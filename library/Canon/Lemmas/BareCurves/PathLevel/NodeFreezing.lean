/-
Near a transverse solution with a node a branch is joined with a path of structures.
-/
import Canon.Lemmas.BareCurves.Freezing.NodeLocal
import Canon.Lemmas.BareCurves.Labels.Near
import Canon.Lemmas.BareCurves.PathLevel.Room
import Canon.Lemmas.BareCurves.PathLevel.SmallCoefficients

/-!
# From a branch to a path of structures

A solution of a path of perturbations has a node and is transverse.  Near it a branch that it solves
is joined with a path of almost complex structures of the target, for which the solution is a
crossing.

## Main definition

* `BareCurves.IsNodeFreezing`: the coefficients on the way.

## Main result

* `BareCurves.IsTamedFamily.exists_isNodeFreezing`: they exist.
-/

open AlgebraicTopology Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : ℝ → EndoField E X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Orientation (𝓡 3) M} [FiniteDimensional ℝ E]

/-- **From a branch to a path of structures.**  Near the curve `u` with a node the templates `T`
with the coefficients `κ 0` give the same fields as the labels `D` of the branch `k`, and the
coefficients `κ 1` are those of a path of structures, for which `u` is a crossing.  All the way the
solutions near `u` are clean, but for `u` itself. -/
structure IsNodeFreezing (closes : C(Circle, OrientedFrameBundle o) → Prop) (J₀ : ℝ → EndoField E X)
    (O : Set X) (ε : ℝ) {n N : ℕ} (D : Labels σ J (range i) n (Fin N → ℝ))
    (R : Fin N → EndoField E X) (t : ℝ) (u : BareMap (range i)) (k : Fin n) {ν : ℕ}
    (T : Fin ν → EndoField E X) (κ : ℝ → ℝ → BareMap (range i) → Fin ν → ℝ) (c : ℝ → Fin ν → ℝ) :
    Prop where
  isWindowed : IsWindowed (range i) O T fun _ => univ
  isMapContinuous :
    IsMapContinuous (fun x : ℝ × ℝ => σ x.2) (fun x => J x.2) (range i) fun x => κ x.1 x.2
  contDiff : ContDiff ℝ ∞ c
  isWithin : ∀ x ∈ Icc (0 : ℝ) 1, ∀ s v y, IsWithin (σ s) (J s) ε y (∑ j, κ x s v j • T j y) 0
  exists_bound : ∃ C, ∀ x ∈ Icc (0 : ℝ) 1, ∀ s v j, |κ x s v j| ≤ C
  one_eq : ∀ᶠ q in @nhds _ (mapTopology σ J (range i)) (t, u), κ 1 q.1 q.2 = c q.1
  eventually : ∀ x ∈ Icc (0 : ℝ) 1, ∀ P, ∀ᶠ q in 𝓝 x ×ˢ D.near t u k P, q.1 ∈ Icc (0 : ℝ) 1 →
    eulerCharacteristic u.carrier ≤ eulerCharacteristic q.2.1.2.1.carrier →
      (∀ p, ∑ j, κ 0 q.2.1.1 q.2.1.2.1 j • T j (q.2.1.2.1.toFun p) =
        ∑ j, D.label q.2.1.1 q.2.1.2.1 q.2.2 p j • R j (q.2.1.2.1.toFun p)) ∧
      (q.2.1.2.1.IsHolomorphic (fun _ => movedField T (J₀ q.2.1.1) (κ q.1 q.2.1.1 q.2.1.2.1)) →
        IsClean E q.2.1.2.1 ∨ q.2.1.1 = t ∧ u.IsIsomorphic q.2.1.2.1)
  isCrossingFor : IsCrossingFor closes (fun s => movedField T (J₀ s) (c s)) i t u

variable [T2Space X] [SecondCountableTopology X] {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}

/-- **Transverse solutions with a node** can be frozen. -/
theorem IsTamedFamily.exists_isNodeFreezing {closes : C(Circle, OrientedFrameBundle o) → Prop}
    (h : IsTamedFamily w σ J J₀ i) (hcl : IsSpinTest closes)
    {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {m : ℤ} {ε₁ : ℝ}
    (hlim : HasCurveLimits σ J 𝒜 m (Icc 0 1) ε₁) {O : Set X} (hO : IsRoom σ J (range i) 𝒜 m O ε₁)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hδε : 8 * δ < ε) (hε : ε ≤ 1 / 2000) (hε₁ : 20 * ε < ε₁)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hJ₀ : ∀ x, IsWithin (σ t) (J t) δ x (J₀ t x) (J t x))
    {Γ : Family σ J J₀ (range i)} {N : ℕ} {R : Fin N → EndoField E X}
    {D : Labels σ J (range i) Γ.number (Fin N → ℝ)} {u : BareMap (range i)}
    (hu : u ∈ Γ.solutions 𝒜 m t)
    (hΓ : ∀ k p x, IsWithin (σ t) (J t) δ x (Γ.branch t u k p x) (J t x) ∧
      IsWithin (σ t) (J t) δ x (∑ j, D.label t u k p j • R j x) 0)
    (hdef : defects (E := E) i u.toFun 1 = ∅) (hnode : (nodes i u.toFun).Nonempty)
    (hT : IsTransverseWith Γ R D O t u {v | (nodes i v.toFun).Nonempty} (IsMovingNode i u.toFun))
    {k : Fin Γ.number} (hk : u.IsHolomorphic (Γ.branch t u k)) :
    ∃ (ν : ℕ) (T : Fin ν → EndoField E X) (κ : ℝ → ℝ → BareMap (range i) → Fin ν → ℝ)
      (c : ℝ → Fin ν → ℝ), IsNodeFreezing closes J₀ O ε D R t u k T κ c := by
  have hσ := h.isTamed
  have hcu : IsCurveWithin σ J 𝒜 m (Icc 0 1) ε₁ t u (Γ.branch t u k) :=
    ⟨ht, Γ.comp_self t u k, fun p => isWithin_mono (hσ t) hδ (by linarith) (hΓ k p _).1, hk, hu.2.1,
      hu.2.2⟩
  have hun := hlim.isNearlyHolomorphic t u _ hcu
  obtain ⟨μ, R', κ, hκ, hT⟩ := hT
  obtain ⟨⟨W, hR'⟩, hlab, d, r, y, v, θ, hch, hv, B, -, hB, hG⟩ := hT k hk
  have hκu (p) :
      IsWithin (σ t) (J t) δ (u.toFun p) (∑ j, κ t u j • R' k j (u.toFun p)) 0 :=
    Labels.self_of_near hun (hlab ∅) le_rfl p ▸ (hΓ k p _).2
  obtain ⟨ν, T, K, c, hTw, hK, hc, hK1, hKε, hKu, hcr⟩ := h.exists_nodePath hcl hO.isOpen
    hO.disjoint (ε := ε / 3) hδ (by linarith) (by linarith) (by linarith)
    (fun x => isWithin_mono (hσ t) hδ (by linarith) (hJ₀ x)) (hO.apply_pos t ht)
    (hlim.eventually_isWithin t u _ hcu) hdef hnode (hO.nonempty t u _ hcu) hR' hκ hκu hch hv hB hG
  obtain ⟨φ, hφ, hφ1, hφε, hφC, hφu⟩ := h.exists_isWithin_smul hTw.isTemplate hK hun
    (ε := ε / 3) (ε' := ε) (by linarith) (by linarith) fun x _ y => hKε x y
  have hφ' (x) (hx : x ∈ Icc (0 : ℝ) 1) (P) :
      ∀ᶠ q in 𝓝 (x, t) ×ˢ nearly (σ t) (J t) u P, φ q.1.1 q.1.2 q.2.1 = 1 := by
    let := mapTopology (fun x : ℝ × ℝ => σ x.2) (fun x => J x.2) (range i)
    obtain ⟨G, hGφ, hG, huG⟩ := mem_nhds_iff.1 (hφu x hx)
    exact (hG ((x, t), u) huG P).mono fun q hq => hGφ hq
  refine ⟨ν, T, fun x s v j => φ x s v * K x s v j, c, hTw, fun x v P => tendsto_pi_nhds.2 fun j =>
    (hφ x v P).mul ((continuous_apply j).continuousAt.tendsto.comp (hK x v P)), hc,
    fun x hx s v y => hφε x hx s v y, hφC, ?_, fun x hx P => ?_, hcr⟩
  · obtain ⟨G, hGφ, hG, huG⟩ :=
      (@mem_nhds_iff _ (mapTopology (fun x : ℝ × ℝ => σ x.2) (fun x => J x.2) (range i)) _ _).1
        (hφu 1 (by simp))
    refine (@mem_nhds_iff _ (mapTopology σ J (range i)) _ _).2 ⟨{q | ((1, q.1), q.2) ∈ G},
      fun q hq => funext fun j => ?_, fun q hq P => ((tendsto_const_nhds.prodMk_nhds
        tendsto_fst).prodMk tendsto_snd).eventually (hG ((1, q.1), q.2) hq P), huG⟩
    show φ 1 q.1 q.2 * K 1 q.1 q.2 j = c q.1 j
    rw [hK1, show φ 1 q.1 q.2 = 1 from hGφ hq, one_mul]
  · have h1 : Tendsto (fun q : ℝ × (ℝ × Σ v : BareMap (range i), u.carrier → v.carrier) ×
        Fin Γ.number => q.2.1) (𝓝 x ×ˢ D.near t u k P) (𝓝 t ×ˢ nearly (σ t) (J t) u P) :=
      (tendsto_fst.mono_left inf_le_left).comp tendsto_snd
    filter_upwards [h1.eventually (((tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds
      tendsto_fst |>.prodMk tendsto_snd).eventually (hφ' 0 (by simp) P)),
      ((tendsto_fst.prodMk_nhds (tendsto_fst.comp h1)).prodMk (tendsto_snd.comp h1)).eventually
        (hφ' x hx P), h1.eventually (hKu P), tendsto_snd.eventually (hlab P)]
      with q h2 h3 h4 h5 hq hχ
    obtain ⟨h6, h7⟩ := h4 hχ
    refine ⟨fun p => ?_, fun hq' => h7 q.1 hq ?_⟩
    · rw [h5 hχ p, ← h6 p]
      simp_all
    · simp_all

end BareCurves
