/-
Near a transverse solution of a perturbation its branches are joined with one structure.
-/
import Canon.Lemmas.BareCurves.Exact.SolvedBranches
import Canon.Lemmas.BareCurves.Freezing.Local
import Canon.Lemmas.BareCurves.Labels.Near

/-!
# Transverse solutions are isolated

Near a clean and transverse solution of a perturbation without parameters, each branch that it
solves is joined with one almost complex structure, by structures that depend on the map.  On the
way the solution stays isolated.

## Main definition

* `BareCurves.IsFreezing`: such a path of structures.

## Main results

* `BareCurves.exists_forall_isFreezing`: these paths exist.
* `BareCurves.eventually_isIsomorphic_of_isFreezing`: the solution is isolated.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Manifold.Orientation (𝓡 3) M} (closes : C(Circle, OrientedFrameBundle o) → Prop)
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

/-- **From a branch to one structure.**  Near the solution `u` the structures `F 0 v` are those of
the branch `k` along the maps `v`.  The structures `F 1 v` are all the same, and `u` has the sign
`s` for them.  At all times `u` is the only solution near `u`. -/
structure IsFreezing (O : Set X) (ε : ℝ) (Λ : StaticFamily σ J (range i)) {N : ℕ}
    (D : Labels (fun _ : Unit => σ) (fun _ => J) (range i) Λ.number (Fin N → ℝ))
    (u : BareMap (range i)) (k : Fin Λ.number) (F : ℝ → BareMap (range i) → EndoField E X)
    (s : ℤˣ) : Prop where
  isMapField : IsMapField (fun _ => σ) (fun _ => J) (fun _ => J) (range i) O ε F
  branch_eq : ∀ P, ∀ᶠ x in D.near () u k P,
    eulerCharacteristic u.carrier ≤ eulerCharacteristic x.1.2.1.carrier →
      ∀ p, Λ.branch () x.1.2.1 x.2 p (x.1.2.1.toFun p) = F 0 x.1.2.1 (x.1.2.1.toFun p)
  one_eq : ∀ v, F 1 v = F 1 u
  isTamed : σ.IsTamed (F 1 u)
  hasSignFor : HasSignFor (F 1 u) i closes u.toFun s
  isIsomorphic : ∀ t P, ∀ᶠ q in 𝓝 t ×ˢ nearly σ J u P,
    eulerCharacteristic u.carrier ≤ eulerCharacteristic q.2.1.carrier →
      q.2.1.IsHolomorphic (fun _ => F q.1 q.2.1) → u.IsIsomorphic q.2.1

variable {closes} in
/-- Only the labels of the branch matter. -/
theorem IsFreezing.congr {O : Set X} {ε : ℝ} {Λ : StaticFamily σ J (range i)} {N : ℕ}
    {D : Labels (fun _ : Unit => σ) (fun _ => J) (range i) Λ.number (Fin N → ℝ)}
    {u : BareMap (range i)} {k k' : Fin Λ.number} {F : ℝ → BareMap (range i) → EndoField E X}
    {s : ℤˣ} (h : IsFreezing closes O ε Λ D u k F s) (hk : D.label () u k' = D.label () u k) :
    IsFreezing closes O ε Λ D u k' F s :=
  { h with
    branch_eq := fun P => by
      have h1 : D.near () u k' P = D.near () u k P := by
        rw [Labels.near, Labels.near, hk]
      exact h1 ▸ h.branch_eq P }

variable {closes} [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V} {K O : Set X}

/-- **Transverse solutions can be frozen.** -/
theorem exists_forall_isFreezing (hcl : IsSpinTest closes)
    (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) (hJ : IsAlmostComplexStructure J)
    (hσ : σ.IsTamed J) (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    {Ω : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ} (hΩ : IsRealVolumeForm J i Ω)
    (hO : IsOpen O) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ Λ : StaticFamily σ J (range i), Λ.IsSmall δ → ∀ {N : ℕ}
      (D : Labels (fun _ : Unit => σ) (fun _ => J) (range i) Λ.number (Fin N → ℝ))
      (u : BareMap (range i)), IsClean E u → IsNearlyHolomorphic σ J u → (∀ p, u.toFun p ∈ K) →
      (∀ p, ∃ q ∈ connectedComponent p, u.toFun q ∈ O) →
      IsTransverseAt Λ D O () u univ (fun _ => False) → ∀ k, u.IsHolomorphic (Λ.branch () u k) →
        ∃ F s, IsFreezing closes O ε Λ D u k F s := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_mapField hcl hw hJ hσ hi hc hΩ hO hK hε
  refine ⟨δ, hδ, fun Λ hΛ N D u hu hun huK huO ⟨m, J', κ, hκ, hκu, hT⟩ k hk => ?_⟩
  obtain ⟨hbr, ⟨C, hC, hCi, hCO, hJC⟩, d, r, y, v, θ, hch, hvel, B, -, hB, hBG⟩ := hT k hk
  have h0 (p) : Λ.branch () u k p (u.toFun p) = J' k 0 (u.toFun p) := by
    have h1 := Labels.self_of_near hun (hbr ∅) le_rfl p
    dsimp only at h1
    rw [hκu] at h1
    exact h1
  have hB' : HasFDerivAt (fun z => y z - ((), κ () (v z)))
      ((0 : (Fin d → ℝ) →L[ℝ] Unit).prod B) 0 := (hasFDerivAt_const () (0 : Fin d → ℝ)).prodMk
        (hB.hasFDerivAt (univ_mem' fun z => mem_univ _))
  obtain ⟨F, s, hF, hF0, hF1, hσF, hs, hF'⟩ := h u hu huK huO (J' k) C hC hCi hCO
    (hJC.mono fun e he x hx => he x hx) (fun p => h0 p ▸ hΛ () u k p _) (fun v => ((), κ () v))
    (fun v A => tendsto_const_nhds.prodMk_nhds ((hκ () v A).comp (tendsto_const_nhds.prodMk
      tendsto_id))) (by rw [hκu]; rfl) hch _
        ((injective_iff_map_eq_zero _).2 fun a ha =>
          by_contra fun h => hBG a h (Prod.ext_iff.1 ha).2)
        hB' hvel
  refine ⟨F, s, hF, fun P => ?_, hF1, hσF, hs, fun t => (hF' t).2⟩
  filter_upwards [hbr P, (tendsto_map.comp (Labels.tendsto_near k)).eventually
    (hF0.filter_mono (le_iSup (fun P => (nearly σ J u P).map Sigma.fst) P))] with x hx hx' hχ p
  exact (hx hχ p).trans (hx' p).symm

omit [SecondCountableTopology X] [T2Space X] in
/-- Near a map that does not solve a branch there are no solutions for branches near this one. -/
theorem Family.IsGivenBy.eventually_not_isHolomorphic {Λ : StaticFamily σ J (range i)}
    {ρ : Unit → BareMap (range i) → ℝ} {N : ℕ} {R : Fin N → EndoField E X} {W : Fin N → Set X}
    {D : Labels (fun _ : Unit => σ) (fun _ => J) (range i) Λ.number (Fin N → ℝ)}
    (h : Λ.IsGivenBy O ρ R W D) (hρ : IsMapContinuous (fun _ => σ) (fun _ => J) (range i) ρ)
    (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    {u : BareMap (range i)} (hu : 0 < ρ () u)
    (hpos : ∀ k p, ∀ v ≠ 0, 0 < σ.toFun (u.toFun p) ![v, Λ.branch () u k p (u.toFun p) v])
    {k : Fin Λ.number} (hk : ¬ u.IsHolomorphic (Λ.branch () u k)) (P : Finset u.carrier) :
    ∀ᶠ x in D.near () u k P, ¬ x.1.2.1.IsHolomorphic (Λ.branch () x.1.2.1 x.2) := by
  exact (h.eventually_isHolomorphic hρ hi
    ⟨univ, univ_mem, fun _ _ => hJ, (hJ.contMDiff.comp contMDiff_snd).contMDiffOn⟩ hσ hu (hpos k)
    P).mono fun x hx hxk => hk (hx hxk)

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] in
/-- **Transverse solutions are isolated**, also while the branches that they solve run through the
structures `F k`. -/
theorem eventually_isIsomorphic_of_isFreezing {Λ : StaticFamily σ J (range i)} {N : ℕ}
    {D : Labels (fun _ : Unit => σ) (fun _ => J) (range i) Λ.number (Fin N → ℝ)} {ε : ℝ}
    {u : BareMap (range i)} {F : Fin Λ.number → ℝ → BareMap (range i) → EndoField E X}
    {s : Fin Λ.number → ℤˣ}
    (hF : ∀ k, u.IsHolomorphic (Λ.branch () u k) → IsFreezing closes O ε Λ D u k (F k) (s k))
    (hu : ∀ k, ¬ u.IsHolomorphic (Λ.branch () u k) → ∀ P, ∀ᶠ x in D.near () u k P,
      ¬ x.1.2.1.IsHolomorphic (Λ.branch () x.1.2.1 x.2))
    {B : ℝ → ∀ v : BareMap (range i), Fin Λ.number → v.carrier → EndoField E X} {θ : ℝ → ℝ} {t : ℝ}
    (hθ : ContinuousAt θ t) {P : Finset u.carrier}
    (hB : ∀ k, ∀ᶠ x in 𝓝 t ×ˢ D.near () u k P,
      eulerCharacteristic u.carrier ≤ eulerCharacteristic x.2.1.2.1.carrier →
        (u.IsHolomorphic (Λ.branch () u k) → ∀ p, B x.1 x.2.1.2.1 x.2.2 p (x.2.1.2.1.toFun p) =
          F k (θ x.1) x.2.1.2.1 (x.2.1.2.1.toFun p)) ∧
        (¬ u.IsHolomorphic (Λ.branch () u k) → ∀ p, B x.1 x.2.1.2.1 x.2.2 p (x.2.1.2.1.toFun p) =
          Λ.branch () x.2.1.2.1 x.2.2 p (x.2.1.2.1.toFun p))) :
    ∀ᶠ q in 𝓝 t ×ˢ nearly σ J u P,
      eulerCharacteristic u.carrier ≤ eulerCharacteristic q.2.1.carrier →
        (∃ k, q.2.1.IsHolomorphic (B q.1 q.2.1 k)) → u.IsIsomorphic q.2.1 := by
  have h1 : Tendsto (fun q : ℝ × Σ v : BareMap (range i), u.carrier → v.carrier => (q.1, (), q.2))
      (𝓝 t ×ˢ nearly σ J u P) (𝓝 t ×ˢ (𝓝 () ×ˢ nearly σ J u P)) :=
    tendsto_fst.prodMk (tendsto_const_nhds.prodMk tendsto_snd)
  refine (h1.eventually (D.eventually_forall (p := fun x =>
    eulerCharacteristic u.carrier ≤ eulerCharacteristic x.2.1.2.1.carrier →
      x.2.1.2.1.IsHolomorphic (B x.1 x.2.1.2.1 x.2.2) → u.IsIsomorphic x.2.1.2.1) fun k => ?_)).mono
    fun q hq hχ ⟨k, hk⟩ => hq k hχ hk
  by_cases hk : u.IsHolomorphic (Λ.branch () u k)
  · filter_upwards [hB k, ((Tendsto.comp hθ tendsto_fst).prodMk ((Labels.tendsto_near k).comp
      tendsto_snd)).eventually ((hF k hk).isIsomorphic (θ t) P)] with x hx hx' hχ hxk
    exact hx' hχ ((isHolomorphic_congr ((hx hχ).1 hk)).1 hxk)
  · filter_upwards [hB k, tendsto_snd.eventually (hu k hk P)] with x hx hx' hχ hxk
    exact absurd ((isHolomorphic_congr ((hx hχ).2 hk)).1 hxk) hx'

end BareCurves
