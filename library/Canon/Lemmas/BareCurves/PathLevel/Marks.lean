/-
Marked solutions of a path of perturbations.
-/
import Canon.Lemmas.BareCurves.CleanFamily
import Canon.Lemmas.BareCurves.CompactMaps
import Canon.Lemmas.BareCurves.CurveCount.Parameters
import Canon.Lemmas.BareCurves.Exact.Basic
import Canon.Lemmas.BareCurves.Freezing.RigidSections
import Canon.Lemmas.BareCurves.PathLevel.NodeCurves

/-!
# Marked solutions

A path of perturbations becomes generic in steps.  The solutions at its ends and the crossings of
earlier steps must stay: near them the branches are paths of almost complex structures of the
target, and labels give these structures.

## Main definitions

* `BareCurves.Family.IsPathNear`: solutions near which the branches are paths of structures.
* `BareCurves.Family.IsMarkedBy`: labels that give the structures near a solution.
* `BareCurves.IsFixed`: such solutions that are regular, and clean or pass a node.

## Main result

* `BareCurves.exists_forall_eventually_isFixed`: the solutions near a fixed one are fixed.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : ℝ → EndoField E X}

section Paths

variable {L : Set X} (Γ : Family σ J J₀ L) {N : ℕ} (R : Fin N → EndoField E X)
  (D : Labels σ J L Γ.number (Fin N → ℝ))

/-- On an open set of maps round the solution `u` the branches that it solves belong to `Q` and are
**paths of structures** `J'` of the target. -/
def Family.IsPathNear (Q : ℝ × BareMap L → Fin Γ.number → Prop) (t : ℝ) (u : BareMap L)
    (J' : Fin Γ.number → ℝ → EndoField E X) : Prop :=
  ∃ G, IsOpen[mapTopology σ J L] G ∧ (t, u) ∈ G ∧ ∀ q ∈ G, ∃ π : Equiv.Perm (Fin Γ.number),
    ∀ k, u.IsHolomorphic (Γ.branch t u k) → Q q (π k) ∧ ∀ p, ∀ x ∈ connectedComponent (q.2.toFun p),
      Γ.branch q.1 q.2 (π k) p x = J' k q.1 x

/-- **The labels `D` give** the branch `k` of a map. -/
def Family.IsLabelledAt (q : ℝ × BareMap L) (k : Fin Γ.number) : Prop :=
  ∀ p, ∀ x ∈ connectedComponent (q.2.toFun p),
    Γ.branch q.1 q.2 k p x = movedField R (J₀ q.1) (D.label q.1 q.2 k p) x

/-- On an open set of maps round the solution `u` the branches that it solves are the structures
`J'`, and **the labels `D` give them** with the templates `R`. -/
def Family.IsMarkedBy (t : ℝ) (u : BareMap L) (J' : Fin Γ.number → ℝ → EndoField E X) : Prop :=
  ∃ G, IsOpen[mapTopology σ J L] G ∧ (t, u) ∈ G ∧ ∀ q ∈ G, ∃ π : Equiv.Perm (Fin Γ.number),
    ∀ k, u.IsHolomorphic (Γ.branch t u k) → ∀ p, ∀ x ∈ connectedComponent (q.2.toFun p),
      Γ.branch q.1 q.2 (π k) p x = J' k q.1 x ∧
        movedField R (J₀ q.1) (D.label q.1 q.2 (π k) p) x = J' k q.1 x

variable {Γ R D}

theorem Family.IsMarkedBy.isPathNear {t : ℝ} {u : BareMap L}
    {J' : Fin Γ.number → ℝ → EndoField E X} (h : Γ.IsMarkedBy R D t u J') :
    Γ.IsPathNear (Γ.IsLabelledAt R D) t u J' := by
  obtain ⟨G, hG, hu, h⟩ := h
  exact ⟨G, hG, hu, fun q hq => (h q hq).imp fun π hπ k hk => ⟨fun p x hx =>
    (hπ k hk p x hx).1.trans (hπ k hk p x hx).2.symm, fun p x hx => (hπ k hk p x hx).1⟩⟩

end Paths

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Orientation (𝓡 3) M} (closes : C(Circle, OrientedFrameBundle o) → Prop)

/-- The solution `u` is **fixed**: near it the branches that it solves belong to `Q`, and these are
paths of structures with support in `O`, for which `u` is regular.  It is clean, or passes a
node. -/
def IsFixed (O : Set X) (Γ : Family σ J J₀ (range i))
    (Q : ℝ × BareMap (range i) → Fin Γ.number → Prop) (t : ℝ) (u : BareMap (range i)) : Prop :=
  (∀ p, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) ∧
  ∃ (N : ℕ) (R : Fin N → EndoField E X) (c : Fin Γ.number → ℝ → Fin N → ℝ),
    IsWindowed (range i) O R (fun _ => univ) ∧ (∀ k, ContDiff ℝ ∞ (c k)) ∧
    Γ.IsPathNear Q t u (fun k s => movedField R (J₀ s) (c k s)) ∧
    ∀ k, u.IsHolomorphic (Γ.branch t u k) →
      IsAlmostComplexStructure (movedField R (J₀ t) (c k t)) ∧
      (σ t).IsTamed (movedField R (J₀ t) (c k t)) ∧
      (∃ s, HasSignFor (movedField R (J₀ t) (c k t)) i closes u.toFun s) ∧
      (IsClean E u ∨ PassesNode (fun s => movedField R (J₀ s) (c k s)) t u)

variable [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] {closes} {K : Set X}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {n : ℤ} {a ε₀ : ℝ}

/-- **The solutions near a fixed one** are clean and fixed, or isomorphic to it. -/
theorem exists_forall_eventually_isFixed (hcl : IsSpinTest closes) (hJ : ∀ t, IsSmoothFamily J t)
    (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    {Ω : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ}
    (hΩ : ∀ t, IsRealVolumeForm (J t) i (Ω t)) (hK : IsCompact K) (hε₀ : 0 < ε₀)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, IsConfined (σ t) (J t) 𝒜 n K a ε₀) :
    ∃ ε > 0, ∀ (J₀ : ℝ → EndoField E X) (Γ : Family σ J J₀ (range i)),
      (∀ t, IsSmoothFamily J₀ t) → (∀ t, (σ t).IsTamed (J₀ t)) → (∀ t m, J₀ t (i m) = J t (i m)) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x, IsWithin (σ t) (J t) ε x (Γ.branch t u k p x) (J t x)) →
      ∀ m ≥ n, ∀ (O : Set X) (Q : ℝ × BareMap (range i) → Fin Γ.number → Prop),
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Γ.solutions 𝒜 m t, IsFixed closes O Γ Q t u →
        (¬ IsClean E u → IsFlat J₀ i K t ∧ ∀ᶠ s in 𝓝[≠] t,
          ∀ v ∈ Γ.solutions 𝒜 (eulerCharacteristic u.carrier) s, IsClean E v) →
        ∀ᶠ q in near (Γ.solutions 𝒜 m) t u,
          IsClean E q.2 ∧ IsFixed closes O Γ Q q.1 q.2 ∨
            ¬ IsClean E u ∧ q.1 = t ∧ q.2.IsIsomorphic u := by
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_forall_symm hJ hσ hσ' hi hK hε₀ hA
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_forall_near_le hJ hσ hσ' hK hε₀ hA
  refine ⟨min (min ε₁ ε₂) ε₀, by positivity, fun J₀ Γ hJ₀ hσ₀ hJJ hΓ m hm O Q t ht u hu hf hnode =>
    ?_⟩
  have hsmall {δ : ℝ} (hδ : min (min ε₁ ε₂) ε₀ ≤ δ) : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x,
      IsWithin (σ t) (J t) δ x (Γ.branch t u k p x) (J t x) := fun t ht u k p x =>
    isWithin_mono (hσ t) (by positivity) hδ (hΓ t ht u k p x)
  obtain ⟨himm, N', R', c, hR', hc', ⟨G, hG, huG, hGq⟩, hk⟩ := hf
  have hun : u ∈ Γ.solutions 𝒜 n t := ⟨hu.1, hm.le.trans hu.2.1, hu.2.2⟩
  have hnear : near (Γ.solutions 𝒜 m) t u ≤ near (Γ.solutions 𝒜 n) t u :=
    inf_le_inf_left _ (principal_mono.2 fun q hq => ⟨hq.1, hm.le.trans hq.2.1, hq.2.2⟩)
  let A (k : Fin Γ.number) (s : ℝ) : EndoField E X := movedField R' (J₀ s) (c k s)
  have hAs {k} (hk' : u.IsHolomorphic (Γ.branch t u k)) : IsSmoothFamily (A k) t :=
    hR'.isTemplate.isSmoothFamily_movedPath (hJ₀ t) (hc' k) (hk k hk').1
  have hAi (k s m) : A k s (i m) = J s (i m) := by
    obtain ⟨C, -, hCL, hRC⟩ := hR'.isTemplate.exists_support
    exact (movedField_eq fun j => .inr (hRC j _ fun h => hCL.le_bot ⟨h, mem_range_self m⟩)).trans
      (hJJ s m)
  have hAΩ {k s} (h : IsAlmostComplexStructure (A k s))
      (h' : (σ s).IsTamed (A k s)) : ∃ Ω, IsRealVolumeForm (A k s) i Ω :=
    (hΩ s).exists_of_isTamed (hJ s).isAlmostComplexStructure h (hσ s) h' fun m => hAi k s m
  have hAσ {k} (hk' : u.IsHolomorphic (Γ.branch t u k)) : ∀ᶠ s in 𝓝 t, (σ s).IsTamed (A k s) :=
    (continuous_id.prodMk (hc' k).continuous).continuousAt.eventually
      (hR'.isTemplate.eventually_isTamed_fst hσ' (hJ t).isAlmostComplexStructure (hJ₀ t) hσ₀
        (hk k hk').1 (hk k hk').2.1)
  have hle : near (Γ.solutions 𝒜 m) t u ≤ nearbyAt σ J t u := hnear.trans
    (h₂ J₀ Γ (hsmall ((min_le_left _ _).trans (min_le_right _ _))) t ht u)
  have hle' : near (Γ.solutions 𝒜 m) t u ≤ around t u := hle.trans (by
    rw [nearbyAt_eq]
    exact inf_le_left)
  have hfst : Tendsto Prod.fst (near (Γ.solutions 𝒜 m) t u) (𝓝 t) :=
    tendsto_fst.mono_left (hle.trans (nearbyAt_le t u))
  have hsol : ∀ᶠ q in near (Γ.solutions 𝒜 m) t u, q.2 ∈ Γ.solutions 𝒜 m q.1 :=
    mem_inf_of_right (mem_principal_self _)
  have huK : ∀ p, u.toFun p ∈ K := by
    obtain ⟨⟨k, hk⟩, hu⟩ := hun
    exact (hA t ht u _ (fun p => hsmall (min_le_right _ _) t ht u k p _) hk hu.1 hu.2).1
  -- the curves near `u` for one branch
  have hcore (k) (hk' : u.IsHolomorphic (Γ.branch t u k)) : ∀ᶠ q in near (Γ.solutions 𝒜 m) t u,
      q.2.IsHolomorphic (fun _ => A k q.1) → (∃ s, HasSignFor (A k q.1) i closes q.2.toFun s) ∧
        (IsClean E q.2 ∨ ¬ IsClean E u ∧ q.1 = t ∧ q.2.IsIsomorphic u) := by
    obtain ⟨hAk, hσk, hs, h⟩ := hk k hk'
    have h1 : ∀ᶠ s in 𝓝 t, IsAlmostComplexStructure (A k s) := by
      obtain ⟨O, hO, hO', -⟩ := hAs hk'
      exact mem_of_superset hO hO'
    have h2 := eventually_exists_hasSignFor (hi t) hcl (hAs hk') hσk himm hc
      ((hAσ hk').mono fun s hs m v w h => eq_zero_of_threefoldDeriv_eq (hi s) hs h)
      ((h1.and (hAσ hk')).mono fun s hs => hAΩ hs.1 hs.2) hs
      (fun hu' => ⟨h.resolve_left hu', fun m hm => ?_⟩)
    · have h3 : ∀ᶠ s in 𝓝 t, ¬ IsClean E u → s ≠ t →
          ∀ v ∈ Γ.solutions 𝒜 (eulerCharacteristic u.carrier) s, IsClean E v := by
        by_cases hu' : IsClean E u
        · exact .of_forall fun s h => absurd hu' h
        · exact (eventually_nhdsWithin_iff.1 (hnode hu').2).mono fun s h _ => h
      filter_upwards [hle' h2, hsol, hfst.eventually h3] with q h3 h4 h5 h6
      refine (h3 h6).imp_right fun h7 => or_iff_not_imp_left.2 fun h8 => ?_
      obtain ⟨h9, ⟨e⟩, h10⟩ := h7.resolve_left h8
      have h11 : q.1 = t := by_contra fun h11 => h8 (h5 h9 h11 q.2 ⟨h4.1,
        (eulerCharacteristic_eq_of_homeomorph e.toHomeomorph).le, h4.2.2⟩)
      exact ⟨h9, h11, h10 h11⟩
    · obtain ⟨C, hC, hCL, hRC⟩ := hR'.isTemplate.exists_support
      obtain ⟨p, hp⟩ := hm
      exact (hnode hu').1.congr (J' := A k) hC.isClosed hCL (fun s x hx =>
        movedField_eq fun j => .inr (hRC j x hx)) m (hp ▸ huK p)
  have hall : ∀ᶠ q in near (Γ.solutions 𝒜 m) t u, ∀ k, u.IsHolomorphic (Γ.branch t u k) →
      IsAlmostComplexStructure (A k q.1) ∧ (σ q.1).IsTamed (A k q.1) ∧
      (q.2.IsHolomorphic (fun _ => A k q.1) → (∃ s, HasSignFor (A k q.1) i closes q.2.toFun s) ∧
        (IsClean E q.2 ∨ ¬ IsClean E u ∧ q.1 = t ∧ q.2.IsIsomorphic u)) := by
    refine eventually_all.2 fun k => ?_
    by_cases hk' : u.IsHolomorphic (Γ.branch t u k)
    · obtain ⟨O, hO, hO', -⟩ := hAs hk'
      filter_upwards [hfst.eventually hO, hfst.eventually (hAσ hk'), hcore k hk'] with q h1 h2 h3 _
        using ⟨hO' _ h1, h2, h3⟩
    · exact .of_forall fun q h => absurd h hk'
  filter_upwards [hall, hsol, hle (mem_nearbyAt_of_isOpen hG huG),
    hnear (h₁ J₀ Γ (hsmall ((min_le_left _ _).trans (min_le_left _ _))) t ht u hun A
      fun k hk' => ⟨hAs hk', (hk k hk').2.1, (hk k hk').2.2.1.choose_spec.isHolomorphic⟩)]
    with q h1 ⟨⟨j, hj⟩, _⟩ h2 h3
  obtain ⟨π, hπ⟩ := hGq q h2
  have h4 (j) (hj : q.2.IsHolomorphic (Γ.branch q.1 q.2 j)) :
      u.IsHolomorphic (Γ.branch t u (π.symm j)) := h3 π
    (fun k hk' p => (hπ k hk').2 p _ mem_connectedComponent) j hj
  have h5 (j) (hj : q.2.IsHolomorphic (Γ.branch q.1 q.2 j)) :=
    h1 _ (h4 j hj)
  have h6 (j) (hj : q.2.IsHolomorphic (Γ.branch q.1 q.2 j)) := (h5 j hj).2.2
    ((isHolomorphic_congr fun p => by
      have h6 := (hπ _ (h4 j hj)).2 p _ mem_connectedComponent
      rwa [π.apply_symm_apply] at h6).1 hj)
  refine or_iff_not_imp_right.2 fun h7 => ?_
  have h8 : IsClean E q.2 := (h6 j hj).2.resolve_right h7
  refine ⟨h8, h8.2.2.1, N', R', fun j => c (π.symm j), hR', fun j => hc' _,
    ⟨G, hG, h2, fun q' hq' => ?_⟩,
    fun j hj => ⟨(h5 j hj).1, (h5 j hj).2.1, (h6 j hj).1, .inl h8⟩⟩
  obtain ⟨π', hπ'⟩ := hGq q' hq'
  exact ⟨π.symm.trans π', fun j hj => hπ' _ (h4 j hj)⟩

end BareCurves
