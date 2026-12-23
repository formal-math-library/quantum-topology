import Canon.Lemmas.Bordism.Torus.StructuredTransport

/-!
# Structures on a vector space

A structure on a whole vector space is homotopic to the constant one with the same value at `0`, by
scaling towards `0`.  So two structures that agree on the vectors at `0` give cells in one path
component.

## Main definitions

* `HigherBord.StructuredSubset.shrink`: the structures scaled towards `0`.

## Main results

* `HigherBord.StructuredSubset.piZero_mk_cell_eq_of_total_eq`: equal structures.
* `HigherBord.StructuredSubset.piZero_mk_cell_eq_of_total_zero`: structures equal at `0`.
-/

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff Topology

noncomputable section

namespace HigherBord.StructuredSubset

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]
  {n a b : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The tangent spaces of the whole space are the whole space. -/
theorem tangentSpace_carrier_eq_top {N : StructuredSubset F E n V} (hN : N.carrier = univ)
    (v : V) : tangentSpace N.carrier v = ⊤ := by
  rw [hN]
  exact tangentSpace_eq_top_of_mem_nhds Filter.univ_mem

/-- Every vector lies on a structure on the whole space. -/
theorem mem_carrier {N : StructuredSubset F E n V} (hN : N.carrier = univ) (v : V) :
    v ∈ N.carrier := by
  rw [hN]
  trivial

/-- Every vector is tangent to a structure on the whole space. -/
theorem mem_tangentSpace_carrier {N : StructuredSubset F E n V} (hN : N.carrier = univ)
    (v u : V) : u ∈ tangentSpace N.carrier v := by
  rw [tangentSpace_carrier_eq_top hN]
  trivial

/-- **The structures scaled towards zero**: at time `p` the one at `v` is that at `(1 - p) v`. -/
def shrink (M : StructuredSubset F E n V) (hM : M.carrier = univ) :
    StructuredFamily F E n V where
  carrier := M.carrier
  isSubmanifold := M.isSubmanifold
  base z := M.base ⟨(1 - z.2.1) • (z.1 : V), mem_carrier hM _⟩
  continuous_base := M.continuous_base.comp
    (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
      (continuous_subtype_val.comp continuous_fst)).subtype_mk _)
  triv z := (LinearEquiv.ofEq _ _ ((tangentSpace_carrier_eq_top hM (z.1 : V)).trans
    (tangentSpace_carrier_eq_top hM ((1 - z.2.1) • (z.1 : V))).symm)).trans
      (M.triv ⟨(1 - z.2.1) • (z.1 : V), mem_carrier hM _⟩)
  continuous_triv := by
    let φ : {w : V × V // w.1 ∈ M.carrier ∧ w.2 ∈ tangentSpace M.carrier w.1} × Icc (0 : ℝ) 1 →
        {w : V × V // w.1 ∈ M.carrier ∧ w.2 ∈ tangentSpace M.carrier w.1} := fun q =>
      ⟨((1 - q.2.1) • q.1.1.1, q.1.1.2), mem_carrier hM _,
        mem_tangentSpace_carrier hM _ _⟩
    have hφ : Continuous φ :=
      ((((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
        (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)))).prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))).subtype_mk _
    exact M.continuous_triv.comp hφ

variable [FiniteDimensional ℝ V] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- Structures on one manifold that agree on all tangent vectors give cells in one path
component. -/
theorem piZero_mk_cell_eq_of_total_eq (M M' : StructuredSubset F E n V)
    (hc : M'.carrier = M.carrier)
    (htot : ∀ (v u : V) (hv : v ∈ M.carrier) (hu : u ∈ tangentSpace M.carrier v)
      (hv' : v ∈ M'.carrier) (hu' : u ∈ tangentSpace M'.carrier v),
        M'.total ⟨v, hv'⟩ ⟨u, hu'⟩ = M.total ⟨v, hv⟩ ⟨u, hu⟩)
    {f : V → Fin (1 + 1) → ℝ} (hf : ContDiff ℝ ∞ f) {I : Cuts a b} (h : M.Fits f I)
    (h' : M'.Fits f I) :
    SSet.π₀.mk (M.cell f hf I h) = SSet.π₀.mk (M'.cell f hf I h') := by
  refine M.piZero_mk_cell_eq_of_transport M' (g := id) (h := id) contDiff_id contDiff_id
    (fun v hv => hc ▸ hv) (fun v hv => hc ▸ hv) (fun _ _ => rfl) (fun _ _ => rfl) ?_ hf hf
    (fun _ _ => rfl) h
  intro v u u' hu'
  obtain ⟨u', hu''⟩ := u'
  obtain ⟨u, hu⟩ := u
  rw [fderiv_id] at hu'
  change u' = u at hu'
  subst hu'
  exact htot _ _ _ _ _ _

/-- **Structures on the whole space that agree at `0` give cells in one path component.** -/
theorem piZero_mk_cell_eq_of_total_zero (M M' : StructuredSubset F E n V) (hM : M.carrier = univ)
    (hM' : M'.carrier = univ)
    (h0 : ∀ (u : V) (hv : (0 : V) ∈ M.carrier) (hu : u ∈ tangentSpace M.carrier 0)
      (hv' : (0 : V) ∈ M'.carrier) (hu' : u ∈ tangentSpace M'.carrier 0),
        M'.total ⟨0, hv'⟩ ⟨u, hu'⟩ = M.total ⟨0, hv⟩ ⟨u, hu⟩)
    {f : V → Fin (1 + 1) → ℝ} (hf : ContDiff ℝ ∞ f) {I : Cuts a b} (h : M.Fits f I)
    (h' : M'.Fits f I) :
    SSet.π₀.mk (M.cell f hf I h) = SSet.π₀.mk (M'.cell f hf I h') := by
  have key : ∀ (L : StructuredSubset F E n V) (hL : L.carrier = univ) (k : L.Fits f I),
      SSet.π₀.mk (L.cell f hf I k) =
        SSet.π₀.mk (((L.shrink hL).at' 1).cell f hf I k) := by
    intro L hL k
    have k₀ : ((L.shrink hL).at' 0).Fits f I := k
    refine (L.piZero_mk_cell_eq_of_total_eq ((L.shrink hL).at' 0) rfl
      (fun v u _ _ _ _ => ?_) hf k k₀).trans
        ((L.shrink hL).piZero_mk_cell_at_eq_of_homotopy (hf.comp contDiff_fst) k₀.toHomotopy)
    refine L.total_congr (v := ⟨(1 - ((0 : Icc (0 : ℝ) 1) : ℝ)) • v, mem_carrier hL _⟩) ?_ rfl
    simp
  refine (key M hM h).trans (((M.shrink hM).at' 1).piZero_mk_cell_eq_of_total_eq
    ((M'.shrink hM').at' 1) (hM'.trans hM.symm) (fun v u _ _ _ _ => ?_) hf h h' |>.trans
      (key M' hM' h').symm)
  have z : ∀ w : V, (1 - ((1 : Icc (0 : ℝ) 1) : ℝ)) • w = 0 := fun w => by simp
  refine (M'.total_congr (v := ⟨(1 - ((1 : Icc (0 : ℝ) 1) : ℝ)) • v, mem_carrier hM' _⟩)
    (v' := ⟨0, mem_carrier hM' _⟩) (u' := ⟨u, mem_tangentSpace_carrier hM' _ _⟩) (z v)
      rfl).trans ((h0 u (mem_carrier hM _)
        (mem_tangentSpace_carrier hM _ _) _ _).trans ?_)
  exact M.total_congr (v' := ⟨(1 - ((1 : Icc (0 : ℝ) 1) : ℝ)) • v, mem_carrier hM _⟩) (z v).symm rfl

end HigherBord.StructuredSubset
