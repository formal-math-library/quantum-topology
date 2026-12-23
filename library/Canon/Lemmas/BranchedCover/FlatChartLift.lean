/-
Flat charts of the covering space of a double branched covering.
-/
import Canon.Lemmas.BranchedCover.FlatChart
import Canon.Lemmas.BranchedCover.TubeLift

/-!
# Flat charts lift to a double branched covering

Let `p : M → X` be a double covering branched along `B`, and let a flat chart of `(X, B)` be
given: an open set of `X` with a homeomorphism onto `ℂ × ℝ` that carries `B` to the axis.  Then
the preimage of the open set is the domain of a flat chart of `(M, p ⁻¹' B)` in which `p` is the
map `(z, t) ↦ (z ^ 2, t)`.

The proof pulls `p` back along the inverse of the chart.  The pullback is a double covering of
`ℝ × ℂ` branched along the line `ℝ × {0}`, so by uniqueness it is the model `(s, w) ↦ (s, w ^ 2)`;
and the pullback is the preimage of the domain of the chart.

## Main result

* `BranchedCover.FlatChart.exists_lift`: the lifted chart.
-/

open Set Topology Manifold3

noncomputable section

namespace BranchedCover

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X] {p : M → X} {B : Set X}

/-- **Flat charts lift.**  Over a flat chart of the base and the branch set, a double branched
covering is the map `(z, t) ↦ (z ^ 2, t)`: the preimage of the domain of the chart is the
domain of a flat chart of the covering space and the preimage of the branch set, in which the
covering is this map. -/
theorem FlatChart.exists_lift (hp : IsDoubleBranchedCover p B) (c : FlatChart X B) :
    ∃ c' : FlatChart M (p ⁻¹' B), c'.source = p ⁻¹' c.source ∧
      ∀ (y : M) (hy : y ∈ c'.source) (hy' : p y ∈ c.source),
        c.toHomeomorph ⟨p y, hy'⟩ =
          ((c'.toHomeomorph ⟨y, hy⟩).1 ^ 2, (c'.toHomeomorph ⟨y, hy⟩).2) := by
  have hpc := continuous_of_isDoubleBranchedCover hp
  -- the inverse of the chart, with the real coordinate first
  let τ : ℝ × ℂ → X := fun q => c.toHomeomorph.symm (q.2, q.1)
  have hτ : Continuous τ :=
    continuous_subtype_val.comp (c.toHomeomorph.symm.continuous.comp (by fun_prop))
  have hτo : IsOpenMap τ :=
    (c.isOpen_source.isOpenMap_subtype_val.comp c.toHomeomorph.symm.isOpenMap).comp
      (Homeomorph.prodComm ℝ ℂ).isOpenMap
  have hτi : Function.Injective τ := fun q q' h => by
    have h1 := c.toHomeomorph.symm.injective (Subtype.ext h)
    exact Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1)
  have hτc : ∀ x : c.source, τ ((c.toHomeomorph x).2, (c.toHomeomorph x).1) = x := fun x => by
    simp [τ]
  have hτs : ∀ q, τ q ∈ c.source := fun q => (c.toHomeomorph.symm (q.2, q.1)).2
  -- the pullback of the covering along the inverse of the chart
  have hP := isDoubleBranchedCover_pullback_fst hp hτ hτo
    fun q => ⟨univ, Filter.univ_mem, hτi.injOn⟩
  have hset : τ ⁻¹' B = {q : ℝ × ℂ | q.2 = 0} := by
    ext q
    have h1 := c.mem_iff (c.toHomeomorph.symm (q.2, q.1))
    rw [Homeomorph.apply_symm_apply] at h1
    exact h1
  rw [hset] at hP
  have hne : ({q : ℝ × ℂ | q.2 = 0}).Nonempty := ⟨(0, 0), rfl⟩
  have hpc' : PathConnectedSpace ↥({q : ℝ × ℂ | q.2 = 0}ᶜ) :=
    FundamentalGroup.pathConnectedSpace_of_circleProd puncturedHomeomorph
  have hopen : IsOpen ({q : ℝ × ℂ | q.2 = 0}ᶜ) :=
    (isClosed_eq continuous_snd continuous_const).isOpen_compl
  have hlpc : LocallyPathConnectedSpace ↥({q : ℝ × ℂ | q.2 = 0}ᶜ) :=
    hopen.locallyPathConnectedSpace
  obtain ⟨φ, hφ⟩ := exists_homeomorph_of_isDoubleBranchedCover isDoubleBranchedCover_real_prod_sq
    hP hne (x := ⟨(0, 1), by simp⟩) fun χ χ' hχ hχ' => monoidHom_zmod_two_eq_of_punctured _ hχ hχ'
  -- the preimage of the domain of the chart is the pullback
  have hmem : ∀ x : {x : (ℝ × ℂ) × M // τ x.1 = p x.2}, x.1.2 ∈ p ⁻¹' c.source := fun x => by
    show p x.1.2 ∈ c.source
    rw [← x.2]
    exact hτs _
  let Ψ : ↥(p ⁻¹' c.source) ≃ₜ {x : (ℝ × ℂ) × M // τ x.1 = p x.2} :=
    { toFun := fun y => ⟨(((c.toHomeomorph ⟨p y, y.2⟩).2, (c.toHomeomorph ⟨p y, y.2⟩).1), y),
        hτc ⟨p y, y.2⟩⟩
      invFun := fun x => ⟨x.1.2, hmem x⟩
      left_inv := fun y => rfl
      right_inv := fun x => by
        refine Subtype.ext (Prod.ext (hτi ?_) rfl)
        rw [hτc]
        exact x.2.symm
      continuous_toFun := by
        have h1 : Continuous fun y : ↥(p ⁻¹' c.source) => c.toHomeomorph ⟨p y, y.2⟩ :=
          c.toHomeomorph.continuous.comp
            (Continuous.subtype_mk (hpc.comp continuous_subtype_val) _)
        exact Continuous.subtype_mk (Continuous.prodMk
          (Continuous.prodMk (continuous_snd.comp h1) (continuous_fst.comp h1))
          continuous_subtype_val) _
      continuous_invFun :=
        Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) hmem }
  -- in the model the covering is the squaring map
  have key : ∀ y : ↥(p ⁻¹' c.source), c.toHomeomorph ⟨p y, y.2⟩ =
      ((φ.symm (Ψ y)).2 ^ 2, (φ.symm (Ψ y)).1) := fun y => by
    have h1 := hφ (φ.symm (Ψ y))
    rw [φ.apply_symm_apply] at h1
    have h2 : (((c.toHomeomorph ⟨p y, y.2⟩).2, (c.toHomeomorph ⟨p y, y.2⟩).1) : ℝ × ℂ) =
        ((φ.symm (Ψ y)).1, (φ.symm (Ψ y)).2 ^ 2) := h1
    exact Prod.ext (congrArg Prod.snd h2) (congrArg Prod.fst h2)
  refine ⟨{ source := p ⁻¹' c.source
            isOpen_source := c.isOpen_source.preimage hpc
            toHomeomorph := (Ψ.trans φ.symm).trans (Homeomorph.prodComm ℝ ℂ)
            mem_iff := fun y => ?_ }, rfl, fun y hy hy' => ?_⟩
  · have h1 := c.mem_iff ⟨p y, y.2⟩
    rw [key y] at h1
    show p y ∈ B ↔ (φ.symm (Ψ y)).2 = 0
    rw [h1]
    exact pow_eq_zero_iff two_ne_zero
  · exact key ⟨y, hy⟩

end BranchedCover
