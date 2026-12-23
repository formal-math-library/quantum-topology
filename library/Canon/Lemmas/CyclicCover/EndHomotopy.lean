/-
A deck transformation is homotopic to the identity near an end with a circle action.
-/
import Canon.Lemmas.CyclicCover.BoundaryDuality
import Mathlib.Topology.Homotopy.Lifting

/-!
# Ends with a circle action

Let the part of `Zᶜ` near `Z` be a product `ℝ × V` and let `ρ` be a loop of self-maps of `V`
based at the identity, all of whose orbits lift to paths from a point to its translate by `d` in
an infinite cyclic covering.  The lift of the homotopy over the end then shows that the deck
transformation `d` is homotopic to the identity near `Z`.  The translation at the end of a lift is
the same for two orbits whose base points are joined.

## Main results

* `CyclicCovering.lift_apply_one_of_joined`: the translation is constant along paths.
* `CyclicCovering.isDeckHomotopicNear_of_end`: the homotopy.
-/

open Set Topology unitInterval

noncomputable section

namespace CyclicCovering

variable {E : Type} [TopologicalSpace E] [AddAction ℤ E]

/-- If every lift of the loop at `y` ends at the translate by `j` of its start, so does every
lift of the loop at a point joined to `y`. -/
theorem lift_apply_one_of_joined {B Y : Type} [TopologicalSpace B] [TopologicalSpace Y]
    {p : E → B} (hp : IsAddQuotientCoveringMap p ℤ) (F : C(I × Y, B))
    (hF : ∀ y, F (1, y) = F (0, y)) {y y' : Y} (hyy' : Joined y' y) {j : ℤ}
    (h : ∀ γ : C(I, E), (∀ s, p (γ s) = F (s, y)) → γ 1 = j +ᵥ γ 0) (γ : C(I, E))
    (hγ : ∀ s, p (γ s) = F (s, y')) : γ 1 = j +ᵥ γ 0 := by
  have cov := hp.isCoveringMap
  obtain ⟨c⟩ := hyy'
  let start : C(I, B) := ⟨fun r => F (0, c r), by fun_prop⟩
  have hstart : start 0 = p (γ 0) := by
    rw [hγ]
    exact congrArg (fun z => F (0, z)) c.source
  let a : C(I, E) := cov.liftPath start (γ 0) hstart
  have ha : ∀ r, p (a r) = F (0, c r) := fun r =>
    congrFun (cov.liftPath_lifts start (γ 0) hstart) r
  let base : C(I × I, B) := ⟨fun z => F (z.1, c z.2), by fun_prop⟩
  let G : C(I × I, E) := cov.liftHomotopy base a fun r => (ha r).symm
  have hG : ∀ z, p (G z) = F (z.1, c z.2) := fun z =>
    congrFun (cov.liftHomotopy_lifts base a fun r => (ha r).symm) z
  have hG0 : ∀ r, G (0, r) = a r := cov.liftHomotopy_zero base a fun r => (ha r).symm
  -- the side over `y'` is `γ`
  have hside : (fun s => G (s, 0)) = γ := by
    refine cov.eq_of_comp_eq (by fun_prop) γ.continuous (funext fun s => ?_) 0 ?_
    · show p (G (s, 0)) = p (γ s)
      rw [hG, hγ, c.source]
    · rw [hG0]
      exact cov.liftPath_zero start (γ 0) hstart
  -- the ends form the translate of the starts
  have hend : (fun r => G (1, r)) = fun r => j +ᵥ a r := by
    refine cov.eq_of_comp_eq (by fun_prop) ((hp.continuous_const_vadd j).comp a.continuous)
      (funext fun r => ?_) 1 ?_
    · show p (G (1, r)) = p (j +ᵥ a r)
      rw [hG, hp.map_vadd, ha, hF]
    · rw [← hG0]
      exact h ⟨fun s => G (s, 1), by fun_prop⟩ fun s => by
        show p (G (s, 1)) = F (s, y)
        rw [hG, c.target]
  calc γ 1 = G (1, 0) := (congrFun hside 1).symm
    _ = j +ᵥ a 0 := congrFun hend 0
    _ = j +ᵥ γ 0 := by rw [← hG0, congrFun hside 0]

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {Z : Set M}
  {p : E → ↥Zᶜ}

/-- **A circle action at the end.**  If the end of `Zᶜ` is `ℝ × V` and every lift of an orbit of
the loop `ρ` of maps of `V` ends at the translate by `d` of its start, the deck transformation
`d` is homotopic to the identity near `Z`. -/
theorem isDeckHomotopicNear_of_end (hp : IsAddQuotientCoveringMap p ℤ) {V : Type}
    [TopologicalSpace V] [CompactSpace V] (β : C(ℝ × V, ↥Zᶜ)) (hβ : IsOpenEmbedding β)
    (hclosed : ∀ a : ℝ, IsClosed (β '' (Iic a ×ˢ univ)))
    (hcpt : IsCompact (β '' (Iio 0 ×ˢ univ))ᶜ) (ρ : C(I × V, V))
    (hρ : ∀ v, ρ (0, v) = v) {d : ℕ}
    (hmono : ∀ (t : ℝ) (v : V) (γ : C(I, E)), (∀ s, p (γ s) = β (t, ρ (s, v))) →
      γ 1 = (d : ℤ) +ᵥ γ 0) :
    IsDeckHomotopicNear p d := by
  intro N hN hZN
  have hK : IsCompact (Subtype.val ⁻¹' Nᶜ : Set ↥Zᶜ) :=
    Subtype.isCompact_iff.2 (by
      rw [Subtype.image_preimage_coe, inter_eq_right.2 (compl_subset_compl.2 hZN)]
      exact hN.isClosed_compl.isCompact)
  -- below some height the end lies in `N`
  set C : Set (ℝ × V) := β ⁻¹' (Subtype.val ⁻¹' Nᶜ) ∩ Iic 0 ×ˢ univ with hC
  have hCc : IsCompact C := by
    rw [hβ.isEmbedding.isCompact_iff, hC, image_preimage_inter]
    exact hK.inter_right (hclosed 0)
  obtain ⟨b, hb⟩ := (hCc.image continuous_fst).bddBelow
  set a := min 0 (b - 1) with ha
  have hin : ∀ t < a, ∀ v, (β (t, v) : M) ∈ N := fun t ht v => by
    by_contra hmem
    have h0 : t ≤ 0 := ht.le.trans (min_le_left _ _)
    have := hb ⟨(t, v), ⟨hmem, h0, mem_univ v⟩, rfl⟩
    have h1 : t < b - 1 := ht.trans_le (min_le_right _ _)
    linarith
  set A : Set ↥Zᶜ := β '' (Iio a ×ˢ univ) with hA
  have hAc : IsCompact Aᶜ := by
    refine (hcpt.union (((isCompact_Icc (a := a) (b := 0)).prod isCompact_univ).image
      β.continuous)).of_isClosed_subset
      (hβ.isOpenMap _ (isOpen_Iio.prod isOpen_univ)).isClosed_compl fun y hy => ?_
    by_cases hy0 : y ∈ β '' (Iio 0 ×ˢ univ)
    · obtain ⟨z, ⟨hz, -⟩, rfl⟩ := hy0
      refine Or.inr ⟨z, ⟨⟨?_, (mem_Iio.1 hz).le⟩, mem_univ _⟩, rfl⟩
      by_contra hlt
      exact hy ⟨z, ⟨lt_of_not_ge hlt, mem_univ _⟩, rfl⟩
    · exact Or.inl hy0
  have hmemA : ∀ y : ↥Zᶜ, (y : M) ∈ (Subtype.val '' Aᶜ)ᶜ ↔ y ∈ A := fun y => by
    rw [mem_compl_iff, Subtype.val_injective.mem_set_image, mem_compl_iff, not_not]
  refine ⟨(Subtype.val '' Aᶜ)ᶜ, (hAc.image continuous_subtype_val).isClosed.isOpen_compl,
    fun z hz ⟨y, _, hy⟩ => y.2 (hy ▸ hz), fun x hx => ?_, ?_⟩
  · by_cases hxZ : x ∈ Z
    · exact hZN hxZ
    · obtain ⟨⟨t, v⟩, ⟨ht, -⟩, hy⟩ := (hmemA ⟨x, hxZ⟩).1 hx
      have := hin t ht v
      rwa [hy] at this
  -- the homotopy, and its lift
  let W := p ⁻¹' (Subtype.val ⁻¹' (Subtype.val '' Aᶜ)ᶜ)
  have hrange : ∀ x : ↥W, p x ∈ range β := fun x =>
    image_subset_range _ _ ((hmemA (p x)).1 x.2)
  let coord : C(↥W, ℝ × V) :=
    ⟨fun x => hβ.isEmbedding.toHomeomorph.symm ⟨p x, hrange x⟩,
      hβ.isEmbedding.toHomeomorph.symm.continuous.comp
        ((hp.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  have hcoord : ∀ x, β (coord x) = p x := fun x =>
    congrArg Subtype.val (hβ.isEmbedding.toHomeomorph.apply_symm_apply ⟨p x, hrange x⟩)
  have hlt : ∀ x, (coord x).1 < a := fun x => by
    obtain ⟨z, ⟨hz, -⟩, hzx⟩ := (hmemA (p x)).1 x.2
    rw [← hcoord] at hzx
    rw [← hβ.injective hzx]
    exact hz
  let base : C(I × ↥W, ↥Zᶜ) :=
    ⟨fun z => β ((coord z.2).1, ρ (z.1, (coord z.2).2)), by fun_prop⟩
  let f : C(↥W, E) := ⟨Subtype.val, continuous_subtype_val⟩
  have h0 : ∀ x, base (0, x) = p (f x) := fun x => by
    show β ((coord x).1, ρ (0, (coord x).2)) = p x
    rw [hρ, Prod.mk.eta, hcoord]
  let H : C(I × ↥W, E) := hp.isCoveringMap.liftHomotopy base f h0
  have hH : ∀ z, p (H z) = base z := fun z =>
    congrFun (hp.isCoveringMap.liftHomotopy_lifts base f h0) z
  have hH0 : ∀ x : ↥W, H (0, x) = x := hp.isCoveringMap.liftHomotopy_zero base f h0
  refine ⟨H, fun s x => ?_, hH0, fun x => ?_⟩
  · rw [hH]
    exact hin _ (hlt x) _
  · have h1 := hmono (coord x).1 (coord x).2 ⟨fun s => H (s, x), by fun_prop⟩
      fun s => hH (s, x)
    rwa [ContinuousMap.coe_mk, hH0] at h1

end CyclicCovering
