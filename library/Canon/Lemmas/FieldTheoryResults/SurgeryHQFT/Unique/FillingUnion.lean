/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Cylinder.Orientation
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Parts

/-!
# Fillings carried into a manifold

A finite family of fillings carried by smooth orientation preserving injections with disjoint
images into one manifold with empty incoming end gives a filling by that manifold, the coloured
graph being the union of the images.

## Main results

* `FieldTheoryResults.HQFTUnique.isBoxEmbedding_comp`: box embeddings move along such injections.
* `FieldTheoryResults.HQFTUnique.exists_filling_of_family`: the filling, with the images of the graphs.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT FieldTheoryResults.SurgeryHQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.HQFTUnique

/-- An orientation preserving map carries interior points to interior points. -/
theorem mapsTo_interior {W W' : HQFT.Cobordism.{0} 2} {j : W.W → W'.W}
    (hj : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j)
    (hp : W.orientation.IsPreserving W'.orientation j) :
    MapsTo j ((𝓡∂ (2 + 1)).interior W.W) ((𝓡∂ (2 + 1)).interior W'.W) := fun p hpi => by
  refine ((hj p).mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv ?_ hpi
  exact (LinearMap.equivOfDetNeZero (show EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ]
    EuclideanSpace ℝ (Fin (2 + 1)) from mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j p).toLinearMap
      fun h0 => (hp p).ne' (by rw [h0, mul_zero])).surjective

/-- A box embedding followed by a smooth orientation preserving injection is a box embedding. -/
theorem isBoxEmbedding_comp {W W' : HQFT.Cobordism.{0} 2} {j : W.W → W'.W}
    (hj : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j)
    (hp : W.orientation.IsPreserving W'.orientation j) (hinj : Function.Injective j)
    {e : ℝ × ℝ × ℝ → W.W} (he : IsBoxEmbedding W e) : IsBoxEmbedding W' (j ∘ e) := by
  obtain ⟨U, hU, hbox, hsm, hi, hm, hpres⟩ := he
  refine ⟨U, hU, hbox, hj.comp_contMDiffOn hsm, fun p hp q hq h => hi hp hq (hinj h),
    fun p hp' => mapsTo_interior hj hp (hm hp'), fun p hp' => ?_⟩
  exact Manifold.Orientation.PreservesAt.comp
    ((W.orientation.preservesAt_toOrientation_iff W'.orientation (e p)).2 (hp (e p)))
    (hpres p hp') ((hj _).mdifferentiableAt (by simp))
    ((hsm.contMDiffAt (hU.mem_nhds hp')).mdifferentiableAt (by simp))

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- **Fillings carried into one manifold with disjoint images form a filling by it.** -/
theorem exists_filling_of_family {ι : Type} [Fintype ι] (P : ι → Filling S φ)
    (Q₀ : XCobordism.{0} PUnit.{1} PUnit.unit 2) (hQ : IsEmpty Q₀.base₀.M)
    (j : ∀ i, (P i).bare.W → Q₀.W)
    (hj : ∀ i, ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (j i))
    (hp : ∀ i, (P i).bare.orientation.IsPreserving Q₀.orientation (j i))
    (hinj : ∀ i, Function.Injective (j i))
    (hdisj : Pairwise fun i i' => Disjoint (range (j i)) (range (j i')))
    (g : C(↥(⋃ i, j i '' (P i).graph.support)ᶜ, X))
    (hg : ∀ i w h h', g ⟨j i w, h'⟩ = (P i).map ⟨w, h⟩)
    (hb : ∀ p ∈ Q₀.base₁.basepoints, ∀ h, g ⟨Q₀.incl₁ p, h⟩ = x) :
    ∃ (Γ : RibbonGraph Q₀.toCobordism) (map : C(↥Γ.supportᶜ, X))
      (hmap : ∀ p ∈ Q₀.base₁.basepoints, ∀ h : Q₀.incl₁ p ∈ Γ.supportᶜ,
        map ⟨Q₀.incl₁ p, h⟩ = x)
      (u : Colouring S φ Γ map)
      (F : ∀ i, (P i).GraphImage ⟨Q₀, hQ, Γ, map, hmap, u⟩ (j i)),
      (∀ y h h', map ⟨y, h⟩ = g ⟨y, h'⟩) ∧
        Γ.support = ⋃ i, j i '' (P i).graph.support ∧
        Function.Bijective (fun ic : Σ i, Fin (P i).graph.coupons => (F ic.1).index ic.2) := by
  classical
  let e : Fin (Fintype.card (Σ i, Fin (P i).graph.coupons)) ≃ Σ i, Fin (P i).graph.coupons :=
    (Fintype.equivFin _).symm
  let sz : (Σ i, Fin (P i).graph.coupons) → ℕ := fun d => (P d.1).graph.size d.2
  let A : (Σ c, Fin (sz (e c))) ≃ Σ i, (P i).graph.Arc :=
    (Equiv.sigmaCongrLeft (β := fun d => Fin (sz d)) e).trans
      (Equiv.sigmaAssoc fun i c => Fin ((P i).graph.size c))
  let π : Equiv.Perm (Σ c, Fin (sz (e c))) :=
    A.trans ((Equiv.sigmaCongrRight fun i => (P i).graph.perm).trans A.symm)
  have hA : ∀ a, A (π a) = ⟨(A a).1, (P (A a).1).graph.perm (A a).2⟩ := fun a =>
    A.apply_symm_apply _
  let arc : (Σ c, Fin (sz (e c))) → ℝ × ℝ × ℝ → Q₀.W := fun a =>
    j (A a).1 ∘ (P (A a).1).graph.arc (A a).2
  let cpn : Fin (Fintype.card (Σ i, Fin (P i).graph.coupons)) → ℝ × ℝ × ℝ → Q₀.W := fun c =>
    j (e c).1 ∘ (P (e c).1).graph.coupon (e c).2
  have hend : ∀ b : Σ i, (P i).graph.Arc, ∀ a, A a = b → ∀ s t z,
      cpn a.1 (portPlace (sz (e a.1)) a.2 s, t, z) =
        j b.1 ((P b.1).graph.coupon b.2.1 (portPlace ((P b.1).graph.size b.2.1) b.2.2 s, t, z)) := by
    rintro _ a rfl s t z
    rfl
  have hcoup : ∀ d d' : Σ i, Fin (P i).graph.coupons, d ≠ d' →
      Disjoint ((j d.1 ∘ (P d.1).graph.coupon d.2) '' box)
        ((j d'.1 ∘ (P d'.1).graph.coupon d'.2) '' box) := by
    rintro ⟨i, c⟩ ⟨i', c'⟩ h
    simp only [image_comp]
    by_cases hi : i = i'
    · subst hi
      exact disjoint_image_of_injective (hinj i)
        ((P i).graph.coupon_disjoint c c' fun hc => h (by rw [hc]))
    · exact (hdisj hi).mono (image_subset_range _ _) (image_subset_range _ _)
  have harc : ∀ d d' : Σ i, (P i).graph.Arc, d ≠ d' →
      Disjoint ((j d.1 ∘ (P d.1).graph.arc d.2) '' box)
        ((j d'.1 ∘ (P d'.1).graph.arc d'.2) '' box) := by
    rintro ⟨i, c⟩ ⟨i', c'⟩ h
    simp only [image_comp]
    by_cases hi : i = i'
    · subst hi
      exact disjoint_image_of_injective (hinj i)
        ((P i).graph.arc_disjoint c c' fun hc => h (by rw [hc]))
    · exact (hdisj hi).mono (image_subset_range _ _) (image_subset_range _ _)
  have hmeet : ∀ (b : Σ i, (P i).graph.Arc) (d : Σ i, Fin (P i).graph.coupons), ∀ p ∈ box,
      ∀ q ∈ box, j b.1 ((P b.1).graph.arc b.2 p) = j d.1 ((P d.1).graph.coupon d.2 q) →
        (p.2.1 = 1 ∧ d = ⟨b.1, b.2.1⟩) ∨ (p.2.1 = 0 ∧ d = ⟨b.1, ((P b.1).graph.perm b.2).1⟩) := by
    rintro ⟨i, a⟩ ⟨i', c⟩ p hp q hq h
    by_cases hi : i = i'
    · subst hi
      rcases (P i).graph.arc_coupon a c p hp q hq (hinj i h) with ⟨h₁, rfl⟩ | ⟨h₀, rfl⟩
      exacts [Or.inl ⟨h₁, rfl⟩, Or.inr ⟨h₀, rfl⟩]
    · exact absurd h ((hdisj hi).ne_of_mem (mem_range_self _) (mem_range_self _))
  let Γ : RibbonGraph Q₀.toCobordism := {
    coupons := Fintype.card (Σ i, Fin (P i).graph.coupons)
    size := fun c => sz (e c)
    size_pos := fun c => (P (e c).1).graph.size_pos _
    perm := π
    coupon := cpn
    arc := arc
    isBoxEmbedding_coupon := fun c =>
      isBoxEmbedding_comp (hj _) (hp _) (hinj _) ((P (e c).1).graph.isBoxEmbedding_coupon _)
    isBoxEmbedding_arc := fun a =>
      isBoxEmbedding_comp (hj _) (hp _) (hinj _) ((P (A a).1).graph.isBoxEmbedding_arc _)
    arc_start := fun a => by
      obtain ⟨δ, hδ, H⟩ := (P (A a).1).graph.arc_start (A a).2
      exact ⟨δ, hδ, fun s hs z hz t ht =>
        (congrArg (j (A a).1) (H s hs z hz t ht)).trans (hend _ a rfl s _ z).symm⟩
    arc_end := fun a => by
      obtain ⟨δ, hδ, H⟩ := (P (A a).1).graph.arc_end (A a).2
      exact ⟨δ, hδ, fun s hs z hz t ht =>
        (congrArg (j (A a).1) (H s hs z hz t ht)).trans (hend _ (π a) (hA a) s _ z).symm⟩
    coupon_disjoint := fun c c' h => hcoup _ _ (e.injective.ne h)
    arc_disjoint := fun a a' h => harc _ _ (A.injective.ne h)
    arc_coupon := fun a c p hp q hq h => by
      rcases hmeet (A a) (e c) p hp q hq h with ⟨h₁, hd⟩ | ⟨h₀, hd⟩
      · exact Or.inl ⟨h₁, e.injective hd⟩
      · refine Or.inr ⟨h₀, e.injective (hd.trans ?_)⟩
        show (⟨(A a).1, ((P (A a).1).graph.perm (A a).2).1⟩ : Σ i, Fin (P i).graph.coupons) =
          ⟨(A (π a)).1, (A (π a)).2.1⟩
        rw [hA] }
  have hsupp : Γ.support = ⋃ i, j i '' (P i).graph.support := by
    ext y
    constructor
    · intro h
      rcases h with h | h <;> simp only [mem_iUnion, mem_image] at h ⊢ <;>
        obtain ⟨c, p, hp, rfl⟩ := h
      · exact ⟨_, _, Or.inl (mem_iUnion.2 ⟨_, p, hp, rfl⟩), rfl⟩
      · exact ⟨_, _, Or.inr (mem_iUnion.2 ⟨_, p, hp, rfl⟩), rfl⟩
    · simp only [mem_iUnion, mem_image]
      rintro ⟨i, w, hw, rfl⟩
      rcases hw with h | h <;> simp only [mem_iUnion, mem_image] at h <;>
        obtain ⟨c, p, hp, rfl⟩ := h
      · refine Or.inl (mem_iUnion.2 ⟨e.symm ⟨i, c⟩, p, hp, ?_⟩)
        show j _ ((P (e (e.symm ⟨i, c⟩)).1).graph.coupon (e (e.symm ⟨i, c⟩)).2 p) = _
        rw [e.apply_symm_apply]
      · refine Or.inr (mem_iUnion.2 ⟨A.symm ⟨i, c⟩, p, hp, ?_⟩)
        show j _ ((P (A (A.symm ⟨i, c⟩)).1).graph.arc (A (A.symm ⟨i, c⟩)).2 p) = _
        rw [A.apply_symm_apply]
  have hmem : ∀ y, y ∈ Γ.supportᶜ → y ∈ (⋃ i, j i '' (P i).graph.support)ᶜ := fun y h h' =>
    h (hsupp.symm ▸ h')
  let map : C(↥Γ.supportᶜ, X) := g.comp
    ⟨fun y => ⟨y.1, hmem y.1 y.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hmapeq : ∀ i w h h', map ⟨j i w, h'⟩ = (P i).map ⟨w, h⟩ := fun i w h h' => hg i w h _
  have hoff : ∀ i w, w ∈ (P i).graph.supportᶜ → j i w ∈ Γ.supportᶜ := by
    intro i w hw h
    rw [hsupp, mem_iUnion] at h
    obtain ⟨i', w', hw', he⟩ := h
    by_cases hi : i' = i
    · subst hi
      exact hw (hinj i' he ▸ hw')
    · exact (hdisj hi).ne_of_mem (mem_range_self _) (mem_range_self _) he
  obtain ⟨u, hu⟩ := exists_isPartsColouring P Γ map (fun c => e c) (fun _ => rfl) hA
    (fun c p _ h => ⟨hoff _ _ h, hmapeq _ _ h _⟩) (fun a p _ h => ⟨hoff _ _ h, hmapeq _ _ h _⟩)
  let idx : (Σ i, Fin (P i).graph.coupons) → Fin Γ.coupons := e.symm
  have hsize : ∀ i c, (P i).graph.size c = Γ.size (idx ⟨i, c⟩) := fun i c => by
    show sz ⟨i, c⟩ = sz (e (e.symm ⟨i, c⟩))
    rw [e.apply_symm_apply]
  have hcast : ∀ i (a : (P i).graph.Arc),
      A ⟨idx ⟨i, a.1⟩, Fin.cast (hsize i a.1) a.2⟩ = ⟨i, a⟩ := by
    intro i a
    have key : ∀ (d : Σ i, Fin (P i).graph.coupons), d = ⟨i, a.1⟩ →
        ∀ h : (P i).graph.size a.1 = (P d.1).graph.size d.2,
        (⟨d.1, d.2, Fin.cast h a.2⟩ : Σ i, (P i).graph.Arc) = ⟨i, a⟩ := by
      rintro _ rfl h
      rfl
    exact key _ (e.apply_symm_apply _) (hsize i a.1)
  refine ⟨Γ, map, fun p hp' h => hb p hp' (hmem _ h), u, fun i => {
    index := fun c => idx ⟨i, c⟩
    index_injective := fun c c' h => eq_of_heq (Sigma.mk.inj (e.symm.injective h)).2
    size_eq := hsize i
    perm_eq := fun a => A.injective ((hA _).trans ?_)
    coupon_eq := fun c p _ => ?_
    arc_eq := fun a p _ => ?_
    map_eq := fun w h h' => hmapeq i w h h'
    arcTrack_eq := fun a s => ?_
    couponTrack_eq := fun c s => ?_
    colour_eq := fun a => ?_
    hom_eq := fun c => ?_ }, fun y h h' => rfl, hsupp, e.symm.bijective⟩
  · refine Eq.trans (congrArg (fun b : Σ i, (P i).graph.Arc =>
      (⟨b.1, (P b.1).graph.perm b.2⟩ : Σ i, (P i).graph.Arc)) (hcast i a)) ?_
    exact (hcast i ((P i).graph.perm a)).symm
  · show j _ ((P (e (e.symm ⟨i, c⟩)).1).graph.coupon (e (e.symm ⟨i, c⟩)).2 p) = _
    rw [e.apply_symm_apply]
  · exact congrArg (fun b : Σ i, (P i).graph.Arc => j b.1 ((P b.1).graph.arc b.2 p)) (hcast i a)
  · refine (hu.arcTrack_eq _ s).trans ?_
    exact congrArg (fun b : Σ i, (P i).graph.Arc => (P b.1).colouring.arcTrack b.2 s) (hcast i a)
  · refine (hu.couponTrack_eq _ s).trans ?_
    exact congrArg (fun d : Σ i, Fin (P i).graph.coupons => (P d.1).colouring.couponTrack d.2 s)
      (e.apply_symm_apply ⟨i, c⟩)
  · refine (hu.colour_eq _).trans ?_
    exact congrArg (fun b : Σ i, (P i).graph.Arc => (P b.1).colouring.colour b.2) (hcast i a)
  · obtain ⟨h, h', he⟩ := hu.hom_eq (idx ⟨i, c⟩)
    have key : ∀ (d : Σ i, Fin (P i).graph.coupons), d = ⟨i, c⟩ → ∀ {a b : C}
        (h : a = _) (h' : _ = b), ∃ (k₁ : a = _) (k₂ : _ = b),
        eqToHom h ≫ (P d.1).colouring.hom d.2 ≫ eqToHom h' =
          eqToHom k₁ ≫ (P i).colouring.hom c ≫ eqToHom k₂ := by
      rintro _ rfl a b h h'
      exact ⟨h, h', rfl⟩
    obtain ⟨k₁, k₂, hk⟩ := key _ (e.apply_symm_apply ⟨i, c⟩) h h'
    exact ⟨k₁, k₂, he.trans hk⟩

end FieldTheoryResults.HQFTUnique

end
