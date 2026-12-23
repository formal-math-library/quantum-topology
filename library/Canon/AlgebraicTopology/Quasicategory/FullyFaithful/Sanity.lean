import Canon.AlgebraicTopology.Quasicategory.FullyFaithful
import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.FoundationalLemmas.FullyFaithful.EssentialImage
import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapHomSpace
import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.FoundationalLemmas.FullyFaithful.ParallelPair
import Canon.Lemmas.InfinityCat.NerveCompact
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial

namespace SSet

private theorem nonempty_edge_of_homSpace' (X : SSet.{u}) (x y : X _⦋0⦌)
    (v : (Δ[0] : SSet.{u}) ⟶ X.homSpace x y) : Nonempty (Edge x y) := by
  unfold homSpace at v
  have hv : v ≫ pullback.snd _ _ = 𝟙 _ := stdSimplex.ext₀
  have h' := v ≫= pullback.condition
  rw [← Category.assoc, ← Category.assoc, hv, Category.id_comp] at h'
  obtain ⟨w, hw_def⟩ : ∃ w, w = v ≫ pullback.fst _ _ := ⟨_, rfl⟩
  rw [← hw_def] at h'
  let f : (Δ[1] : SSet.{u}) ⟶ X :=
    lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _ ≫ w) ≫ (ihom.ev Δ[1]).app X
  have key (i : Fin 2) : (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ f =
      w ≫ lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X := by
    simp only [f, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, lift_snd, Category.comp_id]
      have hΔ : ∀ g : (Δ[0] : SSet.{u}) ⟶ Δ[0], g = 𝟙 _ := fun _ ↦ stdSimplex.ext₀
      rw [← Category.assoc, hΔ (_ ≫ _), Category.id_comp]
  have h0 : w ≫ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X =
      const x := by
    have := congrArg (· ≫ fst X X) h'
    simp only [Category.assoc] at this
    exact this
  have h1 : w ≫ lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X =
      const y := by
    have := congrArg (· ≫ snd X X) h'
    simp only [Category.assoc] at this
    exact this
  refine ⟨Edge.mk (yonedaEquiv f) ?_ ?_⟩
  · apply yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm (n := 0), Equiv.symm_apply_apply,
      stdSimplex.δ_one_eq_const, key, yonedaEquiv_symm_zero]
    exact h0
  · apply yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm (n := 0), Equiv.symm_apply_apply,
      stdSimplex.δ_zero_eq_const, key, yonedaEquiv_symm_zero]
    exact h1

private theorem nonempty_homSpace_of_edge' (X : SSet.{u}) {x y : X _⦋0⦌} (e : Edge x y) :
    Nonempty ((Δ[0] : SSet.{u}) ⟶ X.homSpace x y) := by
  let f : (Δ[1] : SSet.{u}) ⟶ X := yonedaEquiv.symm e.edge
  let w : (Δ[0] : SSet.{u}) ⟶ (ihom Δ[1]).obj X := MonoidalClosed.curry (fst _ _ ≫ f)
  have key (i : Fin 2) :
      w ≫ lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X =
        const (stdSimplex.obj₀Equiv.symm i) ≫ f := by
    have : w ≫ lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) =
        lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ (Δ[1] ◁ w) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, this, Category.assoc, MonoidalClosed.whiskerLeft_curry_ihom_ev_app,
      lift_fst_assoc]
  have h0 : const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0) ≫ f = const x := by
    rw [← stdSimplex.δ_one_eq_const, stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq,
      yonedaEquiv_symm_zero]
  have h1 : const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1) ≫ f = const y := by
    rw [← stdSimplex.δ_zero_eq_const, stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq,
      yonedaEquiv_symm_zero]
  refine ⟨pullback.lift w (𝟙 _) ?_⟩
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, Category.id_comp]
    rw [key, h0]
  · simp only [Category.assoc, lift_snd, Category.id_comp]
    rw [key, h1]

private theorem isEmpty_homSpace_nerve_fin_two' :
    IsEmpty ((Δ[0] : SSet.{0}) ⟶
      (nerve (Fin 2)).homSpace (nerveEquiv.symm 1) (nerveEquiv.symm 0)) := by
  refine ⟨fun v ↦ ?_⟩
  obtain ⟨e⟩ := nonempty_edge_of_homSpace' _ _ _ v
  have h := leOfHom (nerve.homEquiv e)
  simp only [Equiv.apply_symm_apply] at h
  exact absurd h (by decide)

private theorem isIso_of_invStruct' {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌}
    {f : Edge x y} (I : f.InvStruct) : f.IsEquivalence := by
  unfold Edge.IsEquivalence
  exact ⟨⟨Truncated.HomotopyCategory.homMk I.inv.toTruncated,
    (Truncated.HomotopyCategory.homMk_comp_homMk I.homInvId.toTruncated).trans
      (Truncated.HomotopyCategory.homMk_id _),
    (Truncated.HomotopyCategory.homMk_comp_homMk I.invHomId.toTruncated).trans
      (Truncated.HomotopyCategory.homMk_id _)⟩⟩

private theorem not_isIsomorphic_nerve_fin_two' :
    ¬ IsIsomorphic (X := nerve (Fin 2)) (nerveEquiv.symm 0) (nerveEquiv.symm 1) := by
  rintro ⟨e, he⟩
  have h₀ : CategoryTheory.IsIso (Truncated.HomotopyCategory.homMk e.toTruncated) := he
  have := (Truncated.HomotopyCategory.descOfTruncation
    (𝟙 ((truncation 2).obj (nerve (Fin 2))))).map_isIso
      (Truncated.HomotopyCategory.homMk e.toTruncated)
  have key : (Truncated.HomotopyCategory.descOfTruncation
      (𝟙 ((truncation 2).obj (nerve (Fin 2))))).map
        (Truncated.HomotopyCategory.homMk e.toTruncated) = nerve.homEquiv e :=
    Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _
  rw [key] at this
  have hi : CategoryTheory.IsIso (nerve.homEquiv e) := this
  exact absurd (leOfHom (inv (nerve.homEquiv e))) (by decide)

/-- Every vertex of `J` is `x₀` or `x₁`. -/
private theorem coherentIso_vertex (y : coherentIso.{u} _⦋0⦌) :
    y = coherentIso.x₀ ∨ y = coherentIso.x₁ := by
  rcases hy : nerveEquiv y with ⟨⟨_ | _⟩⟩
  · exact Or.inl (nerveEquiv.injective (hy.trans rfl))
  · exact Or.inr (nerveEquiv.injective (hy.trans rfl))

/-- The full subcategory on all objects is the whole simplicial set, `X_{X₀} = X`.
Catalogue: ht-def-full-subcategory. -/
theorem Subcomplex.full_univ (X : SSet.{u}) : Subcomplex.full (Set.univ : Set (X _⦋0⦌)) = ⊤ := by
  ext n x
  exact ⟨fun _ ↦ Set.mem_univ _, fun _ _ ↦ Set.mem_univ _⟩

/-- Degenerate case: the full subcategory on no objects is empty, `X_∅ = ∅`.
Catalogue: ht-def-full-subcategory-generated-by-a-subset-of-objects. -/
theorem Subcomplex.full_empty (X : SSet.{u}) : Subcomplex.full (∅ : Set (X _⦋0⦌)) = ⊥ := by
  ext n x
  exact ⟨fun h ↦ absurd (h (SimplexCategory.const _ _ 0)) (by simp), fun h ↦ absurd h (by simp)⟩

/-- Agreement: in `Δⁿ` the full simplicial subset on the vertices in `S ⊆ {0, …, n}` is Mathlib's
face `stdSimplex.face S` (the simplices all of whose vertices lie in `S`).
Catalogue: ht-def-full-subcategory-generated-by-a-subset-of-objects. -/
theorem Subcomplex.full_eq_face {n : ℕ} (S : Finset (Fin (n + 1))) :
    Subcomplex.full {v : (Δ[n] : SSet.{u}) _⦋0⦌ | stdSimplex.obj₀Equiv v ∈ S} =
      stdSimplex.face S := by
  ext m x
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = Opposite.op ⦋d⦌ := ⟨m.unop.len, rfl⟩
  rw [stdSimplex.mem_face_iff]
  exact ⟨fun h i ↦ h (SimplexCategory.const _ _ i), fun h v ↦ h (v.toOrderHom 0)⟩

/-- Agreement with the full simplicial subset `InfinityCat.fullSubcomplex` on the same vertices. -/
theorem Subcomplex.full_eq_fullSubcomplex (X : SSet.{u}) (A : Set (X _⦋0⦌)) :
    Subcomplex.full A = InfinityCat.fullSubcomplex X A :=
  rfl

namespace Quasicategory

/-- The map of mapping spaces induced by the identity is the identity. -/
theorem mapHomSpace_id (X : SSet.{u}) (x y : X _⦋0⦌) : mapHomSpace (𝟙 X) x y = 𝟙 _ := by
  apply pullback.hom_ext <;> simp [mapHomSpace] <;> rfl

/-- The map of mapping spaces is `homSpaceMapAlong`, the second name of that map. -/
example {X Y : SSet.{u}} (f : X ⟶ Y) (x y : X _⦋0⦌) :
    mapHomSpace f x y = homSpaceMapAlong f x y :=
  FoundationalLemmas.FullyFaithful.mapHomSpace_eq_homSpaceMapAlong f x y

/-- On quasicategories full faithfulness agrees with `InfinityCat.IsFullyFaithful`. -/
example {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y) :
    IsFullyFaithful f ↔ InfinityCat.IsFullyFaithful f :=
  FoundationalLemmas.FullyFaithful.isFullyFaithful_iff_infinityCat f

/-- The identity functor of an ∞-category is fully faithful.
Catalogue: ht-def-fully-faithful-functor. -/
theorem isFullyFaithful_id (X : SSet.{u}) [X.Quasicategory] : IsFullyFaithful (𝟙 X) := by
  intro x y
  refine ⟨𝟙 _, ⟨RelativeMorphism.Homotopy.ofEq (congrArg _ ?_)⟩,
    ⟨RelativeMorphism.Homotopy.ofEq (congrArg _ ?_)⟩⟩
  · rw [mapHomSpace_id]
    exact Category.comp_id _
  · rw [mapHomSpace_id]
    exact Category.comp_id _

/-- Non-instance: the constant functor `N{0 < 1} ⟶ N{0}` is not fully faithful: `Hom(1, 0)` is
empty while `Hom(∗, ∗)` is not. Every map of its mapping spaces is a monomorphism (it is faithful).
Catalogue: ht-def-fully-faithful-functor. -/
theorem not_isFullyFaithful_const_nerve_fin_two :
    ¬ IsFullyFaithful (const (nerveEquiv.symm (0 : Fin 1)) : nerve (Fin 2) ⟶ nerve (Fin 1)) := by
  intro h
  obtain ⟨g, -, -⟩ := h (nerveEquiv.symm 1) (nerveEquiv.symm 0)
  have key (a b : (nerve (Fin 1)) _⦋0⦌) :
      Nonempty ((Δ[0] : SSet.{0}) ⟶ (nerve (Fin 1)).homSpace a b) := by
    obtain rfl : a = b := nerveEquiv.injective (Subsingleton.elim _ _)
    exact nonempty_homSpace_of_edge' _ (Edge.id a)
  exact isEmpty_homSpace_nerve_fin_two'.false ((key _ _).some ≫ g)

/-- The walking parallel pair maps onto `[1]` surjectively on morphisms, and the functor is not
fully faithful: a right inverse on mapping spaces is not enough. -/
example : ¬ IsFullyFaithful (nerveMap (parallelPair (homOfLE (by decide : (0 : Fin 2) ≤ 1))
    (homOfLE (by decide : (0 : Fin 2) ≤ 1)))) :=
  FoundationalLemmas.FullyFaithful.not_isFullyFaithful_collapseParallelPair

/-- `[1]` maps to the walking parallel pair injectively on morphisms, and the functor is not fully
faithful: a left inverse on mapping spaces is not enough. -/
example : ¬ IsFullyFaithful (nerveMap (ComposableArrows.mk₁ (C := WalkingParallelPair)
    (X₀ := .zero) (X₁ := .one) .left)) :=
  FoundationalLemmas.FullyFaithful.not_isFullyFaithful_leftOfParallelPair

/-- An order embedding that is not surjective is fully faithful. -/
example : IsFullyFaithful (nerveMap (Fin.castSuccOrderEmb : Fin 1 ↪o Fin 2).monotone.functor) :=
  InfinityCat.NerveCompact.isFullyFaithful_nerveMap _

/-- The identity functor of an ∞-category is essentially surjective.
Catalogue: ht-def-essentially-surjective-functor. -/
theorem isEssentiallySurjective_id (X : SSet.{u}) [X.Quasicategory] :
    IsEssentiallySurjective (𝟙 X) :=
  fun y ↦ ⟨y, Edge.id y, isIso_of_invStruct' (Edge.InvStruct.invStructId y)⟩

/-- The constant functor `J ⟶ J` at `x₀` is essentially surjective (`x₁ ≅ x₀`), although it is
not surjective on objects.
Catalogue: ht-def-essentially-surjective-functor. -/
theorem isEssentiallySurjective_const_coherentIso :
    IsEssentiallySurjective (const coherentIso.x₀ : coherentIso.{u} ⟶ coherentIso.{u}) := by
  intro y
  refine ⟨coherentIso.x₀, ?_⟩
  have hx : (const coherentIso.x₀ : coherentIso.{u} ⟶ coherentIso.{u}).app _ coherentIso.x₀ =
      coherentIso.x₀ := nerveEquiv.injective rfl
  rw [hx]
  rcases coherentIso_vertex y with rfl | rfl
  · exact ⟨Edge.id _, isIso_of_invStruct' (Edge.InvStruct.invStructId _)⟩
  · exact ⟨coherentIso.hom, isIso_of_invStruct' coherentIso.invStructHom⟩

/-- Non-instance: the constant functor `N{0 < 1} ⟶ N{0 < 1}` at `0` is not essentially
surjective: `1` is not isomorphic to `0`, although there is an edge `0 ⟶ 1`.
Catalogue: ht-def-essentially-surjective-functor. -/
theorem not_isEssentiallySurjective_const_nerve_fin_two :
    ¬ IsEssentiallySurjective
      (const (nerveEquiv.symm (0 : Fin 2)) : nerve (Fin 2) ⟶ nerve (Fin 2)) := by
  intro h
  obtain ⟨x, hx⟩ := h (nerveEquiv.symm 1)
  have e : (const (nerveEquiv.symm (0 : Fin 2)) : nerve (Fin 2) ⟶ nerve (Fin 2)).app _ x =
      nerveEquiv.symm 0 := nerveEquiv.injective rfl
  rw [e] at hx
  exact not_isIsomorphic_nerve_fin_two' hx

/-- Between a point and two points there are maps both ways and no isomorphism: the constant
functor at the two points is not essentially surjective, so edges both ways are not enough. -/
example : ¬ IsEssentiallySurjective (const (nerveEquiv.symm true) :
    nerve (InducedCategory Type fun b : Bool => if b then PUnit.{1} else Bool) ⟶
      nerve (InducedCategory Type fun b : Bool => if b then PUnit.{1} else Bool)) :=
  FoundationalLemmas.FullyFaithful.not_isEssentiallySurjective_const_point

/-- Degenerate case: every functor into an ∞-category with no objects is essentially surjective.
Catalogue: ht-def-essentially-surjective-functor. -/
theorem isEssentiallySurjective_of_isEmpty {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    [IsEmpty (Y _⦋0⦌)] (f : X ⟶ Y) : IsEssentiallySurjective f :=
  fun y ↦ isEmptyElim y

/-- Degenerate case, non-instance: the functor from the empty ∞-category `N(∅)` to the point
`N(∗)` is not essentially surjective.
Catalogue: ht-def-essentially-surjective-functor. -/
theorem not_isEssentiallySurjective_nerve_empty :
    ¬ IsEssentiallySurjective
      (nerveMap (Discrete.functor PEmpty.elim : Discrete PEmpty.{1} ⥤ Discrete PUnit.{1})) := by
  intro h
  obtain ⟨x, -⟩ := h (nerveEquiv.symm ⟨PUnit.unit⟩)
  exact (nerveEquiv x).as.elim

end Quasicategory

end SSet
