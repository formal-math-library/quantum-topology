import Canon.Lemmas.LanglandsStatement.RankOne.TensorMaps

/-!
# Tensor product maps are unique up to isomorphism

The points of the square of the Picard stack are the pairs of line bundles over one algebra, and
their morphisms are the pairs of isomorphisms over one map of algebras.  So two tensor product maps
are isomorphic, by their comparisons with `(L, M) ↦ L ⊗ M`.

## Main results

* `ClassicalLanglands.IsTensorMap.of_iso`: a morphism isomorphic to a tensor product map is one.
* `ClassicalLanglands.IsTensorMap.nonempty_iso`: tensor product maps are isomorphic.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite DerivedGeometry
open scoped CategoryTheory.Bicategory

namespace CategoryTheory.BasedFunctor

variable {𝒮 : Type*} [Category* 𝒮] {C D : BasedCategory 𝒮} {m m' : C ⥤ᵇ D}

/-- Isomorphisms of the values at objects that represent all isomorphism classes, natural among
these, extend to an isomorphism of based functors. -/
theorem nonempty_iso_of_dense {ι : Type*} (s : ι → C.obj) (hs : ∀ P, ∃ i, Nonempty (P ≅ s i))
    (t : ∀ i, m.obj (s i) ≅ m'.obj (s i))
    (ht : ∀ i, D.p.IsHomLift (𝟙 (C.p.obj (s i))) (t i).hom)
    (hn : ∀ {i j} (ν : s i ⟶ s j), m.map ν ≫ (t j).hom = (t i).hom ≫ m'.map ν) :
    Nonempty (m ≅ m') := by
  choose r ρ using hs
  let ρ (P : C.obj) : P ≅ s (r P) := (ρ P).some
  refine ⟨BasedNatIso.mkNatIso (NatIso.ofComponents
    (fun P => m.mapIso (ρ P) ≪≫ t (r P) ≪≫ (m'.mapIso (ρ P)).symm) fun {P Q} μ => ?_) fun P => ?_⟩
  · have h := hn ((ρ P).inv ≫ μ ≫ (ρ Q).hom)
    simp only [Functor.map_comp, Category.assoc] at h
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.mapIso_inv, Category.assoc]
    rw [← cancel_epi (m.map (ρ P).inv), reassoc_of% h, ← m'.map_comp, Iso.hom_inv_id, m'.map_id,
      Category.comp_id, ← Functor.map_comp_assoc, Iso.inv_hom_id, m.map_id, Category.id_comp]
  · have := ht (r P)
    have : C.p.IsHomLift (C.p.map (ρ P).hom) (ρ P).hom := IsHomLift.map _ _
    have : C.p.IsHomLift (C.p.map (ρ P).inv) (ρ P).inv := IsHomLift.map _ _
    have h : D.p.IsHomLift (C.p.map (ρ P).hom ≫ 𝟙 _ ≫ C.p.map (ρ P).inv)
      (m.map (ρ P).hom ≫ (t (r P)).hom ≫ m'.map (ρ P).inv) := inferInstance
    rw [Category.id_comp, ← C.p.map_comp, Iso.hom_inv_id, C.p.map_id] at h
    exact h

/-- Two based functors are isomorphic if their values at the objects `s R x y`, which are all
objects, are compared with the same objects `w R x y` over `R`, naturally. -/
theorem nonempty_iso_of_values {B : 𝒮 → Type*} {s : ∀ R, B R → B R → C.obj}
    (hs : ∀ P, ∃ R x y, P = s R x y) (hr : ∀ R x y, C.p.obj (s R x y) = R)
    {w : ∀ R, B R → B R → D.obj} {e : ∀ R x y, w R x y ⟶ m.obj (s R x y)}
    {e' : ∀ R x y, w R x y ⟶ m'.obj (s R x y)} (he : ∀ R x y, IsIso (e R x y))
    (he' : ∀ R x y, IsIso (e' R x y)) (hl : ∀ R x y, D.p.IsHomLift (𝟙 R) (e R x y))
    (hl' : ∀ R x y, D.p.IsHomLift (𝟙 R) (e' R x y))
    (hn : ∀ {R S x y x' y'} (ν : s R x y ⟶ s S x' y'), ∃ ω : w R x y ⟶ w S x' y',
      e R x y ≫ m.map ν = ω ≫ e S x' y' ∧ e' R x y ≫ m'.map ν = ω ≫ e' S x' y') :
    Nonempty (m ≅ m') := by
  refine nonempty_iso_of_dense (ι := Σ R, B R × B R) (fun i => s i.1 i.2.1 i.2.2) (fun P => ?_)
    (fun i => (asIso (e i.1 i.2.1 i.2.2)).symm ≪≫ asIso (e' i.1 i.2.1 i.2.2)) (fun i => ?_)
    fun {i j} ν => ?_
  · obtain ⟨R, x, y, rfl⟩ := hs P
    exact ⟨⟨R, x, y⟩, ⟨Iso.refl _⟩⟩
  · have := hl i.1 i.2.1 i.2.2
    have := hl' i.1 i.2.1 i.2.2
    have h : D.p.IsHomLift (𝟙 i.1) (inv (e i.1 i.2.1 i.2.2) ≫ e' i.1 i.2.1 i.2.2) := by
      have := IsHomLift.lift_id_inv_isIso D.p i.1 (e i.1 i.2.1 i.2.2)
      infer_instance
    rw [hr]
    exact h
  · obtain ⟨ω, h, h'⟩ := hn ν
    change m.map ν ≫ inv (e j.1 j.2.1 j.2.2) ≫ e' j.1 j.2.1 j.2.2 =
      (inv (e i.1 i.2.1 i.2.2) ≫ e' i.1 i.2.1 i.2.2) ≫ m'.map ν
    rw [Category.assoc, h', ← cancel_epi (e i.1 i.2.1 i.2.2), reassoc_of% h]
    simp

/-- A square of values, carried along a transformation of based functors. -/
theorem comp_app_comp_map (i : m ⟶ m') {P Q : C.obj} (μ : P ⟶ Q) {a b : D.obj}
    {x : a ⟶ m.obj P} {y : b ⟶ m.obj Q} {w : a ⟶ b} (h : x ≫ m.map μ = w ≫ y) :
    (x ≫ i.app P) ≫ m'.map μ = w ≫ y ≫ i.app Q := by
  rw [Category.assoc, ← i.naturality, ← Category.assoc, h, Category.assoc]

/-- A morphism over an identity stays one along a transformation of based functors. -/
theorem isHomLift_comp_app (i : m ⟶ m') {P : C.obj} {R : 𝒮} (hP : C.p.obj P = R) {a : D.obj}
    (x : a ⟶ m.obj P) (hx : D.p.IsHomLift (𝟙 R) x) : D.p.IsHomLift (𝟙 R) (x ≫ i.app P) := by
  subst hP
  have := i.isHomLift' P
  infer_instance

end CategoryTheory.BasedFunctor

namespace ClassicalLanglands

variable {k : CommRingCat.{u}} {X : Over (Spec k)}

/-- Every morphism of pairs is a pair of isomorphisms over one map of algebras. -/
theorem exists_eq_pairPointHom {R S : CommAlgCat.{u} k} {L M : (picardPoints X).obj ⟨R⟩}
    {L' M' : (picardPoints X).obj ⟨S⟩} (μ : pairPoint L M ⟶ pairPoint L' M') :
    ∃ (f : R ⟶ S) (u : bundlePullback f L ⟶ L') (v : bundlePullback f M ⟶ M'),
      μ = pairPointHom f u v := by
  obtain ⟨a, b, h⟩ : ClassicalPrestack.FiberProductPoint.Hom (pairPoint L M) (pairPoint L' M') := μ
  obtain ⟨f, u⟩ : (⟨R, L⟩ : Pseudofunctor.Grothendieck (picardPoints X)) ⟶ ⟨S, L'⟩ := a
  obtain ⟨g, v⟩ : (⟨R, M⟩ : Pseudofunctor.Grothendieck (picardPoints X)) ⟶ ⟨S, M'⟩ := b
  obtain rfl : f = g := (Category.comp_id f).symm.trans (h.trans (Category.id_comp g))
  exact ⟨f, u, v, rfl⟩

/-- A morphism of the Picard stack over an identity is an isomorphism. -/
theorem isIso_of_isHomLift_id {R : CommAlgCat.{u} k} {a b : (picardPrestack X).obj} (φ : a ⟶ b)
    (h : (picardPrestack X).p.IsHomLift (𝟙 R) φ) : IsIso φ :=
  have := (picardPrestack X).isStronglyCocartesian_of_isHomLift (𝟙 R) φ
  Functor.IsStronglyCocartesian.isIso_of_base_isIso (picardPrestack X).p (𝟙 R) φ

theorem base_pairPoint {R : CommAlgCat.{u} k} (L M : (picardPoints X).obj ⟨R⟩) :
    (picardSquare X).p.obj (pairPoint L M) = R :=
  rfl

variable {m m' : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}

/-- Being a tensor product map is invariant under isomorphism. -/
theorem IsTensorMap.of_iso (hm : IsTensorMap m) (i : m ≅ m') : IsTensorMap m' := by
  obtain ⟨e, he, hn⟩ := hm
  -- the new isomorphisms are kept opaque, because the kernel unfolds composites
  obtain ⟨e', h'⟩ : ∃ e' : ∀ (R : CommAlgCat.{u} k) (L M : (picardPoints X).obj ⟨R⟩),
      tensorPoint L M ⟶ m'.obj (pairPoint L M),
      ∀ R L M, e' R L M = e R L M ≫ i.hom.app (pairPoint L M) := ⟨_, fun _ _ _ => rfl⟩
  refine ⟨e', fun R L M => ?_, fun R S f L M L' M' u v => ?_⟩
  · rw [h']
    exact BasedFunctor.isHomLift_comp_app i.hom (base_pairPoint L M) (e R L M) (he R L M)
  · rw [h', h']
    exact BasedFunctor.comp_app_comp_map i.hom (pairPointHom f u v) (hn R S f L M L' M' u v)

/-- **A tensor product map is unique up to isomorphism.** -/
theorem IsTensorMap.nonempty_iso (hm : IsTensorMap m) (hm' : IsTensorMap m') :
    Nonempty (m ≅ m') := by
  obtain ⟨e, he, hn⟩ := hm
  obtain ⟨e', he', hn'⟩ := hm'
  refine BasedFunctor.nonempty_iso_of_values (B := fun R => (picardPoints X).obj ⟨R⟩)
    (s := @pairPoint k X) exists_eq_pairPoint (@base_pairPoint k X) (w := @tensorPoint k X)
    (fun R L M => isIso_of_isHomLift_id _ (he R L M))
    (fun R L M => isIso_of_isHomLift_id _ (he' R L M)) he he' fun {R S L M L' M'} ν => ?_
  obtain ⟨f, u, v, rfl⟩ := exists_eq_pairPointHom ν
  exact ⟨tensorPointHom f u v, hn R S f L M L' M' u v, hn' R S f L M L' M' u v⟩

end ClassicalLanglands
