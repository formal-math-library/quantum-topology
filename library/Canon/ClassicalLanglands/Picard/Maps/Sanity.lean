import Canon.ClassicalLanglands.Picard.Maps.Witnesses.Descent
import Canon.ClassicalLanglands.Picard.Prestack.Sanity
import Canon.Lemmas.ClassicalLanglands.Picard.MapValues
import Canon.Lemmas.ClassicalLanglands.Picard.SchemePrestack
import Canon.Lemmas.SatakeTheory.DerivedFoundations.ClassicalFibration

/-!
# Tests of the prestack of a scheme and of the square of the Picard stack

* The points of a scheme `X` over `R` are the morphisms `Spec R ⟶ X` over `k`, and the morphisms of
  points are the maps of algebras that carry one to the other. So the base has one point over each
  algebra, the affine line its elements, and an empty scheme none over a non-zero one.
* Points descend along faithfully flat maps of algebras.
* Schemes over `k` embed fully faithfully into prestacks.
* Any two bundles form a pair, also two that are not isomorphic, and a morphism to the square is a
  pair of morphisms to the Picard stack.
-/

noncomputable section

namespace ClassicalLanglands.PicardMapsTests

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite DerivedGeometry Limits
open scoped CategoryTheory.Bicategory

variable {k : CommRingCat.{u}} (X : Over (Spec k)) (R : CommAlgCat.{u} k)

/-- **Points:** each object over `R` is given by exactly one morphism `Spec R ⟶ X` over `k`. -/
theorem existsUnique_schemePrestack_point (p : (schemePrestack X).obj) :
    ∃! x : (algSpec k).obj (op ((schemePrestack X).p.obj p)) ⟶ X,
      ((Scheme.schemePoints k).obj X).elementsMk _ x = p := by
  obtain ⟨x, hx, h⟩ := (bijective_schemePrestackPoint X _).existsUnique ⟨p, rfl⟩
  exact ⟨x, congrArg Subtype.val hx, fun y hy => h y (Subtype.ext hy)⟩

variable {X R} in
/-- **Morphisms** from one point to another are the maps of algebras that carry it there. -/
theorem bijOn_schemePrestack_homs {S : CommAlgCat.{u} k} (x : (algSpec k).obj (op R) ⟶ X)
    (y : (algSpec k).obj (op S) ⟶ X) :
    Set.BijOn (fun f : (((Scheme.schemePoints k).obj X).elementsMk R x : (schemePrestack X).obj) ⟶
        ((Scheme.schemePoints k).obj X).elementsMk S y => (schemePrestack X).p.map f) Set.univ
      {φ | (algSpec k).map φ.op ≫ x = y} :=
  ⟨fun f _ => f.2, fun _ _ _ _ h => CategoryOfElements.ext _ _ _ h, fun φ h =>
    ⟨⟨φ, h⟩, trivial, rfl⟩⟩

/-- **Schemes over `k` embed fully faithfully into prestacks:** a morphism from the points of `X` to
those of `Y` is composition with exactly one morphism `X ⟶ Y` over `k`. -/
theorem existsUnique_hom_schemePrestack (Y : Over (Spec k))
    (a : (schemePrestack X).toBasedCategory ⥤ᵇ (schemePrestack Y).toBasedCategory) :
    ∃! f : X ⟶ Y, ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints k).map f) = a :=
  (bijective_schemePrestackMap X Y).existsUnique a

variable {X R} in
/-- **Descent:** for a faithfully flat map of algebras `R ⟶ S`, a point over `S` whose images under
any two maps that agree on `R` are equal is the image of exactly one point over `R`. -/
theorem existsUnique_schemePrestack_descent {S : CommAlgCat.{u} k} (f : R ⟶ S)
    (hf : f.hom.toRingHom.FaithfullyFlat) (y : (algSpec k).obj (op S) ⟶ X)
    (h : ∀ {T : CommAlgCat.{u} k} {z w : (algSpec k).obj (op T) ⟶ X}
      (a : (((Scheme.schemePoints k).obj X).elementsMk S y : (schemePrestack X).obj) ⟶
        ((Scheme.schemePoints k).obj X).elementsMk T z)
      (b : (((Scheme.schemePoints k).obj X).elementsMk S y : (schemePrestack X).obj) ⟶
        ((Scheme.schemePoints k).obj X).elementsMk T w),
      f ≫ (schemePrestack X).p.map a = f ≫ (schemePrestack X).p.map b → z = w) :
    ∃! x : (algSpec k).obj (op R) ⟶ X,
      ∃ g : (((Scheme.schemePoints k).obj X).elementsMk R x : (schemePrestack X).obj) ⟶
        ((Scheme.schemePoints k).obj X).elementsMk S y, (schemePrestack X).p.map g = f := by
  simp only [exists_schemePrestack_hom_iff]
  exact existsUnique_algSpec_map_comp f hf y fun a b hab => h ⟨a, rfl⟩ ⟨b, rfl⟩ hab

variable {X R} in
/-- There are no morphisms over an identity but identities: the prestack is one in sets. -/
theorem schemePrestack_eq_of_isHomLift_id {p q : (schemePrestack X).obj} (f : p ⟶ q)
    (_ : (schemePrestack X).p.IsHomLift (𝟙 R) f) : p = q := by
  obtain ⟨a, x⟩ : ((Scheme.schemePoints k).obj X).Elements := p
  obtain ⟨b, y⟩ : ((Scheme.schemePoints k).obj X).Elements := q
  obtain rfl : a = R := IsHomLift.domain_eq (schemePrestack X).p (𝟙 R) f
  obtain rfl : b = a := IsHomLift.codomain_eq (schemePrestack X).p (𝟙 a) f
  have h : f.1 = 𝟙 b := (IsHomLift.fac' (schemePrestack X).p (𝟙 b) f).trans
    ((Category.id_comp _).trans (Category.id_comp _))
  have hy : ((Scheme.schemePoints k).obj X).map f.1 x = y := f.2
  rw [← hy, h]
  exact Sigma.ext rfl (heq_of_eq (congrArg (fun g => g x)
    (((Scheme.schemePoints k).obj X).map_id b)).symm)

/-- The base has exactly one point over each algebra: points are morphisms over `k`. -/
theorem existsUnique_schemePrestack_base :
    ∃! p : (schemePrestack (𝟙_ (Over (Spec k)))).obj, (schemePrestack (𝟙_ _)).p.obj p = R := by
  refine ⟨(⟨R, CartesianMonoidalCategory.toUnit _⟩ :
    ((Scheme.schemePoints k).obj (𝟙_ (Over (Spec k)))).Elements), rfl, ?_⟩
  rintro p rfl
  exact Sigma.ext rfl (heq_of_eq (CartesianMonoidalCategory.toUnit_unique _ _))

open Polynomial in
/-- **The affine line** has the elements of `R` as its points over `R`, where `a` is the point at
which the coordinate takes the value `a`. -/
theorem bijective_affineLine_points :
    Function.Bijective fun a : R =>
      (⟨((Scheme.schemePoints k).obj ((algSpec k).obj (op (CommAlgCat.of k k[X])))).elementsMk R
          ((algSpec k).map (CommAlgCat.ofHom (aeval a)).op), rfl⟩ :
        {p : (schemePrestack ((algSpec k).obj (op (CommAlgCat.of k k[X])))).obj //
          (schemePrestack _).p.obj p = R}) := by
  refine (bijective_schemePrestackPoint _ R).comp ⟨fun a b h => ?_, fun x => ?_⟩
  · simpa using congrArg (fun f => f.unop.hom Polynomial.X) ((algSpec k).map_injective h)
  · obtain ⟨φ, rfl⟩ := (algSpec k).map_surjective x
    exact ⟨φ.unop.hom Polynomial.X, congrArg (algSpec k).map (Quiver.Hom.unop_inj
      (CommAlgCat.hom_ext (algHom_ext (aeval_X _))))⟩

/-- An empty scheme has no points over a non-zero algebra. -/
theorem schemePrestack_eq_of_isEmpty [IsEmpty X.left] [Nontrivial R] :
    ¬ ∃ p : (schemePrestack X).obj, (schemePrestack X).p.obj p = R := by
  rintro ⟨p, hp⟩
  let q : ((Scheme.schemePoints k).obj X).Elements := p
  let y : (algSpec k).obj (op q.1) ⟶ X := q.2
  obtain rfl : q.1 = R := hp
  obtain ⟨m, hm⟩ := Ideal.exists_maximal q.1
  exact IsEmpty.false (α := X.left) (y.left.base (⟨m, hm.isPrime⟩ : PrimeSpectrum q.1))

/-- A line bundle on `X_R` as a point over `R`. -/
abbrev pointOf (L : (PicardPrestackTests.baseChange X R).LineBundle) :
    (picardPrestack X).obj :=
  PicardPrestackTests.pointOf X R L

/-- A pair of bundles over `R` as a point of the square. -/
def pairOf (L M : (PicardPrestackTests.baseChange X R).LineBundle) : (picardSquare X).obj :=
  ({ fst := pointOf X R L
     snd := pointOf X R M
     iso := Iso.refl R
     isHomLift := IsHomLift.map (𝟭 _) (𝟙 R) } :
    ClassicalPrestack.FiberProductPoint (picardPrestack X).toFinal (picardPrestack X).toFinal)

/-- The bundles of a pair. -/
theorem picardSquare_pair (L M : (PicardPrestackTests.baseChange X R).LineBundle) :
    ∃ P : (picardSquare X).obj, (picardSquareFst X).obj P = pointOf X R L ∧
      (picardSquareSnd X).obj P = pointOf X R M :=
  ⟨pairOf X R L M, rfl, rfl⟩

/-- **Pairs:** a morphism to the square is a pair of morphisms to the Picard stack. -/
theorem existsUnique_hom_picardSquare {W : ClassicalPrestack k}
    (F G : W.toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory) :
    ∃! H : W.toBasedCategory ⥤ᵇ (picardSquare X).toBasedCategory,
      H.comp (picardSquareFst X) = F ∧ H.comp (picardSquareSnd X) = G :=
  SatakeTheory.DerivedFoundations.existsUnique_prodLift F G

/-- In a prestack that is the square of another with its projections the components move
independently. -/
theorem exists_automorphism_of_eq_prod {K : Type u} [CommRing K] {C S : ClassicalPrestack K}
    (F G : S.toBasedCategory ⥤ᵇ C.toBasedCategory) (hS : S = C.prod C)
    (hF : HEq F (ClassicalPrestack.fiberProductFst C.toFinal C.toFinal))
    (hG : HEq G (ClassicalPrestack.fiberProductSnd C.toFinal C.toFinal))
    (a : C.obj) (φ : a ⟶ a) (hφ : C.p.map φ = 𝟙 _) (hne : φ ≠ 𝟙 a) :
    ∃ (P : S.obj) (Φ : P ⟶ P), F.map Φ ≠ 𝟙 _ ∧ G.map Φ = 𝟙 _ := by
  subst hS
  obtain rfl := eq_of_heq hF
  obtain rfl := eq_of_heq hG
  let P : ClassicalPrestack.FiberProductPoint C.toFinal C.toFinal :=
    { fst := a
      snd := a
      iso := Iso.refl (C.p.obj a)
      isHomLift := IsHomLift.map (𝟭 _) (𝟙 (C.p.obj a)) }
  have w : C.toFinal.map φ ≫ P.iso.hom = P.iso.hom ≫ C.toFinal.map (𝟙 a) :=
    (Category.comp_id _).trans (hφ.trans ((Category.id_comp _).trans (C.p.map_id a)).symm)
  exact ⟨P, ({ fst := φ, snd := 𝟙 a, w := w } : P ⟶ P), hne, rfl⟩

/-- A non-trivial automorphism of a bundle gives a pair with an automorphism that fixes the second
bundle and moves the first. -/
theorem picardSquare_independent (a : (picardPrestack X).obj) (φ : a ⟶ a)
    (hφ : (picardPrestack X).p.map φ = 𝟙 _) (hne : φ ≠ 𝟙 a) :
    ∃ (P : (picardSquare X).obj) (Φ : P ⟶ P),
      (picardSquareFst X).map Φ ≠ 𝟙 _ ∧ (picardSquareSnd X).map Φ = 𝟙 _ :=
  exists_automorphism_of_eq_prod (picardSquareFst X) (picardSquareSnd X) rfl HEq.rfl HEq.rfl
    a φ hφ hne

/-- Over the rationals there is such a pair: its first bundle changes sign. -/
theorem exists_picardSquare_independent :
    ∃ (P : (picardSquare (𝟙_ (Over (Spec PicardPrestackTests.rationals.{u})))).obj) (Φ : P ⟶ P),
      (picardSquareFst _).map Φ ≠ 𝟙 _ ∧ (picardSquareSnd _).map Φ = 𝟙 _ :=
  let ⟨a, φ, hφ, hne⟩ := PicardPrestackTests.exists_nontrivial_automorphism
  picardSquare_independent _ a φ hφ hne

variable {X R} in
/-- A map of Picard stacks whose values are tensor products takes a pair of bundles over `R`, when
it keeps their algebra, to the tensor product. -/
theorem isTensorMap_pair {m : (picardSquare X).toBasedCategory ⥤ᵇ
      (picardPrestack X).toBasedCategory} (hm : HasTensorValues m)
    (L M N : (PicardPrestackTests.baseChange X R).LineBundle)
    (h : m.obj (pairOf X R L M) = pointOf X R N) :
    Nonempty (N.1 ≅ Scheme.Modules.tensorObj L.1 M.1) := by
  obtain ⟨e⟩ := hm (pairOf X R L M)
  have key : ∀ (b : (picardPrestack X).obj) (hb : b = pointOf X R N)
      (e₁ : R ⟶ (picardPrestack X).p.obj b) (e₂ : R ⟶ (picardPrestack X).p.obj b)
      (_ : e₁ = eqToHom (by rw [hb]; rfl)) (_ : e₂ = eqToHom (by rw [hb]; rfl)),
      (bundleAt b ≅ Scheme.Modules.tensorObj
        ((Scheme.Modules.pullback (X ◁ (algSpec k).map e₁.op).left).obj L.1)
        ((Scheme.Modules.pullback (X ◁ (algSpec k).map e₂.op).left).obj M.1)) →
      Nonempty (N.1 ≅ Scheme.Modules.tensorObj L.1 M.1) := by
    rintro b rfl e₁ e₂ rfl rfl e'
    have hid : (X ◁ (algSpec k).map (𝟙 R).op).left = 𝟙 _ := by
      rw [op_id, (algSpec k).map_id, whiskerLeft_id]
      rfl
    let i (L : (PicardPrestackTests.baseChange X R).LineBundle) :
        (Scheme.Modules.pullback (X ◁ (algSpec k).map (𝟙 R).op).left).obj L.1 ≅ L.1 :=
      (eqToIso (congrArg (fun f => (Scheme.Modules.pullback f).obj L.1) hid)).trans
        ((Scheme.Modules.pullbackId _).app _)
    let F := Scheme.Modules.tensorFunctor (PicardPrestackTests.baseChange X R)
    exact ⟨e' ≪≫ (F.mapIso (i L)).app _ ≪≫ (F.obj L.1).mapIso (i M)⟩
  exact key _ h _ _ rfl rfl e

end ClassicalLanglands.PicardMapsTests

end
