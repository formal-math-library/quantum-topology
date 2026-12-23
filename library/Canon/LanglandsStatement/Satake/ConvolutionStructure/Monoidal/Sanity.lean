import Canon.LanglandsStatement.Satake.ConvolutionStructure.Monoidal
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.ModuleEquivalence
import Canon.Lemmas.LanglandsSatake.Convolution.ConvolutionSystem
import Canon.Lemmas.LanglandsSatake.GLTwoReductive
import Canon.Lemmas.LanglandsStatement.GLTwoSchubertBoundary
import Canon.Lemmas.LanglandsStatement.LatticeAmbientSmooth
import Canon.Lemmas.SatakeTheory.ConvolutionNotions.Associator.Identity
import Canon.Lemmas.SatakeTheory.ConvolutionNotions.AssociatorUnique
import Canon.Lemmas.SatakeTheory.ConvolutionNotions.CentralConvolution
import Canon.Lemmas.SatakeTheory.ConvolutionNotions.ProductUnique
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.ConvolutionMembers
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.PairingOfClosure
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SatakeMonoidal
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Convolution.DeltaUnit
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Convolution.GraphStep
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Convolution.GraphUniversal
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Fibre.GraphRealisation
import Canon.Lemmas.SatakeCategory.IntermediateExtensionIso
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

/-!
# Tests of convolution as a monoidal structure

The Satake category of every connected reductive group, so of `GL₂`, is monoidal by convolution.
At large levels the product of two objects is the whole convolution complex of their members, it
vanishes with the second factor, and `IC_c ⋆ IC_μ` is `IC_(c + μ)` for central `c`: for a torus this
is the multiplication table.  The convolution of two maps determines their product, and the
associativity determines the constraints of the unit.  Two such structures have the same unit and
the same product, by exactly one map that respects their classes, and the classes determine the
associativity constraint, which is the same for both: the identity is a monoidal functor from one to
the other.  The product of objects is not convolution.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  ClassicalLanglands DerivedGeometry LanglandsSatake Opposite

namespace LanglandsStatement.Satake.ConvolutionMonoidalTests

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  LanglandsSatake.smooth_rationalPoint HasDerivedCategory.standard

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)

omit [IsAlgClosed k] in
/-- The direct image of the structure sheaf of the base point is not zero. -/
theorem not_isZero_delta (n : ℕ) : ¬ IsZero ((pushforwardDModule (ρ.loopPoint (K := k) n 1)).obj
    (DModule.structureSheaf (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj) := by
  intro h
  let pt := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))
  let p := ρ.loopPoint (K := k) n 1
  have : IsProper (ρ.latticeAmbient n k).hom := ρ.isProper_latticeAmbient n k
  have : IsIso pt.hom := by
    change IsIso (Spec.map (CommRingCat.ofHom (algebraMap k k)))
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
    infer_instance
  have : IsClosedImmersion (p.left ≫ (ρ.latticeAmbient n k).hom) := by
    rw [Over.w]; infer_instance
  have : IsClosedImmersion p.left := IsClosedImmersion.of_comp p.left (ρ.latticeAmbient n k).hom
  have h0 : 𝟙 (DModule.structureSheaf pt).obj = 0 :=
    (bijective_map_pushforwardDModule p _ _).injective (h.eq_of_src _ _)
  have e : ((1 : Γ(pt.left, ⊤)) : Γ(pt.left, ⊤)) = 0 := LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom
      (congrArg (fun f : (DModule.structureSheaf pt).obj ⟶ _ => f.val.app (op ⊤)) h0)) _
  have : Nontrivial Γ(pt.left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  exact one_ne_zero e

/-- The products of two monoidal structures correspond: there are isomorphisms, dependent on levels,
that for levels far apart are natural and carry one associativity constraint to the other. -/
def ProductsCorrespond {C : Type*} [Category* C] (M M' : MonoidalCategory C) : Prop :=
  ∃ i : ∀ (A B : C) (_ _ _ : ℕ), M.tensorObj A B ≅ M'.tensorObj A B,
    (∀ A A' B B', ∃ n₀, ∀ l m n, l + n₀ ≤ m → m + n₀ ≤ n → ∀ (f : A ⟶ A') (g : B ⟶ B'),
      M.tensorHom f g ≫ (i A' B' l m n).hom = (i A B l m n).hom ≫ M'.tensorHom f g) ∧
    ∀ A B D, ∃ n₀, ∀ l m n r, l + n₀ ≤ m → m + n₀ ≤ n → n + n₀ ≤ r →
      (M.associator A B D).hom ≫ (i A (M.tensorObj B D) l n r).hom ≫
          M'.whiskerLeft A (i B D l m n).hom =
        (i (M.tensorObj A B) D l m r).hom ≫ M'.whiskerRight (i A B m n r).hom D ≫
          (M'.associator A B D).hom

attribute [local instance] SheafOfModules.hasExt smooth_graphAmbient_prod in
/-- The classes `ψ` determine the associativity constraint: its member at levels far apart is the
only map along which their composites for the two bracketings agree on the threefold product. -/
def ClassesDetermineAssociator (M : MonoidalCategory (ρ.SatakeCategory P))
    (ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
      Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
        ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n) :
    Prop :=
  ∀ (A B C : ρ.SatakeCategory P)
    (α : StableSystem.compatibleFamilies k ((A ⊗ B) ⊗ C).obj (A ⊗ (B ⊗ C)).obj),
    StableSystem.Hom.mk α = (α_ A B C).hom.hom →
      ∃ n₀, ∀ l m n r, l + n₀ ≤ m → m + n₀ ≤ n → n + n₀ ≤ r → ∀ f,
        IsAssociatedPairings externalProduct (fun U V => externalPairing U V)
            (graphComp ρ m n r) (graphComp ρ l m r) (graphComp ρ l m n) (graphComp ρ l n r)
            (graphComp_assoc ρ l m n r).symm (ψ A B m n r) (ψ (A ⊗ B) C l m r) (ψ B C l m n)
            (ψ A (B ⊗ C) l n r) ((graphLift ρ l r).map f) ↔ f = α.1 r

/-- The identity is a monoidal functor from one monoidal structure to the other. -/
def IdentityIsMonoidal {C : Type*} [Category* C] (M M' : MonoidalCategory C) : Prop :=
  Nonempty (@Functor.Monoidal C _ M C _ M' (𝟭 C))

section Structure

variable (c c' : ρ.ConvolutionStructure P)

/-- Under the isomorphisms with the convolution the map `h` is the convolution of the maps `u` and
`v` of members. -/
def IsConvolutionOf {A A' B B' : ρ.SatakeCategory P} (a b : ℕ)
    (u : StableSystem.obj A.obj b ⟶ StableSystem.obj A'.obj b)
    (v : StableSystem.obj B.obj a ⟶ StableSystem.obj B'.obj a)
    (h : c.tensorObj A B ⟶ c.tensorObj A' B') : Prop :=
  h.hom ≫ c.product A' B' a b =
    c.product A B a b ≫ ((ρ.convolutionSystem a b).map u).app _ ≫
      ((ρ.convolutionSystem a b).obj _).map v

/-- The isomorphism `e` of the unit with `U` carries the constraints of the unit to `l` and `r`. -/
def CarriesConstraints {U : ρ.SatakeCategory P} (l : ∀ A, c.tensorObj U A ≅ A)
    (r : ∀ A, c.tensorObj A U ≅ A) (e : c.tensorUnit ≅ U) : Prop :=
  (∀ A, c.whiskerRight e.hom A ≫ (l A).hom = (c.leftUnitor A).hom) ∧
    ∀ A, c.whiskerLeft A e.hom ≫ (r A).hom = (c.rightUnitor A).hom

/-- No member of the unit is zero from the level on at which they are delta modules. -/
theorem not_isZero_unit_member (n : ℕ) (h : c.unit.choose ≤ n) :
    ¬ IsZero (StableSystem.obj c.tensorUnit.obj n) := fun hz =>
  (c.unit.choose_spec n h).elim fun i => not_isZero_delta ρ n (hz.of_iso i.symm)

/-- The units of two structures agree from the levels on at which they are delta modules. -/
theorem nonempty_unit_member_iso (n : ℕ) (h : c.unit.choose ≤ n) (h' : c'.unit.choose ≤ n) :
    Nonempty (StableSystem.obj c.tensorUnit.obj n ≅ StableSystem.obj c'.tensorUnit.obj n) :=
  (c.unit.choose_spec n h).elim fun i => (c'.unit.choose_spec n h').elim fun j => ⟨i ≪≫ j.symm⟩

/-- The unit is not the zero object. -/
theorem not_isZero_unit : ¬ IsZero c.tensorUnit := fun hz => by
  have h0 : StableSystem.Hom.id k c.tensorUnit.obj = 0 :=
    congrArg InducedCategory.Hom.hom (hz.eq_of_src (𝟙 c.tensorUnit) 0)
  obtain ⟨m, hm⟩ := StableSystem.Hom.mk_eq_mk.1
    (h0.trans (Submodule.Quotient.mk_zero _).symm)
  exact not_isZero_unit_member ρ P c (max c.unit.choose m) (le_max_left _ _)
    ((IsZero.iff_id_eq_zero _).2 (hm _ (le_max_right _ _)))

/-- The constraints of the unit are no further choice: any other object with natural constraints
that satisfy the triangle law is the unit, by exactly one isomorphism along which the constraints
agree. -/
theorem existsUnique_unit_iso (U : ρ.SatakeCategory P) (l : ∀ A, c.tensorObj U A ≅ A)
    (r : ∀ A, c.tensorObj A U ≅ A)
    (hr : ∀ {A B} (f : A ⟶ B), c.whiskerRight f U ≫ (r B).hom = (r A).hom ≫ f)
    (h : ∀ A B, (c.associator A U B).hom ≫ c.whiskerLeft A (l B).hom =
      c.whiskerRight (r A).hom B) :
    ∃! e, CarriesConstraints ρ P c l r e := by
  let := c.toMonoidalCategory
  have h' (A B : ρ.SatakeCategory P) : (α_ A B U).hom ≫ A ◁ (r B).hom = (r (A ⊗ B)).hom := by
    rw [← whiskerRight_iff, ← h, comp_whiskerRight, whisker_assoc, ← h B, tensor_whiskerLeft,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, pentagon_assoc]
  have h₁ (A : ρ.SatakeCategory P) : ((r _).symm ≪≫ λ_ U).hom ▷ A ≫ (l A).hom = (λ_ A).hom := by
    rw [Iso.trans_hom, Iso.symm_hom, comp_whiskerRight, leftUnitor_whiskerRight, Category.assoc,
      Category.assoc, ← leftUnitor_naturality, reassoc_of% h, ← comp_whiskerRight_assoc,
      Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  refine ⟨(r _).symm ≪≫ λ_ U, ⟨h₁, fun A => ?_⟩, fun e he => Iso.ext <|
    (whiskerRight_iff _ _).1 ((cancel_mono (l _).hom).1 ((he.1 _).trans (h₁ _).symm))⟩
  rw [Iso.trans_hom, Iso.symm_hom, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    ← cancel_epi (A ◁ (r (𝟙_ _)).hom), ← cancel_epi (α_ A (𝟙_ _) U).hom,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, triangle_assoc, hr, reassoc_of% h']

/-- Two structures have the same product: at levels far apart exactly one map takes the classes of
one to those of the other, and it is an isomorphism. -/
theorem exists_comparison (A B : ρ.SatakeCategory P) :
    ∃ n₀, ∀ l m n, m ≥ l + n₀ → n ≥ m + n₀ →
      ∃ (hT : satakeLevel ρ P (c.tensorObj A B) ≤ n - l)
        (hT' : satakeLevel ρ P (c'.tensorObj A B) ≤ n - l)
        (f : c.tensorObj A B ⟶ c'.tensorObj A B), IsIso f ∧
          SatakeTheory.classAlong hT hT' f (c'.pairing A B l m n) = c.pairing A B l m n ∧
          ∀ g : c.tensorObj A B ⟶ c'.tensorObj A B,
            SatakeTheory.classAlong hT hT' g (c'.pairing A B l m n) = c.pairing A B l m n → g = f :=
  SatakeTheory.exists_comparison_tensorObj c.toMonoidalCategory c'.toMonoidalCategory
    c.isConvolutionPairing c'.isConvolutionPairing A B

/-- **The classes determine the associativity constraint** for a connected reductive group. -/
theorem classesDetermineAssociator [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H) :
    ClassesDetermineAssociator ρ P c.toMonoidalCategory c.pairing :=
  let := c.toMonoidalCategory
  SatakeTheory.isAssociatedPairings_iff_eq_associator hG c.isConvolutionPairing

/-- The tensor product of maps is the only map that is their convolution under the isomorphisms. -/
theorem isConvolutionOf_iff_eq_tensorHom {A A' B B' : ρ.SatakeCategory P} (f : A ⟶ A') (g : B ⟶ B')
    (fs : StableSystem.compatibleFamilies k A.obj A'.obj)
    (gs : StableSystem.compatibleFamilies k B.obj B'.obj) (hf : StableSystem.Hom.mk fs = f.hom)
    (hg : StableSystem.Hom.mk gs = g.hom) :
    ∃ n₀, ∀ a b, n₀ ≤ a → a + n₀ ≤ b → ∀ h,
      IsConvolutionOf ρ P c a b (fs.1 b) (gs.1 a) h ↔ h = c.tensorHom f g := by
  obtain ⟨n₁, h₁⟩ := c.isIso_product A' B'
  obtain ⟨n₂, h₂⟩ := c.natural f g fs gs hf hg
  refine ⟨max n₁ n₂, fun a b ha hb h => ⟨fun hh => ObjectProperty.hom_ext _ ?_, fun hh => ?_⟩⟩
  · obtain ⟨-, _⟩ := h₁ a b (by omega) (by omega)
    exact (cancel_mono (c.product A' B' a b)).1 (hh.trans (h₂ a b (by omega) (by omega)).symm)
  · exact hh ▸ h₂ a b (by omega) (by omega)

/-- At levels far apart a member of the product is the whole convolution complex of the members. -/
theorem nonempty_member_iso_convolution (A B : ρ.SatakeCategory P) :
    ∃ n₀, ∀ a b, n₀ ≤ a → a + n₀ ≤ b → Nonempty
      ((DerivedCategory.singleFunctor _ 0).obj (StableSystem.obj (c.tensorObj A B).obj b) ≅
        ((convolution ρ a b).obj (StableSystem.obj A.obj b)).obj (StableSystem.obj B.obj a)) := by
  let F := fun n => pushforwardDModule (ρ.ambientInclusion n k)
  have h : ∀ n (M M' : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))),
      Function.Bijective ((F n).map (X := M) (Y := M')) := fun n => by
    have := ρ.isClosedImmersion_ambientInclusion n k
    exact bijective_map_pushforwardDModule _
  have : ∀ n, (F n).Full := fun n => ⟨(h n _ _).2⟩
  have : ∀ n, (F n).Faithful := fun n => ⟨fun e => (h n _ _).1 e⟩
  have (n : ℕ) : Nonempty (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))) :=
    ⟨SheafOfModules.unit _⟩
  obtain ⟨n₀, hn⟩ := c.isIso_product A B
  refine ⟨max n₀ (StableSystem.start (c.tensorObj A B).obj), fun a b ha hb => ?_⟩
  obtain ⟨⟨Y, ⟨e⟩⟩, _⟩ := hn a b (by omega) (by omega)
  let i := asIso (c.product A B a b)
  let j := (StableSystemCat.ofLevel k F b).preimageIso
    (StableSystemCat.ofLevelObjIso (c.tensorObj A B).obj (by omega) ≪≫ i)
  exact ⟨(DerivedCategory.singleFunctor _ 0).mapIso (j ≪≫
    (DerivedCategory.homologyFunctor _ 0).mapIso e.symm ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app Y) ≪≫ e⟩

/-- The product with an object that vanishes at large levels vanishes there. -/
theorem isZero_tensorObj {A B : ρ.SatakeCategory P} (m : ℕ)
    (hB : ∀ n, m ≤ n → IsZero (StableSystem.obj B.obj n)) :
    ∃ n₀, ∀ n, n₀ ≤ n → IsZero (StableSystem.obj (c.tensorObj A B).obj n) := by
  obtain ⟨n₀, hn₀⟩ := nonempty_member_iso_convolution ρ P c A B
  refine ⟨max m n₀ + max m n₀, fun n hn => ?_⟩
  obtain ⟨i⟩ := hn₀ (max m n₀) n (le_max_right _ _) (by omega)
  refine (IsZero.iff_id_eq_zero _).2 ((DerivedCategory.singleFunctor _ 0).map_injective ?_)
  exact (((Functor.map_isZero _ (hB _ (le_max_left _ _))).of_iso i).eq_of_src _ _)

/-- The products of two structures are isomorphic at large levels. -/
theorem nonempty_member_iso (A B : ρ.SatakeCategory P) :
    ∃ n₀, ∀ n, n₀ ≤ n → Nonempty (StableSystem.obj (c.tensorObj A B).obj n ≅
      StableSystem.obj (c'.tensorObj A B).obj n) := by
  obtain ⟨n₀, h⟩ := nonempty_member_iso_convolution ρ P c A B
  obtain ⟨n₁, h'⟩ := nonempty_member_iso_convolution ρ P c' A B
  refine ⟨max n₀ n₁ + max n₀ n₁, fun n hn => ?_⟩
  obtain ⟨i⟩ := h (max n₀ n₁) n (le_max_left _ _) (by omega)
  obtain ⟨j⟩ := h' (max n₀ n₁) n (le_max_right _ _) (by omega)
  exact ⟨(DerivedCategory.singleFunctor _ 0).preimageIso (i ≪≫ j.symm)⟩

/-- **The associativity constraint is that of convolution.**  For a connected reductive group the
products of two structures correspond, with their associativity constraints. -/
theorem productsCorrespond [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H) :
    ProductsCorrespond c.toMonoidalCategory c'.toMonoidalCategory :=
  SatakePackage.LanglandsSatake.exists_comparison_of_isConvolutionPairing hG
    c.isConvolutionPairing c'.isConvolutionPairing

/-- **Convolution is unique.**  For a connected reductive group, whose Satake category is semisimple,
the identity is a monoidal functor between two structures. -/
theorem identityIsMonoidal [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
    [IsSemisimpleCategory (ρ.SatakeCategory P)] :
    IdentityIsMonoidal c.toMonoidalCategory c'.toMonoidalCategory :=
  SatakePackage.LanglandsSatake.nonempty_monoidal_id hG c.unit c.isConvolutionPairing
    c'.isConvolutionPairing

/-- **Convolution with a central module.**  For a connected reductive group and `l` orthogonal to
the roots, `IC_l ⋆ IC_μ` is `IC_(l + μ)`. -/
theorem tensorObj_central [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H) {l μ : X →+ ℤ} (hl : ∀ α ∈ P.positiveRoots, l α = 0)
    (hμ : P.IsDominant μ) {A B : ρ.SatakeCategory P}
    (hA : ∃ m, ∀ n, m ≤ n → ρ.IsIntersectionCohomology P n l (StableSystem.obj A.obj n))
    (hB : ∃ m, ∀ n, m ≤ n → ρ.IsIntersectionCohomology P n μ (StableSystem.obj B.obj n)) :
    ∃ m, ∀ n, m ≤ n →
      ρ.IsIntersectionCohomology P n (l + μ) (StableSystem.obj (c.tensorObj A B).obj n) := by
  obtain ⟨n₀, h₀⟩ := nonempty_member_iso_convolution ρ P c A B
  obtain ⟨m₁, h₁⟩ := hA
  obtain ⟨m₂, h₂⟩ := hB
  obtain ⟨N, hN⟩ := ρ.exists_isBounded (P.loopPoint l)
  refine ⟨(n₀ + m₂) + (n₀ + m₁ + N), fun n hn => ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M, n = (n₀ + m₂) + M := ⟨n - (n₀ + m₂), by omega⟩
  obtain ⟨i⟩ := h₀ (n₀ + m₂) (n₀ + m₂ + M) (by omega) (by omega)
  obtain ⟨D, hD, ⟨j⟩⟩ := SatakeTheory.exists_convolution_central_iso hG hl
    (hN.mono (by omega)) hμ (h₁ (n₀ + m₂ + M) (by omega)) (h₂ (n₀ + m₂) (by omega))
  exact ⟨hD.1, hD.2.of_iso ((DerivedCategory.singleFunctor _ 0).preimageIso (i ≪≫ j)).symm⟩

end Structure

/-- **The Satake category of a connected reductive group is monoidal by convolution.** -/
theorem nonempty_convolutionStructure [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H) : Nonempty (ρ.ConvolutionStructure P) := by
  have := fun n => ρ.preservesFiniteLimits_pushforward_ambientInclusion (k := k) n
  have := fun n => ρ.preservesFiniteColimits_pushforward_ambientInclusion (k := k) n
  choose d γ hγ using fun n => ρ.exists_isFundamentalClass_ambientInclusion (k := k) n
  obtain ⟨U⟩ := SatakePackage.SatakeTheory.nonempty_universal_graph hG ρ P
    SatakePackage.SatakeTheory.isPentagon_smoothAssociatorSystem
  obtain ⟨one, hone, hdelta, ⟨β⟩⟩ := SatakePackage.SatakeTheory.exists_delta_unit hG U
  obtain ⟨step, hnat, -⟩ := SatakePackage.SatakeTheory.exists_hasNormalisedStep_graph hγ β
    (SatakePackage.SatakeTheory.hasGraphStep hone hG U hdelta hγ)
  let T := SatakePackage.LanglandsSatake.satakeClosure hG ρ P U.product one hone β step hnat
  let := T.monoidalCategory
  obtain ⟨ψ, hψ, -⟩ := SatakePackage.LanglandsSatake.exists_isConvolutionPairing_closure T
  obtain ⟨e, he, hn, hc⟩ :=
    SatakePackage.LanglandsSatake.exists_convolutionIsos hG ψ hψ.1 hψ.2.1
  obtain ⟨p, hp, hn, hr⟩ :=
    exists_convolutionSystem_isos (S := ρ.convolutionSystem) (fun _ _ => rfl) he hn
  exact ⟨{ T.monoidalCategory with
    unit := hdelta
    product := p
    isIso_product := hp
    natural := hn
    pairing := ψ
    pairing_natural := fun f fs hf => (hr f fs hf).elim fun n hn => (hc _ _ _ _).elim fun m hm =>
      ⟨n + m, fun a b ha hb u v huv => hm a b (by omega) (by omega) u v (fs.1 b)
        (hn a b (by omega) (by omega) u v huv)⟩
    isConvolutionPairing := hψ
    associator_iff := fun A B C αs hα =>
      (SatakeTheory.isAssociatedPairings_iff_eq_associator hG hψ A B C αs hα).imp
        fun _ h a b c e h₁ h₂ h₃ f => (h a b c e h₁ h₂ h₃ f).symm }⟩

/-- The Satake category of `GL₂` is monoidal by convolution. -/
theorem nonempty_convolutionStructure_glTwo (k : Type) [Field k] [IsAlgClosed k] [CharZero k] :
    Nonempty ((GLTwoSchubert.standard k).ConvolutionStructure
      (HopfAlgebra.GLTwoBorelTorus.glTwo k)) :=
  have := LanglandsSatake.connectedSpace_glTwo k
  nonempty_convolutionStructure _ _ (LanglandsSatake.isReductive_glTwo k)

/-- The product of objects is not convolution: its unit is the zero object. -/
theorem not_cartesian [M : CartesianMonoidalCategory (ρ.SatakeCategory P)] :
    ¬ ∃ c : ρ.ConvolutionStructure P, c.toMonoidalCategory = M.toMonoidalCategory := by
  rintro ⟨c, hc⟩
  have hz : IsZero (𝟙_ (ρ.SatakeCategory P)) := (IsZero.iff_id_eq_zero _).2
    (CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _)
  exact not_isZero_unit ρ P c (hc ▸ hz)

end LanglandsStatement.Satake.ConvolutionMonoidalTests

end
