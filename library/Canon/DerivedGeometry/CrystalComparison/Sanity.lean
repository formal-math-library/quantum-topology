import Canon.DerivedGeometry.CrystalComparison
import Canon.DerivedGeometry.DModuleTuples.Sanity
import Canon.DerivedGeometry.HomotopyAlgebra.Sanity
import Canon.DerivedGeometry.SmoothVarieties.Sanity
import Canon.InfinityCat.EquivalentOver.Sanity
import Canon.InfinityCat.Localization.Sanity
import Canon.Lemmas.ClassicalLanglands.KFlatDegree
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Family
import Canon.Lemmas.DerivedGeometry.EmptySchemeFibre
import Canon.Lemmas.DerivedGeometry.EmptySchemeTuples
import Canon.Lemmas.DerivedGeometry.EmptyStackTuples
import Canon.Lemmas.DerivedGeometry.GaussianTuples
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedHomology
import Canon.Lemmas.DerivedGeometry.OperatorFibreEdges
import Canon.Lemmas.DerivedGeometry.QCohFibration.CoCartesianSections
import Canon.Lemmas.DerivedGeometry.QCohFibration.Fibres
import Canon.Lemmas.DerivedGeometry.QCohFibration.SectionsOfBase
import Canon.Lemmas.DerivedGeometry.SchemeStacks.AnimatedPoints
import Canon.Lemmas.DerivedGeometry.SchemeStacks.Existence
import Canon.Lemmas.DerivedGeometry.SchemeStacks.Unit
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.KFlatTupleLocalization
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.TupleLocalization
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Forgetful.UnitTuple
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InverseImageTensor.CoCartesianMaps
import Canon.Lemmas.DerivedGeometry.ToDeRham
import Canon.Lemmas.DerivedGeometry.TupleInvariants
import Canon.Lemmas.DerivedGeometry.VanishingLocus
import Canon.Lemmas.DerivedGeometry.ZeroAlgebra
import Canon.Lemmas.InfinityCat.CatTransfer.DescendedSegal
import Canon.Lemmas.InfinityCat.LocalizationBridgeConverse
import Canon.Lemmas.InfinityCat.UnitVertexObject
import Canon.Lemmas.InfinityCat.UniversalMapUnique
import Canon.Lemmas.FurtherNotions.KFlatTuples.Fibres
import Canon.Lemmas.FurtherNotions.KFlatTuples.Interchange
import Canon.Lemmas.FurtherNotions.KFlatTuples.Single
import Canon.Lemmas.FurtherNotions.NerveFibre
import Canon.Lemmas.FurtherNotions.SwappedPoints
import Canon.Lemmas.SatakeTheory.ForgetfulFunctor.Values
import Canon.RingTheory.ReducedQuotient.Sanity
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.FiberedCategory.Fibered
/-!
# Tests for comparisons of D-modules with sheaves on de Rham prestacks

* A functor has coCartesian lifts exactly when its opposite is a fibred category in Mathlib's sense.
* Complexes of D-modules on smooth schemes have inverse images and tensor products, and these are
  the ones of the underlying complexes of quasi-coherent sheaves.
* On a scheme without points all functors over pointed finite sets exhibit the derived categories,
  and pullback along the natural map forgets the action.  On a prestack without points, which is no
  stack of a scheme, none exhibit the derived category of D-modules.
* The functors keep the lengths of tuples and the places of their entries; pullback is determined by
  forgetting the action, and complexes with equivalent D-modules have the same cohomology.
* The family of the categories of sheaves has these as its fibres and pullbacks as its coCartesian
  edges, and functors to it are families of modules over pairs of an object and a dg point.
* A comparison determines its restrictions to the single schemes and inverts quasi-isomorphisms.  It
  keeps inverse images and tensor products and is a localisation on each scheme, and conversely;
  a functor that depends on schemes and lengths alone is none.  The prestacks of a comparison of
  crystals are the schemes themselves.
-/

noncomputable section

universe u v₁ v₂ u₁ u₂

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry
open AlgebraicGeometry.Scheme (GradedSection ComplexMultilinearMap KFlatTuple isKFlatQuasicoherent)

namespace DerivedGeometry.CrystalComparisonSanity

/-! ### CoCartesian lifts -/

/-- A projection from a product has coCartesian lifts: move the first entry, keep the second. -/
theorem hasCoCartesianLifts_fst (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] :
    HasCoCartesianLifts (CategoryTheory.Prod.fst C D) := by
  rintro ⟨c, d⟩ b g
  have h := IsHomLift.map (CategoryTheory.Prod.fst C D) ((g, 𝟙 d) : (c, d) ⟶ (b, d))
  refine ⟨(b, d), (g, 𝟙 d), { toIsHomLift := h, universal_property' := fun {X} g' φ' hφ' => ?_ }⟩
  have hg : g ≫ g' = φ'.1 :=
    @IsHomLift.eq_of_isHomLift _ _ _ _ (CategoryTheory.Prod.fst C D) _ _ (g ≫ g') φ' hφ'
  let χ : ((b, d) : C × D) ⟶ X := ((show b ⟶ X.1 from g'), φ'.2)
  refine ⟨χ, ⟨IsHomLift.map (CategoryTheory.Prod.fst C D) χ, ?_⟩, ?_⟩
  · exact Prod.ext hg (Category.id_comp _)
  · rintro χ' ⟨hχ, hχ'⟩
    refine Prod.ext ?_ ?_
    · exact (@IsHomLift.eq_of_isHomLift _ _ _ _ (CategoryTheory.Prod.fst C D) (b, d) X
        (show (CategoryTheory.Prod.fst C D).obj (b, d) ⟶ _ from g') χ' hχ).symm
    · exact (Category.id_comp _).symm.trans (congrArg Prod.snd hχ')

section Opposite

variable {T : Type u₁} [Category.{v₁} T] {S : Type u₂} [Category.{v₂} S] {p : T ⥤ S}

/-- Lifts of maps are lifts of the opposite maps. -/
theorem isHomLift_op_iff {R R' : S} {A B : T} {f : R ⟶ R'} {φ : A ⟶ B} :
    p.op.IsHomLift f.op φ.op ↔ p.IsHomLift f φ := by
  refine ⟨fun h => ?_, fun h => by subst_hom_lift p f φ; exact IsHomLift.map p.op φ.op⟩
  refine IsHomLift.of_fac p f φ (congrArg unop (IsHomLift.codomain_eq p.op f.op φ.op))
    (congrArg unop (IsHomLift.domain_eq p.op f.op φ.op)) ?_
  have := congrArg Quiver.Hom.unop (IsHomLift.fac p.op f.op φ.op)
  simpa [eqToHom_unop] using this

/-- Strongly coCartesian maps are strongly Cartesian in the opposite category. -/
theorem isStronglyCartesian_op_iff {R R' : S} {A B : T} {f : R ⟶ R'} {φ : A ⟶ B} :
    p.op.IsStronglyCartesian f.op φ.op ↔ p.IsStronglyCocartesian f φ := by
  constructor
  · intro h
    refine { toIsHomLift := isHomLift_op_iff.1 h.toIsHomLift
             universal_property' := fun {X} g ψ hψ => ?_ }
    have : p.op.IsHomLift (g.op ≫ f.op) ψ.op := isHomLift_op_iff.2 hψ
    obtain ⟨χ, ⟨h₁, h₂⟩, h₃⟩ := h.universal_property' (a' := op X) g.op ψ.op
    exact ⟨χ.unop, ⟨isHomLift_op_iff.1 h₁, congrArg Quiver.Hom.unop h₂⟩, fun χ' ⟨h₁', h₂'⟩ =>
      congrArg Quiver.Hom.unop (h₃ χ'.op ⟨isHomLift_op_iff.2 h₁', congrArg Quiver.Hom.op h₂'⟩)⟩
  · intro h
    refine { toIsHomLift := isHomLift_op_iff.2 h.toIsHomLift
             universal_property' := fun {X} g ψ hψ => ?_ }
    have : p.IsHomLift (f ≫ g.unop) ψ.unop := isHomLift_op_iff.1 hψ
    obtain ⟨χ, ⟨h₁, h₂⟩, h₃⟩ := h.universal_property' (b' := X.unop) g.unop ψ.unop
    exact ⟨χ.op, ⟨isHomLift_op_iff.2 h₁, congrArg Quiver.Hom.op h₂⟩, fun χ' ⟨h₁', h₂'⟩ =>
      congrArg Quiver.Hom.op (h₃ χ'.unop ⟨isHomLift_op_iff.1 h₁', congrArg Quiver.Hom.unop h₂'⟩)⟩

/-- A functor has coCartesian lifts exactly when its opposite is a fibred category in Mathlib's
sense. -/
theorem hasCoCartesianLifts_iff_isFibered : HasCoCartesianLifts p ↔ p.op.IsFibered := by
  constructor
  · intro h
    refine Functor.IsFibered.of_exists_isStronglyCartesian fun A R f => ?_
    obtain ⟨B, φ, hφ⟩ := h A.unop f.unop
    exact ⟨op B, φ.op, isStronglyCartesian_op_iff.2 hφ⟩
  · intro h A b g
    obtain ⟨B, φ, hφ⟩ := Functor.IsPreFibered.exists_isCartesian' (p := p.op) (a := op A) g.op
    exact ⟨B.unop, φ.unop, isStronglyCartesian_op_iff.1
      (Functor.IsFibered.isStronglyCartesian_of_isCartesian p.op g.op φ)⟩

end Opposite

/-- The lifts lie over the given map on the nose: a point among two isomorphic objects has no lift
over the isomorphism to the other one. -/
theorem not_hasCoCartesianLifts_codiscrete :
    ¬ HasCoCartesianLifts
      ((Functor.const (Discrete PUnit.{1})).obj (⟨false⟩ : Codiscrete Bool)) := fun h => by
  let g : (⟨false⟩ : Codiscrete Bool) ⟶ ⟨true⟩ := PUnit.unit
  obtain ⟨B, φ, hφ⟩ := h ⟨PUnit.unit⟩ g
  exact Bool.false_ne_true (congrArg Codiscrete.as
    (IsHomLift.codomain_eq ((Functor.const (Discrete PUnit.{1})).obj _) g φ))

/-- The point does not lift over the step from `0` to `1`. -/
theorem not_hasCoCartesianLifts_step :
    ¬ HasCoCartesianLifts ((Functor.const (Discrete PUnit.{1})).obj (0 : Fin 2)) := fun h => by
  let g : (0 : Fin 2) ⟶ 1 := homOfLE (Fin.zero_le _)
  obtain ⟨B, φ, hφ⟩ := h ⟨PUnit.unit⟩ g
  exact absurd (IsHomLift.codomain_eq ((Functor.const (Discrete PUnit.{1})).obj (0 : Fin 2)) g φ)
    (show ¬ (0 : Fin 2) = 1 by decide)

/-- The square of subsets of two points over `0 ≤ 1 ≤ 2`, the second point and the square's top
both over `2`. -/
def squareToChain : Finset (Fin 2) ⥤ Fin 3 :=
  Monotone.functor (f := fun A => if (1 : Fin 2) ∈ A then 2 else if (0 : Fin 2) ∈ A then 1 else 0)
    (fun A B h => by revert A B h; decide)

/-- In that square the step from `0` to `1` lifts only to the first point, from which there is no
map to the second: there are lifts, and they are not all coCartesian. -/
theorem not_hasCoCartesianLifts_square : ¬ HasCoCartesianLifts squareToChain := fun h => by
  let f : squareToChain.obj ∅ ⟶ 1 := homOfLE (by decide)
  obtain ⟨B, φ, hc⟩ := h ∅ f
  have key : ∀ B : Finset (Fin 2),
      (if (1 : Fin 2) ∈ B then (2 : Fin 3) else if (0 : Fin 2) ∈ B then 1 else 0) = 1 →
        B = {0} := by decide
  obtain rfl : B = {0} := key B (IsHomLift.codomain_eq squareToChain f φ)
  let φ' : (∅ : Finset (Fin 2)) ⟶ {1} := homOfLE (by decide)
  let g : (1 : Fin 3) ⟶ squareToChain.obj {1} := homOfLE (by decide)
  have : squareToChain.IsHomLift (f ≫ g) φ' :=
    Subsingleton.elim (squareToChain.map φ') (f ≫ g) ▸ IsHomLift.map _ φ'
  obtain ⟨χ, -, -⟩ := hc.universal_property' g φ'
  exact absurd χ.le (by decide)

/-! ### Inverse images and tensor products -/

/-- The complexes of D-modules on the smooth separated schemes of finite type over a field of
characteristic zero have inverse images and tensor products. -/
theorem hasInverseImagesAndTensors_smooth (k : Type u) [Field k] [CharZero k] :
    HasInverseImagesAndTensors (smoothSeparatedFiniteType k) :=
  hasInverseImagesAndTensors

variable {k : Type u} [CommRing k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}

/-- Tuples of complexes with no tuple of length `n` among them do not, if they contain the empty
tuple on a scheme: it has an image of length `n`. -/
theorem not_hasInverseImagesAndTensors_of_arity_ne {Q : ObjectProperty (DModuleTuple P)}
    (X : P.FullSubcategory) (hX : Q ⟨X, 0, Fin.elim0⟩) (n : ℕ) (hn : ∀ A, Q A → A.arity ≠ n) :
    ¬ HasInverseImagesAndTensors P Q := fun h => by
  let g : (op X, FinPtd.of.{u + 1} 0) ⟶ (op X, FinPtd.of.{u + 1} n) := (𝟙 (op X), Fin.elim0)
  obtain ⟨B, φ, hφ⟩ := h ⟨_, hX⟩ g
  have : (Q.ι ⋙ DModuleTuple.proj).IsHomLift g φ := hφ.toIsHomLift
  have h1 : FinPtd.of.{u + 1} B.obj.arity = FinPtd.of.{u + 1} n :=
    congrArg Prod.snd (IsHomLift.codomain_eq (Q.ι ⋙ DModuleTuple.proj) g φ)
  exact hn _ B.property (congrArg FinPtd.card h1)

/-- The empty tuples alone do not: the unit on a scheme is no empty tuple. -/
theorem not_hasInverseImagesAndTensors_lengthZero (X : P.FullSubcategory) :
    ¬ HasInverseImagesAndTensors P (fun A => A.arity = 0) :=
  not_hasInverseImagesAndTensors_of_arity_ne X rfl 1 fun _ h h' => zero_ne_one (h.symm.trans h')

/-- Nor do the tuples of any length but two, though they have inverse images and tensor products of
all their entries: those of some entries and of the others form a pair. -/
theorem not_hasInverseImagesAndTensors_lengthNeTwo (X : P.FullSubcategory) :
    ¬ HasInverseImagesAndTensors P (fun A => A.arity ≠ 2) :=
  not_hasInverseImagesAndTensors_of_arity_ne X two_ne_zero.symm 2 fun _ => id

/-- Over the integers not all schemes have them: all vector fields on the Gaussian integers kill
`i`, and modulo two one of them does not. -/
theorem not_hasInverseImagesAndTensors_integers :
    ¬ HasInverseImagesAndTensors (⊤ : ObjectProperty (Over (Spec (CommRingCat.of ℤ)))) := fun h =>
  GaussianTuples.not_hasCoCartesianLifts (hasInverseImagesAndTensors_iff.1 h)

/-- Where they exist, every tuple of complexes of D-modules has a tensor product: a coCartesian map
to a single complex on its scheme, under which every entry goes to this one. -/
theorem exists_tensor (h : HasInverseImagesAndTensors P) (X : P.FullSubcategory) (n : ℕ)
    (K : Fin n → (isKFlatDModuleComplex X.obj).FullSubcategory) :
    ∃ (L : Fin 1 → (isKFlatDModuleComplex X.obj).FullSubcategory)
      (φ : (⟨X, n, K⟩ : DModuleTuple P) ⟶ ⟨X, 1, L⟩),
      φ.1.base = 𝟙 X.obj ∧ (∀ i, φ.1.index i = some 0) ∧
        (DModuleTuple.proj (P := P)).IsStronglyCocartesian
          ((DModuleTuple.proj (P := P)).map φ) φ := by
  let g : (DModuleTuple.proj (P := P)).obj ⟨X, n, K⟩ ⟶ (op X, FinPtd.of.{u + 1} 1) :=
    (𝟙 (op X), fun _ => some 0)
  obtain ⟨⟨Y, m, L⟩, φ, hφ⟩ := hasInverseImagesAndTensors_iff.1 h _ g
  have hl : (DModuleTuple.proj (P := P)).IsHomLift g φ := hφ.toIsHomLift
  have e := IsHomLift.codomain_eq (DModuleTuple.proj (P := P)) g φ
  obtain rfl : Y = X := congrArg (fun t => t.1.unop) e
  obtain rfl : m = 1 := congrArg (fun t => t.2.card) e
  have hg : g = (DModuleTuple.proj (P := P)).map φ :=
    @IsHomLift.eq_of_isHomLift _ _ _ _ (DModuleTuple.proj (P := P)) _ _ g φ hl
  refine ⟨L, φ, congrArg (fun t => t.1.unop.hom) hg.symm, congrFun (congrArg Prod.snd hg.symm), ?_⟩
  rw [← hg]
  exact hφ

/-- Where they exist, every tuple of complexes of D-modules has an inverse image along every map of
schemes: a coCartesian map to a tuple of the same length on the source. -/
theorem exists_inverseImage (h : HasInverseImagesAndTensors P) {X Y : P.FullSubcategory} (f : Y ⟶ X)
    (n : ℕ) (K : Fin n → (isKFlatDModuleComplex X.obj).FullSubcategory) :
    ∃ (L : Fin n → (isKFlatDModuleComplex Y.obj).FullSubcategory)
      (φ : (⟨X, n, K⟩ : DModuleTuple P) ⟶ ⟨Y, n, L⟩),
      φ.1.base = f.hom ∧ (∀ i, φ.1.index i = some i) ∧
        (DModuleTuple.proj (P := P)).IsStronglyCocartesian
          ((DModuleTuple.proj (P := P)).map φ) φ := by
  let g : (DModuleTuple.proj (P := P)).obj ⟨X, n, K⟩ ⟶ (op Y, FinPtd.of.{u + 1} n) :=
    (f.op, fun i => some i)
  obtain ⟨⟨Z, m, L⟩, φ, hφ⟩ := hasInverseImagesAndTensors_iff.1 h _ g
  have hl : (DModuleTuple.proj (P := P)).IsHomLift g φ := hφ.toIsHomLift
  have e := IsHomLift.codomain_eq (DModuleTuple.proj (P := P)) g φ
  obtain rfl : Z = Y := congrArg (fun t => t.1.unop) e
  obtain rfl : m = n := congrArg (fun t => t.2.card) e
  have hg : g = (DModuleTuple.proj (P := P)).map φ :=
    @IsHomLift.eq_of_isHomLift _ _ _ _ (DModuleTuple.proj (P := P)) _ _ g φ hl
  refine ⟨L, φ, congrArg (fun t => t.1.unop.hom) hg.symm, congrFun (congrArg Prod.snd hg.symm), ?_⟩
  rw [← hg]
  exact hφ

/-- On smooth schemes these are the inverse images and tensor products of the underlying complexes
of quasi-coherent sheaves. -/
theorem isStronglyCocartesian_underlying {k : Type u} [Field k] [CharZero k]
    {P : ObjectProperty (Over (Spec (CommRingCat.of k)))} (hP : ∀ X, P X → Smooth X.hom)
    {A B : DModuleTuple P} (φ : A ⟶ B)
    (hφ : (dModuleTuples P).IsStronglyCocartesian ((dModuleTuples P).map φ) φ) :
    (kFlatTuples P).IsStronglyCocartesian ((kFlatTuples P).map φ.1) φ.1 :=
  DModuleTuple.isStronglyCocartesian_forget hP φ

/-! ### The tuples on one scheme -/

section Sheaves

variable {k : Type u} [CommRing k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  (X : P.FullSubcategory)

/-- A tuple is an object over `X` exactly when its scheme is `X`, whatever its length. -/
theorem kFlatFibre_vertex_iff (A : KFlatTuple P) :
    (∃ v : (kFlatFibre X) _⦋0⦌, (kFlatOver X).ι.app _ v = nerveEquiv.symm A) ↔ A.base = X := by
  refine ⟨?_, fun h => ⟨⟨nerveEquiv.symm A, (vertex_mem_fibre_iff _ _ _).2 ?_⟩, rfl⟩⟩
  · rintro ⟨v, hv⟩
    have h := (vertex_mem_fibre_iff _ _ _).1 v.2
    rw [show v.1 = nerveEquiv.symm A from hv] at h
    exact congrArg (fun t => (nerveEquiv t).unop) h
  · subst h
    exact ComposableArrows.ext₀ rfl

/-- Of the maps between tuples on `X` only those over the identity of `X` are edges over `X`. -/
theorem kFlatFibre_edge_iff {m n : ℕ}
    {K : Fin m → (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    {L : Fin n → (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    (f : (⟨X, m, K⟩ : KFlatTuple P) ⟶ ⟨X, n, L⟩) :
    (∃ e : (kFlatFibre X) _⦋1⦌, (kFlatOver X).ι.app _ e = ComposableArrows.mk₁ f) ↔
      f.base = 𝟙 X.obj :=
  ⟨fun ⟨e, he⟩ => (FurtherNotions.KFlatTuples.mk₁_mem_kFlatFibre_iff f).1
      ((show e.1 = ComposableArrows.mk₁ f from he) ▸ e.2),
    fun h => ⟨⟨_, (FurtherNotions.KFlatTuples.mk₁_mem_kFlatFibre_iff f).2 h⟩, rfl⟩⟩

/-- The edges between single complexes that keep the entry are the maps of complexes. -/
theorem kFlatFibre_single_iff {K L : (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    (f : (KFlatTuple.single X).obj K ⟶ (KFlatTuple.single X).obj L) (hf : f.index = some) :
    (∃ e : (kFlatFibre X) _⦋1⦌, (kFlatOver X).ι.app _ e = ComposableArrows.mk₁ f) ↔
      ∃! φ : K ⟶ L, (KFlatTuple.single X).map φ = f := by
  refine (kFlatFibre_edge_iff X f).trans
    ⟨fun h => FurtherNotions.KFlatTuples.existsUnique_single_map X f h hf, ?_⟩
  rintro ⟨φ, rfl, -⟩
  rfl

/-- Any complexes on `X` have a tensor product: an edge from their tuple to one complex that is a
universal multilinear map. -/
theorem exists_kFlatFibre_tensor {n : ℕ}
    (K : Fin n → (isKFlatQuasicoherent X.obj.left).FullSubcategory) :
    ∃ (L : Fin 1 → (isKFlatQuasicoherent X.obj.left).FullSubcategory)
      (f : (⟨X, n, K⟩ : KFlatTuple P) ⟶ ⟨X, 1, L⟩) (e : (kFlatFibre X) _⦋1⦌),
      (kFlatOver X).ι.app _ e = ComposableArrows.mk₁ f ∧ (∀ i, f.index i = some 0) ∧
        (f.map 0).IsUniversal := by
  choose T u hT hu using fun j : Fin 1 => ComplexMultilinearMap.exists_isUniversal (𝟙 X.obj.left)
    (fun a : {a : Fin n // (some 0 : Option (Fin 1)) = some j} => (K a.1).obj)
    fun a => (K a.1).property
  let f : (⟨X, n, K⟩ : KFlatTuple P) ⟶ ⟨X, 1, fun j => ⟨T j, hT j⟩⟩ :=
    ⟨𝟙 X.obj, fun _ => some 0, u⟩
  exact ⟨_, f, ⟨_, (FurtherNotions.KFlatTuples.mk₁_mem_kFlatFibre_iff f).2 rfl⟩, rfl, fun _ => rfl,
    hu 0⟩

end Sheaves

section DModules

variable {k : Type u} [Field k] [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  (X : P.FullSubcategory) [Smooth X.obj.hom]

/-- A tuple of complexes of D-modules is an object over `X` exactly when its scheme is `X`. -/
theorem dModuleFibre_vertex_iff (A : DModuleTuple P) :
    (∃ v : (dModuleFibre X) _⦋0⦌, (dModuleOver X).ι.app _ v = nerveEquiv.symm A) ↔
      A.base = X := by
  refine ⟨?_, fun h => ⟨⟨nerveEquiv.symm A, (vertex_mem_fibre_iff _ _ _).2 ?_⟩, rfl⟩⟩
  · rintro ⟨v, hv⟩
    have h := (vertex_mem_fibre_iff _ _ _).1 v.2
    rw [show v.1 = nerveEquiv.symm A from hv] at h
    exact congrArg (fun t => (nerveEquiv t).unop) h
  · subst h
    exact ComposableArrows.ext₀ rfl

/-- Of the maps between tuples of complexes of D-modules on `X` only those over the identity of `X`
are edges over `X`. -/
theorem dModuleFibre_edge_iff {m n : ℕ}
    {K : Fin m → (isKFlatDModuleComplex X.obj).FullSubcategory}
    {L : Fin n → (isKFlatDModuleComplex X.obj).FullSubcategory}
    (f : (⟨X, m, K⟩ : DModuleTuple P) ⟶ ⟨X, n, L⟩) :
    (∃ e : (dModuleFibre X) _⦋1⦌, (dModuleOver X).ι.app _ e = ComposableArrows.mk₁ f) ↔
      f.1.base = 𝟙 X.obj := by
  have h : ComposableArrows.mk₁ f ∈ (dModuleOver X).obj (op ⦋1⦌) ↔ f.1.base = 𝟙 X.obj :=
    (FurtherNotions.KFlatTuples.mk₁_mem_operatorFibre_iff _ _ _).trans
      ⟨fun ⟨_, _, h⟩ => congrArg (fun t : op X ⟶ op X => t.unop.hom) h, fun h => ⟨rfl, rfl,
        congrArg (fun t : X.obj ⟶ X.obj => (ObjectProperty.homMk t : X ⟶ X).op) h⟩⟩
  exact ⟨fun ⟨e, he⟩ => h.1 ((show e.1 = ComposableArrows.mk₁ f from he) ▸ e.2),
    fun hf => ⟨⟨_, h.2 hf⟩, rfl⟩⟩

/-- The edges between single complexes that keep the entry are the maps of complexes that are linear
over differential operators. -/
theorem dModuleFibre_single_iff
    {K L : (isKFlatDModuleComplex X.obj).FullSubcategory}
    (f : (DModuleTuple.single X).obj K ⟶ (DModuleTuple.single X).obj L) (hf : f.1.index = some) :
    (∃ e : (dModuleFibre X) _⦋1⦌, (dModuleOver X).ι.app _ e = ComposableArrows.mk₁ f) ↔
      ∃! φ : K ⟶ L, (DModuleTuple.single X).map φ = f := by
  refine (dModuleFibre_edge_iff X f).trans ⟨fun h => ?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := DModuleTuple.exists_tupleMap_eq (X := X) (K := fun _ : Fin 1 => K)
      (L := fun _ => L) f h hf
    obtain ⟨ψ, rfl⟩ : ∃ ψ : K ⟶ L, φ = fun _ => ψ :=
      ⟨φ 0, funext fun i => by obtain rfl : i = 0 := Subsingleton.elim _ _; rfl⟩
    have h₀ : (DModuleTuple.single X).map ψ = f := hφ
    have := DModuleTuplesSanity.single_faithful X
    exact ⟨ψ, h₀, fun ψ hψ => (DModuleTuple.single X).map_injective (hψ.trans h₀.symm)⟩
  · rintro ⟨φ, rfl, -⟩
    rfl

/-- On smooth schemes any complexes of D-modules on `X` have a tensor product: an edge from their
tuple to one complex that is a universal multilinear map of the underlying complexes. -/
theorem exists_dModuleFibre_tensor (hP : ∀ X, P X → Smooth X.hom) {n : ℕ}
    (K : Fin n → (isKFlatDModuleComplex X.obj).FullSubcategory) :
    ∃ (L : Fin 1 → (isKFlatDModuleComplex X.obj).FullSubcategory)
      (f : (⟨X, n, K⟩ : DModuleTuple P) ⟶ ⟨X, 1, L⟩) (e : (dModuleFibre X) _⦋1⦌),
      (dModuleOver X).ι.app _ e = ComposableArrows.mk₁ f ∧ (∀ i, f.1.index i = some 0) ∧
        (f.1.map 0).IsUniversal := by
  obtain ⟨L, f, hf, hu⟩ := DModuleTuple.exists_lift_isUniversal hP (⟨X, n, K⟩ : DModuleTuple P)
    (b := (op X, FinPtd.of.{u + 1} 1)) (𝟙 (op X), fun _ => some 0)
  have hb : f.1.base = 𝟙 X.obj := congrArg (fun t => t.1.unop.hom) hf
  obtain ⟨e, he⟩ := (dModuleFibre_edge_iff X f).2 hb
  exact ⟨L, f, e, he, congrFun (congrArg Prod.snd hf), hu 0⟩

/-- The simplices over `X` form the nerve of the category of tuples of complexes of D-modules on `X`
and of the maps over the identity of `X`. -/
theorem nonempty_iso_dModuleFibre :
    Nonempty (dModuleFibre X ≅ nerve (Functor.Fiber (DModuleTuple.proj ⋙ CategoryTheory.Prod.fst
      P.FullSubcategoryᵒᵖ FinPtd.{u + 1}) (op X))) :=
  let ⟨e, _⟩ := FurtherNotions.NerveFibre.exists_iso_fibre _ _
  ⟨e.symm⟩

/-- Over every smooth scheme there are tuples of every length. -/
theorem exists_vertex_arity (n : ℕ) :
    (∃ (v : (dModuleFibre X) _⦋0⦌) (A : DModuleTuple P),
      (dModuleOver X).ι.app _ v = nerveEquiv.symm A ∧ A.arity = n) ∧
    ∃ (v : (kFlatFibre X) _⦋0⦌) (A : KFlatTuple P),
      (kFlatOver X).ι.app _ v = nerveEquiv.symm A ∧ A.arity = n := by
  let A : DModuleTuple P := ⟨X, n, fun _ => EmptySchemeTuples.structureEntry X.obj⟩
  obtain ⟨v, hv⟩ := (dModuleFibre_vertex_iff X A).2 rfl
  obtain ⟨w, hw⟩ := (kFlatFibre_vertex_iff X A.toKFlatTuple).2 rfl
  exact ⟨⟨v, A, hv, rfl⟩, w, _, hw, rfl⟩

/-- The tuples over one scheme are not all the tuples. -/
theorem exists_notMem_fibre {X Y : P.FullSubcategory} [Smooth X.obj.hom] (h : Y ≠ X) :
    (∃ A : DModuleTuple P, ∀ v : (dModuleFibre X) _⦋0⦌,
      (dModuleOver X).ι.app _ v ≠ nerveEquiv.symm A) ∧
    ∃ A : KFlatTuple P, ∀ v : (kFlatFibre X) _⦋0⦌, (kFlatOver X).ι.app _ v ≠ nerveEquiv.symm A :=
  ⟨⟨⟨Y, 0, Fin.elim0⟩, fun v hv => h ((dModuleFibre_vertex_iff X _).1 ⟨v, hv⟩)⟩,
    ⟨⟨Y, 0, Fin.elim0⟩, fun v hv => h ((kFlatFibre_vertex_iff X _).1 ⟨v, hv⟩)⟩⟩

end DModules

/-- The exchange of two copies of `Spec ℤ` gives a map between tuples on them that is no edge over
them. -/
theorem exists_notMem_kFlatFibre :
    ∃ (X : ObjectProperty.FullSubcategory (⊤ : ObjectProperty (Over (Spec (CommRingCat.of ℤ)))))
      (f : (⟨X, 0, Fin.elim0⟩ : KFlatTuple _) ⟶ ⟨X, 0, Fin.elim0⟩),
      ∀ e : (kFlatFibre X) _⦋1⦌, (kFlatOver X).ι.app _ e ≠ ComposableArrows.mk₁ f :=
  ⟨⟨FurtherNotions.SwappedPoints.twoCopies, trivial⟩,
    ⟨FurtherNotions.SwappedPoints.swap, Fin.elim0, fun j => j.elim0⟩, fun e he =>
      FurtherNotions.SwappedPoints.swap_ne_id ((kFlatFibre_edge_iff _ _).1 ⟨e, he⟩)⟩

/-- The simplices over `X` form the nerve of the fibre category over `X`. -/
theorem nonempty_iso_kFlatFibre (X : P.FullSubcategory) :
    Nonempty (kFlatFibre X ≅ nerve (Functor.Fiber (KFlatTuple.proj ⋙ CategoryTheory.Prod.fst
      P.FullSubcategoryᵒᵖ FinPtd.{u + 1}) (op X))) :=
  let ⟨e, _⟩ := FurtherNotions.NerveFibre.exists_iso_fibre _ _
  ⟨e.symm⟩

open FurtherNotions.KFlatTuples in
/-- The exchange of two complexes and a bilinear map compose in the fibre over `X`. -/
theorem kFlatFibre_interchange (X : P.FullSubcategory)
    (K : Fin 2 → (isKFlatQuasicoherent X.obj.left).FullSubcategory)
    {L : Fin 1 → (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    (φ : (⟨X, 2, fun i => K i.rev⟩ : KFlatTuple P) ⟶ ⟨X, 1, L⟩) (hb : φ.base = 𝟙 X.obj) :
    ∃ σ : (kFlatFibre X) _⦋2⦌,
      (kFlatOver X).ι.app _ σ = ComposableArrows.mk₂ (interchange X K) φ ∧
      (kFlatOver X).ι.app _ ((kFlatFibre X).δ 1 σ) = ComposableArrows.mk₁ (interchange X K ≫ φ) :=
  have h {f : X.obj ⟶ X.obj} (hf : f = 𝟙 X.obj) :
      (ObjectProperty.homMk f : X ⟶ X).op = 𝟙 (op X) ≫ 𝟙 (op X) ≫ 𝟙 (op X) :=
    (congrArg (fun g : X.obj ⟶ X.obj => Quiver.Hom.op (ObjectProperty.homMk g)) hf).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  ⟨⟨ComposableArrows.mk₂ (interchange X K) φ, (FurtherNotions.NerveFibre.mem_fibre_iff _ _ _).2
    (ComposableArrows.ext₂ rfl rfl rfl (h rfl) (h hb))⟩, rfl, nerve.δ₁_mk₂_eq _ _⟩

/-- The value of a bilinear map from the complexes `K` on a pair of sections. -/
def onPair {X : P.FullSubcategory} {K : Fin 2 → (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    {L : Fin 1 → (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    (φ : (⟨X, 2, K⟩ : KFlatTuple P) ⟶ ⟨X, 1, L⟩) {U : X.obj.left.Opens}
    (x : ∀ i, GradedSection (K i).obj U) :=
  (φ.map 0).app U fun a => x a.1

open FurtherNotions.KFlatTuples in
/-- The exchange of two complexes and a bilinear map `φ` compose to the map that sends sections `x`
and `y` of degrees `p` and `q` to `(-1)^(pq) φ(y, x)`. -/
theorem onPair_interchange (X : P.FullSubcategory)
    (K : Fin 2 → (isKFlatQuasicoherent X.obj.left).FullSubcategory)
    {L : Fin 1 → (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    (φ : (⟨X, 2, fun i => K i.rev⟩ : KFlatTuple P) ⟶ ⟨X, 1, L⟩) (hφ : ∀ i, φ.index i = some 0)
    (U : X.obj.left.Opens) (x : ∀ i, GradedSection (K i).obj U) (n : ℤ) :
    onPair (interchange X K ≫ φ) x n =
      ((x 0).1 * (x 1).1).negOnePow • onPair φ (fun i => x i.rev) n :=
  interchange_comp X K φ 0 hφ U x n

/-- There are two different schemes over the integers. -/
theorem exists_schemes_ne :
    ∃ X Y : ObjectProperty.FullSubcategory
      (⊤ : ObjectProperty (Over (Spec (CommRingCat.of ℤ)))), Y ≠ X := by
  refine ⟨⟨BaseDModule.base ℤ, trivial⟩,
    ⟨Over.mk (Limits.initial.to (Spec (CommRingCat.of ℤ))), trivial⟩, fun h => ?_⟩
  have h' : (⊥_ Scheme.{0}) = Spec (CommRingCat.of ℤ) := congrArg (fun t => t.obj.left) h
  have : IsEmpty (Spec (CommRingCat.of ℤ)) := h' ▸ inferInstanceAs (IsEmpty (⊥_ Scheme.{0}))
  exact this.false (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum ℤ)

variable (F : P.FullSubcategory ⥤ Prestack k)

/-- The dg points of the value at a scheme are the points of the family over it. -/
theorem exists_point_over_iff (G : P.FullSubcategory ⥤ Prestack k) (c : P.FullSubcategory)
    (R : (DGAlgebra k) _⦋0⦌) :
    (∃ x : (Prestack.pointsFamily G) _⦋0⦌,
      (diagramMappingSimplex.base _).app _ x = nerveEquiv.symm (op c) ∧
        (Prestack.pointsFamily.algebra G).app _ x = R) ↔
      ∃ p : (G.obj c).points _⦋0⦌, (G.obj c).proj.app _ p = (toAnimated k).app _ R := by
  refine ⟨?_, fun ⟨p, hp⟩ =>
    ⟨(diagramMappingSimplex.inclusion (G ⋙ Prestack.dgPointsFunctor k) c).app _ ⟨(p, R), hp⟩,
      ComposableArrows.ext₀ rfl, rfl⟩⟩
  rintro ⟨⟨σ, q⟩, hc, rfl⟩
  obtain rfl : σ = (Functor.const _).obj (op c) := hc.trans (ComposableArrows.ext₀ rfl)
  exact ⟨q.1.1, q.2⟩

/-- An object of the pairs for crystals is a tuple with a point, over some algebra, of the de
Rham prestack of its scheme. -/
theorem crystalPairs_vertex_iff (A : DModuleTuple P) (R : (DGAlgebra k) _⦋0⦌) :
    (∃ v : (crystalPairs F) _⦋0⦌, v.1.1 = nerveEquiv.symm A ∧
        (Prestack.pointsFamily.algebra (F ⋙ Prestack.deRhamFunctor k)).app _ v.1.2 = R) ↔
      ∃ p : (Prestack.deRham (F.obj A.base)).points _⦋0⦌,
        (Prestack.deRham (F.obj A.base)).proj.app _ p = (toAnimated k).app _ R := by
  refine Iff.trans ?_ (exists_point_over_iff (F ⋙ Prestack.deRhamFunctor k) A.base R)
  refine ⟨fun ⟨v, h1, h2⟩ => ⟨v.1.2, ?_, h2⟩, fun ⟨x, h1, h2⟩ => ⟨⟨(nerveEquiv.symm A, x),
    (ComposableArrows.ext₀ rfl).trans h1.symm⟩, rfl, h2⟩⟩
  refine v.2.symm.trans ?_
  rw [h1]
  exact ComposableArrows.ext₀ rfl

/-- An object of the pairs for quasi-coherent sheaves is a tuple with a point, over some algebra,
of the prestack of its scheme. -/
theorem qcohPairs_vertex_iff (A : KFlatTuple P) (R : (DGAlgebra k) _⦋0⦌) :
    (∃ v : (qcohPairs F) _⦋0⦌, v.1.1 = nerveEquiv.symm A ∧
        (Prestack.pointsFamily.algebra F).app _ v.1.2 = R) ↔
      ∃ p : (F.obj A.base).points _⦋0⦌,
        (F.obj A.base).proj.app _ p = (toAnimated k).app _ R := by
  refine Iff.trans ?_ (exists_point_over_iff F A.base R)
  refine ⟨fun ⟨v, h1, h2⟩ => ⟨v.1.2, ?_, h2⟩, fun ⟨x, h1, h2⟩ => ⟨⟨(nerveEquiv.symm A, x),
    (ComposableArrows.ext₀ rfl).trans h1.symm⟩, rfl, h2⟩⟩
  refine v.2.symm.trans ?_
  rw [h1]
  exact ComposableArrows.ext₀ rfl

/-- A map of tuples and a path of dg points form a pair exactly when the path lies over the same map
of schemes. -/
theorem qcohPairs_edge_iff {A B : KFlatTuple P} (f : A ⟶ B)
    (x : (Prestack.pointsFamily F : SSet.{u + 1}) _⦋1⦌) :
    (∃ e : (qcohPairs F) _⦋1⦌, e.1 = (ComposableArrows.mk₁ f, x)) ↔
      x.1 = ComposableArrows.mk₁ (Quiver.Hom.op (ObjectProperty.homMk f.base)) := by
  have h : (operatorToBase (KFlatTuple.proj (P := P))).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      ComposableArrows.mk₁ (Quiver.Hom.op (ObjectProperty.homMk f.base)) := nerveMap_app_mk₁ _ _
  exact ⟨fun ⟨e, he⟩ => ((congrArg (fun p => p.2.1) he).symm.trans
    (e.2.symm.trans (congrArg (fun p => (operatorToBase KFlatTuple.proj).app _ p.1) he))).trans h,
    fun hx => ⟨⟨(ComposableArrows.mk₁ f, x), h.trans hx.symm⟩, rfl⟩⟩

/-- A map of tuples of complexes of D-modules and a path of dg points of the de Rham prestacks form
a pair exactly when the path lies over the same map of schemes. -/
theorem crystalPairs_edge_iff {A B : DModuleTuple P} (f : A ⟶ B)
    (x : (Prestack.pointsFamily (F ⋙ Prestack.deRhamFunctor k) : SSet.{u + 1}) _⦋1⦌) :
    (∃ e : (crystalPairs F) _⦋1⦌, e.1 = (ComposableArrows.mk₁ f, x)) ↔
      x.1 = ComposableArrows.mk₁ (Quiver.Hom.op (ObjectProperty.homMk f.1.base)) := by
  have h : (operatorToBase (DModuleTuple.proj (P := P))).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      ComposableArrows.mk₁ (Quiver.Hom.op (ObjectProperty.homMk f.1.base)) := nerveMap_app_mk₁ _ _
  exact ⟨fun ⟨e, he⟩ => ((congrArg (fun p => p.2.1) he).symm.trans
    (e.2.symm.trans (congrArg (fun p => (operatorToBase DModuleTuple.proj).app _ p.1) he))).trans h,
    fun hx => ⟨⟨(ComposableArrows.mk₁ f, x), h.trans hx.symm⟩, rfl⟩⟩

/-- Without points there are no pairs; with the points of the point every tuple pairs with every
algebra. -/
theorem qcohPairs_empty_and_point :
    (∀ Y : Prestack k, (∀ n, IsEmpty (Y.points _⦋n⦌)) →
      IsEmpty ((qcohPairs ((Functor.const P.FullSubcategory).obj Y)) _⦋0⦌) ∧
        IsEmpty ((crystalPairs ((Functor.const P.FullSubcategory).obj Y)) _⦋0⦌)) ∧
    ∀ (A : KFlatTuple P) (R : (DGAlgebra k) _⦋0⦌),
      ∃ v : (qcohPairs ((Functor.const P.FullSubcategory).obj (Prestack.point k))) _⦋0⦌,
        v.1.1 = nerveEquiv.symm A ∧ (Prestack.pointsFamily.algebra _).app _ v.1.2 = R :=
  ⟨fun _ hY => ⟨⟨fun v => (hY 0).false v.1.2.2.1.1⟩, ⟨fun v => (hY 0).false v.1.2.2.1.1.1.1⟩⟩,
    fun A R => (qcohPairs_vertex_iff _ A R).2 ⟨(toAnimated k).app _ R, rfl⟩⟩

/-- The de Rham prestack of the locus where a nilpotent `c` vanishes has a point over every
algebra, reduced algebras having no nilpotents. -/
theorem exists_deRham_point_vanishingLocus {c : k} (hc : IsNilpotent c)
    (a : (animatedAlgebras k) _⦋0⦌) :
    ∃ p : (Prestack.deRham (vanishingLocus c)).points _⦋0⦌,
      (Prestack.deRham (vanishingLocus c)).proj.app _ p = a := by
  let r := (animatedAlgebras.reducedPoints k).app _ a
  let e := (HomotopyAlgebraSanity.piZeroDiscreteIso
    ((animatedAlgebras.reducedPiZero k).app (op ⦋0⦌) a)).app 0
  have : IsReduced (((animatedAlgebras.reducedPiZero k).app (op ⦋0⦌) a :
      ComposableArrows (CommAlgCat.{u} k) 0).obj 0) :=
    CommAlgCat.ReducedQuotientSanity.isReduced_nilradicalReduction k _
  have : IsReduced (piZeroObj r) :=
    isReduced_of_injective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).1
  have hr : r ∈ algebraLocusSet (fun R : CommAlgCat.{u} k => algebraMap k R c = 0) :=
    (hc.map (algebraMap k (piZeroObj r))).eq_zero
  let q : (InfinityCat.fullSubcomplex (animatedAlgebras k)
      (algebraLocusSet (fun R : CommAlgCat.{u} k => algebraMap k R c = 0)) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨r, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hr⟩
  have hq : (q, a) ∈ (fibreProduct (vanishingLocus c).proj
      (animatedAlgebras.reducedPoints k)).obj (op ⦋0⦌) := rfl
  exact ⟨⟨(q, a), hq⟩, rfl⟩

/-- The components of the ground ring are the ground ring, so that locus has no point over it. -/
theorem not_vanishingLocus_point_ground [Algebra ℚ k] {c : k} (h0 : c ≠ 0)
    (p : (vanishingLocus c).points _⦋0⦌) :
    (vanishingLocus c).proj.app _ p ≠ (toAnimated k).app _ (groundVertex k) := fun hp => by
  have h : algebraMap k (piZeroObj ((vanishingLocus c).proj.app _ p)) c = 0 :=
    (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 p.2
  rw [hp] at h
  obtain ⟨b, -, hb⟩ := (piZeroClass_eq_zero_iff (groundVertex k) 0
    (algebraMap k (CommDGAlgCat.zeroCycles (simplexAlgebra (groundVertex k) 0).1) c)).1
      (((piZeroClass (groundVertex k) 0).commutes c).trans h)
  exact h0 hb.symm

/-- The locus where a nilpotent `c` vanishes has no point over the ground ring in which `c` is not
zero, and its de Rham prestack has one: with the constant family of this locus the tuples pair
with the ground ring for crystals and not for quasi-coherent sheaves. -/
theorem crystalPairs_new_point [Algebra ℚ k] {c : k} (hc : IsNilpotent c) (h0 : c ≠ 0) :
    (∀ A : DModuleTuple P,
      ∃ v : (crystalPairs ((Functor.const P.FullSubcategory).obj (vanishingLocus c))) _⦋0⦌,
        v.1.1 = nerveEquiv.symm A ∧
          (Prestack.pointsFamily.algebra _).app _ v.1.2 = groundVertex k) ∧
    ∀ v : (qcohPairs ((Functor.const P.FullSubcategory).obj (vanishingLocus c))) _⦋0⦌,
      (Prestack.pointsFamily.algebra _).app _ v.1.2 ≠ groundVertex k := by
  refine ⟨fun A => (crystalPairs_vertex_iff _ A _).2 ?_, fun v hv => ?_⟩
  · exact exists_deRham_point_vanishingLocus hc ((toAnimated k).app _ (groundVertex k))
  · obtain ⟨p, hp⟩ := (qcohPairs_vertex_iff _ (nerveEquiv v.1.1) _).1
      ⟨v, (nerveEquiv.symm_apply_apply _).symm, hv⟩
    exact not_vanishingLocus_point_ground h0 p hp

/-- So over the dual numbers pairs for crystals are not those for quasi-coherent sheaves. -/
theorem exists_crystalPairs_not_qcohPairs :
    ∃ (F : ObjectProperty.FullSubcategory
        (⊤ : ObjectProperty (Over (Spec (CommRingCat.of (DualNumber ℚ))))) ⥤
          Prestack (DualNumber ℚ))
      (A : DModuleTuple (⊤ : ObjectProperty (Over (Spec (CommRingCat.of (DualNumber ℚ))))))
      (R : (DGAlgebra (DualNumber ℚ)) _⦋0⦌),
      (∃ v : (crystalPairs F) _⦋0⦌, v.1.1 = nerveEquiv.symm A ∧
        (Prestack.pointsFamily.algebra _).app _ v.1.2 = R) ∧
      ∀ v : (qcohPairs F) _⦋0⦌, (Prestack.pointsFamily.algebra _).app _ v.1.2 ≠ R := by
  obtain ⟨h1, h2⟩ := crystalPairs_new_point
    (P := (⊤ : ObjectProperty (Over (Spec (CommRingCat.of (DualNumber ℚ))))))
    (c := DualNumber.eps) ⟨2, by rw [pow_two, DualNumber.eps_mul_eps]⟩
    fun h => one_ne_zero (α := ℚ) (congrArg TrivSqZeroExt.snd h)
  exact ⟨_, ⟨⟨BaseDModule.base _, trivial⟩, 0, Fin.elim0⟩, _, h1 _, h2⟩

/-! ### The functors on one scheme -/

section Functors

variable {k : Type u} [Field k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}

/-- The forgetful functor keeps the scheme, the length and the underlying complexes. -/
theorem forgetOver_vertex (X : P.FullSubcategory) (v : (dModuleOver X : SSet.{u + 1}) _⦋0⦌) :
    nerveEquiv ((forgetOver X).app _ v).1 = (nerveEquiv v.1).toKFlatTuple :=
  rfl

/-- A complex of D-modules is a tuple of length one. -/
theorem singlesOver_vertex [CharZero k] (X : P.FullSubcategory)
    (K : (isKFlatDModuleComplex X.obj).FullSubcategory) :
    ((singlesOver X).app (op ⦋0⦌) (show (nerve (isKFlatDModuleComplex X.obj).FullSubcategory) _⦋0⦌
        from nerveEquiv.symm K)).1 =
      nerveEquiv.symm (⟨X, 1, fun _ => K⟩ : DModuleTuple P) :=
  ComposableArrows.ext₀ rfl

/-- As a complex of quasi-coherent D-modules it has the same terms and differentials. -/
theorem ofKFlat_map (X : Over (Spec (CommRingCat.of k))) :
    Nonempty (ofKFlat X ⋙ (isQuasicoherentDModule X).ι.mapHomologicalComplex (ComplexShape.up ℤ) ≅
      (isKFlatDModuleComplex X).ι) :=
  ⟨NatIso.ofComponents (fun K => HomologicalComplex.Hom.isoOfComponents
      (fun n => Iso.refl (K.obj.X n)) fun _ _ _ => (Category.id_comp _).trans
        (Category.comp_id _).symm) fun f => HomologicalComplex.hom_ext _ _ fun n =>
          (Category.comp_id (f.hom.f n)).trans (Category.id_comp (f.hom.f n)).symm⟩

end Functors

/-! ### The family of the sheaves -/

section Family

variable {k : Type u} [CommRing k] [Algebra ℚ k] {C : Type (u + 1)} [Category.{u} C]
  (G : C ⥤ Prestack k)

/-- A simplex of sheaves on `G c` lies, in the family, over `c` and over its pointed finite sets. -/
theorem sheavesAt_familyProj (c : C) (n : SimplexCategoryᵒᵖ)
    (s : (Prestack.QCohTensor (G.obj c) : SSet.{u + 1}).obj n) :
    (familyProj G).app n ((sheavesAt G c).app n s) =
      (show ComposableArrows Cᵒᵖ _ from (Functor.const _).obj (op c)).prod'
        (show ComposableArrows FinPtd.{u + 1} _ from (Prestack.qcohProj (G.obj c)).app n s) :=
  congrArg (fun t : (Prestack.QCohTensor (G.obj c) : SSet.{u + 1}).obj n =>
    (show ComposableArrows Cᵒᵖ _ from (Functor.const _).obj (op c)).prod'
      (show ComposableArrows FinPtd.{u + 1} _ from (Prestack.qcohProj (G.obj c)).app n t))
    ((Prestack.QCohTensor (G.obj c) : SSet.{u + 1}).map_id_apply n s)

/-- Different sheaves on `G c` stay different in the family. -/
theorem sheavesAt_injective (c : C) (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((sheavesAt G c).app n) := fun s t h => by
  have h' := eq_of_heq ((Export.RelativeNerveSimplex.ext_iff.1 h).2)
  exact ((Prestack.QCohTensor (G.obj c) : SSet.{u + 1}).map_id_apply n s).symm.trans
    ((congrFun (congrFun h' n.unop) (𝟙 _)).trans
      ((Prestack.QCohTensor (G.obj c) : SSet.{u + 1}).map_id_apply n t))

/-- The family is a coCartesian fibration. -/
theorem isCoCartesianFibration_familyProj : IsCoCartesianFibration (familyProj G) := by
  let e : nerve (AsSmall.{u + 1} Cᵒᵖ) ⊗ NFin.{u + 1} ⟶ nerve (Cᵒᵖ × FinPtd.{u + 1}) :=
    { app := fun _ => ↾fun x => ((x.1 : ComposableArrows (AsSmall.{u + 1} Cᵒᵖ) _) ⋙
        AsSmall.down).prod' (x.2 : ComposableArrows FinPtd.{u + 1} _) }
  let b : nerve (Cᵒᵖ × FinPtd.{u + 1}) ⟶ nerve (AsSmall.{u + 1} Cᵒᵖ) ⊗ NFin.{u + 1} :=
    { app := fun _ => ↾fun x =>
        ((x : ComposableArrows (Cᵒᵖ × FinPtd.{u + 1}) _) ⋙ CategoryTheory.Prod.fst _ _ ⋙ AsSmall.up,
          (x : ComposableArrows (Cᵒᵖ × FinPtd.{u + 1}) _) ⋙ CategoryTheory.Prod.snd _ _) }
  have : IsIso b := ⟨e, rfl, rfl⟩
  have sq : CommSq (𝟙 _) (familyProj G) (QCohFibration.proj G) b := ⟨Category.id_comp _⟩
  exact .of_isPullback (.of_horiz_isIso sq) (QCohFibration.isCoCartesianFibration_proj G)

/-- Pointed finite sets over one object of `C`. -/
def atObject (c : C) : NFin.{u + 1} ⟶ nerve (Cᵒᵖ × FinPtd.{u + 1}) where
  app _ := ↾fun x => ((Functor.const _).obj (op c)).prod' (x : ComposableArrows FinPtd.{u + 1} _)

/-- **The family is `QCoh (G c)`, with its tensor product, over the object `c`.** -/
theorem isPullback_sheavesAt (c : C) :
    IsPullback (sheavesAt G c) (Prestack.qcohProj (G.obj c)) (familyProj G) (atObject c) := by
  rw [sheavesAt_eq_inclusion]
  exact QCohFibration.isPullback_inclusion G c

/-- **Its coCartesian edges are given by pullback**: an edge over `f` from `M`, given by an edge out
of the pullback of `M`, is coCartesian exactly when this edge is. -/
theorem isCoCartesianEdge_familyProj_iff {c c' : C} (f : c' ⟶ c)
    (M : (Prestack.QCohTensor (G.obj c) : SSet.{u + 1}) _⦋0⦌)
    (v : (Prestack.QCohTensor (G.obj c') : SSet.{u + 1}) _⦋1⦌)
    (hv : (Prestack.QCohTensor (G.obj c') : SSet.{u + 1}).δ 1 v =
      (Prestack.pullback (G.map f)).app _ M) :
    IsCoCartesianEdge (familyProj G) (Published3.RelativeNerveEdge.mk
        (F := QCohFibration.diagram G) (AsSmall.up.{u, u + 1, u + 1}.map f.op) M v
          (hv.trans (QCohFibration.diagram_map_app G f.op rfl M).symm)) ↔
      IsCoCartesianEdge (Prestack.qcohProj (G.obj c')) v :=
  QCohFibration.isCoCartesianEdge_mk_iff G f M v hv

variable {G} in
/-- **The functors to the family that keep coCartesian edges are the families of modules over pairs
of an object and a dg point.** -/
theorem exists_isFamilyOver_iff {T : Type (u + 1)} [Category.{u} T]
    {pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}}
    {Λ : ∀ c, (operatorFibre pr c : SSet.{u + 1}) ⟶ Prestack.QCohTensor (G.obj c)} :
    (∃ φ, IsFamilyOver pr G φ Λ) ↔
      ∃ Φ : nerve T ⟶ QCohFibration.total G, Φ ≫ familyProj G = nerveMap pr ∧
        (∀ {A B : T} (f : A ⟶ B), pr.IsStronglyCocartesian (pr.map f) f →
          IsCoCartesianEdge (familyProj G) (Φ.app _ (ComposableArrows.mk₁ f))) ∧
        ∀ c, Λ c ≫ sheavesAt G c = (operatorFibre pr c).ι ≫ Φ := by
  simp only [sheavesAt_eq_inclusion]
  exact QCohFibration.exists_isFamilyOver_iff

end Family

/-! ### One scheme -/

section One

open EmptySchemeTuples

variable {k : Type u} [Field k] [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  {X : P.FullSubcategory} {Y : Prestack k}

omit [CharZero k] in
/-- All functions on the derived stack of a scheme without points are zero. -/
theorem subsingleton_piZero [IsEmpty X.obj.left] {η : (schemeAnimatedPoints k).obj X.obj ⟶ Y.obj}
    (hη : IsUniversalMapTo IsDerivedStack η) (y : Y.points _⦋0⦌) :
    Subsingleton ((animatedAlgebras.piZeroChain (Y.proj.app _ y)).obj (0 : Fin 1)) :=
  let ⟨_, hu⟩ := exists_toSchemeAnimatedPoints k
  subsingleton_piZero_of_isUniversalMapTo ⟨hη.1, hη.2.1, fun W hW hP =>
    ((hu X.obj).2.2 W hW hP).comp (hη.2.2 W hW hP)⟩ y

/-! ### Forgetting the action -/

section Forget

variable [Smooth X.obj.hom] {q : Y ⟶ Prestack.deRham Y}
  {Λ : dModuleFibre X ⟶ Prestack.DModTensor Y}
  {Λ₀ : kFlatFibre X ⟶ Prestack.QCohTensor Y}

/-- On a scheme without points pullback forgets the action, for all functors over pointed finite
sets. -/
theorem isForgetfulPullback_of_isEmpty [IsEmpty X.obj.left]
    {η : (schemeAnimatedPoints k).obj X.obj ⟶ Y.obj} (hη : IsUniversalMapTo IsDerivedStack η)
    (hΛ : Λ ≫ Prestack.qcohProj (Prestack.deRham Y) =
      (dModuleOver X).ι ≫ operatorToNFin (dModuleTuples P))
    (hΛ₀ : Λ₀ ≫ Prestack.qcohProj Y = (kFlatOver X).ι ≫ operatorToNFin (kFlatTuples P)) :
    IsForgetfulPullback q Λ Λ₀ := by
  refine areNaturallyEquivalentOver_of_trivialFibrations
    (Prestack.trivialFibrations_qcohProj_of_zero (subsingleton_piZero hη)) ?_
  rw [Category.assoc, Prestack.pullback_proj, hΛ, Category.assoc, hΛ₀]
  rfl

/-- If the D-module depends on the underlying complexes alone, its pullback forgets the action. -/
theorem isForgetfulPullback_comp (Λ₁ : kFlatFibre X ⟶ Prestack.DModTensor Y) :
    IsForgetfulPullback q (forgetOver X ≫ Λ₁) (Λ₁ ≫ Prestack.pullback q) := by
  have := quasicategory_dgAlgebra k
  have := (Prestack.isSymmetricMonoidal_qcohProj
    (isCoCartesianFamily_moduleFamilyProj k) Y).isCoCartesianFibration.1
  rw [IsForgetfulPullback, Category.assoc]
  exact CatTransfer.areNaturallyEquivalentOver_rfl _

omit [CharZero k] [Smooth X.obj.hom] in
/-- A prestack without points is not the stack of a scheme: that has a point over the zero ring. -/
theorem false_of_isStack (hY : ∀ d, IsEmpty (Y.points.obj d))
    (h : ∃ η : (schemeAnimatedPoints k).obj X.obj ⟶ Y.obj, IsUniversalMapTo IsDerivedStack η) :
    False := by
  obtain ⟨η, hη⟩ := h
  obtain ⟨Z, hZ⟩ := exists_isStronglyFinal_animatedAlgebras k
  obtain ⟨y, -⟩ := hη.2.1.exists_point_over hZ
  exact (hY _).false y

/-- The sheaf of the D-module of a complex is the sheaf of the underlying complex. -/
theorem vertexIso_of_isForgetfulPullback (h : IsForgetfulPullback q Λ Λ₀)
    (A : (dModuleFibre X) _⦋0⦌) :
    (Prestack.QCohTensor Y : SSet.{u + 1}).VertexIso ((Prestack.pullback q).app _ (Λ.app _ A))
      (Λ₀.app _ ((forgetOver X).app _ A)) := by
  have := QCohFibration.quasicategory_QCohTensor Y
  have := quasicategory_operatorFibre (dModuleTuples P) X
  obtain ⟨H, h₀, h₁, -, hH⟩ := h.exists_invertibleTransformation
  exact vertexIso_app_of_areNaturallyEquivalent ⟨H, h₀, h₁, hH⟩ A

/-- So on a prestack with a rational point pullback does not forget the action if the D-module of a
complex has the structure sheaf as its underlying sheaf and the sheaf of the complex is zero. -/
theorem not_isForgetfulPullback_of_zero {v : Y.points _⦋0⦌}
    (hv : Y.proj.app _ v = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k))) {A : (dModuleFibre X) _⦋0⦌}
    (h₁ : (Λ ≫ Prestack.pullback q).app _ A = (Prestack.structureSheaf Y).1)
    (h₀ : (forgetOver X ≫ Λ₀).app _ A = (Prestack.zeroSheaf Y).1) :
    ¬ IsForgetfulPullback q Λ Λ₀ := fun h => by
  have := QCohFibration.quasicategory_QCohTensor Y
  have := quasicategory_dgAlgebra k
  have := (Prestack.isSymmetricMonoidal_qcohProj
    (isCoCartesianFamily_moduleFamilyProj k) Y).isCoCartesianFibration.1
  have e := vertexIso_of_isForgetfulPullback h A
  rw [show (Prestack.pullback q).app _ (Λ.app _ A) = _ from h₁,
    show Λ₀.app _ ((forgetOver X).app _ A) = _ from h₀] at e
  obtain ⟨c⟩ := InfinityCat.nonempty_iso_underlying e.some
  exact (Prestack.ZeroOnPoint.isEmpty_iso_structureSheaf_zeroSheaf hv).elim c

/-- The functor to D-modules keeps lengths and places if the one to sheaves does. -/
theorem proj_of_isForgetfulPullback (h : IsForgetfulPullback q Λ Λ₀)
    (hΛ₀ : Λ₀ ≫ Prestack.qcohProj Y = (kFlatOver X).ι ≫ operatorToNFin (kFlatTuples P)) :
    Λ ≫ Prestack.qcohProj (Prestack.deRham Y) =
      (dModuleOver X).ι ≫ operatorToNFin (dModuleTuples P) := by
  have e := EquivalentOverSanity.comp_eq_of_areNaturallyEquivalentOver h
  rw [Category.assoc, Prestack.pullback_proj, Category.assoc, hΛ₀] at e
  exact e

/-- If the functor to D-modules is a localisation, pullback is determined by forgetting the
action. -/
theorem areNaturallyEquivalent_pullback (h : IsForgetfulPullback q Λ Λ₀)
    (hΛ : IsLocalization Λ {e | DModuleTuple.quasiIso P
      (show ComposableArrows (DModuleTuple P) 1 from e.1).hom})
    {R : (Prestack.DModTensor Y : SSet.{u + 1}) ⟶ Prestack.QCohTensor Y}
    (hR : AreNaturallyEquivalent (Λ ≫ R) (forgetOver X ≫ Λ₀)) :
    AreNaturallyEquivalent R (Prestack.pullback q) := by
  have := QCohFibration.quasicategory_QCohTensor Y
  have := quasicategory_operatorFibre (dModuleTuples P) X
  obtain ⟨H, h₀, h₁, -, hH⟩ := h.exists_invertibleTransformation
  exact LocalizationSanity.areNaturallyEquivalent_of_comp hΛ
    (hR.trans (AreNaturallyEquivalent.symm ⟨H, h₀, h₁, hH⟩))

end Forget

/-! ### All complexes -/

section Complexes

variable [Smooth X.obj.hom] {Λ : dModuleFibre X ⟶ Prestack.DModTensor Y}
  {L : nerve (CochainComplex (DModule X.obj) ℤ) ⟶ Prestack.DMod Y}

omit [CharZero k] in
/-- Single complexes are tuples of length one. -/
theorem singlesOver_toNFin (X : P.FullSubcategory) :
    singlesOver X ≫ (dModuleOver X).ι ≫ operatorToNFin (dModuleTuples P) =
      SSet.const (NFin.pt.{u + 1} 1) :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq rfl)

/-- On a scheme without points all functors over pointed finite sets exhibit the derived
infinity-category of D-modules. -/
theorem isDModuleLocalization_of_isEmpty [IsEmpty X.obj.left]
    {η : (schemeAnimatedPoints k).obj X.obj ⟶ Y.obj} (hη : IsUniversalMapTo IsDerivedStack η)
    (hΛ : Λ ≫ Prestack.qcohProj (Prestack.deRham Y) =
      (dModuleOver X).ι ≫ operatorToNFin (dModuleTuples P)) :
    IsDModuleLocalization Λ L := by
  have hd := Prestack.trivialFibrations_qcohProj_of_zero
    (Prestack.subsingleton_piZero_deRham (subsingleton_piZero hη))
  refine ⟨⟨η, hη⟩, isLocalization_of_contractible (trivialFibrations_toUnit_complexes X.obj)
    (trivialFibrations_toUnit_fibre hd _) _ _, isSymMonFunctor_of_trivialFibrations hd hΛ,
    areNaturallyEquivalentOver_of_trivialFibrations hd ?_⟩
  rw [Category.assoc, Category.assoc, InfinityCat.fibre_ι_comp, SSet.comp_const, SSet.comp_const,
    Category.assoc, hΛ]
  exact (singlesOver_toNFin X).symm

/-- A prestack without points has no such functors: it is not the stack of a scheme. -/
theorem not_isDModuleLocalization_of_isEmpty (hY : ∀ d, IsEmpty (Y.points.obj d)) :
    ¬ IsDModuleLocalization Λ L := fun h =>
  false_of_isStack hY h.isStack

/-- Quasi-isomorphic complexes have equivalent D-modules on the stack: a quasi-isomorphism goes to
an equivalence. -/
theorem invertsEdge_of_quasiIso (h : IsDModuleLocalization Λ L)
    {K K' : CochainComplex (DModule X.obj) ℤ} (f : K ⟶ K') (hf : QuasiIso
      (((isQuasicoherentDModule X.obj).ι.mapHomologicalComplex (ComplexShape.up ℤ)).map f)) :
    InvertsEdge L (ComposableArrows.mk₁ f) :=
  LocalizationSanity.invertsEdge_of_isLocalization h.isLocalization hf

/-- Complexes with equivalent D-modules on the stack have the same cohomology. -/
theorem nonempty_homology_iso (h : IsDModuleLocalization Λ L)
    {K K' : CochainComplex (DModule X.obj) ℤ} (e : (Prestack.DMod Y : SSet.{u + 1}).VertexIso
      (L.app (op ⦋0⦌) (ComposableArrows.mk₀ K)) (L.app (op ⦋0⦌) (ComposableArrows.mk₀ K')))
    (n : ℤ) :
    Nonempty ((((isQuasicoherentDModule X.obj).ι.mapHomologicalComplex _).obj K).homology n ≅
      (((isQuasicoherentDModule X.obj).ι.mapHomologicalComplex _).obj K').homology n) := by
  let j := (isQuasicoherentDModule X.obj).ι.mapHomologicalComplex (ComplexShape.up ℤ)
  exact SatakeTheory.nonempty_iso_of_isLocalization
    (W := (HomologicalComplex.quasiIso _ _).inverseImage j) h.isLocalization e
    (H := j ⋙ HomologicalComplex.homologyFunctor _ _ n) fun _ _ f (hf : QuasiIso (j.map f)) =>
      (quasiIsoAt_iff_isIso_homologyMap _ _).1 ((quasiIso_iff _).1 hf n)

/-- A constant functor is no localisation if the scheme has a point: the structure sheaf and its
shift have different cohomology. -/
theorem not_isDModuleLocalization_const [Nonempty X.obj.left]
    (M : (Prestack.DMod Y : SSet.{u + 1}) _⦋0⦌) : ¬ IsDModuleLocalization Λ (SSet.const M) := by
  intro h
  let K := (ofKFlat X.obj).obj (structureKFlat X.obj)
  let j := (isQuasicoherentDModule X.obj).ι.mapHomologicalComplex (ComplexShape.up ℤ)
  obtain ⟨e⟩ := nonempty_homology_iso h (K := K) (K' := (shiftFunctor _ (1 : ℤ)).obj K)
    ⟨Iso.refl _⟩ 0
  obtain ⟨i⟩ := ofKFlat_map X.obj
  have hK : (j.obj ((shiftFunctor _ (1 : ℤ)).obj K)).ExactAt 0 := by
    refine ShortComplex.exact_of_isZero_X₂ _ ?_
    change Limits.IsZero ((structureKFlat X.obj).obj.X (0 + 1))
    exact HomologicalComplex.isZero_single_obj_X _ _ _ _ (by decide)
  have h0 : Limits.IsZero (structureModule X.obj) := hK.isZero_homology.of_iso
    (((HomologicalComplex.homologyFunctorSingleIso _ (ComplexShape.up ℤ) 0).app _).symm ≪≫
      (HomologicalComplex.homologyFunctor _ _ 0).mapIso (i.app (structureKFlat X.obj)).symm ≪≫ e)
  have : Nonempty (⊤ : X.obj.left.Opens) := ⟨⟨Classical.arbitrary X.obj.left, trivial⟩⟩
  exact one_ne_zero (α := Γ(X.obj.left, ⊤)) (congrArg
    (fun t : structureModule X.obj ⟶ structureModule X.obj =>
      (t.val.app (op (⊤ : X.obj.left.Opens))).hom (1 : Γ(X.obj.left, ⊤))) (h0.eq_of_src (𝟙 _) 0))

/-- The edge of tuples on `X` is a universal multilinear map from the complexes `K` to one. -/
def IsTensorEdge {n : ℕ} (K : Fin n → (isKFlatDModuleComplex X.obj).FullSubcategory)
    (e : (dModuleFibre X) _⦋1⦌) : Prop :=
  ∃ (T : Fin 1 → (isKFlatDModuleComplex X.obj).FullSubcategory)
    (φ : (⟨X, n, K⟩ : DModuleTuple P) ⟶ ⟨X, 1, T⟩),
    φ.1.index = (fun _ => some 0) ∧ (φ.1.map 0).IsUniversal ∧ e.1 = ComposableArrows.mk₁ φ

/-- The D-modules of K-flat complexes have as tensor product the D-module of the tensor product of
the complexes over `O`. -/
theorem exists_tensorProduct_of_isDModuleLocalization (hP : ∀ X, P X → Smooth X.hom)
    (h : IsDModuleLocalization Λ L) {n : ℕ}
    (K : Fin n → (isKFlatDModuleComplex X.obj).FullSubcategory) :
    ∃ e : (dModuleFibre X) _⦋1⦌, IsTensorEdge K e ∧
      (Prestack.qcohProj (Prestack.deRham Y)).app _ (Λ.app _ e) = (NFin.fold n).edge ∧
      IsCoCartesianEdge (Prestack.qcohProj (Prestack.deRham Y)) (Λ.app _ e) := by
  obtain ⟨T, φ, hφ, hu⟩ := DModuleTuple.exists_lift_isUniversal hP
    (⟨X, n, K⟩ : DModuleTuple P) (b := (op X, FinPtd.of 1))
      (𝟙 _, FinPtd.fold.{u + 1} n)
  let e : (dModuleFibre X) _⦋1⦌ := ⟨ComposableArrows.mk₁ φ,
    (FurtherNotions.KFlatTuples.mk₁_mem_operatorFibre_iff _ _ _).2 ⟨rfl, rfl, congrArg Prod.fst hφ⟩⟩
  refine ⟨e, ⟨T, φ, congrArg Prod.snd hφ, hu 0, rfl⟩, ?_, h.isSymMonFunctor.2 _
    (isCoCartesianEdge_operatorFibre
      (DModuleTuple.isStronglyCocartesian_of_isUniversal hP φ hu) rfl)⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h.isSymMonFunctor.1 (op ⦋1⦌)) e).trans
    ((operatorToNFin_app_mk₁ φ).trans (congrArg (fun t => ComposableArrows.mk₁ t.2) hφ))

/-- On smooth schemes the structure sheaf, as a complex of quasi-coherent D-modules, goes to the
unit of the tensor product. -/
theorem isUnitVertex_of_isDModuleLocalization (hP : ∀ X, P X → Smooth X.hom)
    (h : IsDModuleLocalization Λ L) :
    IsUnitVertex (Prestack.qcohProj (Prestack.deRham Y))
      (L.app (op ⦋0⦌) (ComposableArrows.mk₀ ((ofKFlat X.obj).obj (structureKFlat X.obj)))).1 := by
  let φ := DModuleTuple.unitMap X
  let e : (dModuleFibre X) _⦋1⦌ := ⟨ComposableArrows.mk₁ φ,
    (FurtherNotions.KFlatTuples.mk₁_mem_operatorFibre_iff _ _ _).2 ⟨rfl, rfl, rfl⟩⟩
  have hΛ : IsUnitVertex (Prestack.qcohProj (Prestack.deRham Y)) ((singlesOver X ≫ Λ).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (structureKFlat X.obj))) :=
    ⟨Λ.app _ e, (ConcreteCategory.congr_hom (NatTrans.congr_app h.isSymMonFunctor.1 (op ⦋1⦌))
        e).trans ((operatorToNFin_app_mk₁ φ).trans (congrArg (fun t => ComposableArrows.mk₁
          (show FinPtd.of.{u + 1} 0 ⟶ FinPtd.of 1 from t)) (funext fun i => i.elim0))),
      h.isSymMonFunctor.2 _ (isCoCartesianEdge_operatorFibre
        (DModuleTuple.isStronglyCocartesian_unitMap hP X) rfl),
      (SSet.δ_naturality_apply Λ 0 e).symm.trans
        (congrArg (Λ.app _) (Subtype.ext (ComposableArrows.ext₀ rfl)))⟩
  exact IsUnitVertex.of_areNaturallyEquivalentOver h.areNaturallyEquivalent hΛ

end Complexes

end One

/-! ### Comparisons -/

section Comparisons

/-- A restriction to the sheaves on one prestack, over their inclusion into the family. -/
theorem eq_comp_inclusion {k : Type u} [CommRing k] [Algebra ℚ k] {C : Type (u + 1)}
    [Category.{u} C] {G : C ⥤ Prestack k} {c : C} {K : SSet.{u + 1}}
    {l : K ⟶ Prestack.QCohTensor (G.obj c)} {r : K ⟶ QCohFibration.total G}
    (h : l ≫ sheavesAt G c = r) : r = l ≫ QCohFibration.inclusion G c :=
  h.symm.trans (congrArg (l ≫ ·) (sheavesAt_eq_inclusion G c))

variable {k : Type u} [Field k] [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  {F : P.FullSubcategory ⥤ Prestack k}

omit [CharZero k] in
variable (F) in
/-- `F` gives the derived stacks of the schemes, naturally. -/
def IsStacks : Prop :=
  ∃ η : P.ι ⋙ schemeAnimatedPoints k ⟶ F ⋙ ObjectProperty.ι _,
    ∀ X, IsUniversalMapTo IsDerivedStack (η.app X)

/-- Inverse images and tensor products of complexes of D-modules go to those of crystals. -/
def KeepsInverseImages (Φ : nerve (DModuleTuple P) ⟶ sheafFamily (F ⋙ Prestack.deRhamFunctor k)) :
    Prop :=
  ∀ {A B : DModuleTuple P} (φ : A ⟶ B),
    (dModuleTuples P).IsStronglyCocartesian ((dModuleTuples P).map φ) φ →
      IsCoCartesianEdge (familyProj (F ⋙ Prestack.deRhamFunctor k))
        (Φ.app _ (ComposableArrows.mk₁ φ))

/-- The quasi-isomorphisms between tuples of complexes of D-modules on `X`. -/
def quasiIsos (X : P.FullSubcategory) [Smooth X.obj.hom] : Set ((dModuleFibre X) _⦋1⦌) :=
  {e | DModuleTuple.quasiIso P (show ComposableArrows (DModuleTuple P) 1 from e.1).hom}

/-- The complexes of D-modules have the same cohomology. -/
def SameCohomology {X : P.FullSubcategory} (K K' : (isKFlatDModuleComplex X.obj).FullSubcategory) :
    Prop :=
  ∀ n : ℤ, Nonempty (((forgetActionComplex X.obj).obj K.obj).homology n ≅
    ((forgetActionComplex X.obj).obj K'.obj).homology n)

/-- A K-flat complex of quasi-coherent sheaves on `X`, as a tuple of length one. -/
def kFlatSingle {X : P.FullSubcategory} (K : (isKFlatQuasicoherent X.obj.left).FullSubcategory) :
    (kFlatFibre X) _⦋0⦌ :=
  ⟨nerveEquiv.symm ((KFlatTuple.single X).obj K),
    (vertex_mem_fibre_iff _ _ _).2 (ComposableArrows.ext₀ rfl)⟩

/-- A K-flat complex of D-modules on `X`, as a tuple of length one. -/
def dModuleSingle {X : P.FullSubcategory} [Smooth X.obj.hom]
    (K : (isKFlatDModuleComplex X.obj).FullSubcategory) : (dModuleFibre X) _⦋0⦌ :=
  ⟨nerveEquiv.symm ((DModuleTuple.single X).obj K),
    (vertex_mem_fibre_iff _ _ _).2 (ComposableArrows.ext₀ rfl)⟩

omit [CharZero k] in
/-- Such tuples lie over `X` and the pointed set with one element. -/
theorem kFlatSingle_proj {X : P.FullSubcategory}
    (K : (isKFlatQuasicoherent X.obj.left).FullSubcategory) :
    (nerveMap (kFlatTuples P)).app (op ⦋0⦌) ((kFlatOver X).ι.app _ (kFlatSingle K)) =
      ComposableArrows.mk₀ (op X, FinPtd.of 1) :=
  ComposableArrows.ext₀ rfl

/-- The same for D-modules. -/
theorem dModuleSingle_proj {X : P.FullSubcategory} [Smooth X.obj.hom]
    (K : (isKFlatDModuleComplex X.obj).FullSubcategory) :
    (nerveMap (dModuleTuples P)).app (op ⦋0⦌) ((dModuleOver X).ι.app _ (dModuleSingle K)) =
      ComposableArrows.mk₀ (op X, FinPtd.of 1) :=
  ComposableArrows.ext₀ rfl

/-- The forgetful functor takes a complex of D-modules to the underlying complex. -/
theorem forgetOver_single {X : P.FullSubcategory} [Smooth X.obj.hom]
    (K : (isKFlatDModuleComplex X.obj).FullSubcategory) :
    (forgetOver X).app (op ⦋0⦌) (dModuleSingle K) = kFlatSingle ((underlyingKFlat X.obj).obj K) :=
  Subtype.ext (ComposableArrows.ext₀ rfl)

/-- The functor on all tuples determines those on the single schemes. -/
theorem crystalComparison_unique [∀ X : P.FullSubcategory, Smooth X.obj.hom] {Φ Λ Λ'}
    (h : IsCrystalComparison F Φ Λ) (h' : IsCrystalComparison F Φ Λ') : Λ = Λ' :=
  funext fun X => NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun v =>
    sheavesAt_injective (F ⋙ Prestack.deRhamFunctor k) X n (ConcreteCategory.congr_hom
      (NatTrans.congr_app ((h.restrict X).trans (h'.restrict X).symm) n) v))

/-- The same for quasi-coherent sheaves. -/
theorem qcohComparison_unique {Φ Λ Λ'} (h : IsQCohComparison F Φ Λ)
    (h' : IsQCohComparison F Φ Λ') : Λ = Λ' :=
  funext fun X => NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun v =>
    sheavesAt_injective F X n (ConcreteCategory.congr_hom
      (NatTrans.congr_app ((h.restrict X).trans (h'.restrict X).symm) n) v))

/-- A comparison of crystals lies over the schemes, their maps and the places of the entries: maps
of tuples over `f` go to maps over `f`. -/
theorem crystalComparison_proj [∀ X : P.FullSubcategory, Smooth X.obj.hom] {Φ Λ}
    (h : IsCrystalComparison F Φ Λ) :
    Φ ≫ familyProj (F ⋙ Prestack.deRhamFunctor k) = nerveMap (dModuleTuples P) :=
  h.isDerivedFamily.comp_proj

/-- So does a comparison of quasi-coherent sheaves. -/
theorem qcohComparison_proj {Φ Λ} (h : IsQCohComparison F Φ Λ) :
    Φ ≫ familyProj F = nerveMap (kFlatTuples P) :=
  h.isDerivedFamily.comp_proj

/-- A comparison of crystals sends a tuple on `X` to a tuple of D-modules of the same length. -/
theorem crystalComparison_length [∀ X : P.FullSubcategory, Smooth X.obj.hom] {Φ Λ}
    (h : IsCrystalComparison F Φ Λ) (X : P.FullSubcategory) (v : (dModuleFibre X) _⦋0⦌) :
    (Prestack.qcohProj (Prestack.deRham (F.obj X))).app _ ((Λ X).app _ v) =
      NFin.pt.{u + 1} (nerveEquiv v.1).arity := by
  have h1 := sheavesAt_familyProj (F ⋙ Prestack.deRhamFunctor k) X (op ⦋0⦌) ((Λ X).app _ v)
  have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (h.restrict X) (op ⦋0⦌)) v
  have h3 := ConcreteCategory.congr_hom
    (NatTrans.congr_app h.isDerivedFamily.comp_proj (op ⦋0⦌)) v.1
  have h4 := h1.symm.trans ((congrArg ((familyProj _).app _) h2).trans h3)
  exact congrArg (fun t : ComposableArrows ((P.FullSubcategory)ᵒᵖ × FinPtd.{u + 1}) 0 =>
    (t ⋙ CategoryTheory.Prod.snd _ _ : ComposableArrows FinPtd.{u + 1} 0)) h4 |>.trans
      (ComposableArrows.ext₀ rfl)

/-- A comparison of sheaves sends a tuple on `X` to a tuple of sheaves of the same length. -/
theorem qcohComparison_length {Φ Λ} (h : IsQCohComparison F Φ Λ) (X : P.FullSubcategory)
    (v : (kFlatFibre X) _⦋0⦌) :
    (Prestack.qcohProj (F.obj X)).app _ ((Λ X).app _ v) =
      NFin.pt.{u + 1} (nerveEquiv v.1).arity := by
  have h1 := sheavesAt_familyProj F X (op ⦋0⦌) ((Λ X).app _ v)
  have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (h.restrict X) (op ⦋0⦌)) v
  have h3 := ConcreteCategory.congr_hom
    (NatTrans.congr_app h.isDerivedFamily.comp_proj (op ⦋0⦌)) v.1
  have h4 := h1.symm.trans ((congrArg ((familyProj _).app _) h2).trans h3)
  exact congrArg (fun t : ComposableArrows ((P.FullSubcategory)ᵒᵖ × FinPtd.{u + 1}) 0 =>
    (t ⋙ CategoryTheory.Prod.snd _ _ : ComposableArrows FinPtd.{u + 1} 0)) h4 |>.trans
      (ComposableArrows.ext₀ rfl)

/-- A comparison of crystals inverts the quasi-isomorphisms. -/
theorem crystalComparison_inverts [∀ X : P.FullSubcategory, Smooth X.obj.hom] {Φ Λ}
    (h : IsCrystalComparison F Φ Λ) {A B : DModuleTuple P} (φ : A ⟶ B)
    (hφ : DModuleTuple.quasiIso _ φ) : InvertsEdge Φ (ComposableArrows.mk₁ φ) :=
  LocalizationSanity.invertsEdge_of_isLocalization h.isDerivedFamily.isLocalization hφ

/-- **A functor compares quasi-coherent sheaves exactly when it keeps inverse images and tensor
products and, on each scheme `X`, exhibits `QCoh (F X)` as the derived infinity-category of
`X`.** -/
theorem isQCohComparison_iff {Φ : nerve (Scheme.KFlatTuple P) ⟶ QCohFibration.total F}
    {Λ : ∀ X, kFlatFibre X ⟶ Prestack.QCohTensor (F.obj X)}
    (hΦ : Φ ≫ familyProj F = nerveMap (kFlatTuples P))
    (hΛ : ∀ X, Λ X ≫ sheavesAt F X = (kFlatOver X).ι ≫ Φ) :
    IsQCohComparison F Φ Λ ↔
      (∀ {A B : Scheme.KFlatTuple P} (φ : A ⟶ B),
        (kFlatTuples P).IsStronglyCocartesian ((kFlatTuples P).map φ) φ →
          IsCoCartesianEdge (familyProj F) (Φ.app _ (ComposableArrows.mk₁ φ))) ∧
      ∀ X, IsLocalization (Λ X) {e | Scheme.KFlatTuple.quasiIso P
        (show ComposableArrows (Scheme.KFlatTuple P) 1 from e.1).hom} := by
  have key := QCohFibration.isLocalization_iff (Λ := Λ) hΦ (fun X => eq_comp_inclusion (hΛ X))
    (fun A _ f => Scheme.KFlatTuple.exists_isStronglyCocartesian A f)
    (fun _ _ _ hf => Scheme.KFlatTuple.isIso_map_proj_of_quasiIso hf)
    Scheme.KFlatTuple.isStableVertical_verticalQuasiIso (fun A B f => by
      rw [← Scheme.KFlatTuple.verticalPart_quasiIso]
      exact Iff.rfl)
  exact ⟨fun h => key.1 h.isDerivedFamily.isLocalization, fun h => ⟨⟨hΦ, key.2 h⟩, h.1, hΛ⟩⟩

/-- **For the derived stacks of smooth schemes a functor compares crystals exactly when it keeps
inverse images and tensor products and, on each scheme `X`, exhibits `D-mod (F X)` as the derived
infinity-category of left D-modules.** -/
theorem isCrystalComparison_iff [hP : ∀ X : P.FullSubcategory, Smooth X.obj.hom] (hF : IsStacks F)
    {Φ} {Λ : ∀ X, dModuleFibre X ⟶ Prestack.DModTensor (F.obj X)}
    (hΦ : Φ ≫ familyProj (F ⋙ Prestack.deRhamFunctor k) = nerveMap (dModuleTuples P))
    (hΛ : ∀ X, Λ X ≫ sheavesAt (F ⋙ Prestack.deRhamFunctor k) X = (dModuleOver X).ι ≫ Φ) :
    IsCrystalComparison F Φ Λ ↔ KeepsInverseImages Φ ∧ ∀ X, IsLocalization (Λ X) (quasiIsos X) := by
  have hP (X) (hX : P X) : Smooth X.hom := hP ⟨X, hX⟩
  have key := QCohFibration.isLocalization_iff (G := F ⋙ Prestack.deRhamFunctor k) (Λ := Λ)
    (W := DModuleTuple.quasiIso P) hΦ (fun X => eq_comp_inclusion (hΛ X))
    (fun A _ f => DModuleTuple.hasCoCartesianLifts_of_smooth hP A f)
    (fun _ _ _ hf => Scheme.KFlatTuple.isIso_map_proj_of_quasiIso hf)
    (DModuleTuple.isStableVertical_verticalPart hP) (fun _ _ _ => Iff.rfl)
  exact ⟨fun h => key.1 h.isDerivedFamily.isLocalization, fun h =>
    ⟨hF, ⟨hΦ, key.2 h⟩, h.1, hΛ⟩⟩

/-- On each scheme a comparison of quasi-coherent sheaves is a symmetric monoidal functor. -/
theorem isSymMonFunctor_of_isQCohComparison
    {Φ : nerve (Scheme.KFlatTuple P) ⟶ QCohFibration.total F}
    {Λ : ∀ X, kFlatFibre X ⟶ Prestack.QCohTensor (F.obj X)}
    (h : IsQCohComparison F Φ Λ) (X : P.FullSubcategory) :
    IsSymMonFunctor ((kFlatOver X).ι ≫ operatorToNFin (kFlatTuples P))
      (Prestack.qcohProj (F.obj X)) (Λ X) :=
  QCohFibration.isSymMonFunctor_restriction h.isDerivedFamily.comp_proj
    (fun X => eq_comp_inclusion (h.restrict X))
    (fun A _ f => Scheme.KFlatTuple.exists_isStronglyCocartesian A f) h.isCoCartesianEdge X

/-- On each scheme a comparison of crystals is a symmetric monoidal functor. -/
theorem isSymMonFunctor_of_isCrystalComparison [hP : ∀ X : P.FullSubcategory, Smooth X.obj.hom]
    {Φ : nerve (DModuleTuple P) ⟶ QCohFibration.total (F ⋙ Prestack.deRhamFunctor k)}
    {Λ : ∀ X, dModuleFibre X ⟶ Prestack.DModTensor (F.obj X)}
    (h : IsCrystalComparison F Φ Λ) (X : P.FullSubcategory) :
    IsSymMonFunctor ((dModuleOver X).ι ≫ operatorToNFin (dModuleTuples P))
      (Prestack.qcohProj (Prestack.deRham (F.obj X))) (Λ X) :=
  QCohFibration.isSymMonFunctor_restriction (G := F ⋙ Prestack.deRhamFunctor k)
    h.isDerivedFamily.comp_proj (fun X => eq_comp_inclusion (h.restrict X))
    (fun A _ f => DModuleTuple.hasCoCartesianLifts_of_smooth (fun X hX => hP ⟨X, hX⟩) A f)
    h.isCoCartesianEdge X

/-- Complexes of quasi-coherent sheaves on `X` with equivalent sheaves on `F X` have the same
cohomology. -/
theorem nonempty_homology_iso_of_isQCohComparison {Φ Λ} (h : IsQCohComparison F Φ Λ)
    {X : P.FullSubcategory} {K K' : (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    (e : (Prestack.QCohTensor (F.obj X) : SSet.{u + 1}).VertexIso
      ((Λ X).app _ (kFlatSingle K)) ((Λ X).app _ (kFlatSingle K')))
    (n : ℤ) : Nonempty (K.obj.homology n ≅ K'.obj.homology n) := by
  refine nonempty_iso_of_isLocalization_family
    (fun A _ f => KFlatTuple.exists_isStronglyCocartesian A f)
    (fun _ _ _ hf => KFlatTuple.isIso_map_proj_of_quasiIso hf) ?_ h.isDerivedFamily.comp_proj
    h.isDerivedFamily.isLocalization (h.restrict X) (KFlatTuple.tupleFunctor X 1)
    (x := fun _ => K) (y := fun _ => K') (H := Pi.eval _ 0 ⋙ (isKFlatQuasicoherent X.obj.left).ι ⋙
      HomologicalComplex.homologyFunctor _ _ n) (fun x y f hf => ?_) rfl rfl e
  · rw [KFlatTuple.verticalPart_quasiIso]
    exact KFlatTuple.isStableVertical_verticalQuasiIso
  · rw [KFlatTuple.verticalPart_quasiIso] at hf
    have := (KFlatTuple.verticalQuasiIso_ofHoms_iff f).1 hf 0
    exact (quasiIsoAt_iff_isIso_homologyMap _ _).1 ((quasiIso_iff _).1 this n)

/-- Complexes of D-modules on `X` with equivalent crystals on `F X` have the same cohomology. -/
theorem nonempty_homology_iso_of_isCrystalComparison
    [hP : ∀ X : P.FullSubcategory, Smooth X.obj.hom] {Φ Λ} (h : IsCrystalComparison F Φ Λ)
    {X : P.FullSubcategory} {K K' : (isKFlatDModuleComplex X.obj).FullSubcategory}
    (e : (Prestack.DModTensor (F.obj X) : SSet.{u + 1}).VertexIso
      ((Λ X).app _ (dModuleSingle K)) ((Λ X).app _ (dModuleSingle K'))) :
    SameCohomology K K' := by
  intro n
  have hP (X) (hX : P X) : Smooth X.hom := hP ⟨X, hX⟩
  have := DModuleTuple.isEquivalence_tupleFunctor (X := X) (n := 1) hP
  refine nonempty_iso_of_isLocalization_family (G := F ⋙ Prestack.deRhamFunctor k)
    (fun A _ f => DModuleTuple.hasCoCartesianLifts_of_smooth hP A f) (W := DModuleTuple.quasiIso P)
    (fun _ _ _ hf => KFlatTuple.isIso_map_proj_of_quasiIso hf)
    (DModuleTuple.isStableVertical_verticalPart hP) h.isDerivedFamily.comp_proj
    h.isDerivedFamily.isLocalization (h.restrict X) (DModuleTuple.tupleFunctor (X := X) (n := 1))
    (x := fun _ => K) (y := fun _ => K') (H := Pi.eval _ 0 ⋙ (isKFlatDModuleComplex X.obj).ι ⋙
      forgetActionComplex X.obj ⋙ HomologicalComplex.homologyFunctor _ _ n)
    (fun x y f hf => ?_) rfl rfl e
  have := (HomologicalComplex.mem_quasiIso_iff _).1
    ((DModuleTuple.verticalPart_quasiIso_tupleMap_iff f).1 hf 0)
  exact (quasiIsoAt_iff_isIso_homologyMap _ _).1 ((quasiIso_iff _).1 this n)

omit [CharZero k] in
/-- On a scheme with a point the structure sheaf and its shift are K-flat complexes of D-modules
whose underlying complexes have different cohomology. -/
theorem exists_isEmpty_homology_iso (X : P.FullSubcategory) [Nonempty X.obj.left] :
    ∃ K K' : (isKFlatDModuleComplex X.obj).FullSubcategory,
      IsEmpty (((forgetActionComplex X.obj).obj K.obj).homology 0 ≅
        ((forgetActionComplex X.obj).obj K'.obj).homology 0) := by
  let i (n : ℤ) : (forgetActionComplex X.obj).obj ((HomologicalComplex.single _
      (ComplexShape.up ℤ) n).obj (structureModule X.obj)) ≅ (HomologicalComplex.single _
        (ComplexShape.up ℤ) n).obj (SheafOfModules.unit X.obj.left.ringCatSheaf) :=
    (HomologicalComplex.singleMapHomologicalComplex (forgetAction X.obj) (ComplexShape.up ℤ) n).app
      (structureModule X.obj) ≪≫
        (HomologicalComplex.single _ _ n).mapIso (forgetActionStructureModuleIso X.obj)
  let K (n : ℤ) : (isKFlatDModuleComplex X.obj).FullSubcategory := ⟨_,
    isKFlatQuasicoherent_of_iso (i n).symm
      (Scheme.isKFlatQuasicoherent_single_unit_degree X.obj.left n)⟩
  let H := HomologicalComplex.homologyFunctor X.obj.left.Modules (ComplexShape.up ℤ) 0
  have h : Limits.IsZero (H.obj ((HomologicalComplex.single _ (ComplexShape.up ℤ) 1).obj
      (SheafOfModules.unit X.obj.left.ringCatSheaf))) :=
    HomologicalComplex.isZero_single_obj_homology _ _ _ _ (by decide)
  exact ⟨K 0, K 1, ⟨fun e => Scheme.not_isZero_structureSheaf (X := X.obj.left) (h.of_iso
    ((HomologicalComplex.homologyFunctorSingleIso _ (ComplexShape.up ℤ) 0).symm.app _ ≪≫
      H.mapIso (i 0).symm ≪≫ e ≪≫ H.mapIso (i 1)))⟩⟩

/-- A prestack without points has no sheaves to compare with those on a scheme that has a point. -/
theorem not_isQCohComparison_of_isEmpty (X : P.FullSubcategory) [Nonempty X.obj.left]
    (hX : ∀ d, IsEmpty ((F.obj X).points.obj d)) (Φ Λ) : ¬ IsQCohComparison F Φ Λ := fun h => by
  obtain ⟨K, K', hK⟩ := exists_isEmpty_homology_iso X
  have := Prestack.isIso_qcohProj_of_isEmpty (k := k) hX
  exact not_nonempty_iff.2 hK (nonempty_homology_iso_of_isQCohComparison h
    (K := (underlyingKFlat X.obj).obj K) (K' := (underlyingKFlat X.obj).obj K')
    ⟨eqToIso (congrArg _ ((ConcreteCategory.bijective_of_isIso
      ((Prestack.qcohProj (F.obj X)).app (op ⦋0⦌))).1 ((qcohComparison_length h X _).trans
        (qcohComparison_length h X (kFlatSingle ((underlyingKFlat X.obj).obj K'))).symm)))⟩ 0)

/-- If pullback forgets the action, then even the quasi-coherent sheaves on `F X` that underlie the
crystals determine the cohomology of the complexes of D-modules. -/
theorem nonempty_homology_iso_of_pullback {Φ₀ Λ₀} (h₀ : IsQCohComparison F Φ₀ Λ₀)
    {X : P.FullSubcategory} [Smooth X.obj.hom] {q : F.obj X ⟶ Prestack.deRham (F.obj X)}
    {Λ : dModuleFibre X ⟶ Prestack.DModTensor (F.obj X)} (h : IsForgetfulPullback q Λ (Λ₀ X))
    {K K' : (isKFlatDModuleComplex X.obj).FullSubcategory}
    (e : (Prestack.QCohTensor (F.obj X) : SSet.{u + 1}).VertexIso
      ((Λ ≫ Prestack.pullback q).app _ (dModuleSingle K))
      ((Λ ≫ Prestack.pullback q).app _ (dModuleSingle K'))) :
    SameCohomology K K' := by
  have i (K) := vertexIso_of_isForgetfulPullback h (dModuleSingle K)
  simp only [forgetOver_single] at i
  obtain ⟨⟨a⟩, ⟨b⟩, ⟨e⟩⟩ := And.intro (i K) (And.intro (i K') e)
  exact nonempty_homology_iso_of_isQCohComparison h₀ ⟨a.symm ≪≫ e ≪≫ b⟩

/-- Crystals on a prestack without points are not compared with D-modules, even on a scheme without
points: its derived stack has a point over the zero ring. -/
theorem not_isCrystalComparison_of_isEmpty [∀ X : P.FullSubcategory, Smooth X.obj.hom]
    (X : P.FullSubcategory) (hX : ∀ d, IsEmpty ((F.obj X).points.obj d)) (Φ Λ) :
    ¬ IsCrystalComparison F Φ Λ := fun h =>
  let ⟨η, hη⟩ := h.isStack
  false_of_isStack (X := X) hX ⟨η.app X, hη X⟩

/-- The prestacks `F X` of a comparison of crystals are the schemes `X`: they are equivalent to the
points of `X` over animated algebras. -/
theorem exists_isEquivalenceOver_of_isCrystalComparison
    [∀ X : P.FullSubcategory, Smooth X.obj.hom] {Φ Λ} (h : IsCrystalComparison F Φ Λ)
    (X : P.FullSubcategory) : ∃ e : (schemeAnimatedPoints k).obj X.obj ⟶ (F.obj X).obj,
      IsEquivalenceOver ((schemeAnimatedPoints k).obj X.obj).hom (F.obj X).obj.hom e.left :=
  let ⟨_, hη⟩ := h.isStack
  let ⟨_, hu⟩ := exists_toSchemeAnimatedPoints k
  let ⟨e, he, _⟩ :=
    (isUniversalMapTo_id (hu X.obj).1 (hu X.obj).2.1).exists_isEquivalenceOver (hη X)
  ⟨e, he⟩

/-- A functor that depends on schemes and lengths alone does not compare quasi-coherent sheaves, if
there is a scheme with a point. -/
theorem not_isQCohComparison_of_section (X : P.FullSubcategory) [Nonempty X.obj.left]
    (s : nerve (P.FullSubcategoryᵒᵖ × FinPtd.{u + 1}) ⟶ QCohFibration.total F) (Λ) :
    ¬ IsQCohComparison F (nerveMap (kFlatTuples P) ≫ s) Λ := fun h => by
  obtain ⟨K, K', hK⟩ := exists_isEmpty_homology_iso X
  have e (K) : (sheavesAt F X).app _ ((Λ X).app (op ⦋0⦌) (kFlatSingle K)) =
      s.app (op ⦋0⦌) (ComposableArrows.mk₀ (op X, FinPtd.of 1)) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (h.restrict X) (op ⦋0⦌)) (kFlatSingle K)).trans
      (congrArg (s.app (op ⦋0⦌)) (kFlatSingle_proj K))
  exact not_nonempty_iff.2 hK (nonempty_homology_iso_of_isQCohComparison h
    (K := (underlyingKFlat X.obj).obj K) (K' := (underlyingKFlat X.obj).obj K')
    ⟨eqToIso (congrArg _ (sheavesAt_injective F X (op ⦋0⦌) ((e _).trans (e _).symm)))⟩ 0)

/-- A functor that depends on schemes and lengths alone does not compare crystals. -/
theorem not_isCrystalComparison_of_section [∀ X : P.FullSubcategory, Smooth X.obj.hom]
    (X : P.FullSubcategory) [Nonempty X.obj.left]
    (s : nerve (P.FullSubcategoryᵒᵖ × FinPtd.{u + 1}) ⟶
      QCohFibration.total (F ⋙ Prestack.deRhamFunctor k)) (Λ) :
    ¬ IsCrystalComparison F (nerveMap (dModuleTuples P) ≫ s) Λ := fun h => by
  obtain ⟨K, K', hK⟩ := exists_isEmpty_homology_iso X
  have e (K) : (sheavesAt (F ⋙ Prestack.deRhamFunctor k) X).app _
      ((Λ X).app (op ⦋0⦌) (dModuleSingle K)) =
        s.app (op ⦋0⦌) (ComposableArrows.mk₀ (op X, FinPtd.of 1)) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (h.restrict X) (op ⦋0⦌))
      (dModuleSingle K)).trans (congrArg (s.app (op ⦋0⦌)) (dModuleSingle_proj K))
  exact not_nonempty_iff.2 hK (nonempty_homology_iso_of_isCrystalComparison h
    ⟨eqToIso (congrArg _ (sheavesAt_injective (F ⋙ Prestack.deRhamFunctor k) X (op ⦋0⦌)
      ((e K).trans (e K').symm)))⟩ 0)

/-- After a functor that depends on lengths alone pullback does not forget the action, if the
scheme has a point. -/
theorem not_isForgetfulPullback_of_lengths {Φ₀ Λ₀} (h₀ : IsQCohComparison F Φ₀ Λ₀)
    {X : P.FullSubcategory} [Smooth X.obj.hom] [Nonempty X.obj.left]
    {q : F.obj X ⟶ Prestack.deRham (F.obj X)}
    (s : NFin.{u + 1} ⟶ Prestack.DModTensor (F.obj X)) :
    ¬ IsForgetfulPullback q ((dModuleOver X).ι ≫ operatorToNFin (dModuleTuples P) ≫ s) (Λ₀ X) :=
  fun h => by
    obtain ⟨K, K', hK⟩ := exists_isEmpty_homology_iso X
    have i (K) := vertexIso_of_isForgetfulPullback h (dModuleSingle K)
    have hs (K) : ((dModuleOver X).ι ≫ operatorToNFin (dModuleTuples P) ≫ s).app (op ⦋0⦌)
        (dModuleSingle K) = s.app (op ⦋0⦌) (NFin.pt.{u + 1} 1) :=
      congrArg (s.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
    simp only [forgetOver_single, hs] at i
    obtain ⟨⟨a⟩, ⟨b⟩⟩ := And.intro (i K) (i K')
    exact not_nonempty_iff.2 hK
      (nonempty_homology_iso_of_isQCohComparison h₀ ⟨a.symm ≪≫ b⟩ 0)

/-- **The comparisons of quasi-coherent sheaves are the family comparisons** of the tuples of
K-flat complexes, through the pairs of tuples and dg points. -/
theorem exists_isQCohComparison_iff
    {Λ : ∀ X, kFlatFibre X ⟶ Prestack.QCohTensor (F.obj X)} :
    (∃ Φ, IsQCohComparison F Φ Λ) ↔ ∃ φ : qcohPairs F ⟶ moduleFamily k,
      IsFamilyComparison (kFlatTuples P) F (Scheme.KFlatTuple.quasiIso P) φ Λ := by
  constructor
  · rintro ⟨Φ, h⟩
    obtain ⟨φ, hφ⟩ := exists_isFamilyOver_iff.2
      ⟨Φ, h.isDerivedFamily.comp_proj, h.isCoCartesianEdge, h.restrict⟩
    exact ⟨φ, hφ, ((isQCohComparison_iff h.isDerivedFamily.comp_proj h.restrict).1 h).2⟩
  · rintro ⟨φ, h⟩
    obtain ⟨Φ, h₁, h₂, h₃⟩ := exists_isFamilyOver_iff.1 ⟨φ, h.toIsFamilyOver⟩
    exact ⟨Φ, (isQCohComparison_iff h₁ h₃).2 ⟨h₂, h.isLocalization⟩⟩

/-- **The comparisons of crystals are the family comparisons** of the tuples of complexes of
D-modules, for the derived stacks of smooth schemes. -/
theorem exists_isCrystalComparison_iff [∀ X : P.FullSubcategory, Smooth X.obj.hom]
    (hF : IsStacks F) {Λ : ∀ X, dModuleFibre X ⟶ Prestack.DModTensor (F.obj X)} :
    (∃ Φ, IsCrystalComparison F Φ Λ) ↔ ∃ φ : crystalPairs F ⟶ moduleFamily k,
      IsFamilyComparison (dModuleTuples P) (F ⋙ Prestack.deRhamFunctor k)
        (DModuleTuple.quasiIso P) φ Λ := by
  constructor
  · rintro ⟨Φ, h⟩
    obtain ⟨φ, hφ⟩ := (exists_isFamilyOver_iff (G := F ⋙ Prestack.deRhamFunctor k)).2
      ⟨Φ, h.isDerivedFamily.comp_proj, h.isCoCartesianEdge, h.restrict⟩
    exact ⟨φ, hφ, ((isCrystalComparison_iff hF h.isDerivedFamily.comp_proj h.restrict).1 h).2⟩
  · rintro ⟨φ, h⟩
    obtain ⟨Φ, h₁, h₂, h₃⟩ := (exists_isFamilyOver_iff (G := F ⋙ Prestack.deRhamFunctor k)).1
      ⟨φ, h.toIsFamilyOver⟩
    exact ⟨Φ, (isCrystalComparison_iff hF h₁ h₃).2 ⟨h₂, h.isLocalization⟩⟩

end Comparisons

/-! ### Existence -/

section Existence

open EmptySchemeTuples

/-- Over a category with a terminal object, a functor that depends on the objects and lengths alone
keeps inverse images and tensor products and restricts to functors to the single `QCoh (G c)`. -/
theorem exists_family {k : Type u} [CommRing k] [Algebra ℚ k] {C : Type (u + 1)} [Category.{u} C]
    (G : C ⥤ Prestack k) {T : Type (u + 1)} [Category.{u} T] (pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1})
    {c₀ : C} (hc₀ : Limits.IsTerminal c₀) :
    ∃ (Φ : nerve T ⟶ sheafFamily G)
      (Λ : ∀ c, (operatorFibre pr c : SSet.{u + 1}) ⟶ Prestack.QCohTensor (G.obj c)),
      Φ ≫ familyProj G = nerveMap pr ∧ (∀ e, IsCoCartesianEdge (familyProj G) (Φ.app _ e)) ∧
        ∀ c, Λ c ≫ sheavesAt G c = (operatorFibre pr c).ι ≫ Φ := by
  obtain ⟨s, hs, hc⟩ := QCohFibration.exists_section G hc₀
  have h : (nerveMap pr ≫ s) ≫ familyProj G = nerveMap pr :=
    (Category.assoc _ _ _).trans ((congrArg (nerveMap pr ≫ ·) hs).trans (Category.comp_id _))
  have hr (c : C) := QCohFibration.exists_restriction (pr := pr) (L := nerveMap pr ≫ s)
    ((cancel_mono (QCohFibration.toPairs _)).1 ((Category.assoc _ _ _).trans
      (h.trans (QCohFibration.lift_toPairs pr).symm))) c
  choose Λ hΛ using hr
  exact ⟨_, Λ, h, fun _ => hc _, fun c =>
    (congrArg (Λ c ≫ ·) (sheavesAt_eq_inclusion G c)).trans (hΛ c)⟩

variable {k : Type u} [Field k]

instance (X : (emptySchemes k).FullSubcategory) : IsEmpty X.obj.left := X.property

instance (X : (emptySchemes k).FullSubcategory) : Smooth X.obj.hom := inferInstance

/-- Between schemes without points there is one map. -/
def isTerminalOfIsEmpty (X : (emptySchemes k).FullSubcategory) : Limits.IsTerminal X :=
  .ofUniqueHom (fun _ => ObjectProperty.homMk (Over.homMk (isInitialOfIsEmpty.to _)
    (isInitialOfIsEmpty.hom_ext _ _))) fun _ _ =>
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext (isInitialOfIsEmpty.hom_ext _ _))

variable [CharZero k] {F : (emptySchemes k).FullSubcategory ⥤ Prestack k}
  {η : (emptySchemes k).ι ⋙ schemeAnimatedPoints k ⟶ F ⋙ ObjectProperty.ι _}

/-- The derived stacks of the schemes without points have comparisons of quasi-coherent sheaves:
complexes and sheaves are determined by their schemes and lengths. -/
theorem exists_isQCohComparison (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X)) :
    ∃ Φ Λ, IsQCohComparison F Φ Λ := by
  obtain ⟨X₀, hX₀⟩ := exists_isEmpty k
  obtain ⟨Φ, Λ, h, hc, hΛ⟩ := exists_family F (kFlatTuples (emptySchemes k))
    (isTerminalOfIsEmpty ⟨X₀.obj, hX₀⟩)
  have hm (X) := (QCohFibration.isSymMonFunctor_restriction h (fun X => eq_comp_inclusion (hΛ X))
    (fun A _ f => Scheme.KFlatTuple.exists_isStronglyCocartesian A f) (fun _ _ => hc _) X).1
  exact ⟨Φ, Λ, (isQCohComparison_iff h hΛ).2 ⟨fun _ _ => hc _, fun X =>
    isLocalization_kFlat X (Prestack.trivialFibrations_qcohProj_of_zero
      (subsingleton_piZero (hη X))) (hm X)⟩⟩

/-- They have comparisons of crystals as well. -/
theorem exists_isCrystalComparison (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X)) :
    ∃ Φ Λ, IsCrystalComparison F Φ Λ := by
  obtain ⟨X₀, hX₀⟩ := exists_isEmpty k
  obtain ⟨Φ, Λ, h, hc, hΛ⟩ := exists_family (F ⋙ Prestack.deRhamFunctor k)
    (dModuleTuples (emptySchemes k)) (isTerminalOfIsEmpty ⟨X₀.obj, hX₀⟩)
  have hP (X) (hX : emptySchemes k X) : Smooth X.hom := have := hX; inferInstance
  have hm (X) := (QCohFibration.isSymMonFunctor_restriction h (fun X => eq_comp_inclusion (hΛ X))
    (fun A _ f => DModuleTuple.hasCoCartesianLifts_of_smooth hP A f) (fun _ _ => hc _) X).1
  exact ⟨Φ, Λ, (isCrystalComparison_iff ⟨η, hη⟩ h hΛ).2 ⟨fun _ _ => hc _, fun X =>
    isLocalization_dModule X (Prestack.trivialFibrations_qcohProj_of_zero
      (Prestack.subsingleton_piZero_deRham
        (subsingleton_piZero (hη X)))) (hm X)⟩⟩

variable (k) in
/-- **There are comparisons of quasi-coherent sheaves and of crystals**, for schemes without points
and their derived stacks. -/
theorem exists_comparisons :
    ∃ (F : (emptySchemes k).FullSubcategory ⥤ Prestack k)
      (η : (emptySchemes k).ι ⋙ schemeAnimatedPoints k ⟶ F ⋙ ObjectProperty.ι _),
      (∀ X, IsUniversalMapTo IsDerivedStack (η.app X)) ∧ (∃ Φ Λ, IsQCohComparison F Φ Λ) ∧
        ∃ Φ Λ, IsCrystalComparison F Φ Λ := by
  obtain ⟨F, η, hη⟩ : ∃ (F : (emptySchemes k).FullSubcategory ⥤ Prestack k)
      (η : (emptySchemes k).ι ⋙ schemeAnimatedPoints k ⟶ F ⋙ ObjectProperty.ι _),
      ∀ X, IsUniversalMapTo IsDerivedStack (η.app X) := by
    obtain ⟨L, η, hη⟩ := exists_stackification k
    exact ⟨ObjectProperty.lift _ ((emptySchemes k).ι ⋙ schemeAnimatedPoints k ⋙ L)
      fun _ => (hη _).1, Functor.whiskerLeft ((emptySchemes k).ι ⋙ schemeAnimatedPoints k) η,
      fun _ => hη _⟩
  exact ⟨F, η, hη, exists_isQCohComparison hη, exists_isCrystalComparison hη⟩

end Existence

end DerivedGeometry.CrystalComparisonSanity

end
