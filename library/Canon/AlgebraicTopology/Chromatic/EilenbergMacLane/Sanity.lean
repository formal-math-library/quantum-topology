import Canon.AlgebraicTopology.Chromatic.EilenbergMacLane
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.ShortComplex.Ab

namespace MultiplicativeCohomologyTheory

universe u

open CategoryTheory Limits Opposite TopPair AlgebraicGeometry

variable (E : MultiplicativeCohomologyTheory.{u})

/-- The empty space, the coproduct of the empty family of spaces. -/
def emptySpace : TopCat.{u} :=
  TopCat.of (Σ i : PEmpty.{u + 1}, ((PEmpty.elim i : TopCat.{u}) : Type u))

/-- Degenerate: `ESpec(∅)` is the empty scheme, since `E⁰(∅) = 0` by additivity.
Catalogue: ht-not-the-e-scheme-associated-to-a-space. -/
theorem espec_emptySpace_isEmpty : IsEmpty (E.espec.obj emptySpace).left := by
  have : Subsingleton (E.Zeroth emptySpace) :=
    ⟨fun a b => (E.additive 0 PEmpty.{u + 1} (fun i => PEmpty.elim i)).1 (funext fun i => i.elim)⟩
  change IsEmpty (PrimeSpectrum (E.Zeroth emptySpace))
  infer_instance

/-- Degenerate: the structure map `ESpec(pt) → Spec π₀E` is an isomorphism.
Catalogue: ht-not-the-e-scheme-associated-to-a-space. -/
theorem espec_point_hom_isIso : IsIso (E.espec.obj (TopCat.of PUnit.{u + 1})).hom := by
  have h : TopCat.isTerminalPUnit.from (TopCat.of PUnit.{u + 1}) = 𝟙 _ :=
    TopCat.isTerminalPUnit.hom_ext _ _
  change IsIso ((E.zerothRing.rightOp ⋙ Scheme.Spec).map
    (TopCat.isTerminalPUnit.from (TopCat.of PUnit.{u + 1})))
  rw [h, CategoryTheory.Functor.map_id]
  infer_instance

/-- Characterisation: the group law restricts, along the Künneth comparison, to `ESpec(m)`.
Catalogue: ht-con-espec-of-a-group-like-space-is-a-finite-flat-commutative-gro. -/
theorem prodComparison_especMul (X : TopCat.{u}) (m : X ⨯ X ⟶ X)
    [IsIso (prodComparison E.espec X X)] :
    prodComparison E.espec X X ≫ E.especMul X m = E.espec.map m := by
  rw [especMul, IsIso.hom_inv_id_assoc]

/-- Characterisation: the first projection `X × X → X` induces the first projection of
`ESpec X ×_{π₀E} ESpec X` (factors are not swapped).
Catalogue: ht-con-espec-of-a-group-like-space-is-a-finite-flat-commutative-gro. -/
theorem especMul_fst (X : TopCat.{u}) [IsIso (prodComparison E.espec X X)] :
    E.especMul X prod.fst = prod.fst := by
  rw [especMul, ← prodComparison_fst, IsIso.inv_hom_id_assoc]

end MultiplicativeCohomologyTheory

namespace SSet

universe u

open CategoryTheory

/-- Degenerate: the identity of a simplicial set is good.
Catalogue: ht-def-good-map-of-kan-complexes-relative-to-k-n-local-cochains. -/
theorem isGoodMap_id (X : SSet.{u}) (C : QCat.{u}) : IsGoodMap (𝟙 X) C := by
  have h : localSystemPullback (𝟙 X) C = 𝟙 _ := by
    unfold localSystemPullback
    rw [MonoidalClosed.pre_id]
    rfl
  intro A
  rw [h]
  let e : (Bicategory.postcomposing A _ _).obj (𝟙 (localSystems X C)) ≅ 𝟭 _ :=
    NatIso.ofComponents (fun g => Bicategory.rightUnitor g)
      (fun η => Bicategory.rightUnitor_naturality η)
  exact ⟨Functor.Full.of_iso e.symm, Functor.Faithful.of_iso e.symm⟩

/-- Characterisation: if `f` and `g ∘ f` are good, so is `g` (`(g ∘ f)^* = f^* ∘ g^*`).
Catalogue: ht-def-good-map-of-kan-complexes-relative-to-k-n-local-cochains. -/
theorem IsGoodMap.of_comp {X Y W : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ W} {C : QCat.{u}}
    (hf : IsGoodMap f C) (hfg : IsGoodMap (f ≫ g) C) : IsGoodMap g C := by
  have h : localSystemPullback (f ≫ g) C = localSystemPullback g C ≫ localSystemPullback f C := by
    unfold localSystemPullback
    rw [MonoidalClosed.pre_map]
    rfl
  intro A
  obtain ⟨h1, h2⟩ := hf A
  obtain ⟨h3, h4⟩ := hfg A
  rw [h] at h3 h4
  let e : (Bicategory.postcomposing A _ _).obj (localSystemPullback g C ≫ localSystemPullback f C) ≅
      (Bicategory.postcomposing A _ _).obj (localSystemPullback g C) ⋙
        (Bicategory.postcomposing A _ _).obj (localSystemPullback f C) :=
    (Bicategory.associatorNatIsoLeft A _ _).symm
  have := Functor.Full.of_iso e
  have := Functor.Faithful.of_iso e
  exact ⟨Functor.Full.of_comp_faithful
      (F := (Bicategory.postcomposing A _ _).obj (localSystemPullback g C))
      (G := (Bicategory.postcomposing A _ _).obj (localSystemPullback f C)),
    Functor.Faithful.of_comp (F := (Bicategory.postcomposing A _ _).obj (localSystemPullback g C))
      (G := (Bicategory.postcomposing A _ _).obj (localSystemPullback f C))⟩

end SSet

namespace AlgebraicGeometry.Spectral.CochainAlgebras

universe w

open CategoryTheory Simplicial EilenbergMacLaneSpaces ComplementaryLemmas.CartierDuality
open SSet.Truncated (mapHomotopyCategory)

variable {C : AlgebrasOver.{0}} (Ch : CochainAlgebras C) [HasDerivedCategory.{w} AddCommGrpCat.{0}]

/-- A map from a space `X` to `Z(A)` is a map of algebras from `C*(K(ℤ/p, n); A)` to `C*(X; A)`.
The maps of algebras are read in the opposite ∞-category.
Catalogue: ht-con-the-space-z-a-classifying-maps-out-of-the-cochain-algebra-of. -/
theorem bijective_toEmMappingSpace (p n : ℕ) (X : C.spaces _⦋0⦌) :
    Function.Bijective fun g : SSet.hoObj (SSet.opObjEquiv.symm (Ch.cochainsObj X)) ⟶
        SSet.hoObj (SSet.opObjEquiv.symm
          (Ch.cochainsObj (em (AddCommGrpCat.of (ZMod p)) n))) =>
      (Ch.unit X ≫ (mapHomotopyCategory ((SSet.truncation 2).map (mapsToBase C))).map g :
        SSet.hoObj X ⟶ SSet.hoObj (Ch.emMappingSpace p n)) := by
  obtain ⟨e, he, hu⟩ := Ch.isUnitTransformation.2.2 X
  have h : InfinityCat.MapEdge.component Ch.unitTransformation Ch.isUnitTransformation.1
      Ch.isUnitTransformation.2.1 X = e := SSet.Edge.ext he.symm
  have : SSet.Quasicategory (SSet.op C.algebras) := SSet.JoyalHorn.quasicategory_op
  have := C.spaces_quasicategory
  subst h
  exact InfinityCat.IsUniversalArrow.bijective_homMk (D := SSet.op C.algebras) (E := C.spaces)
    (G := mapsToBase C) hu _

end AlgebraicGeometry.Spectral.CochainAlgebras

namespace AddCommGrpCat

open CategoryTheory

/-- `ℤ` is in `Lat(p)` (a lattice of rank one).
Catalogue: ht-def-the-category-lat-p-and-its-dualizing-functor. -/
theorem isLat_int (p : ℕ) : IsLat p (AddCommGrpCat.of ℤ) :=
  Or.inl ⟨1, ⟨(AddEquiv.funUnique (Fin 1) ℤ).symm⟩⟩

/-- `ℤ/p` is in `Lat(p)` (a finite `p`-group).
Catalogue: ht-def-the-category-lat-p-and-its-dualizing-functor. -/
theorem isLat_zmod (p : ℕ) [Fact p.Prime] : IsLat p (AddCommGrpCat.of (ZMod p)) :=
  Or.inr ⟨inferInstanceAs (Finite (ZMod p)), 1, by rw [Nat.card_zmod, pow_one]⟩

/-- Non-instance: `ℤ/3` is not in `Lat(2)` (finite, not free, not a `2`-group).
Catalogue: ht-def-the-category-lat-p-and-its-dualizing-functor. -/
theorem not_isLat_zmod_three : ¬ IsLat 2 (AddCommGrpCat.of (ZMod 3)) := by
  rintro (⟨n, ⟨e⟩⟩ | ⟨-, k, hk⟩)
  · cases n with
    | zero =>
      have h : Nat.card (ZMod 3) = Nat.card (Fin 0 → ℤ) := Nat.card_congr e.toEquiv
      rw [Nat.card_zmod, Nat.card_unique] at h
      exact absurd h (by norm_num)
    | succ n =>
      have : Infinite (Fin (n + 1) → ℤ) :=
        Infinite.of_injective (fun k : ℤ => fun _ : Fin (n + 1) => k) (fun a b h => congrFun h 0)
      have : Finite (Fin (n + 1) → ℤ) := Finite.of_equiv (ZMod 3) e.toEquiv
      exact not_finite (Fin (n + 1) → ℤ)
  · have h3 : 3 ∣ 2 ^ k := ((Nat.card_zmod 3).symm.trans hk) ▸ dvd_refl 3
    exact absurd (Nat.prime_three.dvd_of_dvd_pow h3) (by norm_num)

end AddCommGrpCat

namespace ComplementaryLemmas.LatDualizing

universe w

open CategoryTheory Limits Opposite Simplicial ComplementaryLemmas.EilenbergMacLane

section Complexes

variable {M N : AddCommGrpCat.{0}}

/-- The homomorphism from the integers to the rational numbers. -/
abbrev intCast : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℚ :=
  AddCommGrpCat.ofHom (Int.castAddHom ℚ)

/-- The homomorphism from the rational numbers to their quotient by the integers. -/
abbrev modIntegers : AddCommGrpCat.of ℚ ⟶ AddCommGrpCat.of (AddCircle (1 : ℚ)) :=
  AddCommGrpCat.ofHom (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ)))

/-- The integers vanish modulo the integers. -/
theorem intCast_comp_modIntegers : intCast ≫ modIntegers = 0 := by
  ext
  exact (QuotientAddGroup.eq_zero_iff _).2 ⟨1, (one_zsmul (1 : ℚ)).trans Int.cast_one.symm⟩

/-- The resolution has the rational numbers in degree `-2`. -/
noncomputable def rationalIso : resolution.X (-2) ≅ AddCommGrpCat.of ℚ :=
  HomologicalComplex.doubleXIso₀ _ _

/-- The resolution has the rational numbers modulo the integers in degree `-1`. -/
noncomputable def circleIso : resolution.X (-1) ≅ AddCommGrpCat.of (AddCircle (1 : ℚ)) :=
  HomologicalComplex.doubleXIso₁ _ _ (by norm_num)

/-- The differential of the resolution. -/
theorem resolution_d :
    resolution.d (-2) (-1) = rationalIso.hom ≫ modIntegers ≫ circleIso.inv :=
  HomologicalComplex.double_d _ _ _

/-- The resolution ends in degree `-1`. -/
theorem resolution_d_eq_zero (i : ℤ) : resolution.d (-1) i = 0 :=
  HomologicalComplex.double_d_eq_zero₀ _ _ _ _ (by norm_num)

/-- The resolution has two terms. -/
theorem isZero_resolution_X {i : ℤ} (h₂ : i ≠ -2) (h₁ : i ≠ -1) : IsZero (resolution.X i) :=
  HomologicalComplex.isZero_double_X _ _ _ h₂ h₁

/-- The map from the homomorphisms to the integers, in degree `-2`, to the dual complex. -/
noncomputable def fromDual (M : AddCommGrpCat.{0}) :
    shifted ((preadditiveYoneda.obj (AddCommGrpCat.of ℤ)).obj (op M)) 2 ⟶ dualComplex.obj (op M) :=
  HomologicalComplex.mkHomFromSingle
    ((preadditiveCoyoneda.obj (op M)).map (intCast ≫ rationalIso.inv)) (by
      intro k hk
      obtain rfl : -1 = k := hk
      change (preadditiveCoyoneda.obj (op M)).map (intCast ≫ rationalIso.inv) ≫
        (preadditiveCoyoneda.obj (op M)).map (resolution.d (-2) (-1)) = 0
      rw [← Functor.map_comp, resolution_d, Category.assoc, Iso.inv_hom_id_assoc,
        ← Category.assoc, intCast_comp_modIntegers, zero_comp, Functor.map_zero])

/-- The map from the characters, in degree `-1`, to the dual complex. -/
noncomputable def fromCharacters (M : AddCommGrpCat.{0}) :
    shifted (AddCommGrpCat.pontryaginDual.obj (op M)) 1 ⟶ dualComplex.obj (op M) :=
  HomologicalComplex.mkHomFromSingle
    ((preadditiveCoyoneda.obj (op M)).map circleIso.inv) (by
      intro k hk
      change (preadditiveCoyoneda.obj (op M)).map circleIso.inv ≫
        (preadditiveCoyoneda.obj (op M)).map (resolution.d (-1) k) = 0
      rw [← Functor.map_comp, resolution_d_eq_zero, comp_zero, Functor.map_zero])

/-- The dual complex has zero terms outside the degrees `-2` and `-1`. -/
theorem isZero_dualComplex_X {i : ℤ} (h₂ : i ≠ -2) (h₁ : i ≠ -1) :
    IsZero ((dualComplex.obj (op M)).X i) :=
  (preadditiveCoyoneda.obj (op M)).map_isZero (isZero_resolution_X h₂ h₁)

/-- A homomorphism to the rational numbers with values in the integers. -/
theorem exists_comp_intCast_eq {x : M ⟶ AddCommGrpCat.of ℚ} (hx : x ≫ modIntegers = 0) :
    ∃ y : M ⟶ AddCommGrpCat.of ℤ, y ≫ intCast = x := by
  have h1 : ∀ m, x.hom m ∈ AddSubgroup.zmultiples (1 : ℚ) := fun m =>
    (QuotientAddGroup.eq_zero_iff _).1 (congrArg
      (fun ψ : M ⟶ AddCommGrpCat.of (AddCircle (1 : ℚ)) => ψ.hom m) hx)
  choose k hk using fun m => AddSubgroup.mem_zmultiples_iff.1 (h1 m)
  refine ⟨AddCommGrpCat.ofHom
    { toFun := k
      map_zero' := Int.cast_injective (α := ℚ) (by rw [← zsmul_one, hk, map_zero, Int.cast_zero])
      map_add' := fun a b => Int.cast_injective (α := ℚ) (by
        rw [Int.cast_add, ← zsmul_one, hk, ← zsmul_one (k a), hk, ← zsmul_one (k b), hk,
          map_add]) }, AddCommGrpCat.ext fun m => ?_⟩
  change ((k m : ℤ) : ℚ) = x.hom m
  rw [← zsmul_one, hk]

/-- For a lattice `M` the dual complex is `Hom(M, ℤ)` in degree `-2`. -/
theorem quasiIso_fromDual (hM : AddCommGroup.IsLattice M) : QuasiIso (fromDual M) := by
  obtain ⟨n, ⟨e⟩⟩ := hM
  have : Module.Projective ℤ M := .of_equiv' e.toIntLinearEquiv.symm
  have hX (i : ℤ) (hi : i ≠ -2) : IsZero
      ((shifted ((preadditiveYoneda.obj (AddCommGrpCat.of ℤ)).obj (op M)) 2).X i) :=
    HomologicalComplex.isZero_single_obj_X _ _ _ _ hi
  refine ⟨fun i => ?_⟩
  by_cases h₂ : i = -2
  · subst h₂
    rw [quasiIsoAt_iff' _ (-3) (-2) (-1) (by simp) (by simp), ShortComplex.quasiIso_iff_of_zeros]
    rotate_left
    · exact (hX (-3) (by norm_num)).eq_of_src _ _
    · exact (hX (-1) (by norm_num)).eq_of_tgt _ _
    · exact (isZero_dualComplex_X (by norm_num) (by norm_num)).eq_of_src _ _
    let s := HomologicalComplex.singleObjXSelf (.up ℤ) (-((2 : ℕ) : ℤ))
      ((preadditiveCoyoneda.obj (op M)).obj (AddCommGrpCat.of ℤ))
    have hf : (fromDual M).f (-2) = s.hom ≫
        (preadditiveCoyoneda.obj (op M)).map (intCast ≫ rationalIso.inv) :=
      HomologicalComplex.mkHomFromSingle_f _ _
    have hm : Mono ((preadditiveCoyoneda.obj (op M)).map (intCast ≫ rationalIso.inv)) := by
      have : Mono intCast := (AddCommGrpCat.mono_iff_injective _).2 Int.cast_injective
      exact (AddCommGrpCat.mono_iff_injective _).2 fun a b h =>
        (cancel_mono (intCast ≫ rationalIso.inv)).1 h
    constructor
    · rw [ShortComplex.ab_exact_iff]
      intro x hx
      change M ⟶ resolution.X (-2) at x
      have hx' : x ≫ resolution.d (-2) (-1) = 0 := hx
      rw [resolution_d, ← Category.assoc, ← Category.assoc, Preadditive.IsIso.comp_right_eq_zero]
        at hx'
      obtain ⟨y, hy⟩ := exists_comp_intCast_eq hx'
      refine ⟨s.inv.hom y, ?_⟩
      change ((fromDual M).f (-2)).hom _ = x
      have hs : s.hom.hom (s.inv.hom y) = y := DFunLike.congr_fun
        (congrArg AddCommGrpCat.Hom.hom s.inv_hom_id) y
      rw [hf]
      refine (congrArg ((preadditiveCoyoneda.obj (op M)).map (intCast ≫ rationalIso.inv)).hom
        hs).trans ?_
      change y ≫ intCast ≫ rationalIso.inv = x
      rw [← Category.assoc, hy, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · change Mono ((fromDual M).f (-2))
      rw [hf]
      exact @mono_comp _ _ _ _ _ _ (@IsIso.mono_of_iso _ _ _ _ _ (Iso.isIso_hom s)) _ hm
  · by_cases h₁ : i = -1
    · subst h₁
      rw [quasiIsoAt_iff_exactAt _ _ (HomologicalComplex.exactAt_single_obj _ _ _ _ h₂),
        HomologicalComplex.exactAt_iff' _ (-2) (-1) 0 (by simp) (by simp)]
      rw [ShortComplex.ab_exact_iff]
      intro x _
      change M ⟶ resolution.X (-1) at x
      obtain ⟨h, hh⟩ := Module.projective_lifting_property
        (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).toIntLinearMap
        (x ≫ circleIso.hom).hom.toIntLinearMap (QuotientAddGroup.mk'_surjective _)
      refine ⟨AddCommGrpCat.ofHom h.toAddMonoidHom ≫ rationalIso.inv, ?_⟩
      change (AddCommGrpCat.ofHom h.toAddMonoidHom ≫ rationalIso.inv) ≫ resolution.d (-2) (-1) = x
      rw [resolution_d, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, Iso.comp_inv_eq]
      exact AddCommGrpCat.ext fun m => LinearMap.congr_fun hh m
    · rw [quasiIsoAt_iff_exactAt _ _ (HomologicalComplex.exactAt_single_obj _ _ _ _ h₂)]
      exact ShortComplex.exact_of_isZero_X₂ _ (isZero_dualComplex_X h₂ h₁)

/-- For a finite group `M` the dual complex is the group of characters in degree `-1`. -/
theorem isIso_fromCharacters [Finite M] : IsIso (fromCharacters M) := by
  have : ∀ i, IsIso ((fromCharacters M).f i) := fun i => by
    by_cases h₁ : i = -1
    · subst h₁
      have hf : (fromCharacters M).f (-1) = (HomologicalComplex.singleObjXSelf _ _ _).hom ≫
          (preadditiveCoyoneda.obj (op M)).map circleIso.inv :=
        HomologicalComplex.mkHomFromSingle_f _ _
      rw [hf]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) (Functor.map_isIso _ _)
    · have hX : IsZero ((shifted (AddCommGrpCat.pontryaginDual.obj (op M)) 1).X i) :=
        HomologicalComplex.isZero_single_obj_X _ _ _ _ h₁
      have hY : IsZero ((dualComplex.obj (op M)).X i) := by
        by_cases h₂ : i = -2
        · subst h₂
          have h0 (x : M ⟶ resolution.X (-2)) : x = 0 := by
            rw [← Preadditive.IsIso.comp_right_eq_zero x rationalIso.hom]
            refine AddCommGrpCat.ext fun m => ?_
            have h := congrArg (x ≫ rationalIso.hom).hom (card_nsmul_eq_zero' (x := m))
            rw [map_nsmul, map_zero, nsmul_eq_mul, mul_eq_zero] at h
            exact h.resolve_left (Nat.cast_ne_zero.2 Nat.card_pos.ne')
          have : Subsingleton (M ⟶ resolution.X (-2)) := ⟨fun x y => (h0 x).trans (h0 y).symm⟩
          exact AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of (M ⟶ resolution.X (-2)))
        · exact isZero_dualComplex_X h₂ h₁
      exact ⟨0, hX.eq_of_src _ _, hY.eq_of_src _ _⟩
  exact HomologicalComplex.Hom.isIso_of_components _

end Complexes

section Spaces

open AlgebraicGeometry.Spectral AlgebraicGeometry.Spectral.EilenbergMacLaneSpaces

/-- The map from the homomorphisms to the integers is natural. -/
theorem fromDual_naturality {M N : AddCommGrpCat.{0}} (f : M ⟶ N) :
    shiftedMap ((preadditiveYoneda.obj (AddCommGrpCat.of ℤ)).map f.op) 2 ≫ fromDual M =
      fromDual N ≫ dualComplex.map f.op := by
  refine HomologicalComplex.from_single_hom_ext ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  refine (congrArg₂ (· ≫ ·) (HomologicalComplex.single_map_f_self _ _ _)
    (HomologicalComplex.mkHomFromSingle_f _ _)).trans (Eq.trans ?_
      (congrArg (· ≫ _) (HomologicalComplex.mkHomFromSingle_f _ _)).symm)
  simp only [Category.assoc]
  rfl

/-- The map from the characters is natural. -/
theorem fromCharacters_naturality {M N : AddCommGrpCat.{0}} (f : M ⟶ N) :
    shiftedMap (AddCommGrpCat.pontryaginDual.map f.op) 1 ≫ fromCharacters M =
      fromCharacters N ≫ dualComplex.map f.op := by
  refine HomologicalComplex.from_single_hom_ext ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
  refine (congrArg₂ (· ≫ ·) (HomologicalComplex.single_map_f_self _ _ _)
    (HomologicalComplex.mkHomFromSingle_f _ _)).trans (Eq.trans ?_
      (congrArg (· ≫ _) (HomologicalComplex.mkHomFromSingle_f _ _)).symm)
  simp only [Category.assoc]
  rfl

/-- The value of the dualizing functor is the space of the dual complex. -/
theorem toMap_app {p : ℕ} (M : AddCommGrpCat.Lat p) :
    (LatDualizing.toMap p).app (op ⦋0⦌) (ComposableArrows.mk₀ (op M)) =
      CoherentNerve.vertexOf (spaceKan (dualComplex.obj (op M.obj))) :=
  congrArg ((CoherentNerve.ofNerve InfinityCat.Kan.{0}).app _) (nerveMap_app_mk₀ _ _)

variable [HasDerivedCategory.{w} AddCommGrpCat.{0}] {I J : CochainComplex AddCommGrpCat.{0} ℤ}
  {P P' : DerivedCategory AddCommGrpCat.{0}}

/-- The space of a complex is `Ω^∞` of its object of the derived category. -/
noncomputable def spaceIso (e : DerivedCategory.Q.obj I ≅ P) :
    SSet.hoObj (CoherentNerve.vertexOf (spaceKan I)) ≅ SSet.hoObj (omegaInfinity P) where
  hom := spaceHom (e.hom ≫ (representativeIso P).inv)
  inv := spaceHom ((representativeIso P).hom ≫ e.inv)
  hom_inv_id := (spaceHom_comp _ _).symm.trans ((congrArg spaceHom (by simp)).trans (spaceHom_id _))
  inv_hom_id := (spaceHom_comp _ _).symm.trans ((congrArg spaceHom (by simp)).trans (spaceHom_id _))

/-- The identification of the space of a complex is natural. -/
theorem spaceIso_hom_naturality (e : DerivedCategory.Q.obj I ≅ P)
    (e' : DerivedCategory.Q.obj J ≅ P') (g : I ⟶ J) (h : P ⟶ P')
    (hg : DerivedCategory.Q.map g ≫ e'.hom = e.hom ≫ h) :
    mapClass (X := spaceKan I) (Y := spaceKan J) (space.map g) ≫ (spaceIso e').hom =
      (spaceIso e).hom ≫ omegaInfinityMap h := by
  refine (congrArg (· ≫ _) (spaceHom_Q_map g).symm).trans ((spaceHom_comp _ _).symm.trans
    ((congrArg spaceHom ?_).trans (spaceHom_comp _ _)))
  rw [← Category.assoc, hg]
  simp

/-- The dualizing functor on objects, up to an identification in the derived category. -/
noncomputable def valueIso {p : ℕ} (M : AddCommGrpCat.Lat p)
    (e : DerivedCategory.Q.obj (dualComplex.obj (op M.obj)) ≅ P) :
    SSet.hoObj ((LatDualizing.toMap p).app (op ⦋0⦌) (ComposableArrows.mk₀ (op M))) ≅
      SSet.hoObj (omegaInfinity P) :=
  eqToIso (congrArg SSet.hoObj (toMap_app M)) ≪≫ spaceIso e

/-- The dualizing functor on morphisms. -/
theorem valueIso_hom_naturality {p : ℕ} {M N : AddCommGrpCat.Lat p} (f : M ⟶ N)
    (e : DerivedCategory.Q.obj (dualComplex.obj (op N.obj)) ≅ P)
    (e' : DerivedCategory.Q.obj (dualComplex.obj (op M.obj)) ≅ P') (h : P ⟶ P')
    (hf : DerivedCategory.Q.map (dualComplex.map f.hom.op) ≫ e'.hom = e.hom ≫ h) :
    SSet.Truncated.HomotopyCategory.homMk
        ((nerve.edgeMk f.op).map (LatDualizing.toMap p)).toTruncated ≫ (valueIso M e').hom =
      (valueIso N e).hom ≫ omegaInfinityMap h := by
  have h' := homotopyHom_comp_eqToHom (toMap_app N) (toMap_app M)
    ((nerve.edgeMk f.op).map (LatDualizing.toMap p))
    (InfinityCat.SpacesProduct.edgeOfHom (kanFunctor.map (dualComplex.map f.hom.op)))
    (congrArg ((CoherentNerve.ofNerve InfinityCat.Kan.{0}).app _) (nerveMap_app_mk₁ _ _))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (spaceIso e').hom) h').trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) (spaceIso_hom_naturality e e' _ h hf)

end Spaces

end ComplementaryLemmas.LatDualizing

namespace AlgebraicGeometry.Spectral.LatDualizing

universe w

open CategoryTheory Opposite Simplicial ComplementaryLemmas.LatDualizing EilenbergMacLaneSpaces

/-- A square with two isomorphisms may be read in either direction. -/
theorem comp_hom_eq {𝒟 : Type*} [Category* 𝒟] {X Y X' Y' : 𝒟} (e : X ≅ Y) (e' : X' ≅ Y')
    (a : X ⟶ X') (b : Y ⟶ Y') (h : e.inv ≫ a = b ≫ e'.inv) : a ≫ e'.hom = e.hom ≫ b := by
  rw [← cancel_epi e.inv, reassoc_of% h, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

/-- The vertex `M` of `N(Lat(p))`, as a vertex of `N(Lat(p)^op)^op`. -/
abbrev latVertex {p : ℕ} (M : AddCommGrpCat.Lat p) :
    (SSet.op (nerve (AddCommGrpCat.Lat p)ᵒᵖ)) _⦋0⦌ :=
  SSet.opObjEquiv.symm (ComposableArrows.mk₀ (op M) : (nerve (AddCommGrpCat.Lat p)ᵒᵖ) _⦋0⦌)

variable {p : ℕ} [HasDerivedCategory.{w} AddCommGrpCat.{0}]

/-- For a lattice `M` the space `Ω^{∞-2}M^∨` is `K(M^∨, 2)` with `M^∨ = Hom(M, ℤ)`.
Catalogue: ht-def-the-category-lat-p-and-its-dualizing-functor. -/
noncomputable def isoLattice (M : AddCommGrpCat.Lat p) (h : AddCommGroup.IsLattice M.obj) :
    SSet.hoObj ((toMap p).app _ (ComposableArrows.mk₀ (op M))) ≅
      SSet.hoObj (em ((preadditiveYoneda.obj (AddCommGrpCat.of ℤ)).obj (op M.obj)) 2) :=
  have := quasiIso_fromDual h
  valueIso M (asIso (DerivedCategory.Q.map (fromDual M.obj))).symm

/-- For a finite `p`-group `M` the space `Ω^{∞-2}M^∨` is `K(M^*, 1) = BM^*`.
Catalogue: ht-def-the-category-lat-p-and-its-dualizing-functor. -/
noncomputable def isoFinite (M : AddCommGrpCat.Lat p) (h : AddCommGrpCat.IsFinitePGroup p M.obj) :
    SSet.hoObj ((toMap p).app _ (ComposableArrows.mk₀ (op M))) ≅
      SSet.hoObj (em (AddCommGrpCat.pontryaginDual.obj (op M.obj)) 1) :=
  have := h.1
  have := isIso_fromCharacters (M := M.obj)
  valueIso M (asIso (DerivedCategory.Q.map (fromCharacters M.obj))).symm

/-- On a map `f : M → N` between lattices, `Ω^{∞-2}f^∨` is `K(f^∨, 2)`.
Catalogue: ht-def-the-category-lat-p-and-its-dualizing-functor. -/
theorem isoLattice_naturality {M N : AddCommGrpCat.Lat p} (f : M ⟶ N)
    (hM : AddCommGroup.IsLattice M.obj) (hN : AddCommGroup.IsLattice N.obj) :
    SSet.Truncated.HomotopyCategory.homMk ((nerve.edgeMk f.op).map (toMap p)).toTruncated ≫
        (isoLattice M hM).hom =
      (isoLattice N hN).hom ≫ omegaInfinityMap ((DerivedCategory.singleFunctor _ _).map
        ((preadditiveYoneda.obj (AddCommGrpCat.of ℤ)).map f.hom.op)) := by
  have := quasiIso_fromDual hM
  have := quasiIso_fromDual hN
  refine valueIso_hom_naturality f _ _ _ (comp_hom_eq _ _ _ _ ?_)
  exact (DerivedCategory.Q.map_comp _ _).symm.trans
    ((congrArg DerivedCategory.Q.map (fromDual_naturality f.hom).symm).trans
      (DerivedCategory.Q.map_comp _ _))

/-- On a map `f : M → N` between finite `p`-groups, `Ω^{∞-2}f^∨` is `K(f^*, 1)`.
Catalogue: ht-def-the-category-lat-p-and-its-dualizing-functor. -/
theorem isoFinite_naturality {M N : AddCommGrpCat.Lat p} (f : M ⟶ N)
    (hM : AddCommGrpCat.IsFinitePGroup p M.obj) (hN : AddCommGrpCat.IsFinitePGroup p N.obj) :
    SSet.Truncated.HomotopyCategory.homMk ((nerve.edgeMk f.op).map (toMap p)).toTruncated ≫
        (isoFinite M hM).hom =
      (isoFinite N hN).hom ≫ omegaInfinityMap ((DerivedCategory.singleFunctor _ _).map
        (AddCommGrpCat.pontryaginDual.map f.hom.op)) := by
  have := hM.1
  have := hN.1
  have := isIso_fromCharacters (M := M.obj)
  have := isIso_fromCharacters (M := N.obj)
  refine valueIso_hom_naturality f _ _ _ (comp_hom_eq _ _ _ _ ?_)
  exact (DerivedCategory.Q.map_comp _ _).symm.trans
    ((congrArg DerivedCategory.Q.map (fromCharacters_naturality f.hom).symm).trans
      (DerivedCategory.Q.map_comp _ _))

/-- The dualizing functor carries `ℤ` to `K(ℤ, 2) ≃ CP^∞`.
Catalogue: ht-def-the-category-lat-p-and-its-dualizing-functor. -/
theorem nonempty_iso_int :
    Nonempty (SSet.hoObj ((toMap p).app _
        (ComposableArrows.mk₀ (op (⟨AddCommGrpCat.of ℤ, AddCommGrpCat.isLat_int p⟩ :
          AddCommGrpCat.Lat p)))) ≅
      SSet.hoObj (em (AddCommGrpCat.of ℤ) 2)) := by
  let e : (preadditiveYoneda.obj (AddCommGrpCat.of ℤ)).obj (op (AddCommGrpCat.of ℤ)) ≅
      AddCommGrpCat.of ℤ :=
    ((AddCommGrpCat.homAddEquiv (M := AddCommGrpCat.of ℤ) (N := AddCommGrpCat.of ℤ)).trans
      (zmultiplesAddHom ℤ).symm).toAddCommGrpIso
  let F := DerivedCategory.singleFunctor AddCommGrpCat.{0} (-((2 : ℕ) : ℤ))
  have h1 : F.map e.hom ≫ F.map e.inv = 𝟙 _ := by rw [← F.map_comp, e.hom_inv_id, F.map_id]
  have h2 : F.map e.inv ≫ F.map e.hom = 𝟙 _ := by rw [← F.map_comp, e.inv_hom_id, F.map_id]
  exact ⟨isoLattice _ ⟨1, ⟨(AddEquiv.funUnique (Fin 1) ℤ).symm⟩⟩ ≪≫
    { hom := omegaInfinityMap (F.map e.hom)
      inv := omegaInfinityMap (F.map e.inv)
      hom_inv_id := (omegaInfinityMap_comp _ _).symm.trans
        ((congrArg omegaInfinityMap h1).trans (omegaInfinityMap_id _))
      inv_hom_id := (omegaInfinityMap_comp _ _).symm.trans
        ((congrArg omegaInfinityMap h2).trans (omegaInfinityMap_id _)) }⟩

variable {C : AlgebrasOver.{0}} (Ch : CochainAlgebras C)

/-- For a lattice `M` the algebra `O_M` is `C*(X; A)` with `X ≃ K(M^∨, 2)`.
Catalogue: ht-con-the-formal-spectra-o-m-and-the-functor-x-on-lat-p. -/
theorem cochains_app_lattice (M : AddCommGrpCat.Lat p) (h : AddCommGroup.IsLattice M.obj) :
    ∃ X : C.spaces _⦋0⦌, (cochains p Ch).app _ (latVertex M) = Ch.cochainsObj X ∧
      Nonempty (SSet.hoObj X ≅
        SSet.hoObj (em ((preadditiveYoneda.obj (AddCommGrpCat.of ℤ)).obj (op M.obj)) 2)) :=
  ⟨_, rfl, ⟨isoLattice M h⟩⟩

/-- For a finite `p`-group `M` the algebra `O_M` is `C*(X; A)` with `X ≃ BM^*`, as for the Quillen
`p`-divisible group.
Catalogue: ht-con-the-formal-spectra-o-m-and-the-functor-x-on-lat-p. -/
theorem cochains_app_finite (M : AddCommGrpCat.Lat p)
    (h : AddCommGrpCat.IsFinitePGroup p M.obj) :
    ∃ X : C.spaces _⦋0⦌, (cochains p Ch).app _ (latVertex M) = Ch.cochainsObj X ∧
      Nonempty (SSet.hoObj X ≅
        SSet.hoObj (em (AddCommGrpCat.pontryaginDual.obj (op M.obj)) 1)) :=
  ⟨_, rfl, ⟨isoFinite M h⟩⟩

end AlgebraicGeometry.Spectral.LatDualizing
