import Mathlib.CategoryTheory.ObjectProperty.Opposite
import Mathlib.CategoryTheory.Shift.CommShiftTwo
import Mathlib.CategoryTheory.Triangulated.Opposite.Pretriangulated
import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

namespace CategoryTheory

open Limits Pretriangulated Pretriangulated.Opposite

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace Triangulated.TStructure

variable (t : TStructure C)

/-- The t-structure deduced from `t` by translation by `a`: its halves `≤ 0`, `≥ 0` are
`P^{≤a}`, `P^{≥a}`, so that `(t.shift a).le n = t.le (n + a)`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 1.3.2(ii).
Catalogue: rt-def-shift-t-structure. -/
def shift (a : ℤ) : TStructure C where
  le n := t.le (n + a)
  ge n := t.ge (n + a)
  le_shift n b n' h X hX := t.le_shift (n + a) b (n' + a) (by omega) X hX
  ge_shift n b n' h X hX := t.ge_shift (n + a) b (n' + a) (by omega) X hX
  zero' _ _ f hX hY := t.zero_of_isLE_of_isGE f (0 + a) (1 + a) (by omega) ⟨hX⟩ ⟨hY⟩
  le_zero_le := t.le_monotone (by omega)
  ge_one_le := t.ge_antitone (by omega)
  exists_triangle_zero_one A := t.exists_triangle A (0 + a) (1 + a) (by omega)

/-- The dual t-structure on `Cᵒᵖ` (shift by `n` on `Cᵒᵖ` being the
shift by `-n` on `C`): `(Pᵒᵖ)^{≤0} = (P^{≥0})ᵒᵖ`, `(Pᵒᵖ)^{≥0} = (P^{≤0})ᵒᵖ`, hence
`t.op.le n = (t.ge (-n)).op`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 1.3.2(iii).
Catalogue: rt-def-dual-t-structure. -/
noncomputable def op : TStructure Cᵒᵖ where
  le n := (t.ge (-n)).op
  ge n := (t.le (-n)).op
  le_shift n a n' h X hX := (t.ge (-n')).prop_of_iso
    ((shiftFunctorOpIso C a (-a) (by omega)).app X).unop
    (t.ge_shift (-n) (-a) (-n') (by omega) X.unop hX)
  ge_shift n a n' h X hX := (t.le (-n')).prop_of_iso
    ((shiftFunctorOpIso C a (-a) (by omega)).app X).unop
    (t.le_shift (-n) (-a) (-n') (by omega) X.unop hX)
  zero' _ _ f hX hY := Quiver.Hom.unop_inj (by
    simpa only [unop_zero] using
      t.zero_of_isLE_of_isGE f.unop (-1) (-0) (by omega) ⟨hY⟩ ⟨hX⟩)
  le_zero_le _ h := t.ge_antitone (by omega) _ h
  ge_one_le _ h := t.le_monotone (by omega) _ h
  exists_triangle_zero_one A := by
    obtain ⟨X, Y, hX, hY, f, g, h, hT⟩ := t.exists_triangle A.unop (-1) 0 (by omega)
    exact ⟨Opposite.op Y, Opposite.op X, hY, hX, g.op, f.op, _, op_distinguished _ hT⟩

/-- The strict lower half `P^{<a} := P^{≤a-1}`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.3.4, unnumbered.
Catalogue: rt-not-strict-truncation-range-notation-p-p. -/
abbrev lt (a : ℤ) : ObjectProperty C := t.le (a - 1)

/-- The strict upper half `P^{>a} := P^{≥a+1}`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.3.4, unnumbered.
Catalogue: rt-not-strict-truncation-range-notation-p-p. -/
abbrev gt (a : ℤ) : ObjectProperty C := t.ge (a + 1)

/-- A t-structure is non-degenerate if the intersection of the `P^{≤n}` and the intersection of
the `P^{≥n}` (over all `n : ℤ`) consist of zero objects only.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.3, unnumbered, between 1.3.6 and 1.3.7.
Catalogue: rt-def-non-degenerate-t-structure. -/
class IsNonDegenerate : Prop where
  isZero_of_forall_le (X : C) (hX : ∀ n : ℤ, t.le n X) : IsZero X
  isZero_of_forall_ge (X : C) (hX : ∀ n : ℤ, t.ge n X) : IsZero X

/-- The `n`-th cohomology functor `H^n X := H^0(X[n])` with values in the heart, where
`H^0 = τ≥0 τ≤0`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.3, unnumbered, between 1.3.6 and 1.3.7.
Catalogue: rt-def-cohomology-objects-t-structure. -/
noncomputable def homology [IsTriangulated C] (n : ℤ) : C ⥤ t.heart.FullSubcategory :=
  t.heart.lift (shiftFunctor C n ⋙ t.truncGELE 0 0) fun X =>
    (t.mem_heart_iff ((t.truncGELE 0 0).obj (X⟦n⟧))).2 ⟨inferInstance, inferInstance⟩

end Triangulated.TStructure

/-- `P_b^I`: the smallest strictly full subcategory stable under extensions containing the
shifts `A[-i]` for `i ∈ I` (so `P_b^{≤0}`, `P_b^{≥0}` are `I = Set.Iic 0`, `Set.Ici 0`).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 1.3.12.
Catalogue: rt-con-subcategories-p-b-0-p-b-0-p-b-i-generated-admissible-abelian. -/
def ObjectProperty.shiftsExtensionClosure (A : ObjectProperty C) (I : Set ℤ) :
    ObjectProperty C := fun X =>
  ∀ Q : ObjectProperty C, Q.IsClosedUnderIsomorphisms → Q.IsTriangulatedClosed₂ →
    (∀ i ∈ I, ∀ Y, A Y → Q (Y⟦-i⟧)) → Q X

section PiShift

variable {ι : Type*} {P : ι → Type*} [∀ i, Category* (P i)] {A : Type*} [AddMonoid A]
  [∀ i, HasShift (P i) A]

/-- The componentwise shift on a product of categories, `(K_i)⟦n⟧ = (K_i⟦n_i⟧)` for `n : ι → A`:
the translation in each variable of BBD (1.3.20).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, (1.3.20.1)-(1.3.20.4).
Catalogue: rt-con-comparison-morphisms-between-h-n-t-exact-multifunctor-pt-coh. -/
noncomputable instance Pi.hasShift : HasShift (∀ i, P i) (ι → A) :=
  hasShiftMk _ _
    { F n := Functor.pi fun i => shiftFunctor (P i) (n i)
      zero := NatIso.ofComponents
        (fun X => Pi.isoMk fun i => (shiftFunctorZero (P i) A).app (X i))
        fun f => funext fun i => (shiftFunctorZero (P i) A).hom.naturality (f i)
      add m n := NatIso.ofComponents
        (fun X => Pi.isoMk fun i => (shiftFunctorAdd (P i) (m i) (n i)).app (X i))
        fun f => funext fun i => (shiftFunctorAdd (P i) (m i) (n i)).hom.naturality (f i)
      assoc_hom_app m₁ m₂ m₃ X := by
        funext i
        have := shiftFunctorAdd_assoc_hom_app (C := P i) (m₁ i) (m₂ i) (m₃ i) (X i)
        simp only [shiftFunctorAdd', Iso.trans_hom, NatTrans.comp_app, eqToIso.hom,
          eqToHom_app, Category.assoc] at this
        dsimp [Pi.isoMk]
        simp only [Functor.eqToHom_proj]
        exact this
      zero_add_hom_app n X := by
        funext i
        dsimp [Pi.isoMk]
        simp only [Functor.eqToHom_proj]
        exact shiftFunctorAdd_zero_add_hom_app (C := P i) (n i) (X i)
      add_zero_hom_app n X := by
        funext i
        dsimp [Pi.isoMk]
        simp only [Functor.eqToHom_proj]
        exact shiftFunctorAdd_add_zero_hom_app (C := P i) (n i) (X i) }

end PiShift

namespace Triangulated

variable (ι : Type*) [Fintype ι]

/-- The sum `n ↦ Σ n_i` of an index tuple, along which the shift of the target of a multifunctor
is pulled back: `T(K_i⟦n_i⟧) ≅ T(K_i)⟦Σ n_i⟧`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, (1.3.20.1)-(1.3.20.4).
Catalogue: rt-con-comparison-morphisms-between-h-n-t-exact-multifunctor-pt-coh. -/
def multiShiftSum : (ι → ℤ) →+ ℤ where
  toFun n := ∑ i, n i
  map_zero' := by simp only [Pi.zero_apply, Finset.sum_const_zero]
  map_add' m n := by simp only [Pi.add_apply, Finset.sum_add_distrib]

variable [LinearOrder ι]

/-- The Koszul exponent `Σ_{i < j} m_i n_j` of two index tuples.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, (1.3.20.1)-(1.3.20.4).
Catalogue: rt-con-comparison-morphisms-between-h-n-t-exact-multifunctor-pt-coh. -/
def koszulExponent (m n : ι → ℤ) : ℤ :=
  ∑ i, ∑ j, if i < j then m i * n j else 0

variable (C) in
/-- The shift `n ↦ ⟦Σ n_i⟧` by `ι → ℤ` on `C`, twisted by the Koszul signs
`(-1) ^ Σ_{i < j} m_i n_j`. For `ι = Fin 2` these are the signs `(-1) ^ (m_0 n_1)` of Mathlib's
`CommShift₂Setup.int`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, (1.3.20.1)-(1.3.20.4).
Catalogue: rt-con-comparison-morphisms-between-h-n-t-exact-multifunctor-pt-coh. -/
noncomputable def multiShiftTwistData :
    TwistShiftData (PullbackShift C (multiShiftSum ι)) (ι → ℤ) where
  z m n := (-1) ^ koszulExponent ι m n
  z_zero_zero := by
    simp only [koszulExponent, Pi.zero_apply, mul_zero, ite_self, Finset.sum_const_zero,
      zpow_zero]
  assoc _ _ _ := by
    rw [← zpow_add, ← zpow_add]
    congr 1
    simp only [koszulExponent, Pi.add_apply, add_mul, mul_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · ac_rfl
    · rfl
  commShift a b := ⟨fun c => by
    ext X
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.commShiftIso_id_hom_app, Functor.id_obj, CatCenter.app_neg_one_zpow]
    change 𝟙 _ ≫ (shiftFunctor C (multiShiftSum ι c)).map ((koszulExponent ι a b).negOnePow • 𝟙 X) =
      ((koszulExponent ι a b).negOnePow • 𝟙 _) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, Units.smul_def]
    exact (Functor.map_zsmul _).trans
      ((congrArg _ (Functor.map_id _ _)).trans (Units.smul_def _ _).symm)⟩

end Triangulated

namespace Functor

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {P : ι → Type*} [∀ i, Category* (P i)]
  [∀ i, HasShift (P i) ℤ]

/-- A multifunctor `T : ∏ P_i → C` regarded as a functor to `C` with the Koszul-twisted shift
`n ↦ ⟦Σ n_i⟧` by `ι → ℤ`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, (1.3.20.1)-(1.3.20.4).
Catalogue: rt-con-comparison-morphisms-between-h-n-t-exact-multifunctor-pt-coh. -/
def toMultiShift (T : (∀ i, P i) ⥤ C) :
    (∀ i, P i) ⥤ (Triangulated.multiShiftTwistData C ι).Category :=
  T

/-- The `n`-ary shift-compatibility datum of a multifunctor `T : ∏ P_i → C`: isomorphisms
`T(K_i⟦n_i⟧) ≅ T(K_i)⟦Σ n_i⟧`, natural in `(K_i)`, compatible with `0` and with sums of index
tuples up to the Koszul signs `(-1) ^ Σ_{i < j} m_i n_j`. This is the `n`-ary analogue of
Mathlib's `Functor.CommShift₂Int`, in the uncurried form described there: a
`Functor.CommShift (ι → ℤ)` structure for the componentwise shift on `∀ i, P i` and the twisted
shift `Triangulated.multiShiftTwistData` on `C`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, (1.3.20.1)-(1.3.20.4).
Catalogue: rt-con-comparison-morphisms-between-h-n-t-exact-multifunctor-pt-coh. -/
abbrev CommShiftMultiInt (T : (∀ i, P i) ⥤ C) : Type _ :=
  T.toMultiShift.CommShift (ι → ℤ)

/-- The isomorphism `T(K_i⟦n_i⟧) ≅ T(K_i)⟦m⟧` of the shift datum, for `Σ n_i = m`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, (1.3.20.1)-(1.3.20.4).
Catalogue: rt-con-comparison-morphisms-between-h-n-t-exact-multifunctor-pt-coh. -/
noncomputable def commShiftMultiIso (T : (∀ i, P i) ⥤ C) [T.CommShiftMultiInt] (n : ι → ℤ)
    (m : ℤ) (hm : ∑ i, n i = m) :
    shiftFunctor (∀ i, P i) n ⋙ T ≅ T ⋙ shiftFunctor C m :=
  T.toMultiShift.commShiftIso n ≪≫ isoWhiskerLeft T.toMultiShift
    ((Triangulated.multiShiftTwistData C ι).shiftIso n ≪≫
      pullbackShiftIso C (Triangulated.multiShiftSum ι) n m hm.symm)

variable [∀ i, Preadditive (P i)] [∀ i, HasZeroObject (P i)]
  [∀ i (n : ℤ), (shiftFunctor (P i) n).Additive] [∀ i, Pretriangulated (P i)]

/-- A multifunctor `T : ∏ P_i → C` with a shift datum is exact (triangulated) in each variable:
for every `i`, every triangle `X → Y → Z → X⟦e_i⟧` of `∏ P_j` (`e_i` the `i`-th unit tuple) that
is distinguished in the `i`-th variable and constant in the others (`f_j`, `g_j` isomorphisms
and `h_j` the canonical identification `Z_j ≅ X_j⟦0⟧`) is sent to the distinguished triangle
`T X → T Y → T Z → (T X)⟦1⟧`, the last map going through the shift datum.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 1.3.16.
Catalogue: rt-con-comparison-morphisms-between-h-n-t-exact-multifunctor-pt-coh. -/
def IsTriangulatedInEachVariable (T : (∀ i, P i) ⥤ C) [T.CommShiftMultiInt] : Prop :=
  ∀ (i : ι) {X Y Z : ∀ j, P j} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : Z ⟶ X⟦(Pi.single i 1 : ι → ℤ)⟧),
    Triangle.mk (f i) (g i)
        (h i ≫ eqToHom (congrArg (fun a : ℤ => (X i)⟦a⟧) (Pi.single_eq_same i 1))) ∈
      distTriang (P i) →
    (∀ j (hj : j ≠ i), IsIso (f j) ∧ IsIso (g j) ∧
      f j ≫ g j ≫ h j = (shiftFunctorZero' (P j) ((Pi.single i 1 : ι → ℤ) j)
        (Pi.single_eq_of_ne hj 1)).inv.app (X j)) →
    Triangle.mk (T.map f) (T.map g)
      (T.map h ≫ (T.commShiftMultiIso (Pi.single i 1) 1 (Fintype.sum_pi_single' i 1)).hom.app X) ∈
        distTriang C

end Functor

namespace Triangulated.TStructure

variable {ι : Type*} {P : ι → Type*} [∀ i, Category* (P i)] [∀ i, Preadditive (P i)]
  [∀ i, HasZeroObject (P i)] [∀ i, HasShift (P i) ℤ]
  [∀ i (n : ℤ), (shiftFunctor (P i) n).Additive] [∀ i, Pretriangulated (P i)]
  (tP : ∀ i, TStructure (P i)) (t : TStructure C) (T : (∀ i, P i) ⥤ C)

/-- A multifunctor `T : ∏ P_i → C` is left t-exact if `T(P_1^{≥0}, …, P_m^{≥0}) ⊆ C^{≥0}`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 1.3.16.
Catalogue: rt-con-comparison-morphisms-between-h-n-t-exact-multifunctor-pt-coh. -/
def IsLeftTExactMulti : Prop :=
  ∀ K : ∀ i, P i, (∀ i, (tP i).ge 0 (K i)) → t.ge 0 (T.obj K)

/-- A multifunctor `T : ∏ P_i → C` is right t-exact if `T(P_1^{≤0}, …, P_m^{≤0}) ⊆ C^{≤0}`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 1.3.16.
Catalogue: rt-con-comparison-morphisms-between-h-n-t-exact-multifunctor-pt-coh. -/
def IsRightTExactMulti : Prop :=
  ∀ K : ∀ i, P i, (∀ i, (tP i).le 0 (K i)) → t.le 0 (T.obj K)

variable [Fintype ι] [LinearOrder ι] [T.CommShiftMultiInt]

/-- The comparison morphism (1.3.20.1) `H^0 T(K_i) → ᵖT(H^0 K_i) = H^0 T(H^0 K_i)` of a
multifunctor `T`, exact in each variable (relative to its shift datum) and left t-exact: the
morphism whose composite with `H^0 T(H^0 K_i → τ≥0 K_i)` is `H^0 T(K_i → τ≥0 K_i)`
(with `H^0 = τ≥0 τ≤0`). By 1.3.17(ii), `H^0 T(H^0 K_i → τ≥0 K_i)` is an isomorphism, so this
determines it.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, (1.3.20.1)-(1.3.20.4).
Catalogue: rt-con-comparison-morphisms-between-h-n-t-exact-multifunctor-pt-coh. -/
structure LeftTExactComparison (K : ∀ i, P i) where
  isTriangulatedInEachVariable : T.IsTriangulatedInEachVariable
  isLeftTExact : IsLeftTExactMulti tP t T
  /-- The comparison morphism `H^0 T(K_i) → H^0 T(H^0 K_i)`. -/
  hom : (t.truncGELE 0 0).obj (T.obj K) ⟶
    (t.truncGELE 0 0).obj (T.obj fun i => ((tP i).truncGELE 0 0).obj (K i))
  fac : hom ≫ (t.truncGELE 0 0).map (T.map fun i => ((tP i).truncGE 0).map
      (((tP i).truncLEι 0).app (K i))) =
    (t.truncGELE 0 0).map (T.map fun i => ((tP i).truncGEπ 0).app (K i))

/-- The comparison morphism (1.3.20.4), `n = 0`, `ᵖT(H^0 K_i) = H^0 T(H^0 K_i) → H^0 T(K_i)` of a
multifunctor `T`, exact in each variable (relative to its shift datum) and right t-exact: the
morphism whose precomposite with `H^0 T(τ≤0 K_i → H^0 K_i)` is `H^0 T(τ≤0 K_i → K_i)`.
The source characterises this morphism on p. 39. By the statement there, applied to
`τ≤0 K_i`, the morphism `H^0 T(τ≤0 K_i → H^0 K_i)` is an isomorphism, so the
factorisation `fac` determines `hom`, as in the left t-exact case. The source gives that
isomorphism without a reference number; it is not proved in this library.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, (1.3.20.1)-(1.3.20.4).
Catalogue: rt-con-comparison-morphisms-between-h-n-t-exact-multifunctor-pt-coh. -/
structure RightTExactComparison (K : ∀ i, P i) where
  isTriangulatedInEachVariable : T.IsTriangulatedInEachVariable
  isRightTExact : IsRightTExactMulti tP t T
  /-- The comparison morphism `H^0 T(H^0 K_i) → H^0 T(K_i)`. -/
  hom : (t.truncGELE 0 0).obj (T.obj fun i => ((tP i).truncGELE 0 0).obj (K i)) ⟶
    (t.truncGELE 0 0).obj (T.obj K)
  fac : (t.truncGELE 0 0).map (T.map fun i => ((tP i).truncGEπ 0).app
      (((tP i).truncLE 0).obj (K i))) ≫ hom =
    (t.truncGELE 0 0).map (T.map fun i => ((tP i).truncLEι 0).app (K i))

variable {tP t T}

/-- The comparison morphisms (1.3.20.2)/(1.3.20.3): for an index tuple `(n_i)` with `Σ n_i = m`,
`H^m T(K_i) → ᵖT(H^{n_i} K_i) = H^0 T(H^0(K_i⟦n_i⟧))`, the comparison (1.3.20.1) at the tuple
`(K_i⟦n_i⟧)` preceded by `H^0` of the shift datum `T(K_i)⟦m⟧ ≅ T(K_i⟦n_i⟧)`. (Through the
datum, `ᵖT(H^{n_i} K_i)` is BBD's `H^m T((H^{n_i} K_i)[-n_i])`.)
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, (1.3.20.1)-(1.3.20.4).
Catalogue: rt-con-comparison-morphisms-between-h-n-t-exact-multifunctor-pt-coh. -/
noncomputable def LeftTExactComparison.shiftedHom {K : ∀ i, P i} (n : ι → ℤ) (m : ℤ)
    (hm : ∑ i, n i = m) (c : LeftTExactComparison tP t T (K⟦n⟧)) :
    (t.truncGELE 0 0).obj ((T.obj K)⟦m⟧) ⟶
      (t.truncGELE 0 0).obj (T.obj fun i => ((tP i).truncGELE 0 0).obj ((K i)⟦n i⟧)) :=
  (t.truncGELE 0 0).map ((T.commShiftMultiIso n m hm).inv.app K) ≫ c.hom

/-- The comparison morphisms (1.3.20.4) for general `m`: for an index tuple `(n_i)` with
`Σ n_i = m`, `ᵖT(H^{n_i} K_i) = H^0 T(H^0(K_i⟦n_i⟧)) → H^m T(K_i)`, the comparison (1.3.20.4)
with `n = 0` at the tuple `(K_i⟦n_i⟧)` followed by `H^0` of the shift datum
`T(K_i⟦n_i⟧) ≅ T(K_i)⟦m⟧`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, (1.3.20.1)-(1.3.20.4).
Catalogue: rt-con-comparison-morphisms-between-h-n-t-exact-multifunctor-pt-coh. -/
noncomputable def RightTExactComparison.shiftedHom {K : ∀ i, P i} (n : ι → ℤ) (m : ℤ)
    (hm : ∑ i, n i = m) (c : RightTExactComparison tP t T (K⟦n⟧)) :
    (t.truncGELE 0 0).obj (T.obj fun i => ((tP i).truncGELE 0 0).obj ((K i)⟦n i⟧)) ⟶
      (t.truncGELE 0 0).obj ((T.obj K)⟦m⟧) :=
  c.hom ≫ (t.truncGELE 0 0).map ((T.commShiftMultiIso n m hm).hom.app K)

end Triangulated.TStructure

end CategoryTheory
