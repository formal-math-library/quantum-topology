import Canon.Khovanov.JonesWenzlProjector.Stacking
import Canon.Lemmas.BarNatan.JonesWenzl.AboveFinite
import Mathlib.Algebra.Homology.Bifunctor

/-!
# Operations on two complexes as total complexes

An operation of two slots that is additive in each extends to formal direct sums, as a bifunctor.
The complex that it makes of two complexes of formal direct sums is the total complex, in Mathlib's
sense, of the bicomplex of its values.

## Main definitions

* `BarNatan.matBifunctor`: the extension of an operation of two slots to formal direct sums.
* `BarNatan.stackSums`: stacking of formal sums of tangles.

## Main results

* `BarNatan.nonempty_boundedAboveOperation_iso_mapBifunctor`,
  `BarNatan.nonempty_complexOperation_iso_mapBifunctor`: operations on two complexes.
* `BarNatan.nonempty_stackComplex_iso_mapBifunctor`: the tensor product of complexes of tangles.
-/

open CategoryTheory
open scoped CategoryTheory.Prod

namespace BarNatan

universe v v' u u'

/-- A pair of objects as a family with two members. -/
def pairFunctor (A : Fin 2 → Type u) [∀ i, Category.{v} (A i)] : A 0 × A 1 ⥤ ∀ i, A i :=
  Functor.pi' fun i => match i with
    | 0 => CategoryTheory.Prod.fst (A 0) (A 1)
    | 1 => CategoryTheory.Prod.snd (A 0) (A 1)

section Summands

variable {A : Type u} [Category.{v} A] [Preadditive A] {c : ComplexShape ℤ}

open Classical in
/-- The entry of the identity from the summand `s` in degree `p` to the summand `x` in any degree:
the identity if they are the same summand, and zero if not. -/
noncomputable def toSummand (K : HomologicalComplex (Mat_ A) c) (p : ℤ) (s : (K.X p).ι)
    (x : ComplexSummand K) : (K.X p).X s ⟶ (K.X x.1).X x.2 :=
  if h : (⟨p, s⟩ : Σ p : ℤ, (K.X p).ι) = ⟨x.1, x.2⟩ then
    eqToHom (congrArg (fun w : Σ p : ℤ, (K.X p).ι => (K.X w.1).X w.2) h) else 0

theorem ComplexSummand.eq_of_sigma_eq {K : HomologicalComplex (Mat_ A) c} {x y : ComplexSummand K}
    (h : (⟨x.1, x.2⟩ : Σ p : ℤ, (K.X p).ι) = ⟨y.1, y.2⟩) : x = y := by
  obtain ⟨⟨p, hp⟩, s⟩ := x
  obtain ⟨⟨q, hq⟩, t⟩ := y
  cases h
  rfl

theorem toSummand_self (K : HomologicalComplex (Mat_ A) c) {p : ℤ} (hp : ¬ Limits.IsZero (K.X p))
    (s : (K.X p).ι) : toSummand K p s ⟨⟨p, hp⟩, s⟩ = 𝟙 _ :=
  dif_pos rfl

theorem isIso_toSummand {K : HomologicalComplex (Mat_ A) c} (x : ComplexSummand K) :
    IsIso (toSummand K x.1 x.2 x) := by
  rw [show toSummand K x.1 x.2 x = 𝟙 _ from toSummand_self K x.1.2 x.2]
  infer_instance

theorem toSummand_of_ne {K : HomologicalComplex (Mat_ A) c} {p : ℤ} {s : (K.X p).ι}
    {x : ComplexSummand K} (h : (⟨p, s⟩ : Σ p : ℤ, (K.X p).ι) ≠ ⟨x.1, x.2⟩) :
    toSummand K p s x = 0 :=
  dif_neg h

theorem sum_d_comp_toSummand (K : HomologicalComplex (Mat_ A) c) {p p' : ℤ} (h : c.Rel p p')
    (s : (K.X p).ι) (y : ComplexSummand K) :
    ∑ k, K.d p p' s k ≫ toSummand K p' k y = K.d p y.1 s y.2 := by
  obtain ⟨⟨q, hq⟩, t⟩ := y
  by_cases hpq : q = p'
  · subst hpq
    rw [Finset.sum_eq_single t]
    · rw [toSummand_self K hq, Category.comp_id]
    · intro k _ hk
      rw [toSummand_of_ne, Limits.comp_zero]
      intro h'
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h'
      exact hk h'
    · simp
  · rw [K.shape p q fun h' => hpq (c.next_eq h' h)]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [toSummand_of_ne, Limits.comp_zero]
    intro h'
    exact hpq (congrArg Sigma.fst h').symm

theorem toSummand_comp_summandD {K : HomologicalComplex (Mat_ A) c} (x y : ComplexSummand K)
    {p' : ℤ} (h : c.Rel x.1 p') : toSummand K x.1 x.2 x ≫ summandD K x y =
      ∑ k, K.d x.1 p' x.2 k ≫ toSummand K p' k y := by
  rw [show toSummand K x.1 x.2 x = 𝟙 _ from toSummand_self K x.1.2 x.2, sum_d_comp_toSummand K h]
  exact Category.id_comp _

theorem toSummand_comp_summandId {K : HomologicalComplex (Mat_ A) c} (x y : ComplexSummand K) :
    toSummand K x.1 x.2 x ≫ summandId K x y =
      ∑ k, (𝟙 (K.X x.1) : Mat_.Hom _ _) x.2 k ≫ toSummand K x.1 k y := by
  rw [show toSummand K x.1 x.2 x = 𝟙 _ from toSummand_self K x.1.2 x.2,
    Finset.sum_eq_single x.2, Mat_.id_apply_self]
  · refine congrArg _ ?_
    by_cases h : x = y
    · subst h
      rw [show toSummand K x.1 x.2 x = 𝟙 _ from toSummand_self K x.1.2 x.2]
      exact dif_pos rfl
    · rw [toSummand_of_ne fun h' => h (ComplexSummand.eq_of_sigma_eq h')]
      exact dif_neg h
  · intro k _ hk
    rw [Mat_.id_apply_of_ne _ _ _ hk.symm, Limits.zero_comp]
  · simp

end Summands

section Total

variable {C : Fin 2 → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
variable {C' : Type u'} [Category.{v'} C'] [Preadditive C'] {c : ComplexShape ℤ}
variable {F : (∀ i, C i) ⥤ C'} (hF : IsSlotAdditive F)

/-- The extension of a functor of two slots to formal direct sums, as a bifunctor: two formal sums
go to the formal sum of the values at all pairs of a summand of the one and a summand of the
other. -/
noncomputable def matBifunctor : Mat_ (C 0) ⥤ Mat_ (C 1) ⥤ Mat_ C' :=
  Functor.curry.obj (pairFunctor (fun i => Mat_ (C i)) ⋙ matFunctor F hF)

instance : (matBifunctor hF).PreservesZeroMorphisms where
  map_zero _ _ := NatTrans.ext (funext fun _ =>
    (isSlotAdditive_matFunctor hF).map_eq_zero _ 0 rfl)

instance (M : Mat_ (C 0)) : ((matBifunctor hF).obj M).PreservesZeroMorphisms where
  map_zero _ _ := (isSlotAdditive_matFunctor hF).map_eq_zero _ 1 rfl

variable (Ω : ∀ i, HomologicalComplex (Mat_ (C i)) c) (hΩ : ∀ i, boundedAbove (Ω i))

/-- The inclusion of the values at the chain objects of the degrees `p` and `q` into the chain
object of total degree `r`. -/
noncomputable def pairInclusion (p q r : ℤ) :
    ((matBifunctor hF).obj ((Ω 0).X p)).obj ((Ω 1).X q) ⟶ aboveObj F Ω hΩ r :=
  fun j x => F.map (fun i => match i with
    | 0 => toSummand (Ω 0) p (j 0) (x.1 0)
    | 1 => toSummand (Ω 1) q (j 1) (x.1 1))

variable {Ω}

/-- The two summands of a choice, as a summand of the values at their chain objects. -/
def splitIndex {r : ℤ} (x : AboveIndex Ω r) :
    (((matBifunctor hF).obj ((Ω 0).X (x.1 0).1)).obj ((Ω 1).X (x.1 1).1)).ι :=
  fun i => match i with
    | 0 => (x.1 0).2
    | 1 => (x.1 1).2

theorem isIso_pairInclusion_apply {r : ℤ} (x : AboveIndex Ω r) :
    IsIso (pairInclusion hF Ω hΩ (x.1 0).1 (x.1 1).1 r (splitIndex hF x) x) := by
  refine @Functor.map_isIso _ _ _ _ _ _ F _ ((isIso_pi_iff _).2 fun i => ?_)
  match i with
  | 0 => exact isIso_toSummand (x.1 0)
  | 1 => exact isIso_toSummand (x.1 1)

theorem pairInclusion_comp_apply {r : ℤ} {Z : Mat_ C'} (m : aboveObj F Ω hΩ r ⟶ Z)
    (x : AboveIndex Ω r) (z : Z.ι) :
    (pairInclusion hF Ω hΩ (x.1 0).1 (x.1 1).1 r ≫ m) (splitIndex hF x) z =
      pairInclusion hF Ω hΩ (x.1 0).1 (x.1 1).1 r (splitIndex hF x) x ≫ m x z := by
  refine (Finset.sum_eq_single (ι := (aboveObj F Ω hΩ r).ι) x (fun y _ hy => ?_)
    fun h => absurd (Finset.mem_univ _) h)
  obtain ⟨i, hi⟩ : ∃ i, x.1 i ≠ y.1 i := by
    by_contra h
    push Not at h
    exact hy (Subtype.ext (funext h)).symm
  have h0 : pairInclusion hF Ω hΩ (x.1 0).1 (x.1 1).1 r (splitIndex hF x) y = 0 := by
    refine hF.map_eq_zero _ i ?_
    match i with
    | 0 => exact toSummand_of_ne fun h => hi (ComplexSummand.eq_of_sigma_eq h)
    | 1 => exact toSummand_of_ne fun h => hi (ComplexSummand.eq_of_sigma_eq h)
  rw [h0, Limits.zero_comp]

theorem isZero_matBifunctor_left {M : Mat_ (C 0)} (h : Limits.IsZero M) (N : Mat_ (C 1)) :
    Limits.IsZero (((matBifunctor hF).obj M).obj N) :=
  ((matBifunctor hF).map_isZero h).obj N

theorem isZero_matBifunctor_right (M : Mat_ (C 0)) {N : Mat_ (C 1)} (h : Limits.IsZero N) :
    Limits.IsZero (((matBifunctor hF).obj M).obj N) :=
  ((matBifunctor hF).obj M).map_isZero h

/-- A property of the summands of a part holds for all of them if it holds for the choices of
summands, unless the part is zero. -/
theorem isZero_or_forall_splitIndex {p q r : ℤ} (hr : p + q = r)
    {P : ∀ p q : ℤ, (((matBifunctor hF).obj ((Ω 0).X p)).obj ((Ω 1).X q)).ι → Prop}
    (hP : ∀ x : AboveIndex Ω r, P (x.1 0).1 (x.1 1).1 (splitIndex hF x)) :
    Limits.IsZero (((matBifunctor hF).obj ((Ω 0).X p)).obj ((Ω 1).X q)) ∨ ∀ j, P p q j := by
  by_cases hp : Limits.IsZero ((Ω 0).X p)
  · exact Or.inl (isZero_matBifunctor_left hF hp _)
  by_cases hq : Limits.IsZero ((Ω 1).X q)
  · exact Or.inl (isZero_matBifunctor_right hF _ hq)
  refine Or.inr fun j => ?_
  let y : ∀ i, ComplexSummand (Ω i) := fun i => match i with
    | 0 => ⟨⟨p, hp⟩, j 0⟩
    | 1 => ⟨⟨q, hq⟩, j 1⟩
  have hy := hP ⟨y, (Fin.sum_univ_two _).trans hr⟩
  rwa [show splitIndex hF (⟨y, (Fin.sum_univ_two _).trans hr⟩ : AboveIndex Ω r) = j from
    funext fun i => match i with
      | 0 => rfl
      | 1 => rfl] at hy

/-- Two maps out of the chain object that agree on all its parts agree. -/
theorem aboveObj_hom_ext {r : ℤ} {Z : Mat_ C'} {m m' : aboveObj F Ω hΩ r ⟶ Z}
    (h : ∀ p q, p + q = r → pairInclusion hF Ω hΩ p q r ≫ m = pairInclusion hF Ω hΩ p q r ≫ m') :
    m = m' := by
  ext x z
  have hx : ((x.1 0).1 : ℤ) + (x.1 1).1 = r := (Fin.sum_univ_two _).symm.trans x.2
  have := isIso_pairInclusion_apply hF hΩ x
  exact (cancel_epi _).1 ((pairInclusion_comp_apply hF hΩ m x z).symm.trans
    ((congrFun (congrFun (h _ _ hx) (splitIndex hF x)) z).trans
      (pairInclusion_comp_apply hF hΩ m' x z)))

/-- Maps on the parts are put together to a map on the chain object. -/
theorem exists_forall_pairInclusion_comp {r : ℤ} {Z : Mat_ C'}
    (φ : ∀ p q, p + q = r → (((matBifunctor hF).obj ((Ω 0).X p)).obj ((Ω 1).X q) ⟶ Z)) :
    ∃ m : aboveObj F Ω hΩ r ⟶ Z, ∀ p q (h : p + q = r),
      pairInclusion hF Ω hΩ p q r ≫ m = φ p q h := by
  have hx (x : AboveIndex Ω r) : ((x.1 0).1 : ℤ) + (x.1 1).1 = r :=
    (Fin.sum_univ_two _).symm.trans x.2
  have hi (x : AboveIndex Ω r) := isIso_pairInclusion_apply hF hΩ x
  let m : aboveObj F Ω hΩ r ⟶ Z := fun (x : AboveIndex Ω r) z =>
    inv (pairInclusion hF Ω hΩ (x.1 0).1 (x.1 1).1 r (splitIndex hF x) x) ≫
      φ _ _ (hx x) (splitIndex hF x) z
  refine ⟨m, fun p q h => ?_⟩
  obtain h0 | h0 := isZero_or_forall_splitIndex hF h (P := fun p q j => ∀ z (h : p + q = r),
    (pairInclusion hF Ω hΩ p q r ≫ m) j z = φ p q h j z)
    (fun x z h => (pairInclusion_comp_apply hF hΩ m x z).trans (IsIso.hom_inv_id_assoc _ _))
  · exact h0.eq_of_src _ _
  · exact Mat_.hom_ext _ _ fun j z => h0 j z h

variable (Ω) in
/-- The chain object as a cofan. -/
noncomputable def aboveCofan [c.TensorSigns] (r : ℤ) :
    ((((matBifunctor hF).mapBifunctorHomologicalComplex c c).obj (Ω 0)).obj
      (Ω 1)).toGradedObject.CofanMapObjFun (ComplexShape.π c c c) r :=
  GradedObject.CofanMapObjFun.mk _ _ r (aboveObj F Ω hΩ r) fun pq _ =>
    pairInclusion hF Ω hΩ pq.1 pq.2 r

/-- The chain object of total degree `r` is the coproduct of its parts. -/
noncomputable def isColimitAboveCofan [c.TensorSigns] (r : ℤ) :
    Limits.IsColimit (aboveCofan hF Ω hΩ r) :=
  Limits.Cofan.IsColimit.mk _
    (fun s => (exists_forall_pairInclusion_comp hF hΩ fun p q h => s.inj ⟨(p, q), h⟩).choose)
    (fun s i => (exists_forall_pairInclusion_comp hF hΩ fun p q h =>
      s.inj ⟨(p, q), h⟩).choose_spec _ _ i.2)
    fun s _ h => aboveObj_hom_ext hF hΩ fun p q hpq => (h ⟨(p, q), hpq⟩).trans
      ((exists_forall_pairInclusion_comp hF hΩ fun p q h =>
        s.inj ⟨(p, q), h⟩).choose_spec _ _ hpq).symm

include hΩ in
/-- Complexes bounded above have a total complex. -/
theorem hasMapBifunctor [c.TensorSigns] :
    HomologicalComplex.HasMapBifunctor (Ω 0) (Ω 1) (matBifunctor hF) c :=
  GradedObject.CofanMapObjFun.hasMap _ _ _ (isColimitAboveCofan hF hΩ)

/-- The entries of a family of matrices followed by the inclusion of a part. -/
theorem matMap_comp_pairInclusion_apply {M : ∀ i, Mat_ (C i)} {p q r : ℤ}
    (u : M ⟶ (pairFunctor fun i => Mat_ (C i)).obj ((Ω 0).X p, (Ω 1).X q))
    (j : ∀ i, (M i).ι) (y : AboveIndex Ω r) :
    ((matFunctor F hF).map u ≫ pairInclusion hF Ω hΩ p q r) j y =
      F.map (X := fun i => (M i).X (j i)) (Y := fun i => ((Ω i).X (y.1 i).1).X (y.1 i).2)
        (fun i => match i with
          | 0 => ∑ k, u 0 (j 0) k ≫ toSummand (Ω 0) p k (y.1 0)
          | 1 => ∑ k, u 1 (j 1) k ≫ toSummand (Ω 1) q k (y.1 1)) := by
  let P := (pairFunctor fun i => Mat_ (C i)).obj ((Ω 0).X p, (Ω 1).X q)
  let e : ∀ i (k : (P i).ι), (P i).X k ⟶ ((Ω i).X (y.1 i).1).X (y.1 i).2 := fun i => match i with
    | 0 => fun k => toSummand (Ω 0) p k (y.1 0)
    | 1 => fun k => toSummand (Ω 1) q k (y.1 1)
  have h1 := hF.map_sum (X := fun i => (M i).X (j i))
    (Y := fun i => ((Ω i).X (y.1 i).1).X (y.1 i).2) fun i k => u i (j i) k ≫ e i k
  refine Eq.trans ?_ (h1.symm.trans (congrArg F.map (funext fun i => ?_)))
  · refine Finset.sum_congr rfl fun k _ => (F.map_comp _ _).symm.trans
      (congrArg F.map (funext fun i => ?_))
    match i with
    | 0 => rfl
    | 1 => rfl
  · match i with
    | 0 => rfl
    | 1 => rfl

theorem pairInclusion_comp_aboveD_apply {p' q' r s : ℤ} (x : AboveIndex Ω r)
    (y : AboveIndex Ω s) (hp : c.Rel (x.1 0).1 p') (hq : c.Rel (x.1 1).1 q') :
    (pairInclusion hF Ω hΩ (x.1 0).1 (x.1 1).1 r ≫ aboveD F Ω hΩ r s) (splitIndex hF x) y =
      (((matBifunctor hF).map ((Ω 0).d (x.1 0).1 p')).app ((Ω 1).X (x.1 1).1) ≫
        pairInclusion hF Ω hΩ p' (x.1 1).1 s) (splitIndex hF x) y +
        ((x.1 0).1 : ℤ).negOnePow • (((matBifunctor hF).obj ((Ω 0).X (x.1 0).1)).map
          ((Ω 1).d (x.1 1).1 q') ≫ pairInclusion hF Ω hΩ (x.1 0).1 q' s) (splitIndex hF x) y := by
  have h1 := matMap_comp_pairInclusion_apply hF hΩ (r := s) (q := (x.1 1).1)
    (M := (pairFunctor fun i => Mat_ (C i)).obj ((Ω 0).X (x.1 0).1, (Ω 1).X (x.1 1).1))
    ((pairFunctor fun i => Mat_ (C i)).map ((Ω 0).d (x.1 0).1 p' ×ₘ 𝟙 _)) (splitIndex hF x) y
  have h2 := matMap_comp_pairInclusion_apply hF hΩ (r := s) (p := (x.1 0).1)
    (M := (pairFunctor fun i => Mat_ (C i)).obj ((Ω 0).X (x.1 0).1, (Ω 1).X (x.1 1).1))
    ((pairFunctor fun i => Mat_ (C i)).map (𝟙 _ ×ₘ (Ω 1).d (x.1 1).1 q')) (splitIndex hF x) y
  refine ((pairInclusion_comp_apply hF hΩ (aboveD F Ω hΩ r s) x y).trans ?_).trans
    (congrArg₂ (fun f g => f + ((x.1 0).1 : ℤ).negOnePow • g) h1.symm h2.symm)
  change _ ≫ aboveEntry F Ω x.1 y.1 = _
  have s0 : operationSign (fun l => ((x.1 l).1 : ℤ)) 0 = 1 := by
    simp [operationSign]
  have s1 : operationSign (fun l => ((x.1 l).1 : ℤ)) 1 = (((x.1 0).1 : ℤ).negOnePow : ℤ) := by
    rw [operationSign, show (Finset.univ.filter (· < (1 : Fin 2))) = {0} from rfl,
      Finset.sum_singleton, neg_one_pow_natAbs]
  rw [aboveEntry, Fin.sum_univ_two, s0, s1, one_smul]
  refine (Preadditive.comp_add _ _ _ _ _ _).trans (congrArg₂ (· + ·) ?_
    ((Preadditive.comp_zsmul _ _ _).trans (congrArg _ ?_)))
  · refine (F.map_comp _ _).symm.trans (congrArg F.map (funext fun i => ?_))
    match i with
    | 0 => exact toSummand_comp_summandD (x.1 0) (y.1 0) hp
    | 1 => exact toSummand_comp_summandId (x.1 1) (y.1 1)
  · refine (F.map_comp _ _).symm.trans (congrArg F.map (funext fun i => ?_))
    match i with
    | 0 => exact toSummand_comp_summandId (x.1 0) (y.1 0)
    | 1 => exact toSummand_comp_summandD (x.1 1) (y.1 1) hq

/-- The differential on a part: that of the first factor, and with the sign of the degree there
that of the second. -/
theorem pairInclusion_comp_aboveD {p p' q q' r : ℤ} (hp : c.Rel p p') (hq : c.Rel q q')
    (hr : p + q = r) (s : ℤ) :
    pairInclusion hF Ω hΩ p q r ≫ aboveD F Ω hΩ r s =
      ((matBifunctor hF).map ((Ω 0).d p p')).app ((Ω 1).X q) ≫ pairInclusion hF Ω hΩ p' q s +
        p.negOnePow • ((matBifunctor hF).obj ((Ω 0).X p)).map ((Ω 1).d q q') ≫
          pairInclusion hF Ω hΩ p q' s := by
  obtain h0 | h0 := isZero_or_forall_splitIndex hF hr (P := fun p q j => ∀ p' q' y, c.Rel p p' →
    c.Rel q q' → (pairInclusion hF Ω hΩ p q r ≫ aboveD F Ω hΩ r s) j y =
      (((matBifunctor hF).map ((Ω 0).d p p')).app ((Ω 1).X q) ≫ pairInclusion hF Ω hΩ p' q s) j y +
        p.negOnePow • (((matBifunctor hF).obj ((Ω 0).X p)).map ((Ω 1).d q q') ≫
          pairInclusion hF Ω hΩ p q' s) j y)
    fun x _ _ y hp hq => pairInclusion_comp_aboveD_apply hF hΩ x y hp hq
  · exact h0.eq_of_src _ _
  · exact Mat_.hom_ext _ _ fun j z => h0 j _ _ z hp hq

/-- For differentials that step by one the signs of a total complex are `(-1) ^ p`. -/
theorem StepsByOne.tensorSign_eq [c.TensorSigns] (hc : StepsByOne c) (p : ℤ) :
    c.ε p = p.negOnePow := by
  have h1 : c.ε 1 = -1 := by
    rcases hc with rfl | rfl
    · rw [ComplexShape.ε_succ _ (p := 0) (q := 1) (by simp), ComplexShape.ε_zero]
    · have h := ComplexShape.ε_succ (ComplexShape.down ℤ) (p := 1) (q := 0) (by simp)
      rw [ComplexShape.ε_zero] at h
      rw [h, neg_neg]
  have hs (n : ℤ) : c.ε (n + 1) = -c.ε n := by rw [ComplexShape.ε_add, h1, mul_neg_one]
  induction p using Int.induction_on with
  | zero => simp
  | succ n ih => rw [hs, ih, Int.negOnePow_succ]
  | pred n ih =>
    rw [← neg_inj, ← hs, sub_add_cancel, ih, Int.negOnePow_sub, Int.negOnePow_one, mul_neg_one,
      neg_neg]

/-- **The operation of two complexes bounded above is the total complex** of the bicomplex of the
values at their chain objects. -/
theorem nonempty_boundedAboveOperation_iso_mapBifunctor [c.TensorSigns] (hc : StepsByOne c) :
    ∃ _ : HomologicalComplex.HasMapBifunctor (Ω 0) (Ω 1) (matBifunctor hF) c,
      Nonempty (boundedAboveOperation F hF hc Ω hΩ ≅
        HomologicalComplex.mapBifunctor (Ω 0) (Ω 1) (matBifunctor hF) c) := by
  have := hasMapBifunctor hF hΩ
  let T := HomologicalComplex.mapBifunctor (Ω 0) (Ω 1) (matBifunctor hF) c
  let φ (r : ℤ) : aboveObj F Ω hΩ r ≅ T.X r :=
    GradedObject.CofanMapObjFun.iso (isColimitAboveCofan hF hΩ r)
  have hφ (p q r) (h : p + q = r) : pairInclusion hF Ω hΩ p q r ≫ (φ r).hom =
      HomologicalComplex.ιMapBifunctor (Ω 0) (Ω 1) (matBifunctor hF) c p q r h :=
    GradedObject.CofanMapObjFun.inj_iso_hom (isColimitAboveCofan hF hΩ r) (p, q) h
  have hn (p : ℤ) : ∃ p', c.Rel p p' := by
    rcases hc with rfl | rfl
    · exact ⟨p + 1, rfl⟩
    · exact ⟨p - 1, sub_add_cancel p 1⟩
  have comm (r s : ℤ) (hrs : c.Rel r s) : (φ r).hom ≫ T.d r s = aboveD F Ω hΩ r s ≫ (φ s).hom := by
    refine aboveObj_hom_ext hF hΩ fun p q hpq => ?_
    subst hpq
    obtain ⟨⟨p', hp⟩, ⟨q', hq⟩⟩ := hn p, hn q
    have hp' : p' + q = s := c.next_eq (c.rel_add hp q) hrs
    have hq' : p + q' = s := c.next_eq (c.add_rel p hq) hrs
    rw [← Category.assoc, hφ _ _ _ rfl, ← Category.assoc,
      pairInclusion_comp_aboveD hF hΩ hp hq rfl, HomologicalComplex.mapBifunctor.d_eq,
      Preadditive.comp_add, HomologicalComplex.mapBifunctor.ι_D₁,
      HomologicalComplex.mapBifunctor.ι_D₂,
      HomologicalComplex.mapBifunctor.d₁_eq _ _ _ _ hp _ _ hp',
      HomologicalComplex.mapBifunctor.d₂_eq _ _ _ _ _ hq _ hq', Preadditive.add_comp,
      Linear.units_smul_comp, Category.assoc, Category.assoc, hφ _ _ _ hp', hφ _ _ _ hq',
      show ComplexShape.ε₁ c c c (p, q) = 1 from rfl, one_smul,
      show ComplexShape.ε₂ c c c (p, q) = p.negOnePow from hc.tensorSign_eq p]
  refine ⟨this, ⟨HomologicalComplex.Hom.isoOfComponents φ fun r s hrs => (comm r s hrs).trans
    (congrArg (· ≫ (φ s).hom) (if_pos hrs).symm)⟩⟩

/-- **The operation of two formal complexes is the total complex** of the bicomplex of the values at
their chain objects. -/
theorem nonempty_complexOperation_iso_mapBifunctor (K : ∀ i, Kom (Mat_ (C i))) :
    ∃ _ : HomologicalComplex.HasMapBifunctor (K 0).obj (K 1).obj (matBifunctor hF) (.up ℤ),
      Nonempty ((complexOperation F K).obj ≅
        HomologicalComplex.mapBifunctor (K 0).obj (K 1).obj (matBifunctor hF) (.up ℤ)) := by
  have hK (i) : boundedAbove (K i).obj := by
    obtain ⟨a, b, h⟩ := (K i).property
    exact ⟨b, fun p hp => h p (Or.inr hp)⟩
  obtain ⟨h, ⟨e⟩⟩ := nonempty_boundedAboveOperation_iso_mapBifunctor hF hK (Or.inl rfl)
  exact ⟨h, (nonempty_boundedAboveOperation_iso_complexOperation hF K hK).map fun f => f.symm ≪≫ e⟩

end Total

section Stacking

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ} {a b c : ℕ}

variable (R a b c) in
/-- Stacking of formal sums of tangles, the first on top of the second. -/
noncomputable def stackSums : Mat_ (ShiftedDotted R (b + c)) ⥤ Mat_ (ShiftedDotted R (a + b)) ⥤
    Mat_ (ShiftedDotted R (a + c)) :=
  matBifunctor (isSlotAdditive_stackOp (R := R) (a := a) (b := b) (c := c))

instance : (stackSums R a b c).PreservesZeroMorphisms :=
  inferInstanceAs (matBifunctor isSlotAdditive_stackOp).PreservesZeroMorphisms

instance (M : Mat_ (ShiftedDotted R (b + c))) :
    ((stackSums R a b c).obj M).PreservesZeroMorphisms where
  map_zero _ _ := (isSlotAdditive_matFunctor isSlotAdditive_stackOp).map_eq_zero _ 1 rfl

/-- **The tensor product of complexes of tangles is the total complex** of the bicomplex of stacked
tangles. -/
theorem nonempty_stackComplex_iso_mapBifunctor [sh.TensorSigns] (hc : StepsByOne sh)
    (X : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh)
    (Y : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh) (hX : boundedAbove X)
    (hY : boundedAbove Y) :
    ∃ _ : HomologicalComplex.HasMapBifunctor X Y (stackSums R a b c) sh,
      Nonempty (stackComplex hc X Y hX hY ≅
        HomologicalComplex.mapBifunctor X Y (stackSums R a b c) sh) :=
  nonempty_boundedAboveOperation_iso_mapBifunctor isSlotAdditive_stackOp
    (boundedAbove_stackFamily hX hY) hc

end Stacking

end BarNatan
