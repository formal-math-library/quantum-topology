/-
The algebra of planes in coherent data from standard readings of data on families of planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.PlanesFrames
import Canon.Bridge.Proofs.FactorizationHomology.IntervalModule.StandardPlanes

/-!
# Standard readings of data on planes

* `PlanesPseudo.composite`, `PlanesPseudo.SameCell`: identifications at composites, and equality
  of identifications at equal morphisms.
* `PlanesPseudo.StandardReadings`: the values of data on families of planes at the standard
  morphisms identified with the tensor product, the unit and their selections, with the laws.
* `StandardReadings.planeMul`, `isAlgebra_planeMul`, `isBalanced_planeMul`: coherent data that
  agree with such data on planes have the algebra of planes and its two turns.
-/

universe w

open CategoryTheory MonoidalCategory InfinityCat OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam Disk2Op

variable {k : Type w} [CommRing k] {A : Pr.{w, w, w+1} k}

theorem planesZero_cats : (![] : Fin 0 → Pr.{w, w, w+1} k) = fun _ => A :=
  funext fun i => i.elim0

theorem planesTwo_cats : (![A, A] : Fin 2 → Pr.{w, w, w+1} k) = fun _ => A :=
  funext fun i => by fin_cases i <;> rfl

theorem planesThree_cats : (![A, A, A] : Fin 3 → Pr.{w, w, w+1} k) = fun _ => A :=
  funext fun i => by fin_cases i <;> rfl

/-- The selection of the first two of three copies. -/
abbrev firstTwoCats (A : Pr.{w, w, w+1} k) : triple A A A ⟶ pair A A :=
  selectCats (X := triple A A A) (Y := pair A A) (FamPseudo.twoIndex 0 1) ![0, 1]
    (fun l => by fin_cases l <;> rfl) FamPseudo.twoIndex_inj fun l => by fin_cases l <;> rfl

/-- The selection of the last two of three copies. -/
abbrev lastTwoCats (A : Pr.{w, w, w+1} k) : triple A A A ⟶ pair A A :=
  selectCats (X := triple A A A) (Y := pair A A) (FamPseudo.twoIndex 1 2) ![1, 2]
    (fun l => by fin_cases l <;> rfl) FamPseudo.twoIndex_inj fun l => by fin_cases l <;> rfl

/-- The selection of no copy. -/
abbrev dropCats (A : Pr.{w, w, w+1} k) : single A ⟶ empty k :=
  selectCats (X := single A) (Y := empty k) (fun _ => none) (fun j => j.elim0) (fun j => j.elim0)
    (fun _ _ j => j.elim0) fun j => j.elim0

/-- The selection of the first two of three planes. -/
abbrev firstTwoHom : planes.{w + 1} 3 ⟶ planes.{w + 1} 2 :=
  selectHom (X := planes.{w + 1} 3) (Y := planes.{w + 1} 2) (FamPseudo.twoIndex 0 1)
    (fun _ _ _ => rfl) FamPseudo.twoIndex_inj

/-- The selection of the last two of three planes. -/
abbrev lastTwoHom : planes.{w + 1} 3 ⟶ planes.{w + 1} 2 :=
  selectHom (X := planes.{w + 1} 3) (Y := planes.{w + 1} 2) (FamPseudo.twoIndex 1 2)
    (fun _ _ _ => rfl) FamPseudo.twoIndex_inj

/-- The selection of no plane. -/
abbrev dropPlaneHom : planes.{w + 1} 1 ⟶ planes.{w + 1} 0 :=
  selectHom (X := planes.{w + 1} 1) (Y := planes.{w + 1} 0) (fun _ => none)
    (fun _ j => j.elim0) fun _ _ j => j.elim0

namespace PlanesPseudo

variable (Vp : PlanesPseudo A) {l m n : ℕ}

/-- The identification at a composite given by identifications at the two morphisms. -/
abbrev composite {f : planes.{w + 1} l ⟶ planes.{w + 1} m}
    {g : planes.{w + 1} m ⟶ planes.{w + 1} n} {R : planesPower A l ⟶ planesPower A m}
    {S : planesPower A m ⟶ planesPower A n} (a : (Vp.val l m).obj ⟨f⟩ ⟶ R)
    (b : (Vp.val m n).obj ⟨g⟩ ⟶ S) : (Vp.val l n).obj ⟨f ≫ g⟩ ⟶ R ≫ S :=
  Vp.comp f g (f ≫ g) rfl ≫ hcomp a b

/-- Two identifications at equal morphisms with equal values are the same. -/
def SameCell {f f' : planes.{w + 1} m ⟶ planes.{w + 1} n}
    {R R' : planesPower A m ⟶ planesPower A n} (a : (Vp.val m n).obj ⟨f⟩ ⟶ R)
    (a' : (Vp.val m n).obj ⟨f'⟩ ⟶ R') : Prop :=
  ∃ (e : f = f') (h : R = R'), a ≫ eqToHom h =
    eqToHom (congrArg (fun t : planes.{w + 1} m ⟶ planes.{w + 1} n => (Vp.val m n).obj ⟨t⟩) e) ≫
      a'

variable [MonoidalCategory A.carrier] [BraidedCategory A.carrier]

/-- The values at the standard morphisms of planes identified with the tensor product, the unit
and their selections, with the laws of an algebra and its two turns. -/
structure StandardReadings (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))
    (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier)
    (pick : ∀ (n : ℕ) (j : Fin n), (Vp.val n 1).obj ⟨inertHom (planes.{w + 1} n) j⟩ ⟶
      Hom.proj (planesPower A n) j) where
  /-- The multiplication. -/
  mul : (Vp.val 2 1).obj ⟨mulMap.toHom⟩ ⟶ castPower planesTwo_cats rfl (tensorHom A hA)
  /-- The unit. -/
  unit : (Vp.val 0 1).obj ⟨unitMap.toHom⟩ ⟶ castPower planesZero_cats rfl (unitHom A)
  /-- The first two of three planes. -/
  first : (Vp.val 3 2).obj ⟨firstTwoHom⟩ ⟶
    castPower planesThree_cats planesTwo_cats (firstTwoCats A)
  /-- The last two of three planes. -/
  last : (Vp.val 3 2).obj ⟨lastTwoHom⟩ ⟶
    castPower planesThree_cats planesTwo_cats (lastTwoCats A)
  /-- No plane. -/
  drop : (Vp.val 1 0).obj ⟨dropPlaneHom⟩ ⟶ castPower rfl planesZero_cats (dropCats A)
  /-- The multiplication of the first two of three planes. -/
  mulLeft : (Vp.val 3 2).obj ⟨mulLeftMap.toHom⟩ ⟶
    castPower planesThree_cats planesTwo_cats (tensorLeftHom A hA)
  /-- The multiplication of the last two of three planes. -/
  mulRight : (Vp.val 3 2).obj ⟨mulRightMap.toHom⟩ ⟶
    castPower planesThree_cats planesTwo_cats (tensorRightHom A hA)
  /-- The unit on the left. -/
  unitLeft : (Vp.val 1 2).obj ⟨unitLeftMap.toHom⟩ ⟶
    castPower rfl planesTwo_cats (unitLeftHom A)
  /-- The unit on the right. -/
  unitRight : (Vp.val 1 2).obj ⟨unitRightMap.toHom⟩ ⟶
    castPower rfl planesTwo_cats (unitRightHom A)
  /-- The exchange. -/
  swap : (Vp.val 2 2).obj ⟨swapMap.toHom⟩ ⟶
    castPower planesTwo_cats planesTwo_cats (Hom.swap A A)
  first_zero : Vp.SameCell (Vp.composite first (pick 2 0)) (pick 3 0)
  first_one : Vp.SameCell (Vp.composite first (pick 2 1)) (pick 3 1)
  last_zero : Vp.SameCell (Vp.composite last (pick 2 0)) (pick 3 1)
  last_one : Vp.SameCell (Vp.composite last (pick 2 1)) (pick 3 2)
  mulLeft_zero : Vp.SameCell (Vp.composite mulLeft (pick 2 0)) (Vp.composite first mul)
  mulLeft_one : Vp.SameCell (Vp.composite mulLeft (pick 2 1)) (pick 3 2)
  mulRight_zero : Vp.SameCell (Vp.composite mulRight (pick 2 0)) (pick 3 0)
  mulRight_one : Vp.SameCell (Vp.composite mulRight (pick 2 1)) (Vp.composite last mul)
  unitLeft_zero : Vp.SameCell (Vp.composite unitLeft (pick 2 0)) (Vp.composite drop unit)
  unitLeft_one : Vp.SameCell (Vp.composite unitLeft (pick 2 1)) (Vp.unit 1)
  unitRight_zero : Vp.SameCell (Vp.composite unitRight (pick 2 0)) (Vp.unit 1)
  unitRight_one : Vp.SameCell (Vp.composite unitRight (pick 2 1)) (Vp.composite drop unit)
  swap_zero : Vp.SameCell (Vp.composite swap (pick 2 0)) (pick 2 1)
  swap_one : Vp.SameCell (Vp.composite swap (pick 2 1)) (pick 2 0)
  assoc : (Vp.val 3 1).map (X := ⟨mulLeftMap.toHom ≫ mulMap.toHom⟩)
      (Y := ⟨mulRightMap.toHom ≫ mulMap.toHom⟩) (Path.Homotopic.Quotient.mk planesAssocPath) ≫
      Vp.composite mulRight mul ≫ eqToHom (castPower_comp ..).symm =
    (Vp.composite mulLeft mul ≫ eqToHom (castPower_comp ..).symm) ≫
      castCell planesThree_cats rfl (associatorCell A hA)
  leftUnit : (Vp.val 1 1).map (X := ⟨𝟙 _⟩)
      (Y := ⟨unitLeftMap.toHom ≫ mulMap.toHom⟩) (Path.Homotopic.Quotient.mk planesLeftUnitPath) ≫
      Vp.composite unitLeft mul ≫ eqToHom (castPower_comp ..).symm =
    (Vp.unit 1 ≫ eqToHom (castPower_id rfl).symm) ≫
      castCell rfl rfl (Groupoid.inv (leftUnitorCell A hA))
  rightUnit : (Vp.val 1 1).map (X := ⟨𝟙 _⟩)
      (Y := ⟨unitRightMap.toHom ≫ mulMap.toHom⟩) (Path.Homotopic.Quotient.mk planesRightUnitPath) ≫
      Vp.composite unitRight mul ≫ eqToHom (castPower_comp ..).symm =
    (Vp.unit 1 ≫ eqToHom (castPower_id rfl).symm) ≫
      castCell rfl rfl (Groupoid.inv (rightUnitorCell A hA))
  braid : (Vp.val 2 1).map (X := ⟨mulMap.toHom⟩)
      (Y := ⟨swapMap.toHom ≫ mulMap.toHom⟩) (Path.Homotopic.Quotient.mk planesHalfTurnPath) ≫
      Vp.composite swap mul ≫ eqToHom (castPower_comp ..).symm =
    mul ≫ castCell planesTwo_cats rfl (braidingCell A hA)
  twist : (Vp.val 1 1).map (X := ⟨𝟙 _⟩) (Y := ⟨𝟙 _⟩)
      (Path.Homotopic.Quotient.mk planesFullTurnPath) ≫
      Vp.unit 1 ≫ eqToHom (castPower_id rfl).symm =
    (Vp.unit 1 ≫ eqToHom (castPower_id rfl).symm) ≫ castCell rfl rfl (twistCell A θ)

end PlanesPseudo

namespace FamPseudo

variable {P : Surface.{w + 1} false → Prop}
  {W : FamPseudo k (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) P}
  {Vp : PlanesPseudo A} {hA : W.HasValue (Surface.plane.{w + 1} false) A}

namespace PlanesAgreement

variable (K : W.PlanesAgreement Vp hA) {l m n : ℕ} {b : Fin l → Pr.{w, w, w+1} k}
  {c : Fin m → Pr.{w, w, w+1} k} {d : Fin n → Pr.{w, w, w+1} k}

/-- Readings whose identifications are the same are equal. -/
theorem readingOf_eq_of_sameCell (hc : c = fun _ => A) (hd : d = fun _ => A)
    {f f' : planes.{w + 1} m ⟶ planes.{w + 1} n}
    {R R' : PrOp.Fam.of c ⟶ PrOp.Fam.of d} {a : (Vp.val m n).obj ⟨f⟩ ⟶ castPower hc hd R}
    {a' : (Vp.val m n).obj ⟨f'⟩ ⟶ castPower hc hd R'} (h : Vp.SameCell a a') :
    K.readingOf hc hd f R a = K.readingOf hc hd f' R' a' := by
  subst hc hd
  obtain ⟨e, h', ha⟩ := h
  exact K.readingOf_congr rfl rfl e h' ha

theorem sameCell_eqToHom {f f' : planes.{w + 1} m ⟶ planes.{w + 1} n}
    {R R' S S' : planesPower A m ⟶ planesPower A n} {a : (Vp.val m n).obj ⟨f⟩ ⟶ R}
    {a' : (Vp.val m n).obj ⟨f'⟩ ⟶ R'} (h : Vp.SameCell a a') (e : R = S) (e' : R' = S') :
    Vp.SameCell (a ≫ eqToHom e) (a' ≫ eqToHom e') := by
  subst e e'
  simpa using h

variable {ι : W.InertIso}
  {pick : ∀ (n : ℕ) (j : Fin n), (Vp.val n 1).obj ⟨inertHom (planes.{w + 1} n) j⟩ ⟶
    Hom.proj (planesPower A n) j} (hK : K.IsInert ι pick)

include hK in
/-- A reading followed by a projection. -/
theorem readingOf_comp_proj (hc : c = fun _ => A) (hd : d = fun _ => A) (j : Fin n)
    (hj : (fun _ : Fin 1 => d j) = fun _ => A) (f : planes.{w + 1} m ⟶ planes.{w + 1} n)
    (R : PrOp.Fam.of c ⟶ PrOp.Fam.of d) (a : (Vp.val m n).obj ⟨f⟩ ⟶ castPower hc hd R) :
    K.readingOf hc hd f R a ≫ Reading.proj ι (Frame.planesWith hA hd) j =
      K.readingOf hc hj (f ≫ inertHom (planes.{w + 1} n) j) (R ≫ Hom.proj (PrOp.Fam.of d) j)
        (Vp.composite a (pick n j) ≫
          eqToHom (by rw [castPower_comp hc hd hj, castPower_proj])) := by
  subst hc hd
  rw [K.proj_planesWith hK rfl j rfl]
  refine (K.readingOf_comp rfl rfl rfl f _ R _ a _).trans ?_
  exact congrArg (K.readingOf rfl rfl _ _)
    ((congrArg (_ ≫ ·) (congrArg (fun t => hcomp a t ≫ _) (Category.comp_id (pick n j)))).trans
      (Category.assoc _ _ _).symm)

include hK in
/-- Equal composites of identifications with a projection and with a further one. -/
theorem comp_proj_eq_comp (hb : b = fun _ => A) (hc : c = fun _ => A) (hd : d = fun _ => A)
    (j : Fin n) (hj : (fun _ : Fin 1 => d j) = fun _ => A)
    {f : planes.{w + 1} l ⟶ planes.{w + 1} n} {R : PrOp.Fam.of b ⟶ PrOp.Fam.of d}
    {a : (Vp.val l n).obj ⟨f⟩ ⟶ castPower hb hd R} {g : planes.{w + 1} l ⟶ planes.{w + 1} m}
    {S : PrOp.Fam.of b ⟶ PrOp.Fam.of c} {a' : (Vp.val l m).obj ⟨g⟩ ⟶ castPower hb hc S}
    {g' : planes.{w + 1} m ⟶ planes.{w + 1} 1} {S' : PrOp.Fam.of c ⟶ PrOp.Fam.of fun _ => d j}
    {a'' : (Vp.val m 1).obj ⟨g'⟩ ⟶ castPower hc hj S'}
    (h : Vp.SameCell (Vp.composite a (pick n j)) (Vp.composite a' a'')) :
    K.readingOf hb hd f R a ≫ Reading.proj ι (Frame.planesWith hA hd) j =
      K.readingOf hb hc g S a' ≫ K.readingOf hc hj g' S' a'' := by
  rw [K.readingOf_comp_proj hK hb hd j hj f R a, K.readingOf_comp hb hc hj g g' S S' a' a'']
  refine K.readingOf_eq_of_sameCell hb hj ?_
  rw [← Category.assoc (Vp.comp g g' (g ≫ g') rfl)]
  exact sameCell_eqToHom h _ _

include hK in
/-- Equal composites of identifications with a projection and with a projection. -/
theorem comp_proj_eq_proj (hc : c = fun _ => A) (hd : d = fun _ => A)
    (j : Fin n) (i : Fin m) (hj : (fun _ : Fin 1 => d j) = fun _ => A)
    (hi : (fun _ : Fin 1 => c i) = fun _ => A) (e : d j = c i)
    {f : planes.{w + 1} m ⟶ planes.{w + 1} n} {R : PrOp.Fam.of c ⟶ PrOp.Fam.of d}
    {a : (Vp.val m n).obj ⟨f⟩ ⟶ castPower hc hd R}
    (h : Vp.SameCell (Vp.composite a (pick n j)) (pick m i)) :
    HEq (K.readingOf hc hd f R a ≫ Reading.proj ι (Frame.planesWith hA hd) j)
      (Reading.proj ι (Frame.planesWith hA hc) i) := by
  subst hc hd
  rw [K.readingOf_comp_proj hK rfl rfl j rfl f R a, K.proj_planesWith hK rfl i rfl]
  exact heq_of_eq (K.readingOf_eq_of_sameCell rfl rfl (sameCell_eqToHom h _ _))

/-- Isomorphisms of readings equal to readings of the data, from their equations on powers. -/
theorem cell_eq_of_eq {c : Fin m → Pr.{w, w, w+1} k} {d : Fin n → Pr.{w, w, w+1} k}
    {hc : c = fun _ => A} {hd : d = fun _ => A} {f f' : planes.{w + 1} m ⟶ planes.{w + 1} n}
    {R R' : PrOp.Fam.of c ⟶ PrOp.Fam.of d} {a : (Vp.val m n).obj ⟨f⟩ ⟶ castPower hc hd R}
    {a' : (Vp.val m n).obj ⟨f'⟩ ⟶ castPower hc hd R'}
    {r r' : Frame.planesWith hA hc ⟶ Frame.planesWith hA hd} (hr : r = K.readingOf hc hd f R a)
    (hr' : r' = K.readingOf hc hd f' R' a') {p : Path.Homotopic.Quotient r.hom r'.hom}
    {p' : Path.Homotopic.Quotient f f'} (hp : HEq p p') {q : r.read ⟶ r'.read} {q' : R ⟶ R'}
    (hq : HEq q q') (h : (Vp.val m n).map (X := ⟨f⟩) (Y := ⟨f'⟩) p' ≫ a' =
      a ≫ castCell hc hd q') :
    Reading.cell r r' p = q := by
  subst hr hr'
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hq
  exact K.cell_readingOf_eq hc hd f f' R R' a a' p h

end PlanesAgreement

section Input

variable [MonoidalCategory A.carrier] [BraidedCategory A.carrier]
  {hcoc : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier))}
  {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
  {pick : ∀ (n : ℕ) (j : Fin n), (Vp.val n 1).obj ⟨inertHom (planes.{w + 1} n) j⟩ ⟶
    Hom.proj (planesPower A n) j}
  (D : Vp.StandardReadings hcoc θ pick) (K : W.PlanesAgreement Vp hA)

/-- Coherent data that agree with data having standard readings multiply planes by the tensor
product. -/
def PlanesAgreement.planeMul : W.PlaneMul A where
  hasValue := hA
  cocont := hcoc
  mulIso := (K.readingOf planesTwo_cats rfl _ _ D.mul).iso
  unitIso := (K.readingOf planesZero_cats rfl _ _ D.unit).iso

variable {ι : W.InertIso} (hK : K.IsInert ι pick)

theorem planeMul_mul : (K.planeMul D).mul = K.readingOf planesTwo_cats rfl _ _ D.mul :=
  rfl

theorem planeMul_unit : (K.planeMul D).unit = K.readingOf planesZero_cats rfl _ _ D.unit :=
  rfl

include hK in
theorem firstTwoPlanes_eq :
    firstTwoPlanes ι hA = K.readingOf planesThree_cats planesTwo_cats _ _ D.first :=
  Reading.hom_ext (ι := ι) fun l => match l with
    | 0 => (firstTwoPlanes_proj_0 ι hA).trans
        (eq_of_heq (K.comp_proj_eq_proj hK _ _ (0 : Fin 2) (0 : Fin 3) rfl rfl rfl
          D.first_zero)).symm
    | 1 => (firstTwoPlanes_proj_1 ι hA).trans
        (eq_of_heq (K.comp_proj_eq_proj hK _ _ (1 : Fin 2) (1 : Fin 3) rfl rfl rfl
          D.first_one)).symm

include hK in
theorem lastTwoPlanes_eq :
    lastTwoPlanes ι hA = K.readingOf planesThree_cats planesTwo_cats _ _ D.last :=
  Reading.hom_ext (ι := ι) fun l => match l with
    | 0 => (lastTwoPlanes_proj_0 ι hA).trans
        (eq_of_heq (K.comp_proj_eq_proj hK _ _ (0 : Fin 2) (1 : Fin 3) rfl rfl rfl
          D.last_zero)).symm
    | 1 => (lastTwoPlanes_proj_1 ι hA).trans
        (eq_of_heq (K.comp_proj_eq_proj hK _ _ (1 : Fin 2) (2 : Fin 3) rfl rfl rfl D.last_one)).symm

theorem dropAll_eq :
    dropAll ι hA (Frame.one hA) = K.readingOf rfl planesZero_cats _ _ D.drop :=
  hom_ext_planesZero ι _ _

include hK in
theorem mulLeft_eq :
    (K.planeMul D).mulLeft ι = K.readingOf planesThree_cats planesTwo_cats _ _ D.mulLeft :=
  Reading.hom_ext (ι := ι) fun l => match l with
    | 0 => ((K.planeMul D).mulLeft_proj_zero ι).trans ((congrArg₂ (· ≫ ·)
        (firstTwoPlanes_eq D K hK) (planeMul_mul D K)).trans
          (K.comp_proj_eq_comp hK _ planesTwo_cats _ 0 rfl D.mulLeft_zero).symm)
    | 1 => ((K.planeMul D).mulLeft_proj_one ι).trans
        (eq_of_heq (K.comp_proj_eq_proj hK _ _ (1 : Fin 2) (2 : Fin 3) rfl rfl rfl
          D.mulLeft_one)).symm

include hK in
theorem mulRight_eq :
    (K.planeMul D).mulRight ι = K.readingOf planesThree_cats planesTwo_cats _ _ D.mulRight :=
  Reading.hom_ext (ι := ι) fun l => match l with
    | 0 => ((K.planeMul D).mulRight_proj_zero ι).trans
        (eq_of_heq (K.comp_proj_eq_proj hK _ _ (0 : Fin 2) (0 : Fin 3) rfl rfl rfl
          D.mulRight_zero)).symm
    | 1 => ((K.planeMul D).mulRight_proj_one ι).trans ((congrArg₂ (· ≫ ·)
        (lastTwoPlanes_eq D K hK) (planeMul_mul D K)).trans
          (K.comp_proj_eq_comp hK _ planesTwo_cats _ 1 rfl D.mulRight_one).symm)

theorem swap_proj (Γ : W.PlaneMul A) (l : Fin 2) :
    PlaneMul.swap ι Γ ≫ Reading.proj ι (Frame.planesTwo Γ.hasValue) l =
      (match l with
        | 0 => Reading.proj ι (Frame.planesTwo Γ.hasValue) 1
        | 1 => Reading.proj ι (Frame.planesTwo Γ.hasValue) 0) := by
  unfold PlaneMul.swap
  rw [Reading.lift_proj]
  fin_cases l <;> rfl

include hK in
theorem swap_eq :
    PlaneMul.swap ι (K.planeMul D) = K.readingOf planesTwo_cats planesTwo_cats _ _ D.swap :=
  Reading.hom_ext (ι := ι) fun l => match l with
    | 0 => (swap_proj (K.planeMul D) 0).trans
        (eq_of_heq (K.comp_proj_eq_proj hK _ _ (0 : Fin 2) (1 : Fin 2) rfl rfl rfl
          D.swap_zero)).symm
    | 1 => (swap_proj (K.planeMul D) 1).trans
        (eq_of_heq (K.comp_proj_eq_proj hK _ _ (1 : Fin 2) (0 : Fin 2) rfl rfl rfl D.swap_one)).symm

include hK in
omit [MonoidalCategory A.carrier] [BraidedCategory A.carrier] in
/-- A composite with a projection whose identification is that of an identity is an identity. -/
theorem comp_proj_eq_id {n : ℕ} {d : Fin n → Pr.{w, w, w+1} k} (hd : d = fun _ => A) (j : Fin n)
    (hj : (fun _ : Fin 1 => d j) = fun _ => A) {f : planes.{w + 1} 1 ⟶ planes.{w + 1} n}
    {R : single A ⟶ PrOp.Fam.of d} {a : (Vp.val 1 n).obj ⟨f⟩ ⟶ castPower rfl hd R}
    (h : Vp.SameCell (Vp.composite a (pick n j)) (Vp.unit 1)) :
    HEq (K.readingOf rfl hd f R a ≫ Reading.proj ι (Frame.planesWith hA hd) j)
      (𝟙 (Frame.one hA)) := by
  subst hd
  rw [K.readingOf_comp_proj hK rfl rfl j rfl f R a]
  refine heq_of_eq ((K.readingOf_eq_of_sameCell rfl rfl
    (PlanesAgreement.sameCell_eqToHom h _ (castPower_id rfl).symm)).trans (K.readingOf_id rfl))

include hK in
theorem unitLeft_eq :
    (K.planeMul D).unitLeft ι = K.readingOf rfl planesTwo_cats _ _ D.unitLeft :=
  Reading.hom_ext (ι := ι) fun l => match l with
    | 0 => ((K.planeMul D).unitLeft_proj_zero ι).trans ((congrArg₂ (· ≫ ·)
        (dropAll_eq D K) (planeMul_unit D K)).trans
          (K.comp_proj_eq_comp hK _ planesZero_cats _ 0 rfl D.unitLeft_zero).symm)
    | 1 => ((K.planeMul D).unitLeft_proj_one ι).trans
        (eq_of_heq (comp_proj_eq_id K hK planesTwo_cats 1 rfl D.unitLeft_one)).symm

include hK in
theorem unitRight_eq :
    (K.planeMul D).unitRight ι = K.readingOf rfl planesTwo_cats _ _ D.unitRight :=
  Reading.hom_ext (ι := ι) fun l => match l with
    | 0 => ((K.planeMul D).unitRight_proj_zero ι).trans
        (eq_of_heq (comp_proj_eq_id K hK planesTwo_cats 0 rfl D.unitRight_zero)).symm
    | 1 => ((K.planeMul D).unitRight_proj_one ι).trans ((congrArg₂ (· ≫ ·)
        (dropAll_eq D K) (planeMul_unit D K)).trans
          (K.comp_proj_eq_comp hK _ planesZero_cats _ 1 rfl D.unitRight_one).symm)

include hK in
/-- Coherent data that agree with data having standard readings have the algebra of planes. -/
theorem isAlgebra_planeMul : (K.planeMul D).IsAlgebra ι where
  assoc := by
    refine K.cell_eq_of_eq ((congrArg (· ≫ _) (mulLeft_eq D K hK)).trans
      (K.readingOf_comp _ planesTwo_cats rfl _ _ _ _ D.mulLeft D.mul))
      ((congrArg (· ≫ _) (mulRight_eq D K hK)).trans
      (K.readingOf_comp _ planesTwo_cats rfl _ _ _ _ D.mulRight D.mul)) HEq.rfl HEq.rfl ?_
    have := D.assoc
    simp only [PlanesPseudo.composite, Category.assoc] at this ⊢
    exact this
  leftUnit := by
    refine K.cell_eq_of_eq (K.readingOf_id rfl).symm
      ((congrArg (· ≫ _) (unitLeft_eq D K hK)).trans
      (K.readingOf_comp _ planesTwo_cats rfl _ _ _ _ D.unitLeft D.mul)) HEq.rfl HEq.rfl ?_
    have := D.leftUnit
    simp only [PlanesPseudo.composite, Category.assoc] at this ⊢
    exact this
  rightUnit := by
    refine K.cell_eq_of_eq (K.readingOf_id rfl).symm
      ((congrArg (· ≫ _) (unitRight_eq D K hK)).trans
      (K.readingOf_comp _ planesTwo_cats rfl _ _ _ _ D.unitRight D.mul)) HEq.rfl HEq.rfl ?_
    have := D.rightUnit
    simp only [PlanesPseudo.composite, Category.assoc] at this ⊢
    exact this

include hK in
/-- Coherent data that agree with data having standard readings have the two turns. -/
theorem isBalanced_planeMul : (K.planeMul D).IsBalanced ι θ where
  braid := by
    refine K.cell_eq_of_eq (planeMul_mul D K)
      ((congrArg (· ≫ _) (swap_eq D K hK)).trans
      (K.readingOf_comp _ planesTwo_cats rfl _ _ _ _ D.swap D.mul)) HEq.rfl HEq.rfl ?_
    have := D.braid
    simp only [PlanesPseudo.composite, Category.assoc] at this ⊢
    exact this
  twist := by
    refine K.cell_eq_of_eq (K.readingOf_id rfl).symm (K.readingOf_id rfl).symm HEq.rfl HEq.rfl ?_
    have := D.twist
    simp only [Category.assoc] at this ⊢
    exact this

end Input

end FamPseudo

end FactorizationHomology.Bridge

end
