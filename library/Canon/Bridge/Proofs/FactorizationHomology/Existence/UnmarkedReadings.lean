/-
The standard readings on planes without marks of data in a square-zero extension.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.PowerWords
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.StandardReadings
import Canon.Bridge.Proofs.FactorizationHomology.Existence.SideReflection
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SquareZero.TensorSides

/-!
# Standard readings without marks

The first projection of a square-zero extension carries the tensor product, the unit, the
selections, the constraints, the braiding and the twist to those of `A`.  So data on families of
planes in the extension with standard readings give data with standard readings on planes without
marks.

* `lifts_tensor`, `lifts_unit` and the others: the standard morphisms.
* `sidePick`, `sideReadings`: the standard readings on planes without marks.
-/

universe w

open CategoryTheory MonoidalCategory MonoidalRightAction InfinityCat OperadicNerve Canon

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam MarkedPointSurface SquareZero

variable {k : Type w} [CommRing k] {A M : Pr.{w, w, w+1} k} {m n : ℕ}

/-- Functors between tuples agree when their entries do. -/
theorem functor_ext_tuples {C D : Type*} [Category C] [Category D]
    {L L' : (Fin m → C) ⥤ (Fin n → D)} (h : ∀ x j, L.obj x j = L'.obj x j)
    (h' : ∀ {x y : Fin m → C} (f : x ⟶ y) (j : Fin n), HEq (L.map f j) (L'.map f j)) : L = L' := by
  refine Functor.hext (fun x => funext (h x)) fun x y f => ?_
  have key : ∀ {a a' b b' : Fin n → D} (ha : a = a') (hb : b = b') {g : a ⟶ b} {g' : a' ⟶ b'},
      (∀ j, HEq (g j) (g' j)) → HEq g g' := by
    intro a a' b b' ha hb g g' hg
    subst ha hb
    exact heq_of_eq (funext fun j => eq_of_heq (hg j))
  exact key (funext (h x)) (funext (h y)) (h' f)

/-- Morphisms moved to powers lift when their entries agree. -/
theorem lifts_castPower {c : Fin m → Pr.{w, w, w+1} k} {d : Fin n → Pr.{w, w, w+1} k}
    {c' : Fin m → Pr.{w, w, w+1} k} {d' : Fin n → Pr.{w, w, w+1} k}
    {hc : c = fun _ => pr A M} {hd : d = fun _ => pr A M} {hc' : c' = fun _ => A}
    {hd' : d' = fun _ => A} {R : PrOp.Fam.of c ⟶ PrOp.Fam.of d}
    {R' : PrOp.Fam.of c' ⟶ PrOp.Fam.of d'} (hi : Hom.index R = Hom.index R')
    (h : ∀ (x : (planesPower (pr A M) m).total) (j : Fin n),
      ((castFun hc ⋙ Hom.functor R ⋙ castFunBack hd) ⋙ fstPow A M n).obj x j =
        (fstPow A M m ⋙ castFun hc' ⋙ Hom.functor R' ⋙ castFunBack hd').obj x j)
    (h' : ∀ {x y : (planesPower (pr A M) m).total} (f : x ⟶ y) (j : Fin n),
      HEq (((castFun hc ⋙ Hom.functor R ⋙ castFunBack hd) ⋙ fstPow A M n).map f j)
        ((fstPow A M m ⋙ castFun hc' ⋙ Hom.functor R' ⋙ castFunBack hd').map f j)) :
    Lifts (castPower hc hd R) (castPower hc' hd' R') :=
  ⟨(index_castPower hc hd R).trans (hi.trans (index_castPower hc' hd' R').symm), by
    rw [functor_castPower, functor_castPower]
    exact functor_ext_tuples (C := (pr A M).carrier) (D := A.carrier) h h'⟩

/-- The first projection carries the selections of one member to one another. -/
theorem lifts_proj (n : ℕ) (j : Fin n) :
    Lifts (Hom.proj (planesPower (pr A M) n) j) (Hom.proj (planesPower A n) j) :=
  ⟨rfl, rfl⟩

theorem lifts_first :
    Lifts (castPower planesThree_cats planesTwo_cats (firstTwoCats (pr A M)))
      (castPower planesThree_cats planesTwo_cats (firstTwoCats A)) :=
  lifts_castPower rfl (fun x j => by fin_cases j <;> rfl)
    fun f j => by fin_cases j <;> rfl

theorem lifts_last :
    Lifts (castPower planesThree_cats planesTwo_cats (lastTwoCats (pr A M)))
      (castPower planesThree_cats planesTwo_cats (lastTwoCats A)) :=
  lifts_castPower rfl (fun x j => by fin_cases j <;> rfl)
    fun f j => by fin_cases j <;> rfl

theorem lifts_drop :
    Lifts (castPower rfl planesZero_cats (dropCats (pr A M)))
      (castPower rfl planesZero_cats (dropCats A)) :=
  lifts_castPower rfl (fun _ j => j.elim0) fun _ j => j.elim0

theorem lifts_swap :
    Lifts (castPower planesTwo_cats planesTwo_cats (Hom.swap (pr A M) (pr A M)))
      (castPower planesTwo_cats planesTwo_cats (Hom.swap A A)) :=
  lifts_castPower rfl (fun x j => by fin_cases j <;> rfl)
    fun f j => by fin_cases j <;> rfl

/-- An isomorphism moved between powers is projected to another moved one when its entries are. -/
theorem heq_fst_castCell {c : Fin m → Pr.{w, w, w+1} k} {d : Fin n → Pr.{w, w, w+1} k}
    {c' : Fin m → Pr.{w, w, w+1} k} {d' : Fin n → Pr.{w, w, w+1} k}
    {hc : c = fun _ => pr A M} {hd : d = fun _ => pr A M} {hc' : c' = fun _ => A}
    {hd' : d' = fun _ => A} {R S : PrOp.Fam.of c ⟶ PrOp.Fam.of d}
    {R' S' : PrOp.Fam.of c' ⟶ PrOp.Fam.of d'} {C : R ⟶ S} {C' : R' ⟶ S'}
    (x : (planesPower A m).total) (j : Fin n)
    (h : HEq ((fstFunctor A M).map
        ((castCat (congrFun hd j)).map (cellApp C ((castFun hc).obj ((inlPow A M m).obj x)) j)))
      ((castCat (congrFun hd' j)).map (cellApp C' ((castFun hc').obj x) j))) :
    HEq ((fstPow A M n).map (cellApp (castCell hc hd C) ((inlPow A M m).obj x)) j)
      (cellApp (castCell hc' hd' C') x j) := by
  subst hc hd hc' hd'
  exact h

section Tensor

variable [MonoidalCategory A.carrier] [BraidedCategory A.carrier] [Pr.IsTensorCategory k A]
  [MonoidalRightAction A.carrier M.carrier] [Pr.IsRightModuleCategory k A M]
  (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))
  (hB : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor (pr A M).carrier)))

theorem lifts_tensor :
    Lifts (castPower planesTwo_cats rfl (tensorHom (pr A M) hB))
      (castPower planesTwo_cats rfl (tensorHom A hA)) :=
  lifts_castPower rfl (fun x j => by fin_cases j; rfl)
    fun f j => by fin_cases j; rfl

theorem lifts_unit :
    Lifts (castPower planesZero_cats rfl (unitHom (pr A M)))
      (castPower planesZero_cats rfl (unitHom A)) :=
  lifts_castPower rfl (fun x j => by fin_cases j; rfl)
    fun f j => by fin_cases j; rfl

theorem lifts_mulLeft :
    Lifts (castPower planesThree_cats planesTwo_cats (tensorLeftHom (pr A M) hB))
      (castPower planesThree_cats planesTwo_cats (tensorLeftHom A hA)) :=
  lifts_castPower rfl (fun x j => by fin_cases j <;> rfl)
    fun f j => by fin_cases j <;> rfl

theorem lifts_mulRight :
    Lifts (castPower planesThree_cats planesTwo_cats (tensorRightHom (pr A M) hB))
      (castPower planesThree_cats planesTwo_cats (tensorRightHom A hA)) :=
  lifts_castPower rfl (fun x j => by fin_cases j <;> rfl)
    fun f j => by fin_cases j <;> rfl

theorem lifts_unitLeft :
    Lifts (castPower rfl planesTwo_cats (unitLeftHom (pr A M)))
      (castPower rfl planesTwo_cats (unitLeftHom A)) :=
  lifts_castPower rfl (fun x j => by fin_cases j <;> rfl)
    fun f j => by fin_cases j <;> rfl

theorem lifts_unitRight :
    Lifts (castPower rfl planesTwo_cats (unitRightHom (pr A M)))
      (castPower rfl planesTwo_cats (unitRightHom A)) :=
  lifts_castPower rfl (fun x j => by fin_cases j <;> rfl)
    fun f j => by fin_cases j <;> rfl

variable {V : PlanesPseudo (pr A M)} (hS : (SquareZero.sides A M).IsStable markedForget V)

/-- The selections of one plane, read on planes without marks. -/
def sidePick (pick : ∀ (n : ℕ) (j : Fin n),
      (V.val n 1).obj ⟨inertHom (Disk2Op.planes.{w + 1} n) j⟩ ⟶
        Hom.proj (planesPower (pr A M) n) j) (n : ℕ) (j : Fin n) :
    ((sidePseudo hS).val n 1).obj ⟨inertHom (Disk2Op.planes.{w + 1} n) j⟩ ⟶
      Hom.proj (planesPower A n) j :=
  reflect hS (lifts_proj n j) (pick n j)

omit [MonoidalCategory A.carrier] [BraidedCategory A.carrier] [Pr.IsTensorCategory k A]
  [MonoidalRightAction A.carrier M.carrier] [Pr.IsRightModuleCategory k A M] in
theorem sameCell_reflect_composite {l : ℕ}
    {f : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} m}
    {g : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n}
    {f' : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} n}
    {R : planesPower (pr A M) l ⟶ planesPower (pr A M) m}
    {R' : planesPower A l ⟶ planesPower A m}
    {S : planesPower (pr A M) m ⟶ planesPower (pr A M) n} {S' : planesPower A m ⟶ planesPower A n}
    {T : planesPower (pr A M) l ⟶ planesPower (pr A M) n} {T' : planesPower A l ⟶ planesPower A n}
    (L : Lifts R R') (L' : Lifts S S') (L'' : Lifts T T') {a : (V.val l m).obj ⟨f⟩ ⟶ R}
    {b : (V.val m n).obj ⟨g⟩ ⟶ S} {c : (V.val l n).obj ⟨f'⟩ ⟶ T}
    (h : V.SameCell (V.composite a b) c) :
    (sidePseudo hS).SameCell ((sidePseudo hS).composite (reflect hS L a) (reflect hS L' b))
      (reflect hS L'' c) := by
  rw [reflect_composite hS L L' a b]
  exact sameCell_reflect hS (L.comp L') L'' h

omit [MonoidalCategory A.carrier] [BraidedCategory A.carrier] [Pr.IsTensorCategory k A]
  [MonoidalRightAction A.carrier M.carrier] [Pr.IsRightModuleCategory k A M] in
theorem sameCell_reflect_composites {l r : ℕ}
    {f : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} m}
    {g : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n}
    {f' : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} r}
    {g' : Disk2Op.planes.{w + 1} r ⟶ Disk2Op.planes.{w + 1} n}
    {R : planesPower (pr A M) l ⟶ planesPower (pr A M) m}
    {R' : planesPower A l ⟶ planesPower A m}
    {S : planesPower (pr A M) m ⟶ planesPower (pr A M) n} {S' : planesPower A m ⟶ planesPower A n}
    {T : planesPower (pr A M) l ⟶ planesPower (pr A M) r} {T' : planesPower A l ⟶ planesPower A r}
    {U : planesPower (pr A M) r ⟶ planesPower (pr A M) n} {U' : planesPower A r ⟶ planesPower A n}
    (L : Lifts R R') (L' : Lifts S S') (K : Lifts T T') (K' : Lifts U U')
    {a : (V.val l m).obj ⟨f⟩ ⟶ R} {b : (V.val m n).obj ⟨g⟩ ⟶ S}
    {a' : (V.val l r).obj ⟨f'⟩ ⟶ T} {b' : (V.val r n).obj ⟨g'⟩ ⟶ U}
    (h : V.SameCell (V.composite a b) (V.composite a' b')) :
    (sidePseudo hS).SameCell ((sidePseudo hS).composite (reflect hS L a) (reflect hS L' b))
      ((sidePseudo hS).composite (reflect hS K a') (reflect hS K' b')) := by
  rw [reflect_composite hS K K' a' b']
  exact sameCell_reflect_composite hS L L' (K.comp K') h

omit [MonoidalCategory A.carrier] [BraidedCategory A.carrier] [Pr.IsTensorCategory k A]
  [MonoidalRightAction A.carrier M.carrier] [Pr.IsRightModuleCategory k A M] in
/-- An equation of identifications along a path, reflected. -/
theorem reflect_law {f f' : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n} (γ : Path f f')
    {R R₁ S S₁ : planesPower (pr A M) m ⟶ planesPower (pr A M) n}
    {R' R₁' S' S₁' : planesPower A m ⟶ planesPower A n} (L : Lifts R R') (L₁ : Lifts R₁ R₁')
    {a : (V.val m n).obj ⟨f'⟩ ⟶ R} {b : (V.val m n).obj ⟨f⟩ ⟶ R₁} {e : R = S} {e₁ : R₁ = S₁}
    {C : S₁ ⟶ S} {e' : R' = S'} {e₁' : R₁' = S₁'} {C' : S₁' ⟶ S'}
    (h : (V.val m n).map (X := ⟨f⟩) (Y := ⟨f'⟩) (Path.Homotopic.Quotient.mk γ) ≫ a ≫ eqToHom e =
      (b ≫ eqToHom e₁) ≫ C)
    (hC : ∀ x j,
      HEq ((fstPow A M n).map (cellApp C ((inlPow A M m).obj x)) j) (cellApp C' x j)) :
    ((sidePseudo hS).val m n).map (X := ⟨f⟩) (Y := ⟨f'⟩) (Path.Homotopic.Quotient.mk γ) ≫
        reflect hS L a ≫ eqToHom e' = (reflect hS L₁ b ≫ eqToHom e₁') ≫ C' := by
  subst e e₁ e' e₁'
  simp only [eqToHom_refl, Category.comp_id] at h ⊢
  rw [reflect_map hS γ L a, h, reflect_postcomp hS L₁ L b C C' hC]

variable [BraidedCategory (SquareZero A M)] {θB : 𝟭 (pr A M).carrier ≅ 𝟭 (pr A M).carrier}
  {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
  {pick : ∀ (n : ℕ) (j : Fin n), (V.val n 1).obj ⟨inertHom (Disk2Op.planes.{w + 1} n) j⟩ ⟶
    Hom.proj (planesPower (pr A M) n) j}

/-- Data in a square-zero extension with standard readings have standard readings on planes
without marks, for the tensor product, the braiding and the twist of the first summand. -/
def sideReadings (D : V.StandardReadings hB θB pick)
    (hβ : ∀ a b : A.carrier,
      (β_ ((inlFunctor A M).obj a) ((inlFunctor A M).obj b)).hom.fst = (β_ a b).hom)
    (hθ : ∀ a : A.carrier, (θB.hom.app ((inlFunctor A M).obj a)).fst = θ.hom.app a) :
    (sidePseudo hS).StandardReadings hA θ (sidePick hS pick) where
  mul := reflect hS (lifts_tensor hA hB) D.mul
  unit := reflect hS lifts_unit D.unit
  first := reflect hS lifts_first D.first
  last := reflect hS lifts_last D.last
  drop := reflect hS lifts_drop D.drop
  mulLeft := reflect hS (lifts_mulLeft hA hB) D.mulLeft
  mulRight := reflect hS (lifts_mulRight hA hB) D.mulRight
  unitLeft := reflect hS lifts_unitLeft D.unitLeft
  unitRight := reflect hS lifts_unitRight D.unitRight
  swap := reflect hS lifts_swap D.swap
  first_zero := sameCell_reflect_composite hS _ _ _ D.first_zero
  first_one := sameCell_reflect_composite hS _ _ _ D.first_one
  last_zero := sameCell_reflect_composite hS _ _ _ D.last_zero
  last_one := sameCell_reflect_composite hS _ _ _ D.last_one
  mulLeft_zero := sameCell_reflect_composites hS _ _ _ _ D.mulLeft_zero
  mulLeft_one := sameCell_reflect_composite hS _ _ _ D.mulLeft_one
  mulRight_zero := sameCell_reflect_composite hS _ _ _ D.mulRight_zero
  mulRight_one := sameCell_reflect_composites hS _ _ _ _ D.mulRight_one
  unitLeft_zero := sameCell_reflect_composites hS _ _ _ _ D.unitLeft_zero
  unitLeft_one := by
    rw [reflect_unit hS 1]
    exact sameCell_reflect_composite hS _ _ _ D.unitLeft_one
  unitRight_zero := by
    rw [reflect_unit hS 1]
    exact sameCell_reflect_composite hS _ _ _ D.unitRight_zero
  unitRight_one := sameCell_reflect_composites hS _ _ _ _ D.unitRight_one
  swap_zero := sameCell_reflect_composite hS _ _ _ D.swap_zero
  swap_one := sameCell_reflect_composite hS _ _ _ D.swap_one
  assoc := by
    rw [reflect_composite, reflect_composite]
    exact reflect_law hS _ _ _ D.assoc
      fun x j => heq_fst_castCell x j (by fin_cases j; rfl)
  leftUnit := by
    rw [reflect_composite, reflect_unit hS 1]
    exact reflect_law hS _ _ _ D.leftUnit
      fun x j => heq_fst_castCell x j (by fin_cases j; rfl)
  rightUnit := by
    rw [reflect_composite, reflect_unit hS 1]
    exact reflect_law hS _ _ _ D.rightUnit
      fun x j => heq_fst_castCell x j (by fin_cases j; rfl)
  braid := by
    have h := reflect_law hS planesHalfTurnPath
      ((lifts_swap (A := A) (M := M)).comp (lifts_tensor hA hB)) (lifts_tensor hA hB) (e₁ := rfl)
      (e₁' := rfl) (b := D.mul) (a := V.composite D.swap D.mul) (e' := (castPower_comp ..).symm)
      (C' := castCell planesTwo_cats rfl (braidingCell A hA))
      (C := castCell planesTwo_cats rfl (braidingCell (pr A M) hB))
      (e := (castPower_comp ..).symm) (by simpa using D.braid)
      fun x j => heq_fst_castCell x j (by fin_cases j; exact heq_of_eq (hβ _ _))
    rw [reflect_composite]
    simpa using h
  twist := by
    rw [reflect_unit hS 1]
    exact reflect_law hS _ _ _ D.twist
      fun x j => heq_fst_castCell x j (by fin_cases j; exact heq_of_eq (hθ _))

end Tensor

end FactorizationHomology.Bridge

end
