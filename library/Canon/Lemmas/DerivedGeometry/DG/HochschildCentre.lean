import Canon.Lemmas.DerivedGeometry.DG.HochschildTransform
import Canon.Lemmas.DerivedGeometry.DG.LeftDerivation
import Canon.Lemmas.DerivedGeometry.DGHom.AtiyahDerivation

/-!
# The Hochschild classes of tangent vectors are central

The Hochschild class of a class `ξ` of maps of degree `-1` from the differentials to `R` is the
operator `d δ + δ d` on a resolution of the diagonal, for the derivation `δ` of `R ⊗ R` that `ξ`
gives on the first factor.  Such operators commute with all maps up to homotopy, so the class is
central in Hochschild cohomology.

## Main results

* `DerivedGeometry.DG.DiagonalResolution.tangentClass_eq_chi`: the class as an operator.
* `DerivedGeometry.DG.DiagonalResolution.tangentClass_comm`: it is central.
-/

universe u

open CategoryTheory DirectSum DerivedGeometry.DGModule DerivedGeometry.Twist CommDGAlgCat

namespace DerivedGeometry.DG

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}

/-- The difference of the two ways to multiply into the first neighbourhood from the right. -/
noncomputable def secondDifference (a : (tensor R R).obj.carrier) (r : R.obj.carrier) :
    (differentials R).carrier :=
  ⟨(derivationSection R).hom.toAlgHom ((multiplication R).hom.toAlgHom a * r) -
    (toNeighbourhood R).hom.toAlgHom a * (derivationSection R).hom.toAlgHom r, by
    change (augmentation R).hom.toAlgHom
      ((derivationSection R).hom.toAlgHom ((multiplication R).hom.toAlgHom a * r) -
      (toNeighbourhood R).hom.toAlgHom a * (derivationSection R).hom.toAlgHom r) = 0
    rw [map_sub, map_mul (augmentation R).hom.toAlgHom, augmentation_derivationSection_apply,
      augmentation_derivationSection_apply]
    exact sub_self _⟩

/-- A tensor in the first neighbourhood. -/
theorem toNeighbourhood_tm (b c : R.obj.carrier) : (toNeighbourhood R).hom.toAlgHom (tm b c) =
    (zeroSection R).hom.toAlgHom b * (derivationSection R).hom.toAlgHom c := by
  have h : (tm b c : TensorCarrier R R) = tm b 1 * tm 1 c := by
    rw [tm_mul b c (SetLike.one_mem_graded R.obj.deg) (SetLike.one_mem_graded R.obj.deg), mul_one,
      one_mul, mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]
  rw [h]
  exact map_mul (toNeighbourhood R).hom.toAlgHom (tm b 1) (tm 1 c)

/-- The difference on a tensor is a multiple of the universal derivation. -/
theorem secondDifference_tm {i : ℤ} {b : R.obj.carrier} (hb : b ∈ R.obj.deg i)
    (c r : R.obj.carrier) :
    secondDifference (tm b c) r = twistPow R.obj i (c * r) • universalDerivation R b := by
  have h := universalDerivation_mul hb (c * r)
  rw [← sub_eq_iff_eq_add] at h
  refine Eq.trans (Subtype.ext ?_) h
  let z := (zeroSection R).hom.toAlgHom
  let D := (derivationSection R).hom.toAlgHom
  change D (b * c * r) - (toNeighbourhood R).hom.toAlgHom (tm b c) * D r =
    D (b * (c * r)) - z (b * (c * r)) - z b * (D (c * r) - z (c * r))
  rw [toNeighbourhood_tm, mul_sub, ← map_mul z, sub_sub_sub_cancel_right, map_mul D c, mul_assoc,
    mul_assoc]

variable (ξ : homCycles (differentials R) (DGModule.self R.obj) (-1))

/-- A cycle of degree `-1` is linear up to the sign of the scalar. -/
theorem cycle_smul (r : R.obj.carrier) (w : (differentials R).carrier) :
    (show R.obj.carrier from ξ.1 (r • w)) = twist R.obj r * (show R.obj.carrier from ξ.1 w) := by
  refine (map_smul_twist ξ.2.1 r w).trans ?_
  rw [show twistPow R.obj (-1) r = twist R.obj r by simp [twistPow]]
  rfl

theorem secondDifference_add (a a' : (tensor R R).obj.carrier) (r : R.obj.carrier) :
    secondDifference (a + a') r = secondDifference a r + secondDifference a' r :=
  Subtype.ext (by
    change (derivationSection R).hom.toAlgHom ((multiplication R).hom.toAlgHom (a + a') * r) -
      (toNeighbourhood R).hom.toAlgHom (a + a') * (derivationSection R).hom.toAlgHom r =
      ((derivationSection R).hom.toAlgHom ((multiplication R).hom.toAlgHom a * r) -
      (toNeighbourhood R).hom.toAlgHom a * (derivationSection R).hom.toAlgHom r) +
      ((derivationSection R).hom.toAlgHom ((multiplication R).hom.toAlgHom a' * r) -
      (toNeighbourhood R).hom.toAlgHom a' * (derivationSection R).hom.toAlgHom r)
    rw [map_add, add_mul, map_add, map_add, add_mul]
    abel)

/-- On the difference the cycle is its derivation on the first factor. -/
theorem cycle_secondDifference (a : (tensor R R).obj.carrier) (r : R.obj.carrier) :
    (show R.obj.carrier from ξ.1 (secondDifference a r)) =
      (multiplication R).hom.toAlgHom ((leftDerivation R (derivationOfCycle ξ)).1 a) * r := by
  let L : (tensor R R).obj.carrier →+ R.obj.carrier :=
    AddMonoidHom.mk' (fun a => ξ.1 (secondDifference a r))
      fun a a' => by rw [secondDifference_add, map_add]; rfl
  let L' : (tensor R R).obj.carrier →+ R.obj.carrier :=
    AddMonoidHom.mk' (fun a => (multiplication R).hom.toAlgHom
      ((leftDerivation R (derivationOfCycle ξ)).1 a) * r)
      fun a a' => by rw [map_add, map_add, add_mul]
  suffices H : ∀ a : TensorCarrier R R, L a = L' a from H a
  intro a
  induction a using tensor_induction with
  | h0 => exact (map_zero L).trans (map_zero L').symm
  | hadd x y hx hy =>
    exact (map_add L x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add L' x y).symm)
  | h i j b c hb hc =>
    let g : (differentials R).carrier →+ R.obj.carrier := ξ.1
    let δ : R.obj.carrier →ₗ[k] R.obj.carrier := (derivationOfCycle ξ).1
    have h1 : L (tm b c) = g (twistPow R.obj i (c * r) • universalDerivation R b) :=
      congrArg g (secondDifference_tm hb c r)
    have h2 : L' (tm b c) = δ b * c * r := by
      change (multiplication R).hom.toAlgHom (leftMap R (derivationOfCycle ξ) (tm b c)) * r = _
      rw [leftMap_tm]
      rfl
    have hδ : δ b ∈ R.obj.deg (i - 1) := (derivationOfCycle ξ).2.1 hb
    rw [h1, h2, mul_assoc, mul_eq_twistPow_mul hδ]
    refine (cycle_smul ξ _ _).trans (congrArg (· * δ b) ?_)
    rw [twist_eq_twistPow, twistPow_twistPow]
    refine congrArg (fun f : R.obj.carrier →+ R.obj.carrier => f (c * r)) ?_
    simp only [twistPow, Int.even_add, Int.even_sub, iff_comm]

namespace DiagonalResolution

variable (P : DiagonalResolution R)

/-- The graded lift, with values in the structure sheaf of the first neighbourhood. -/
noncomputable def liftMap : P.module.toDGModule.carrier →+ (firstNeighbourhood R).obj.carrier :=
  P.lift

theorem augmentation_liftMap (x : P.module.toDGModule.carrier) :
    (augmentation R).hom.toAlgHom (P.liftMap x) = P.map.1 x :=
  DFunLike.congr_fun P.neighbourhoodProjection_comp_lift x

/-- The difference of the derivation section on the diagonal and the graded lift. -/
noncomputable def secondPart : P.module.toDGModule.carrier →+ (differentials R).carrier :=
  AddMonoidHom.mk' (fun x => ⟨(derivationSection R).hom.toAlgHom
      ((augmentation R).hom.toAlgHom (P.liftMap x)) - P.liftMap x, by
    change (augmentation R).hom.toAlgHom ((derivationSection R).hom.toAlgHom
      ((augmentation R).hom.toAlgHom (P.liftMap x)) - P.liftMap x) = 0
    rw [map_sub, augmentation_derivationSection_apply, sub_self]⟩)
    fun x y => Subtype.ext (by
      change (derivationSection R).hom.toAlgHom ((augmentation R).hom.toAlgHom
          (P.liftMap (x + y))) - P.liftMap (x + y) =
        ((derivationSection R).hom.toAlgHom ((augmentation R).hom.toAlgHom (P.liftMap x)) -
          P.liftMap x) +
        ((derivationSection R).hom.toAlgHom ((augmentation R).hom.toAlgHom (P.liftMap y)) -
          P.liftMap y)
      simp only [map_add]
      abel)

theorem liftMap_smul (a : (tensor R R).obj.carrier) (x : P.module.toDGModule.carrier) :
    P.liftMap (a • x) = (toNeighbourhood R).hom.toAlgHom a * P.liftMap x := by
  refine (map_smul_twist P.lift_mem a x).trans ?_
  rw [show twistPow (tensor R R).obj 0 a = a by simp [twistPow]]
  rfl

theorem secondPart_smul (a : (tensor R R).obj.carrier) (x : P.module.toDGModule.carrier) :
    P.secondPart (a • x) = secondDifference a ((augmentation R).hom.toAlgHom (P.liftMap x)) +
      (multiplication R).hom.toAlgHom a • P.secondPart x := by
  let D := (derivationSection R).hom.toAlgHom
  let v := P.liftMap x
  let r := (augmentation R).hom.toAlgHom v
  have h0 : (augmentation R).hom.toAlgHom (D r - v) = 0 := (P.secondPart x).2
  refine Subtype.ext ?_
  change D ((augmentation R).hom.toAlgHom (P.liftMap (a • x))) - P.liftMap (a • x) =
    (D ((multiplication R).hom.toAlgHom a * r) - (toNeighbourhood R).hom.toAlgHom a * D r) +
      (zeroSection R).hom.toAlgHom ((multiplication R).hom.toAlgHom a) * (D r - v)
  rw [← toNeighbourhood_mul a h0, liftMap_smul, map_mul (augmentation R).hom.toAlgHom, mul_sub]
  change D ((multiplication R).hom.toAlgHom a * r) - (toNeighbourhood R).hom.toAlgHom a * v = _
  abel

/-- The class `ξ` on the second part. -/
noncomputable def secondValue : P.module.toDGModule.carrier →+ (diagonalModule R).carrier :=
  (show (differentials R).carrier →+ (diagonalModule R).carrier from ξ.1).comp P.secondPart

theorem secondValue_smul (a : (tensor R R).obj.carrier) (x : P.module.toDGModule.carrier) :
    (show R.obj.carrier from P.secondValue ξ (a • x)) =
      (multiplication R).hom.toAlgHom ((leftDerivation R (derivationOfCycle ξ)).1 a) *
        (show R.obj.carrier from P.map.1 x) +
      twist R.obj ((multiplication R).hom.toAlgHom a) *
        (show R.obj.carrier from P.secondValue ξ x) := by
  let g : (differentials R).carrier →+ R.obj.carrier := ξ.1
  change g (P.secondPart (a • x)) = _
  rw [secondPart_smul, map_add]
  refine congrArg₂ (fun s t : R.obj.carrier => s + t) ?_ (cycle_smul ξ _ _)
  rw [augmentation_liftMap]
  exact cycle_secondDifference ξ a _

/-- The differential of the second part is the boundary of the first neighbourhood, up to sign. -/
theorem homD_secondPart :
    homD P.module.toDGModule (conormalSheaf R) 0 P.secondPart = -P.conormalBoundary := by
  refine AddMonoidHom.ext fun x => Subtype.ext ?_
  let D := (derivationSection R).hom.toAlgHom
  let ε := (augmentation R).hom.toAlgHom
  let S := (firstNeighbourhood R).obj
  have h1 := DFunLike.congr_fun P.conormalInclusion_comp_conormalBoundary x
  have h2 : (P.conormalBoundary x).1 = S.d (P.liftMap x) - P.liftMap (P.module.toDGModule.d x) := by
    refine h1.trans ((homD_apply _ _ 0 _ x).trans ?_)
    rw [Int.negOnePow_zero, Units.val_one, one_smul]
    rfl
  have h3 : ε (S.d (P.liftMap x)) = ε (P.liftMap (P.module.toDGModule.d x)) := by
    have h := (P.conormalBoundary x).2
    rw [← sub_eq_zero, ← map_sub, ← h2]
    exact h
  let q : P.module.toDGModule.carrier →+ (conormalSheaf R).carrier := P.secondPart
  have h5 : homD P.module.toDGModule (conormalSheaf R) 0 q x =
      (conormalSheaf R).d (q x) - q (P.module.toDGModule.d x) := by
    rw [homD_apply, Int.negOnePow_zero, Units.val_one, one_smul]
  have h4 : ((homD P.module.toDGModule (conormalSheaf R) 0 P.secondPart) x).1 =
      S.d (D (ε (P.liftMap x)) - P.liftMap x) -
        (D (ε (P.liftMap (P.module.toDGModule.d x))) - P.liftMap (P.module.toDGModule.d x)) :=
    congrArg (fun w : (differentials R).carrier => w.1) h5
  refine h4.trans ?_
  rw [map_sub, ← (derivationSection R).hom.map_d, ← (augmentation R).hom.map_d]
  change D (ε (S.d (P.liftMap x))) - _ - _ = -(P.conormalBoundary x).1
  rw [h2, h3]
  abel

theorem homD_secondValue : homD P.module.toDGModule (diagonalModule R) (-1) (P.secondValue ξ) =
    (show (conormalSheaf R).carrier →+ (diagonalModule R).carrier from ξ.1).comp
      P.conormalBoundary := by
  let g : (conormalSheaf R).carrier →+ (diagonalModule R).carrier := ξ.1
  let q : P.module.toDGModule.carrier →+ (conormalSheaf R).carrier := P.secondPart
  have hg : homD (conormalSheaf R) (diagonalModule R) (-1) g = 0 := ξ.2.2
  have h := homD_comp (M := P.module.toDGModule) (P := diagonalModule R) (-1) 0 g q
  rw [hg, AddMonoidHom.zero_comp, zero_add, zero_add] at h
  refine h.trans (AddMonoidHom.ext fun x => ?_)
  have hq : homD P.module.toDGModule (conormalSheaf R) 0 q x = -P.conormalBoundary x :=
    DFunLike.congr_fun P.homD_secondPart x
  rw [AddMonoidHom.smul_apply, AddMonoidHom.comp_apply, hq, map_neg, Int.negOnePow_neg,
    Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul, neg_neg]
  rfl

/-- The derivation on the first factor, followed by the map to the diagonal. -/
noncomputable def firstValue : P.module.toDGModule.carrier →+ (diagonalModule R).carrier :=
  P.map.1.comp (P.module.connection (leftDerivation R (derivationOfCycle ξ)))

theorem firstValue_smul (a : (tensor R R).obj.carrier) (x : P.module.toDGModule.carrier) :
    (show R.obj.carrier from P.firstValue ξ (a • x)) =
      (multiplication R).hom.toAlgHom ((leftDerivation R (derivationOfCycle ξ)).1 a) *
        (show R.obj.carrier from P.map.1 x) +
      twist R.obj ((multiplication R).hom.toAlgHom a) *
        (show R.obj.carrier from P.firstValue ξ x) := by
  let e : P.module.toDGModule.carrier →+ R.obj.carrier := P.map.1
  have he (b : (tensor R R).obj.carrier) (y : P.module.toDGModule.carrier) :
      e (b • y) = (multiplication R).hom.toAlgHom b * e y := map_smul_eq P.map b y
  change e (P.module.connection _ (a • x)) = _
  rw [P.module.connection_smul, map_add, he, he, Twist.map_twist]
  rfl

theorem secondPart_mem {m : ℤ} {x : P.module.toDGModule.carrier}
    (hx : x ∈ P.module.toDGModule.deg m) :
    P.secondPart x ∈ (differentials R).deg m := by
  have h : P.liftMap x ∈ (firstNeighbourhood R).obj.deg m := by
    have h := P.lift_mem.1 hx
    rw [add_zero] at h
    exact h
  exact sub_mem ((derivationSection R).hom.map_mem ((augmentation R).hom.map_mem h)) h

theorem firstValue_sub_secondValue_mem :
    P.firstValue ξ - P.secondValue ξ ∈
      gradedHom P.module.toDGModule (diagonalModule R) (-1) := by
  let δ := leftDerivation R (derivationOfCycle ξ)
  refine ⟨fun {m x} hx => sub_mem ?_ (ξ.2.1.1 (P.secondPart_mem hx)), fun {e a} ha x => ?_⟩
  · exact homCycles_zero_mem P.map (P.module.connection_mem δ hx)
  · let f : P.module.toDGModule.carrier →+ R.obj.carrier := P.firstValue ξ
    let s : P.module.toDGModule.carrier →+ R.obj.carrier := P.secondValue ξ
    have h1 := P.firstValue_smul ξ a x
    have h2 := P.secondValue_smul ξ a x
    change f (a • x) - s (a • x) = ((-1 * e).negOnePow : ℤ) •
      ((multiplication R).hom.toAlgHom a * (f x - s x))
    refine (congrArg₂ (fun p q : R.obj.carrier => p - q) h1 h2).trans ?_
    rw [add_sub_add_left_eq_sub, ← mul_sub, twist_apply ((multiplication R).hom.map_mem ha),
      smul_mul_assoc, neg_one_mul, Int.negOnePow_neg]
    rfl

theorem homD_firstValue : homD P.module.toDGModule (diagonalModule R) (-1) (P.firstValue ξ) =
    P.map.1.comp (P.module.chiMap (leftDerivation R (derivationOfCycle ξ))) := by
  have h := homD_comp (M := P.module.toDGModule) (P := diagonalModule R) 0 (-1) P.map.1
    (P.module.connection (leftDerivation R (derivationOfCycle ξ)))
  rw [show homD _ _ 0 P.map.1 = 0 from P.map.2.2, AddMonoidHom.zero_comp, zero_add,
    Int.negOnePow_zero, Units.val_one, one_smul, add_zero] at h
  exact h

/-- **The Hochschild class of a class `ξ` is the operator of the derivation of `ξ` on the first
factor.** -/
theorem tangentClass_eq_chi : P.tangentClass (show (-1 : ℤ) + -1 = -2 by norm_num) (homClass ξ) =
    P.module.chi (leftDerivation R (derivationOfCycle ξ)) := by
  refine (SemifreeModule.homComp_bijective P.isQuasiIsoMap (-2)).1 ?_
  rw [homComp_tangentClass]
  have key : homD P.module.toDGModule (diagonalModule R) (-2 + 1)
      (P.firstValue ξ - P.secondValue ξ) =
        P.map.1.comp (P.module.chiMap (leftDerivation R (derivationOfCycle ξ))) -
          (show (conormalSheaf R).carrier →+ (diagonalModule R).carrier from ξ.1).comp
            P.conormalBoundary := by
    rw [show (-2 + 1 : ℤ) = -1 by norm_num, map_sub, homD_firstValue, homD_secondValue]
  refine (QuotientAddGroup.eq_iff_sub_mem.2 ?_).symm
  exact AddSubgroup.mem_addSubgroupOf.2 ⟨P.firstValue ξ - P.secondValue ξ,
    P.firstValue_sub_secondValue_mem ξ, key⟩

/-- **The Hochschild classes of the classes of degree two are central.** -/
theorem tangentClass_comm {n l : ℤ} (h : -2 + n = l) (h' : n + -2 = l)
    (ξ : homHomology (differentials R) (DGModule.self R.obj) (-1)) (b : P.Hochschild n) :
    homComp h' (P.tangentClass (show (-1 : ℤ) + -1 = -2 by norm_num) ξ) b =
      homComp h b (P.tangentClass (show (-1 : ℤ) + -1 = -2 by norm_num) ξ) := by
  obtain ⟨ξ, rfl⟩ := QuotientAddGroup.mk_surjective ξ
  rw [tangentClass_eq_chi]
  exact SemifreeModule.chi_natural _ P.module h h' b

end DiagonalResolution

end DerivedGeometry.DG
