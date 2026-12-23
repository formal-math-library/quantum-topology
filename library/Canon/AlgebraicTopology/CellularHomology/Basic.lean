import Canon.Algebra.Homology.Kunneth
import Canon.Topology.CWComplex.Classical.Basic
import Canon.Topology.Homotopy.NDRPair
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Homotopy.HomotopyGroup

open CategoryTheory Limits Set unitInterval
open scoped Topology Topology.Homotopy MonoidalCategory

universe u

noncomputable section

namespace Topology

variable (Y : Type u) [TopologicalSpace Y]

abbrev PointedQuotient (A : Set Y) : Type u :=
  Quot fun p q : Y ⊕ Unit ↦ Sum.elim (· ∈ A) (fun _ ↦ True) p ∧ Sum.elim (· ∈ A) (fun _ ↦ True) q

def PointedQuotient.base (A : Set Y) : PointedQuotient Y A := Quot.mk _ (.inr ())

variable {Y} in
def PointedQuotient.mk (A : Set Y) : C(Y, PointedQuotient Y A) :=
  ⟨fun y ↦ Quot.mk _ (.inl y), continuous_quot_mk.comp continuous_inl⟩

variable {Y} in
def PointedQuotient.map {Z : Type u} [TopologicalSpace Z] {A : Set Y} {B : Set Z} (f : C(Y, Z))
    (hf : MapsTo f A B) : C(PointedQuotient Y A, PointedQuotient Z B) where
  toFun := Quot.lift (fun p ↦ Quot.mk _ (Sum.elim (fun y ↦ .inl (f y)) .inr p)) fun p q h ↦
    Quot.sound ⟨by cases p <;> [exact hf h.1; trivial], by cases q <;> [exact hf h.2; trivial]⟩
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp
    ((continuous_inl.comp f.continuous).sumElim continuous_inr))

abbrev ReducedSuspension (y₀ : Y) : Type u :=
  Quot fun p q : Y × I ↦ (p.1 = y₀ ∨ p.2 = 0 ∨ p.2 = 1) ∧ (q.1 = y₀ ∨ q.2 = 0 ∨ q.2 = 1)

def ReducedSuspension.base (y₀ : Y) : ReducedSuspension Y y₀ := Quot.mk _ (y₀, 0)

variable {Y} in
def ReducedSuspension.map {Z : Type u} [TopologicalSpace Z] {y₀ : Y} {z₀ : Z} (f : C(Y, Z))
    (hf : f y₀ = z₀) : C(ReducedSuspension Y y₀, ReducedSuspension Z z₀) where
  toFun := Quot.lift (fun p ↦ Quot.mk _ (f p.1, p.2)) fun p q h ↦ Quot.sound
    ⟨h.1.imp_left fun e ↦ (congrArg f e).trans hf, h.2.imp_left fun e ↦ (congrArg f e).trans hf⟩
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp (by fun_prop))

abbrev InclusionCofiber (A : Set Y) : Type u :=
  Quot fun p q : (Y ⊕ A × I) ⊕ Unit ↦ (∃ a : A, p = .inl (.inl a) ∧ q = .inl (.inr (a, 0))) ∨
    ∃ a : A, p = .inl (.inr (a, 1)) ∧ q = .inr ()

def InclusionCofiber.collapseCone (A : Set Y) : C(InclusionCofiber Y A, PointedQuotient Y A) where
  toFun := Quot.lift (Sum.elim (Sum.elim (fun y ↦ Quot.mk _ (.inl y)) fun _ ↦ Quot.mk _ (.inr ()))
      fun _ ↦ Quot.mk _ (.inr ())) (by
    rintro _ _ (⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩)
    · exact Quot.sound ⟨a.2, trivial⟩
    · rfl)
  continuous_toFun := continuous_quot_lift _
    (((continuous_quot_mk.comp continuous_inl).sumElim continuous_const).sumElim continuous_const)

def InclusionCofiber.collapseBase (A : Set Y) : C(InclusionCofiber Y A,
    ReducedSuspension (PointedQuotient A ∅) (PointedQuotient.base A ∅)) where
  toFun := Quot.lift (Sum.elim (Sum.elim (fun _ ↦ ReducedSuspension.base _ _)
      fun p ↦ Quot.mk _ (Quot.mk _ (.inl p.1), p.2)) fun _ ↦ ReducedSuspension.base _ _) (by
    rintro _ _ (⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩)
    · exact Quot.sound ⟨.inr (.inl rfl), .inr (.inl rfl)⟩
    · exact Quot.sound ⟨.inr (.inr rfl), .inr (.inl rfl)⟩)
  continuous_toFun := continuous_quot_lift _ ((continuous_const.sumElim
    (continuous_quot_mk.comp ((continuous_quot_mk.comp (continuous_inl.comp continuous_fst)).prodMk
      continuous_snd))).sumElim continuous_const)

structure TripleBoundaryMap (A : Set Y) (B : Set A) where
  toContinuousMap : C(PointedQuotient Y A, ReducedSuspension (PointedQuotient A B)
    (PointedQuotient.base A B))
  homotopicRel : (toContinuousMap.comp (InclusionCofiber.collapseCone Y A)).HomotopicRel
    ((ReducedSuspension.map (PointedQuotient.map (.id A) (mapsTo_empty _ B)) rfl).comp
      (InclusionCofiber.collapseBase Y A)) {Quot.mk _ (.inr ())}
  isNDR : Nonempty (ContinuousMap.NDRPair A)

abbrev CWSpace.TopologicalBoundaryMap (X : Type u) [TopologicalSpace X] [CWSpace X] (n : ℕ) :=
  TripleBoundaryMap (RelCWComplex.skeletonLT (univ : Set X) (n + 1))
    {x | (x : X) ∈ RelCWComplex.skeletonLT (univ : Set X) n}
    {x | ((x : RelCWComplex.skeletonLT (univ : Set X) (n + 1)) : X) ∈
      RelCWComplex.skeletonLT (univ : Set X) (n - 1 : ℕ)}

end Topology

open Topology

variable {X : Type u} [TopologicalSpace X] {x₀ : X}

variable (X x₀) in
def ProvisionalReducedHomology : ℕ → Type u
  | 0 => {c : ZerothHomotopy X // c ≠ ZerothHomotopy.mk x₀} →₀ ℤ
  | 1 => Additive (Abelianization (HomotopyGroup.Pi 1 X x₀))
  | n + 2 => Additive (HomotopyGroup.Pi (n + 2) X x₀)

instance ProvisionalReducedHomology.instAddCommGroup :
    ∀ n, AddCommGroup (ProvisionalReducedHomology X x₀ n)
  | 0 => inferInstanceAs (AddCommGroup (_ →₀ ℤ))
  | 1 => inferInstanceAs (AddCommGroup (Additive (Abelianization _)))
  | n + 2 => inferInstanceAs (AddCommGroup (Additive (HomotopyGroup.Pi (n + 2) X x₀)))

def GenLoop.suspension {n : ℕ} (f : Ω^ (Fin n) X x₀) :
    Ω^ (Fin (n + 1)) (ReducedSuspension X x₀) (ReducedSuspension.base X x₀) :=
  ⟨⟨fun y ↦ Quot.mk _ (f fun i ↦ y i.castSucc, y (Fin.last n)), continuous_quot_mk.comp
    ((f.1.continuous.comp (continuous_pi fun i ↦ continuous_apply i.castSucc)).prodMk
      (continuous_apply _))⟩, fun y ⟨i, hi⟩ ↦ by
    induction i using Fin.lastCases with
    | last => exact Quot.sound ⟨.inr hi, .inr (.inl rfl)⟩
    | cast j => exact Quot.sound ⟨.inl (f.2 _ ⟨j, hi⟩), .inr (.inl rfl)⟩⟩

def HomotopyGroup.suspension (n : ℕ) :
    HomotopyGroup.Pi n X x₀ → HomotopyGroup.Pi (n + 1) (ReducedSuspension X x₀) (.base X x₀) :=
  Quotient.map GenLoop.suspension fun f g h ↦ h.map fun H ↦
    { toFun := fun p ↦ Quot.mk _ (H (p.1, fun i ↦ p.2 i.castSucc), p.2 (Fin.last n))
      continuous_toFun := continuous_quot_mk.comp ((H.continuous.comp (continuous_fst.prodMk
        (continuous_pi fun i ↦ (continuous_apply i.castSucc).comp continuous_snd))).prodMk
          ((continuous_apply _).comp continuous_snd))
      map_zero_left := fun y ↦ congrArg (fun a ↦ Quot.mk _ (a, y (Fin.last n))) (H.apply_zero _)
      map_one_left := fun y ↦ congrArg (fun a ↦ Quot.mk _ (a, y (Fin.last n))) (H.apply_one _)
      prop' := fun t y ⟨i, hi⟩ ↦ by
        induction i using Fin.lastCases with
        | last => exact Quot.sound ⟨.inr hi, .inr hi⟩
        | cast j =>
          exact congrArg (fun a ↦ Quot.mk _ (a, y (Fin.last n))) (H.eq_fst t ⟨j, hi⟩) }

def HomotopyGroup.suspensionHom (n : ℕ) :
    HomotopyGroup.Pi (n + 1) X x₀ →* HomotopyGroup.Pi (n + 2) (ReducedSuspension X x₀) (.base X x₀)
    where
  toFun := HomotopyGroup.suspension (n + 1)
  map_one' := congrArg (Quotient.mk _) (GenLoop.ext _ _ fun _ ↦ Quot.sound ⟨.inl rfl, .inl rfl⟩)
  map_mul' a b := Quotient.inductionOn₂ a b fun p q ↦
    (congrArg (HomotopyGroup.suspension (n + 1)) (HomotopyGroup.mul_spec (i := 0))).trans <|
      (congrArg (Quotient.mk _) (GenLoop.ext _ _ fun y ↦ by
        simp only [GenLoop.suspension, GenLoop.transAt, GenLoop.copy, GenLoop.mk_apply,
          ContinuousMap.coe_mk]
        split_ifs <;> congr 3 <;> funext i <;>
          simp only [Fin.castSucc_zero, Function.update_apply, Fin.castSucc_eq_zero_iff])).trans
        (HomotopyGroup.mul_spec (i := Fin.castSucc 0) (p := GenLoop.suspension p)
          (q := GenLoop.suspension q)).symm

def ProvisionalReducedHomology.suspension : ∀ n, ProvisionalReducedHomology X x₀ n →+
    ProvisionalReducedHomology (ReducedSuspension X x₀) (.base X x₀) (n + 1)
  | 0 => Finsupp.liftAddHom fun c ↦ zmultiplesHom _ (Additive.ofMul (Abelianization.of
      (HomotopyGroup.suspension 0 (HomotopyGroup.pi0EquivZerothHomotopy.symm c.1))))
  | 1 => (Abelianization.lift (HomotopyGroup.suspensionHom 0)).toAdditive
  | n + 2 => (HomotopyGroup.suspensionHom (n + 1)).toAdditive

variable {Y : Type u} [TopologicalSpace Y] {y₀ : Y}

def HomotopyGroup.mapHom (f : C(X, Y)) (hf : f x₀ = y₀) (n : ℕ) :
    HomotopyGroup.Pi (n + 1) X x₀ →* HomotopyGroup.Pi (n + 1) Y y₀ where
  toFun := Quotient.map (fun g ↦ ⟨f.comp g.1, fun y hy ↦ (congrArg f (g.2 y hy)).trans hf⟩)
    fun _ _ h ↦ h.map fun H ↦ H.compContinuousMap f
  map_one' := congrArg (Quotient.mk _) (GenLoop.ext _ _ fun _ ↦ hf)
  map_mul' a b := Quotient.inductionOn₂ a b fun p q ↦ (congrArg (Quotient.map _ _)
    (HomotopyGroup.mul_spec (i := 0))).trans <| (congrArg (Quotient.mk _) (GenLoop.ext _ _
      fun y ↦ by simp only [GenLoop.transAt, GenLoop.copy, GenLoop.mk_apply,
        ContinuousMap.comp_apply, ContinuousMap.coe_mk]; split_ifs <;> rfl)).trans
          (HomotopyGroup.mul_spec (i := 0)).symm

open Classical in
def ProvisionalReducedHomology.map (f : C(X, Y)) (hf : f x₀ = y₀) :
    ∀ n, ProvisionalReducedHomology X x₀ n →+ ProvisionalReducedHomology Y y₀ n
  | 0 => Finsupp.liftAddHom fun c ↦ zmultiplesHom _ <|
      let d : ZerothHomotopy Y := Quotient.map f (fun _ _ (h : Joined _ _) ↦ h.map f.continuous) c.1
      if h : d = ZerothHomotopy.mk y₀ then 0 else Finsupp.single ⟨d, h⟩ 1
  | 1 => (Abelianization.map (HomotopyGroup.mapHom f hf 0)).toAdditive
  | n + 2 => (HomotopyGroup.mapHom f hf (n + 1)).toAdditive

namespace Topology

def CWSpace.cellularChainGroupMap [CWSpace X] [CWSpace Y] (f : C(X, Y))
    (hf : ∀ n : ℕ, MapsTo f (RelCWComplex.skeletonLT (univ : Set X) n : Set X)
      (RelCWComplex.skeletonLT (univ : Set Y) n : Set Y)) (n : ℕ) :
    ProvisionalReducedHomology (PointedQuotient (RelCWComplex.skeletonLT (univ : Set X) (n + 1))
      {x | (x : X) ∈ RelCWComplex.skeletonLT (univ : Set X) n}) (PointedQuotient.base _ _) n →+
    ProvisionalReducedHomology (PointedQuotient (RelCWComplex.skeletonLT (univ : Set Y) (n + 1))
      {x | (x : Y) ∈ RelCWComplex.skeletonLT (univ : Set Y) n}) (PointedQuotient.base _ _) n :=
  ProvisionalReducedHomology.map (PointedQuotient.map
    (⟨fun x ↦ ⟨f x, hf (n + 1) x.2⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩ :
      C(RelCWComplex.skeletonLT (univ : Set X) (n + 1),
        RelCWComplex.skeletonLT (univ : Set Y) (n + 1)))
    fun _ hx ↦ hf n hx) rfl n

end Topology

namespace ChainComplex

variable {R : Type u} [CommRing R] {K L : ChainComplex (ModuleCat.{u} R) ℤ}

def relativeChains (i : K ⟶ L) : ChainComplex (ModuleCat.{u} R) ℤ := cokernel i

def reducedChains (C : ChainComplex (ModuleCat.{u} R) ℤ) (v : C.X 0) (hv : C.d 0 (-1) v = 0) :
    ChainComplex (ModuleCat.{u} R) ℤ :=
  relativeChains (HomologicalComplex.mkHomFromSingle (K := C) (A := ModuleCat.of R R)
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ v)) fun k hk ↦ by
      obtain rfl : k = -1 := by simp only [ComplexShape.down_Rel] at hk; omega
      exact ModuleCat.hom_ext (LinearMap.ext_ring (by
        simpa only [Int.reduceNeg, ModuleCat.hom_comp, ConcreteCategory.hom_ofHom,
          LinearMap.coe_comp, Function.comp_apply, LinearMap.toSpanSingleton_apply, one_smul,
          ModuleCat.hom_zero, LinearMap.zero_apply] using hv)))

def reducedHomology (C : ChainComplex (ModuleCat.{u} R) ℤ) (v : C.X 0) (hv : C.d 0 (-1) v = 0)
    (n : ℤ) : ModuleCat.{u} R :=
  (reducedChains C v hv).homology n

def withCoefficients (C : ChainComplex (ModuleCat.{u} R) ℤ) (π : ModuleCat.{u} R) :
    ChainComplex (ModuleCat.{u} R) ℤ :=
  ((MonoidalCategory.tensorRight π).mapHomologicalComplex _).obj C

def withCoefficientsMap (C : ChainComplex (ModuleCat.{u} R) ℤ) {π ρ : ModuleCat.{u} R}
    (g : π ⟶ ρ) : C.withCoefficients π ⟶ C.withCoefficients ρ :=
  (NatTrans.mapHomologicalComplex ((MonoidalCategory.tensoringRight _).map g) _).app C

def relativeHomologyWith (i : K ⟶ L) (π : ModuleCat.{u} R) (n : ℤ) : ModuleCat.{u} R :=
  ((relativeChains i).withCoefficients π).homology n

def relativeCochains (i : K ⟶ L) (π : ModuleCat.{u} R) : CochainComplex (ModuleCat.{u} R) ℤ :=
  (relativeChains i).homCochainComplex π

def relativeCohomology (i : K ⟶ L) (π : ModuleCat.{u} R) (n : ℤ) : ModuleCat.{u} R :=
  (relativeCochains i π).homology n

end ChainComplex

def EuclideanSpace.hemisphereCell (n : ℕ) (q : Fin (n + 1)) (ε : ℤˣ)
    (x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun i ↦ if h : (i : ℕ) < q then
    ((ε : ℤ) : ℝ) * (x : EuclideanSpace ℝ (Fin q)).ofLp ⟨i, h⟩
    else if (i : ℕ) = q then ((ε : ℤ) : ℝ) * √(1 - ‖(x : EuclideanSpace ℝ (Fin q))‖ ^ 2) else 0

def EuclideanSpace.sphereSkeleton (n : ℕ) (q : Fin (n + 1)) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x | ‖x‖ = 1 ∧ ∀ i : Fin (n + 1), (q : ℕ) < i → x.ofLp i = 0}

def EuclideanSpace.cubeToBall (q : ℕ) (y : Fin q → ℝ) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 :=
  ⟨(√(‖WithLp.toLp 2 y‖ ^ 2 + (1 - ‖y‖) ^ 2))⁻¹ • WithLp.toLp 2 y, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact inv_mul_le_one_of_le₀ ((le_abs_self _).trans (Real.abs_le_sqrt (by
      nlinarith [sq_nonneg (1 - ‖y‖)]))) (Real.sqrt_nonneg _)⟩

def EuclideanSpace.sphereCellVector (n : ℕ) (q : Fin (n + 1)) (y : Fin q → ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun i ↦ if h : (i : ℕ) < q then y ⟨i, h⟩ else if (i : ℕ) = q then 1 - ‖y‖ else 0

def EuclideanSpace.sphereCellMap (n : ℕ) (q : Fin (n + 1)) (ε : ℤˣ) :
    PartialEquiv (Fin q → ℝ) (EuclideanSpace ℝ (Fin (n + 1))) :=
  have hε : ((ε : ℤ) : ℝ) * ((ε : ℤ) : ℝ) = 1 := by
    have h := congrArg (fun u : ℤˣ ↦ ((u : ℤ) : ℝ)) (Int.units_mul_self ε)
    push_cast at h
    exact h
  have hεa : |((ε : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> push_cast <;> norm_num
  have hlt (y : Fin q → ℝ) (i : Fin q) : (sphereCellVector n q y).ofLp ⟨i, i.2.trans q.2⟩ = y i :=
    by simp only [sphereCellVector, WithLp.ofLp_toLp]; rw [dif_pos i.2]
  have hself (y : Fin q → ℝ) : (sphereCellVector n q y).ofLp q = 1 - ‖y‖ := by
    simp only [sphereCellVector, WithLp.ofLp_toLp, lt_irrefl, ↓reduceDIte, ↓reduceIte]
  have hgt (y : Fin q → ℝ) (i : Fin (n + 1)) (hi : (q : ℕ) < i) :
      (sphereCellVector n q y).ofLp i = 0 := by
    simp only [sphereCellVector, WithLp.ofLp_toLp]; rw [dif_neg (by omega), if_neg (by omega)]
  have hN (y : Fin q → ℝ) : 0 < ‖sphereCellVector n q y‖ := norm_pos_iff.2 fun h ↦ by
    by_cases hy : y = 0
    · have := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x.ofLp q) h
      simp only [hself, hy, norm_zero, sub_zero, WithLp.ofLp_zero, Pi.zero_apply] at this
      exact one_ne_zero this
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
      have := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x.ofLp ⟨i, i.2.trans q.2⟩) h
      simp only [hlt, WithLp.ofLp_zero, Pi.zero_apply] at this
      exact hi this
  { toFun y := ((ε : ℤ) : ℝ) • ‖sphereCellVector n q y‖⁻¹ • sphereCellVector n q y
    invFun x i := ((ε : ℤ) : ℝ) * x.ofLp ⟨i, i.2.trans q.2⟩ /
      (‖fun j : Fin q ↦ x.ofLp ⟨j, j.2.trans q.2⟩‖ + |x.ofLp q|)
    source := Metric.ball 0 1
    target := {x | x ∈ sphereSkeleton n q ∧ 0 < ((ε : ℤ) : ℝ) * x.ofLp q}
    map_source' y hy := by
      refine ⟨⟨?_, fun i hi ↦ ?_⟩, ?_⟩
      · rw [norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hN y).ne',
          Real.norm_eq_abs, hεa, mul_one]
      · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hgt y i hi, mul_zero]
      · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hself]
        rw [← mul_assoc, hε, one_mul]
        exact mul_pos (inv_pos.2 (hN y)) (sub_pos.2 (mem_ball_zero_iff.1 hy))
    map_target' x hx := by
      have hq : 0 < |x.ofLp q| := abs_pos.2 fun h ↦ by
        simp only [mem_ofPred_eq, h, mul_zero, lt_self_iff_false, and_false] at hx
      have hs : 0 < ‖fun j : Fin q ↦ x.ofLp ⟨j, j.2.trans q.2⟩‖ + |x.ofLp q| :=
        add_pos_of_nonneg_of_pos (norm_nonneg _) hq
      rw [mem_ball_zero_iff]
      have e : (fun i : Fin q ↦ ((ε : ℤ) : ℝ) * x.ofLp ⟨i, i.2.trans q.2⟩ /
          (‖fun j : Fin q ↦ x.ofLp ⟨j, j.2.trans q.2⟩‖ + |x.ofLp q|)) =
          (((ε : ℤ) : ℝ) / (‖fun j : Fin q ↦ x.ofLp ⟨j, j.2.trans q.2⟩‖ + |x.ofLp q|)) •
            fun j : Fin q ↦ x.ofLp ⟨j, j.2.trans q.2⟩ := by
        funext i; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [e, norm_smul, Real.norm_eq_abs, abs_div, hεa, abs_of_pos hs, div_mul_eq_mul_div, one_mul,
        div_lt_one hs]
      linarith
    left_inv' y hy := by
      have hy' : ‖y‖ < 1 := mem_ball_zero_iff.1 hy
      have hNy := hN y
      set N := ‖sphereCellVector n q y‖
      have e : (fun j : Fin q ↦ (((ε : ℤ) : ℝ) • N⁻¹ • sphereCellVector n q y).ofLp
          ⟨j, j.2.trans q.2⟩) = (((ε : ℤ) : ℝ) * N⁻¹) • y := by
        funext j
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hlt]
        ring
      have eq : (((ε : ℤ) : ℝ) • N⁻¹ • sphereCellVector n q y).ofLp q =
          ((ε : ℤ) : ℝ) * (N⁻¹ * (1 - ‖y‖)) := by
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hself]
      have hden : ‖(((ε : ℤ) : ℝ) * N⁻¹) • y‖ + |((ε : ℤ) : ℝ) * (N⁻¹ * (1 - ‖y‖))| = N⁻¹ := by
        simp only [norm_smul, Real.norm_eq_abs, abs_mul, hεa, abs_inv, abs_of_pos hNy,
          abs_of_pos (sub_pos.2 hy'), one_mul]
        ring
      funext i
      simp only
      rw [e, eq, hden, div_eq_iff (inv_ne_zero hNy.ne')]
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hlt]
      linear_combination (N⁻¹ * y i) * hε
    right_inv' x hx := by
      obtain ⟨⟨hx1, hx0⟩, hxq⟩ := hx
      set s := ‖fun j : Fin q ↦ x.ofLp ⟨j, j.2.trans q.2⟩‖ + |x.ofLp q|
      have hq : |x.ofLp q| = ((ε : ℤ) : ℝ) * x.ofLp q := by
        rw [← abs_of_pos hxq, abs_mul, hεa, one_mul]
      have hs : 0 < s := add_pos_of_nonneg_of_pos (norm_nonneg _) (hq ▸ hxq)
      set y : Fin q → ℝ := fun i ↦ ((ε : ℤ) : ℝ) * x.ofLp ⟨i, i.2.trans q.2⟩ / s
      have hy : y = (((ε : ℤ) : ℝ) / s) • fun j : Fin q ↦ x.ofLp ⟨j, j.2.trans q.2⟩ := by
        funext i; simp only [y, Pi.smul_apply, smul_eq_mul]; ring
      have hny : ‖y‖ = s⁻¹ * ‖fun j : Fin q ↦ x.ofLp ⟨j, j.2.trans q.2⟩‖ := by
        rw [hy, norm_smul, Real.norm_eq_abs, abs_div, hεa, abs_of_pos hs, one_div]
      have hv : sphereCellVector n q y = (((ε : ℤ) : ℝ) / s) • x := by
        ext i
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        rcases lt_trichotomy (i : ℕ) q with h | h | h
        · have := hlt y ⟨i, h⟩
          simp only [Fin.eta] at this
          rw [this]
          simp only [y]
          ring
        · obtain rfl : i = q := Fin.ext h
          rw [hself, hny]
          field_simp
          linarith
        · rw [hgt y i h, hx0 i h, mul_zero]
      change ((ε : ℤ) : ℝ) • ‖sphereCellVector n q y‖⁻¹ • sphereCellVector n q y = x
      rw [hv, norm_smul, hx1, Real.norm_eq_abs, abs_div, hεa, abs_of_pos hs, smul_smul, smul_smul,
        mul_one]
      field_simp
      rw [sq, hε, one_smul] }

namespace EuclideanSpace

instance instCWComplexSphere (n : ℕ) :
    Topology.CWComplex (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  have hεa (ε : ℤˣ) : |((ε : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> push_cast <;> norm_num
  have hself (q : Fin (n + 1)) (y : Fin q → ℝ) : (sphereCellVector n q y).ofLp q = 1 - ‖y‖ := by
    simp only [sphereCellVector, WithLp.ofLp_toLp, lt_irrefl, ↓reduceDIte, ↓reduceIte]
  have hne (q : Fin (n + 1)) (y : Fin q → ℝ) : sphereCellVector n q y ≠ 0 := fun h ↦ by
    by_cases hy : y = 0
    · have := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x.ofLp q) h
      simp only [hself, hy, norm_zero, sub_zero, WithLp.ofLp_zero, Pi.zero_apply] at this
      exact one_ne_zero this
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
      have := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x.ofLp ⟨i, i.2.trans q.2⟩) h
      simp only [sphereCellVector, WithLp.ofLp_toLp, i.2, ↓reduceDIte, WithLp.ofLp_zero,
        Pi.zero_apply] at this
      exact hi this
  have hnorm (q : Fin (n + 1)) (ε : ℤˣ) (y : Fin q → ℝ) : ‖sphereCellMap n q ε y‖ = 1 := by
    change ‖((ε : ℤ) : ℝ) • ‖sphereCellVector n q y‖⁻¹ • sphereCellVector n q y‖ = 1
    rw [norm_smul, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne q y)), Real.norm_eq_abs, hεa, mul_one]
  have hle (q : Fin (n + 1)) (ε : ℤˣ) (y : Fin q → ℝ) (hy : ‖y‖ = 1) (i : Fin (n + 1))
      (hi : (q : ℕ) ≤ i) : (sphereCellMap n q ε y).ofLp i = 0 := by
    change (((ε : ℤ) : ℝ) • ‖sphereCellVector n q y‖⁻¹ • sphereCellVector n q y).ofLp i = 0
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rcases hi.lt_or_eq with hi | hi
    · simp only [sphereCellVector, WithLp.ofLp_toLp]
      rw [dif_neg (by omega), if_neg (by omega), mul_zero, mul_zero]
    · obtain rfl : q = i := Fin.ext hi
      rw [hself, hy, sub_self, mul_zero, mul_zero]
  have hcont (q : Fin (n + 1)) (ε : ℤˣ) : Continuous (sphereCellMap n q ε) := by
    have hv : Continuous (sphereCellVector n q) := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
      by_cases h : (i : ℕ) < q
      · simp only [h, ↓reduceDIte]
        fun_prop
      · by_cases h' : (i : ℕ) = q
        · simp only [h', lt_irrefl, ↓reduceDIte, ↓reduceIte]
          fun_prop
        · simp only [h, h', ↓reduceDIte, ↓reduceIte]
          fun_prop
    exact (continuous_const (y := ((ε : ℤ) : ℝ))).smul
      ((hv.norm.inv₀ fun y ↦ norm_ne_zero_iff.2 (hne q y)).smul hv)
  have hcov (x : EuclideanSpace ℝ (Fin (n + 1))) (hx : ‖x‖ = 1) (m : ℕ)
      (h : ∀ i : Fin (n + 1), m ≤ (i : ℕ) → x.ofLp i = 0) :
      ∃ (q : Fin (n + 1)) (ε : ℤˣ), (q : ℕ) < m ∧ x ∈ (sphereCellMap n q ε).target := by
    induction m with
    | zero =>
      obtain rfl : x = 0 := by ext i; exact h i (Nat.zero_le _)
      simp only [norm_zero, zero_ne_one] at hx
    | succ m ih =>
      by_cases hm : m < n + 1
      · by_cases hxm : x.ofLp ⟨m, hm⟩ = 0
        · obtain ⟨q, ε, hq, hmem⟩ := ih fun i hi ↦ by
            rcases hi.lt_or_eq with hi | hi
            · exact h i hi
            · obtain rfl : (⟨m, hm⟩ : Fin (n + 1)) = i := Fin.ext hi
              exact hxm
          exact ⟨q, ε, by omega, hmem⟩
        · have hsk : x ∈ sphereSkeleton n ⟨m, hm⟩ := ⟨hx, fun i hi ↦ h i hi⟩
          rcases lt_or_gt_of_ne hxm with hneg | hpos
          · exact ⟨⟨m, hm⟩, -1, Nat.lt_succ_self m, hsk, by push_cast; linarith⟩
          · exact ⟨⟨m, hm⟩, 1, Nat.lt_succ_self m, hsk, by push_cast; linarith⟩
      · obtain ⟨q, ε, hq, hmem⟩ := ih fun i hi ↦ absurd i.2 (by omega)
        exact ⟨q, ε, by omega, hmem⟩
  have himage (q : Fin (n + 1)) (ε : ℤˣ) :
      sphereCellMap n q ε '' Metric.ball 0 1 = (sphereCellMap n q ε).target :=
    (sphereCellMap n q ε).image_source_eq_target
  Topology.CWComplex.mkFinite _ (fun k ↦ {ε : ℤˣ // k ≤ n})
    (fun k ε ↦ sphereCellMap n ⟨k, Nat.lt_succ_of_le ε.2⟩ ε.1)
    (Filter.eventually_atTop.2 ⟨n + 1, fun _ hk ↦ ⟨fun ε ↦ by have := ε.2; omega⟩⟩)
    (fun _ ↦ inferInstance)
    (fun _ _ ↦ rfl)
    (fun _ _ ↦ (hcont _ _).continuousOn)
    (by
      rintro k ⟨ε, hk⟩
      refine continuousOn_pi.2 fun i ↦ ContinuousOn.div (by fun_prop) (by fun_prop) ?_
      rintro x ⟨-, hx⟩
      exact (add_pos_of_nonneg_of_pos (norm_nonneg _)
        (abs_pos.2 fun h ↦ by simp only [h, mul_zero, lt_self_iff_false] at hx)).ne')
    (by
      rintro ⟨k, ε, hk⟩ - ⟨k', ε', hk'⟩ - hne
      change Disjoint (sphereCellMap n ⟨k, Nat.lt_succ_of_le hk⟩ ε '' Metric.ball 0 1)
        (sphereCellMap n ⟨k', Nat.lt_succ_of_le hk'⟩ ε' '' Metric.ball 0 1)
      rw [himage, himage]
      refine Set.disjoint_left.2 fun x ⟨⟨_, hx0⟩, hx⟩ ⟨⟨_, hx0'⟩, hx'⟩ ↦ ?_
      rcases lt_trichotomy k k' with h | rfl | h
      · simp only [hx0 ⟨k', Nat.lt_succ_of_le hk'⟩ h, mul_zero, lt_self_iff_false] at hx'
      ·
        refine hne (congrArg _ (Subtype.ext ?_))
        rcases Int.units_eq_one_or ε with rfl | rfl <;>
          rcases Int.units_eq_one_or ε' with rfl | rfl <;>
          first | rfl | (push_cast at hx hx'; linarith)
      · simp only [hx0' ⟨k, Nat.lt_succ_of_le hk⟩ h, mul_zero, lt_self_iff_false] at hx)
    (by
      rintro k ⟨ε, hk⟩ y hy
      obtain ⟨q, ε', hq, hmem⟩ := hcov _ (hnorm ⟨k, Nat.lt_succ_of_le hk⟩ ε y) k
        (hle ⟨k, Nat.lt_succ_of_le hk⟩ ε y (mem_sphere_zero_iff_norm.1 hy))
      refine mem_iUnion₂.2 ⟨q, hq, mem_iUnion.2 ⟨⟨ε', Nat.lt_succ_iff.1 q.2⟩, ?_⟩⟩
      rw [← himage] at hmem
      exact image_mono Metric.ball_subset_closedBall hmem)
    (by
      ext x
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
        obtain ⟨ε, y, -, rfl⟩ := mem_iUnion.1 hk
        exact mem_sphere_zero_iff_norm.2 (hnorm _ _ _)
      · obtain ⟨q, ε, -, hmem⟩ := hcov x (mem_sphere_zero_iff_norm.1 hx) (n + 1)
          fun i hi ↦ absurd i.2 (by omega)
        rw [← himage] at hmem
        exact mem_iUnion.2 ⟨q, mem_iUnion.2 ⟨⟨ε, Nat.lt_succ_iff.1 q.2⟩,
          image_mono Metric.ball_subset_closedBall hmem⟩⟩)

end EuclideanSpace

namespace Topology.RelCWComplex

variable [T2Space X] (C : Set X) {D : Set X} [RelCWComplex C D]

def prismSkeleton (n : ℕ) : Set (X × I) :=
  {p | p.1 ∈ skeletonLT C (n + 1) ∧ (p.2 = 0 ∨ p.2 = 1) ∨ p.1 ∈ skeletonLT C n}

def prismBoundary (n : ℕ) : Set ((Fin n → ℝ) × I) :=
  {p | p.1 ∈ Metric.closedBall 0 1 ∧ (p.1 ∈ Metric.sphere 0 1 ∨ p.2 = 0 ∨ p.2 = 1)}

def deformationCochain {n : ℕ} (H : C(prismSkeleton C n, Y)) (j : cell C n) :
    Quot (@ContinuousMap.Homotopic (prismBoundary n) Y _ _) :=
  Quot.mk _ (H.comp ⟨fun p ↦ ⟨(map n j p.1.1, p.1.2), p.2.2.elim
      (fun h ↦ .inr (cellFrontier_subset_skeletonLT n j ⟨_, h, rfl⟩))
      fun h ↦ .inl ⟨closedCell_subset_skeletonLT n j ⟨_, p.2.1, rfl⟩, h⟩⟩,
    (((continuousOn n j).comp_continuous (continuous_fst.comp continuous_subtype_val)
      fun p ↦ p.2.1).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩)

end Topology.RelCWComplex
