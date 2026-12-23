import Canon.Lemmas.ClassicalLanglands.Picard.TablePoints
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Smooth.Fiber

/-!
# Disjoint points over an étale cover

Disjoint points are determined by their table up to nilpotent elements. So over the parameters of
any table they are the points of an étale cover: an open part of a power of the algebra of the
table.

## Main results

* `ClassicalLanglands.Picard.CoordTable.IsAt.eq_of_isNilpotent_sub`: the table determines the
  points.
* `ClassicalLanglands.Picard.CoordTable.IsAt.exists_etale`: disjoint points at one value of the
  parameters are points over an étale cover.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.CoordTable

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A] {ι : Type u} [Fintype ι]
  [DecidableEq ι] {b : ι → A} {R : Type u} [CommRing R] [Algebra k R]
  {φ : CoordTable (k := k) b R}

/-- The functions with the given table are combinations of the family. -/
private theorem sum_smul_mk (a : A) :
    ∑ l, φ.toLinearMap a l • Ideal.Quotient.mk φ.ideal (1 ⊗ₜ b l) =
      Ideal.Quotient.mk φ.ideal (1 ⊗ₜ a) := by
  refine Eq.trans ?_ ((combination_apply b φ.ideal (φ.toLinearMap a)).trans
    (Ideal.Quotient.eq.2 (φ.relation_mem a)).symm)
  rw [combination, LinearMap.sum_apply]
  rfl

/-- Points with the given table are points of the algebra of the table. -/
private theorem exists_algHom {S : Type u} [CommRing S] [Algebra k S] [Algebra R S]
    [IsScalarTower k R S] (p : A →ₐ[k] S)
    (hp : ∀ a, ∑ l, algebraMap R S (φ.toLinearMap a l) * p (b l) = p a) :
    ∃ q : (R ⊗[k] A) ⧸ φ.ideal →ₐ[R] S, ∀ a, q (Ideal.Quotient.mk φ.ideal (1 ⊗ₜ a)) = p a := by
  let q : R ⊗[k] A →ₐ[R] S :=
    Algebra.TensorProduct.lift (Algebra.ofId R S) p fun _ _ ↦ .all _ _
  have hq (c a) : q (c ⊗ₜ a) = algebraMap R S c * p a :=
    Algebra.TensorProduct.lift_tmul _ _ _ _ _
  refine ⟨Ideal.Quotient.liftₐ φ.ideal q fun u hu ↦ ?_, fun a ↦ (hq 1 a).trans (by simp)⟩
  rw [φ.ideal_eq_span] at hu
  refine (Ideal.span_le (I := RingHom.ker q)).2 ?_ hu
  rintro _ ⟨a, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, relation, map_sub, map_sum, hq, map_one, one_mul,
    ← hp, sub_eq_zero]
  exact Finset.sum_congr rfl fun l _ ↦ (hq _ _).symm

variable (R) in
/-- The powers of a free algebra. -/
private theorem exists_power (ι : Type u) [Finite ι] (Q : Type u) [CommRing Q] [Algebra R Q]
    [Module.Free R Q] [Module.Finite R Q] :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra R T) (p : ι → Q →ₐ[R] T) (_ : Module.Flat R T)
      (_ : Algebra.FinitePresentation R T), ∀ {S : Type u} [CommRing S] [Algebra R S]
        (q : ι → Q →ₐ[R] S), ∃! g : T →ₐ[R] S, ∀ i, g.comp (p i) = q i := by
  classical
  have := Fintype.ofFinite ι
  let T := ⨂[R] _ : ι, Q
  have B := Basis.piTensorProduct (R := R) fun _ : ι ↦ Module.Free.chooseBasis R Q
  have : Module.Free R T := .of_basis B
  have : Module.Finite R T := .of_basis B
  have : Module.FinitePresentation R T := Module.finitePresentation_of_projective R T
  let p (i : ι) : Q →ₐ[R] T := PiTensorProduct.singleAlgHom (R := R) (A := fun _ ↦ Q) i
  refine ⟨T, inferInstance, inferInstance, p, inferInstance, .of_finitePresentation R T,
    fun {S} _ _ q ↦ ?_⟩
  let g : T →ₐ[R] S := PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebra R ι S).compLinearMap fun i ↦ (q i).toLinearMap) (by simp)
    (by simp [Finset.prod_mul_distrib])
  have hg (i) : g.comp (p i) = q i := AlgHom.ext fun u ↦ by
    refine (PiTensorProduct.lift.tprod _).trans
      ((Finset.prod_eq_single i (fun j _ hj ↦ ?_) (by simp)).trans ?_)
    · exact (congrArg (q j) (Pi.mulSingle_eq_of_ne (M := fun _ ↦ Q) hj u)).trans (map_one _)
    · exact congrArg (q i) (Pi.mulSingle_eq_same (M := fun _ ↦ Q) i u)
  exact ⟨g, hg, fun g' hg' ↦ PiTensorProduct.algHom_ext fun i ↦ (hg' i).trans (hg i).symm⟩

namespace IsAt

section

variable {x : ι → A →ₐ[k] R} (hx : φ.IsAt x)
include hx

/-- Points with the same table that are equal up to nilpotent elements are equal. -/
theorem eq_of_isNilpotent_sub {y : ι → A →ₐ[k] R} (hy : φ.IsAt y)
    (h : ∀ i a, IsNilpotent (x i a - y i a)) : x = y := by
  refine funext fun i ↦ AlgHom.ext fun a ↦ ?_
  set U := Matrix.of fun i l ↦ x i (b l)
  let w := U⁻¹.mulVec (Pi.single i 1)
  have hw (j) : ∑ l, w l * x j (b l) = (Pi.single i 1 : ι → R) j := by
    have : U.mulVec w = Pi.single i 1 := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hx.isUnit_det, Matrix.one_mulVec]
    rw [← this]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  let v : ι → R := fun m ↦ ∑ l, w l * φ.toLinearMap (b l * a) m
  have hv {p : ι → A →ₐ[k] R} (hp : φ.IsAt p) (j) :
      ∑ m, v m * p j (b m) = (∑ l, w l * p j (b l)) * p j a := by
    simp only [v, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_assoc, ← _root_.map_mul, ← hp.sum_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ mul_assoc _ _ _
  have hvw : v = x i a • w := by
    refine Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 hx.isUnit_det)
      (funext fun j ↦ ?_)
    calc U.mulVec v j = ∑ m, v m * x j (b m) := Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
      _ = x i a * (Pi.single i 1 : ι → R) j := by
        rw [hv hx, hw]
        obtain rfl | hj := eq_or_ne j i
        · exact mul_comm _ _
        · rw [Pi.single_eq_of_ne hj, zero_mul, mul_zero]
      _ = U.mulVec (x i a • w) j := by
        rw [Matrix.mulVec_smul, ← hw, Pi.smul_apply, smul_eq_mul]
        exact congrArg _ (Finset.sum_congr rfl fun l _ ↦ mul_comm _ _)
  have hu : IsUnit (∑ l, w l * y i (b l)) := by
    have h1 : ∑ l, w l * y i (b l) = 1 - ∑ l, w l * (x i (b l) - y i (b l)) := by
      simp only [mul_sub, Finset.sum_sub_distrib, hw, Pi.single_eq_same, sub_sub_cancel]
    rw [h1]
    exact (mem_nilradical.1 (Ideal.sum_mem _ fun l _ ↦
      Ideal.mul_mem_left _ _ (mem_nilradical.2 (h i (b l))))).isUnit_one_sub
  have h1 := hv hy i
  rw [hvw] at h1
  refine hu.mul_left_cancel (Eq.trans ?_ h1)
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [Pi.smul_apply, smul_eq_mul]; ring

/-- The points over another algebra. -/
theorem map {S : Type u} [CommRing S] [Algebra k S] (f : R →ₐ[k] S) :
    (φ.map f).IsAt fun i ↦ f.comp (x i) where
  isUnit_det := by
    convert! hx.isUnit_det.map f
    exact (AlgHom.map_det f _).symm
  sum_eq a i := by
    rw [AlgHom.comp_apply, ← hx.sum_eq, map_sum]
    exact Finset.sum_congr rfl fun l _ ↦ (_root_.map_mul f _ _).symm

end

/-- An algebra whose maps are determined by disjoint points with a given table is unramified over
the parameters of the table. -/
theorem formallyUnramified {T : Type u} [CommRing T] [Algebra k T] [Algebra R T]
    [IsScalarTower k R T] {x : ι → A →ₐ[k] T}
    (hx : (φ.map (IsScalarTower.toAlgHom k R T)).IsAt x)
    (hext : ∀ {S : Type u} [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
      {g g' : T →ₐ[R] S}, (∀ i a, g (x i a) = g' (x i a)) → g = g') :
    Algebra.FormallyUnramified R T :=
  Algebra.FormallyUnramified.iff_comp_injective.2 fun S _ _ I hI g g' hg ↦ by
    let _ : Algebra k S := Algebra.compHom S (algebraMap k R)
    have : IsScalarTower k R S := .of_algebraMap_eq' rfl
    have hmap (g : T →ₐ[R] S) : (φ.map (IsScalarTower.toAlgHom k R T)).map (g.restrictScalars k) =
        φ.map (IsScalarTower.toAlgHom k R S) :=
      CoordTable.ext (LinearMap.ext fun a ↦ funext fun l ↦ g.commutes _)
    have key := (hmap g ▸ hx.map (g.restrictScalars k)).eq_of_isNilpotent_sub
      (hmap g' ▸ hx.map (g'.restrictScalars k)) fun i a ↦ ⟨2, by
        have h1 := Ideal.Quotient.eq.1 (DFunLike.congr_fun hg (x i a))
        exact (Ideal.mem_bot).1 (hI ▸ Ideal.pow_mem_pow h1 2)⟩
    exact hext fun i a ↦ DFunLike.congr_fun (congrFun key i) a

/-- **Disjoint points at one value of the parameters spread out to an étale cover.** -/
theorem exists_etale {z : R →ₐ[k] k} {x₀ : ι → A →ₐ[k] k} (h : (φ.map z).IsAt x₀) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra k T) (f : R →ₐ[k] T) (z' : T →ₐ[k] k)
      (x : ι → A →ₐ[k] T), f.toRingHom.Etale ∧ z'.comp f = z ∧ (φ.map f).IsAt x ∧
        ∀ i, z'.comp (x i) = x₀ i := by
  let Q := (R ⊗[k] A) ⧸ φ.ideal
  let B : Module.Basis ι R Q :=
    .ofEquivFun (FreeQuotient.equiv ⟨φ.ideal, FreeQuotient.bijective_combination b φ⟩).symm
  have : Module.Free R Q := .of_basis B
  have : Module.Finite R Q := .of_basis B
  obtain ⟨T₀, _, _, p, _, _, hp⟩ := exists_power R ι Q
  let _ : Algebra k T₀ := Algebra.compHom T₀ (algebraMap k R)
  have : IsScalarTower k R T₀ := .of_algebraMap_eq' rfl
  let π : A →ₐ[k] Q := (Ideal.Quotient.mkₐ k φ.ideal).comp Algebra.TensorProduct.includeRight
  let d : T₀ := (Matrix.of fun i l ↦ p i (π (b l))).det
  let T := Localization.Away d
  let p' (i : ι) : Q →ₐ[R] T := (IsScalarTower.toAlgHom R T₀ T).comp (p i)
  let x (i : ι) : A →ₐ[k] T := ((p' i).restrictScalars k).comp π
  have hx : (φ.map (IsScalarTower.toAlgHom k R T)).IsAt x := by
    refine ⟨?_, fun a i ↦ ?_⟩
    · convert! IsLocalization.Away.algebraMap_isUnit (S := T) d
      exact (RingHom.map_det (algebraMap T₀ T) _).symm
    · refine Eq.trans ?_ (congrArg (p' i) (φ.sum_smul_mk a))
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_smul, Algebra.smul_def]
      rfl
  have : Algebra.FormallyUnramified R T := hx.formallyUnramified fun {S} _ _ _ _ {g g'} hg ↦ by
    have h2 : g.comp (IsScalarTower.toAlgHom R T₀ T) = g'.comp (IsScalarTower.toAlgHom R T₀ T) :=
      (hp fun i ↦ g.comp (p' i)).unique (fun i ↦ rfl) fun i ↦ Ideal.Quotient.algHom_ext R <|
        Algebra.TensorProduct.ext (Subsingleton.elim _ _) (AlgHom.ext fun a ↦ (hg i a).symm)
    exact AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext (Submonoid.powers d)
      (congrArg AlgHom.toRingHom h2))
  have : Algebra.FinitePresentation T₀ T := IsLocalization.Away.finitePresentation d
  have : Algebra.FinitePresentation R T := .trans R T₀ T
  have : Module.Flat T₀ T := IsLocalization.flat T (Submonoid.powers d)
  have : Module.Flat R T := .trans R T₀ T
  have : Algebra.Etale R T := .of_formallyUnramified_of_flat
  let _ : Algebra R k := z.toRingHom.toAlgebra
  have : IsScalarTower k R k := .of_algebraMap_eq fun c ↦ (z.commutes c).symm
  choose q hq using fun i ↦ φ.exists_algHom (x₀ i) fun a ↦ h.sum_eq a i
  obtain ⟨z₀, hz₀, -⟩ := hp q
  have hz (i a) : z₀ (p i (π a)) = x₀ i a := (DFunLike.congr_fun (hz₀ i) _).trans (hq i a)
  have hd : IsUnit (z₀ d) := by
    convert! h.isUnit_det
    refine (AlgHom.map_det z₀ _).trans (congrArg Matrix.det (Matrix.ext fun i l ↦ ?_))
    exact hz i (b l)
  let z' : T →ₐ[R] k := IsLocalization.Away.liftAlgHom d hd
  exact ⟨T, inferInstance, inferInstance, IsScalarTower.toAlgHom k R T, z'.restrictScalars k, x,
    RingHom.etale_algebraMap.2 inferInstance, AlgHom.ext z'.commutes, hx,
    fun i ↦ AlgHom.ext fun a ↦ (IsLocalization.Away.lift_eq d hd _).trans (hz i a)⟩

end IsAt

end ClassicalLanglands.Picard.CoordTable
