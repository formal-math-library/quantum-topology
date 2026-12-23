import Canon.Topology.Homotopy.HomotopyGroup.Relative
import Canon.Topology.Homotopy.Suspension
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

universe u

noncomputable section

open CategoryTheory Limits AlgebraicTopology Metric Simplicial MonoidalCategory Topology
  Topology.Homotopy

namespace TopCat

def pairChains (X : TopCat.{u}) (A : Set X) (G : ModuleCat.{u} ℤ) :
    ShortComplex (ChainComplex (ModuleCat.{u} ℤ) ℕ) :=
  ShortComplex.mk _ _ (cokernel.condition
    (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj G).map
      (ofHom ⟨Subtype.val, continuous_subtype_val⟩ : of A ⟶ X)))

def pairBoundary (X : TopCat.{u}) (A : Set X) (G : ModuleCat.{u} ℤ) (n : ℕ) :
    (pairChains X A G).X₃.homology (n + 1) ⟶ (pairChains X A G).X₁.homology n := by
  haveI : Mono (ofHom ⟨Subtype.val, continuous_subtype_val⟩ : of A ⟶ X) :=
    (mono_iff_injective _).2 Subtype.val_injective
  exact ShortComplex.ShortExact.δ (S := pairChains X A G)
    { exact := ShortComplex.cokernelSequence_exact (((singularChainComplexFunctor
          (ModuleCat.{u} ℤ)).obj G).map
            (ofHom ⟨Subtype.val, continuous_subtype_val⟩ : of A ⟶ X))
      mono_f := Functor.map_mono ((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj G) _
      epi_g := (inferInstance : Epi (cokernel.π (((singularChainComplexFunctor
          (ModuleCat.{u} ℤ)).obj G).map
            (ofHom ⟨Subtype.val, continuous_subtype_val⟩ : of A ⟶ X)))) }
    (n + 1) n rfl

def pairMap {X Y : TopCat.{u}} {A : Set X} {B : Set Y} (G : ModuleCat.{u} ℤ) (f : X ⟶ Y)
    (hf : Set.MapsTo f.hom A B) (n : ℕ) :
    (pairChains X A G).X₃.homology n ⟶ (pairChains Y B G).X₃.homology n :=
  HomologicalComplex.homologyMap (cokernel.map (pairChains X A G).f (pairChains Y B G).f
    (((singularChainComplexFunctor _).obj G).map
      (ofHom ⟨fun a ↦ ⟨f.hom a.1, hf a.2⟩,
        (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩ : of A ⟶ of B))
    (((singularChainComplexFunctor _).obj G).map f)
    (by
      have h : (ofHom ⟨Subtype.val, continuous_subtype_val⟩ : of A ⟶ X) ≫ f =
          (ofHom ⟨fun a ↦ ⟨f.hom a.1, hf a.2⟩,
            (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩ : of A ⟶ of B) ≫
            ofHom ⟨Subtype.val, continuous_subtype_val⟩ := rfl
      exact ((((singularChainComplexFunctor _).obj G).map_comp _ _).symm.trans
        (congrArg ((singularChainComplexFunctor _).obj G).map h)).trans
          (((singularChainComplexFunctor _).obj G).map_comp _ _))) n

end TopCat

namespace EuclideanSpace

def diskBoundary (n : ℕ) : Set (closedUnitDisk n) :=
  {z | ‖(z : EuclideanSpace ℝ (Fin n))‖ = 1}

def simplexCentered (n : ℕ) (t : stdSimplex ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ t.1 j.succ - ((n : ℝ) + 1)⁻¹

def fundamentalSimplex (n : ℕ) : {σ : C(stdSimplex ℝ (Fin (n + 1)), closedUnitDisk n) //
    ∀ (t : stdSimplex ℝ (Fin (n + 1))) i, t.1 i = 0 → σ t ∈ diskBoundary n} :=
  have hpos (t : stdSimplex ℝ (Fin (n + 1))) :
      0 < ‖simplexCentered n t‖ + ∏ i, t.1 i := by
    have h0 := t.2.1
    have h1 := t.2.2
    by_contra hle
    have hP := Finset.prod_nonneg fun i (_ : i ∈ Finset.univ) ↦ h0 i
    have hw := norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg (simplexCentered n t)))
    have hs (j : Fin n) : t.1 j.succ = ((n : ℝ) + 1)⁻¹ := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hw
      simp only [simplexCentered, PiLp.toLp_apply, PiLp.zero_apply] at this
      linarith
    simp only [Fin.sum_univ_succ, hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    have hinv : ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1) = 1 := inv_mul_cancel₀ (by positivity)
    have hs0 : t.1 0 = ((n : ℝ) + 1)⁻¹ := by linear_combination h1 - hinv
    have : 0 < ∏ i, t.1 i := Finset.prod_pos fun i _ ↦
      Fin.cases (motive := fun i ↦ 0 < t.1 i) (by rw [hs0]; positivity)
        (fun j ↦ by rw [hs j]; positivity) i
    linarith [norm_nonneg (simplexCentered n t)]
  ⟨{ toFun t := ⟨(‖simplexCentered n t‖ + ∏ i, t.1 i)⁻¹ • simplexCentered n t,
        by
          rw [closedUnitDisk, mem_closedBall_zero_iff, norm_smul, norm_inv,
            Real.norm_of_nonneg (hpos t).le, inv_mul_le_iff₀ (hpos t), mul_one]
          linarith [Finset.prod_nonneg fun i (_ : i ∈ Finset.univ) ↦ t.2.1 i]⟩
     continuous_toFun := by
        have hc : Continuous fun t : stdSimplex ℝ (Fin (n + 1)) ↦ simplexCentered n t := by
          unfold simplexCentered
          refine PiLp.continuous_toLp 2 _ |>.comp (continuous_pi fun j ↦ ?_)
          exact ((continuous_apply j.succ).comp continuous_subtype_val).sub continuous_const
        refine Continuous.subtype_mk (Continuous.smul (Continuous.inv₀ ((continuous_norm.comp
          hc).add (continuous_finsetProd _ fun i _ ↦ (continuous_apply i).comp
            continuous_subtype_val)) fun t ↦ (hpos t).ne') hc) _ },
    fun t i hi ↦ by
      have h := hpos t
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, add_zero] at h
      change ‖(‖simplexCentered n t‖ + ∏ j, t.1 j)⁻¹ • simplexCentered n t‖ = 1
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, add_zero, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ h.ne']⟩

def diskFundamentalClass (n : ℕ) : (TopCat.pairChains (TopCat.of (closedUnitDisk n))
    (diskBoundary n) (ModuleCat.of ℤ ℤ)).X₃.homology n :=
  match n with
  | 0 =>
    let S := TopCat.pairChains (TopCat.of (closedUnitDisk 0)) (diskBoundary 0)
      (ModuleCat.of ℤ ℤ)
    ((S.X₃.liftCycles (SSet.ιChainComplex _
        (((TopCat.of (closedUnitDisk 0)).toSSetObjEquiv _).symm (fundamentalSimplex 0).1) ≫
          S.g.f 0) 0 ChainComplex.next_nat_zero
        (by rw [HomologicalComplex.shape _ 0 0 (by simp only [ComplexShape.down_Rel, zero_add,
          one_ne_zero, not_false_eq_true]), comp_zero])) ≫
      S.X₃.homologyπ 0).hom 1
  | m + 1 =>
    let S := TopCat.pairChains (TopCat.of (closedUnitDisk (m + 1))) (diskBoundary (m + 1))
      (ModuleCat.of ℤ ℤ)
    ((S.X₃.liftCycles (SSet.ιChainComplex _
        (((TopCat.of (closedUnitDisk (m + 1))).toSSetObjEquiv _).symm
          (fundamentalSimplex (m + 1)).1) ≫ S.g.f (m + 1)) m (ChainComplex.next_nat_succ m)
        (by
          refine (Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (S.g.comm (m + 1) m)).trans ?_)
          refine (Category.assoc _ _ _).symm.trans ?_
          refine (congrArg (· ≫ S.g.f m) (SSet.ιChainComplex_d (R := ModuleCat.of ℤ ℤ)
            (x := ((TopCat.of (closedUnitDisk (m + 1))).toSSetObjEquiv _).symm
              (fundamentalSimplex (m + 1)).1))).trans ?_
          refine (Preadditive.sum_comp _ _ _).trans (Finset.sum_eq_zero fun i _ ↦ ?_)
          let τ : TopCat.toSSet.obj (TopCat.of (diskBoundary (m + 1))) _⦋m⦌ :=
            ((TopCat.of _).toSSetObjEquiv _).symm ⟨fun z ↦ ⟨(fundamentalSimplex (m + 1)).1
                (stdSimplex.map i.succAbove z), (fundamentalSimplex (m + 1)).2 _ i (by
                  simp only [stdSimplex.map, FunOnFinite.linearMap_apply_apply,
                    Fin.succAbove_ne, Finset.filter_false, Finset.sum_empty])⟩,
              Continuous.subtype_mk ((fundamentalSimplex (m + 1)).1.continuous.comp
                (stdSimplex.continuous_map _)) _⟩
          have hτ : (TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
              TopCat.of (diskBoundary (m + 1)) ⟶ _)).app _ τ = (TopCat.toSSet.obj _).δ i
                (((TopCat.of (closedUnitDisk (m + 1))).toSSetObjEquiv _).symm
                  (fundamentalSimplex (m + 1)).1) :=
            ((TopCat.of _).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ ↦ rfl)
          have hz : SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val,
              continuous_subtype_val⟩ : TopCat.of (diskBoundary (m + 1)) ⟶ _))
                (ModuleCat.of ℤ ℤ) ≫ S.g = 0 := S.zero
          have h0 : (TopCat.toSSet.obj (TopCat.of (closedUnitDisk (m + 1)))).ιChainComplex
              (R := ModuleCat.of ℤ ℤ) ((TopCat.toSSet.obj _).δ i
                (((TopCat.of (closedUnitDisk (m + 1))).toSSetObjEquiv _).symm
                  (fundamentalSimplex (m + 1)).1)) ≫ S.g.f m = 0 := by
            rw [← hτ]
            refine (congrArg (· ≫ S.g.f m) (SSet.ι_chainComplexMap_f (R := ModuleCat.of ℤ ℤ)
              (f := TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
                TopCat.of (diskBoundary (m + 1)) ⟶ _)) (x := τ))).symm.trans ?_
            refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
              ((HomologicalComplex.comp_f _ _ m).symm.trans
                ((congrArg (HomologicalComplex.Hom.f · m) hz).trans
                  (by simp only [HomologicalComplex.zero_f])))).trans comp_zero)
          exact (Preadditive.zsmul_comp _ _ _).trans ((congrArg _ h0).trans (smul_zero _)))) ≫
      S.X₃.homologyπ (m + 1)).hom 1

def sphereFundamentalClass (n : ℕ) :
    (TopCat.pairChains (TopCat.of (closedUnitDisk (n + 1))) (diskBoundary (n + 1))
      (ModuleCat.of ℤ ℤ)).X₁.homology n :=
  (TopCat.pairBoundary _ _ _ n).hom (diskFundamentalClass (n + 1))

def uliftDiskFundamentalClass (n : ℕ) :
    (TopCat.pairChains (TopCat.of (ULift.{u} (closedUnitDisk n)))
    (ULift.down ⁻¹' diskBoundary n) (ModuleCat.of ℤ (ULift.{u} ℤ))).X₃.homology n :=
  let D (m : ℕ) : TopCat.{u} := TopCat.of (ULift.{u} (closedUnitDisk m))
  let σ (m : ℕ) : C(stdSimplex ℝ (Fin (m + 1)), ULift.{u} (closedUnitDisk m)) :=
    ⟨fun t ↦ ULift.up ((fundamentalSimplex m).1 t),
      continuous_uliftUp.comp (fundamentalSimplex m).1.continuous⟩
  match n with
  | 0 =>
    let S := TopCat.pairChains (D 0) (ULift.down ⁻¹' diskBoundary 0) (ModuleCat.of ℤ (ULift.{u} ℤ))
    ((S.X₃.liftCycles (SSet.ιChainComplex _ (((D 0).toSSetObjEquiv _).symm (σ 0)) ≫
          S.g.f 0) 0 ChainComplex.next_nat_zero
        (by rw [HomologicalComplex.shape _ 0 0 (by simp only [ComplexShape.down_Rel, zero_add,
          one_ne_zero, not_false_eq_true]), comp_zero])) ≫
      S.X₃.homologyπ 0).hom (ULift.up 1)
  | m + 1 =>
    let S := TopCat.pairChains (D (m + 1)) (ULift.down ⁻¹' diskBoundary (m + 1))
      (ModuleCat.of ℤ (ULift.{u} ℤ))
    ((S.X₃.liftCycles (SSet.ιChainComplex _ (((D (m + 1)).toSSetObjEquiv _).symm (σ (m + 1))) ≫
        S.g.f (m + 1)) m (ChainComplex.next_nat_succ m)
        (by
          refine (Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (S.g.comm (m + 1) m)).trans ?_)
          refine (Category.assoc _ _ _).symm.trans ?_
          refine (congrArg (· ≫ S.g.f m) (SSet.ιChainComplex_d
            (R := ModuleCat.of ℤ (ULift.{u} ℤ))
            (x := ((D (m + 1)).toSSetObjEquiv _).symm (σ (m + 1))))).trans ?_
          refine (Preadditive.sum_comp _ _ _).trans (Finset.sum_eq_zero fun i _ ↦ ?_)
          let B := TopCat.of.{u} (ULift.down ⁻¹' diskBoundary (m + 1) : Set (D (m + 1)))
          let τ : TopCat.toSSet.obj B _⦋m⦌ :=
            (B.toSSetObjEquiv _).symm ⟨fun z ↦ ⟨σ (m + 1) (stdSimplex.map i.succAbove z),
                (fundamentalSimplex (m + 1)).2 _ i (by
                  simp only [stdSimplex.map, FunOnFinite.linearMap_apply_apply,
                    Fin.succAbove_ne, Finset.filter_false, Finset.sum_empty])⟩,
              Continuous.subtype_mk ((σ (m + 1)).continuous.comp
                (stdSimplex.continuous_map _)) _⟩
          have hτ : (TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
              B ⟶ D (m + 1))).app _ τ = (TopCat.toSSet.obj _).δ i
                (((D (m + 1)).toSSetObjEquiv _).symm (σ (m + 1))) :=
            ((D (m + 1)).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ ↦ rfl)
          have hz : SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val,
              continuous_subtype_val⟩ : B ⟶ D (m + 1)))
                (ModuleCat.of ℤ (ULift.{u} ℤ)) ≫ S.g = 0 := S.zero
          have h0 : (TopCat.toSSet.obj (D (m + 1))).ιChainComplex
              (R := ModuleCat.of ℤ (ULift.{u} ℤ)) ((TopCat.toSSet.obj _).δ i
                (((D (m + 1)).toSSetObjEquiv _).symm (σ (m + 1)))) ≫ S.g.f m = 0 := by
            rw [← hτ]
            refine (congrArg (· ≫ S.g.f m) (SSet.ι_chainComplexMap_f
              (R := ModuleCat.of ℤ (ULift.{u} ℤ))
              (f := TopCat.toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ :
                B ⟶ D (m + 1))) (x := τ))).symm.trans ?_
            refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
              ((HomologicalComplex.comp_f _ _ m).symm.trans
                ((congrArg (HomologicalComplex.Hom.f · m) hz).trans
                  (by simp only [HomologicalComplex.zero_f])))).trans comp_zero)
          exact (Preadditive.zsmul_comp _ _ _).trans ((congrArg _ h0).trans (smul_zero _)))) ≫
      S.X₃.homologyπ (m + 1)).hom (ULift.up 1)

end EuclideanSpace

open EuclideanSpace

namespace Cube

def fundamentalSimplex (n : ℕ) : {σ : C(stdSimplex ℝ (Fin (n + 1)), Fin n → unitInterval) //
    ∀ (t : stdSimplex ℝ (Fin (n + 1))) i, t.1 i = 0 → σ t ∈ Cube.boundary (Fin n)} :=
  let v (t : stdSimplex ℝ (Fin (n + 1))) : Fin n → ℝ := fun j ↦ t.1 j.succ - ((n : ℝ) + 1)⁻¹
  have hpos (t : stdSimplex ℝ (Fin (n + 1))) : 0 < ‖v t‖ + ∏ i, t.1 i := by
    have h0 := t.2.1
    have h1 := t.2.2
    by_contra hle
    have hP := Finset.prod_nonneg fun i (_ : i ∈ Finset.univ) ↦ h0 i
    have hw := norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg (v t)))
    have hs (j : Fin n) : t.1 j.succ = ((n : ℝ) + 1)⁻¹ := by
      have := congrFun hw j
      simp only [v, Pi.zero_apply] at this
      linarith
    simp only [Fin.sum_univ_succ, hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    have hinv : ((n : ℝ) + 1)⁻¹ * ((n : ℝ) + 1) = 1 := inv_mul_cancel₀ (by positivity)
    have hs0 : t.1 0 = ((n : ℝ) + 1)⁻¹ := by linear_combination h1 - hinv
    have : 0 < ∏ i, t.1 i := Finset.prod_pos fun i _ ↦
      Fin.cases (motive := fun i ↦ 0 < t.1 i) (by rw [hs0]; positivity)
        (fun j ↦ by rw [hs j]; positivity) i
    linarith [norm_nonneg (v t)]
  have hcoord (t : stdSimplex ℝ (Fin (n + 1))) (j : Fin n) :
      -1 ≤ v t j / (‖v t‖ + ∏ i, t.1 i) ∧ v t j / (‖v t‖ + ∏ i, t.1 i) ≤ 1 := by
    have hj := abs_le.1 ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (v t) j))
    have hP := Finset.prod_nonneg fun i (_ : i ∈ Finset.univ) ↦ t.2.1 i
    constructor
    · rw [le_div_iff₀ (hpos t)]
      linarith
    · rw [div_le_one (hpos t)]
      linarith
  ⟨{ toFun t j := ⟨(1 + v t j / (‖v t‖ + ∏ i, t.1 i)) / 2,
        by constructor <;> linarith [hcoord t j]⟩
     continuous_toFun := by
        have hv : Continuous v := continuous_pi fun j ↦
          ((continuous_apply j.succ).comp continuous_subtype_val).sub continuous_const
        have hD : Continuous fun t : stdSimplex ℝ (Fin (n + 1)) ↦ ‖v t‖ + ∏ i, t.1 i :=
          (continuous_norm.comp hv).add (continuous_finsetProd _ fun i _ ↦
            (continuous_apply i).comp continuous_subtype_val)
        exact continuous_pi fun j ↦ Continuous.subtype_mk ((continuous_const.add
          (((continuous_apply j).comp hv).div hD fun t ↦ (hpos t).ne')).div_const _) _ },
    fun t i hi ↦ by
      have hP : ∏ k, t.1 k = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
      have hn : 0 < ‖v t‖ := by
        have := hpos t
        rwa [hP, add_zero] at this
      have : Nonempty (Fin n) := by
        by_contra h
        rw [not_nonempty_iff] at h
        exact hn.ne' (by rw [Subsingleton.elim (v t) 0, norm_zero])
      obtain ⟨j, hj⟩ := Finite.exists_max fun j ↦ |v t j|
      have hnorm : |v t j| = ‖v t‖ := le_antisymm
        ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (v t) j))
        ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun k ↦ (Real.norm_eq_abs _).trans_le (hj k))
      refine ⟨j, ?_⟩
      rcases (abs_eq hn.le).1 hnorm with h | h
      · refine Or.inr (Subtype.ext ?_)
        change (1 + v t j / (‖v t‖ + ∏ i, t.1 i)) / 2 = 1
        rw [hP, add_zero, h, div_self hn.ne']
        norm_num
      · refine Or.inl (Subtype.ext ?_)
        change (1 + v t j / (‖v t‖ + ∏ i, t.1 i)) / 2 = 0
        rw [hP, add_zero, h, neg_div, div_self hn.ne']
        norm_num⟩

def collapseRel (n : ℕ) (p q : (Fin n → unitInterval) ⊕ Unit) : Prop :=
  Sum.elim (· ∈ Cube.boundary (Fin n)) (fun _ ↦ True) p ∧
    Sum.elim (· ∈ Cube.boundary (Fin n)) (fun _ ↦ True) q

def boundaryCollapse (n : ℕ) : TopCat.{u} :=
  TopCat.of (ULift.{u} (Quot (collapseRel n)))

def boundaryCollapseFundamentalClass (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
      (boundaryCollapse.{u} n) :=
  match n with
  | 0 =>
    let Q := boundaryCollapse.{u} 0
    let K := (TopCat.toSSet.obj Q).chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))
    let σ : (TopCat.toSSet.obj Q) _⦋0⦌ := (Q.toSSetObjEquiv _).symm
      ⟨fun t ↦ ULift.up (Quot.mk _ (.inl ((fundamentalSimplex 0).1 t))), continuous_uliftUp.comp
        (continuous_quot_mk.comp (continuous_inl.comp (fundamentalSimplex 0).1.continuous))⟩
    let κ : (TopCat.toSSet.obj Q) _⦋0⦌ :=
      (Q.toSSetObjEquiv _).symm (ContinuousMap.const _ (ULift.up (Quot.mk _ (.inr ()))))
    ((K.liftCycles (SSet.ιChainComplex _ κ - SSet.ιChainComplex _ σ) 0
        ChainComplex.next_nat_zero
        (by rw [HomologicalComplex.shape _ 0 0 (by simp only [ComplexShape.down_Rel, zero_add,
          one_ne_zero, not_false_eq_true]), comp_zero])) ≫
      K.homologyπ 0).hom (ULift.up 1)
  | m + 1 =>
    let Q := boundaryCollapse.{u} (m + 1)
    let K := (TopCat.toSSet.obj Q).chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))
    let σ : (TopCat.toSSet.obj Q) _⦋m + 1⦌ := (Q.toSSetObjEquiv _).symm
      ⟨fun t ↦ ULift.up (Quot.mk _ (.inl ((fundamentalSimplex (m + 1)).1 t))),
        continuous_uliftUp.comp (continuous_quot_mk.comp
          (continuous_inl.comp (fundamentalSimplex (m + 1)).1.continuous))⟩
    let κ (k : ℕ) : (TopCat.toSSet.obj Q) _⦋k⦌ :=
      (Q.toSSetObjEquiv _).symm (ContinuousMap.const _ (ULift.up (Quot.mk _ (.inr ()))))
    ((K.liftCycles (SSet.ιChainComplex _ σ - SSet.ιChainComplex _ (κ (m + 1))) m
        (ChainComplex.next_nat_succ m) (by
          have hσ (i : Fin (m + 2)) : (TopCat.toSSet.obj Q).δ i σ = κ m :=
            (Q.toSSetObjEquiv _).injective (ContinuousMap.ext fun z ↦
              show ULift.up (Quot.mk (collapseRel (m + 1)) (.inl ((fundamentalSimplex (m + 1)).1
                (stdSimplex.map (S := ℝ) i.succAbove z)))) =
                  ULift.up (Quot.mk (collapseRel (m + 1)) (.inr ())) from
              congrArg ULift.up (Quot.sound ⟨(fundamentalSimplex (m + 1)).2 _ i (by
                simp only [stdSimplex.map, FunOnFinite.linearMap_apply_apply, Fin.succAbove_ne,
                  Finset.filter_false, Finset.sum_empty]), trivial⟩))
          have hκ (i : Fin (m + 2)) : (TopCat.toSSet.obj Q).δ i (κ (m + 1)) = κ m :=
            (Q.toSSetObjEquiv _).injective (ContinuousMap.ext fun _ ↦ rfl)
          refine (Preadditive.sub_comp _ _ _).trans ?_
          rw [SSet.ιChainComplex_d, SSet.ιChainComplex_d]
          exact sub_eq_zero.2 (Finset.sum_congr rfl fun i _ ↦ by rw [hσ i, hκ i]))) ≫
      K.homologyπ (m + 1)).hom (ULift.up 1)

end Cube

namespace GenLoop

variable {n : ℕ} {X : Type u} [TopologicalSpace X] {x : X}

def collapseMap (γ : Ω^ (Fin n) X x) : Cube.boundaryCollapse.{u} n ⟶ TopCat.of X :=
  TopCat.ofHom ⟨fun q ↦ Quot.lift (Sum.elim γ fun _ ↦ x) (fun p q h ↦ by
      have hx : ∀ p : (Fin n → unitInterval) ⊕ Unit,
          Sum.elim (· ∈ Cube.boundary (Fin n)) (fun _ ↦ True) p →
            Sum.elim γ (fun _ ↦ x) p = x := fun p hp ↦ match p, hp with
        | .inl y, hy => GenLoop.boundary γ y hy
        | .inr _, _ => rfl
      exact (hx p h.1).trans (hx q h.2).symm) q.down,
    (continuous_quot_lift _ (γ.1.continuous.sumElim continuous_const)).comp continuous_uliftDown⟩

def collapseHomotopy {γ₀ γ₁ : Ω^ (Fin n) X x}
    (F : ContinuousMap.HomotopyRel γ₀.1 γ₁.1 (Cube.boundary (Fin n))) :
    TopCat.Homotopy (collapseMap γ₀) (collapseMap γ₁) :=
  have hx (t : unitInterval) : ∀ p : (Fin n → unitInterval) ⊕ Unit,
      Sum.elim (· ∈ Cube.boundary (Fin n)) (fun _ ↦ True) p →
        Sum.elim (fun y ↦ F (t, y)) (fun _ ↦ x) p = x := fun p hp ↦ match p, hp with
    | .inl y, hy => (F.eq_fst t hy).trans (GenLoop.boundary γ₀ y hy)
    | .inr _, _ => rfl
  { toFun p := Quot.lift (Sum.elim (fun y ↦ F (p.1, y)) fun _ ↦ x)
      (fun a b h ↦ (hx p.1 a h.1).trans (hx p.1 b h.2).symm) p.2.down
    continuous_toFun := by
      have hc : Continuous fun p : unitInterval × ((Fin n → unitInterval) ⊕ Unit) ↦
          Sum.elim (fun y ↦ F (p.1, y)) (fun _ ↦ x) p.2 :=
        ((F.continuous.sumElim continuous_const).comp
          (Homeomorph.prodSumDistrib (X := unitInterval)).continuous).congr fun p ↦
            match p with
            | (_, .inl _) => rfl
            | (_, .inr _) => rfl
      let g : unitInterval × Quot (Cube.collapseRel n) → X := fun p ↦
        Quot.lift (Sum.elim (fun y ↦ F (p.1, y)) fun _ ↦ x)
          (fun a b h ↦ (hx p.1 a h.1).trans (hx p.1 b h.2).symm) p.2
      have hg : Continuous g := isQuotientMap_quot_mk.continuous_lift_prod_right hc
      exact hg.comp (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd))
    map_zero_left := by
      rintro ⟨q⟩
      induction q using Quot.ind with
      | mk a =>
        cases a with
        | inl y => exact F.apply_zero y
        | inr _ => rfl
    map_one_left := by
      rintro ⟨q⟩
      induction q using Quot.ind with
      | mk a =>
        cases a with
        | inl y => exact F.apply_one y
        | inr _ => rfl }

end GenLoop

namespace HomotopyGroup

def hurewicz (n : ℕ) {X : Type u} [TopologicalSpace X] (x : X) :
    HomotopyGroup (Fin n) X x →
      ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
        (TopCat.of X) :=
  Quotient.lift (fun γ ↦ (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map
      (GenLoop.collapseMap γ)).hom (Cube.boundaryCollapseFundamentalClass n))
    fun _ _ h ↦ congrArg (fun φ ↦ ModuleCat.Hom.hom φ (Cube.boundaryCollapseFundamentalClass n))
      (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
        (GenLoop.collapseHomotopy h.some) _ n)

end HomotopyGroup

namespace PointedTopCat

def reducedConeBase (Y : PointedTopCat.{u}) : Set (reducedCone.obj Y).right :=
  Set.range (reducedConeIncl.app Y).right.hom

def toConeBase (Y : PointedTopCat.{u}) : Y.right ⟶ TopCat.of (reducedConeBase Y) :=
  TopCat.ofHom ⟨fun y ↦ ⟨_, y, rfl⟩, (reducedConeIncl.app Y).right.hom.continuous.subtype_mk _⟩

def homologySuspension (Y : PointedTopCat.{u}) (G : ModuleCat.{u} ℤ) (k : ℕ) :
    ((singularHomologyFunctor _ (k + 1)).obj G).obj Y.right ⟶
      ((singularHomologyFunctor _ (k + 2)).obj G).obj (suspension.obj Y).right :=
  have hpt (Z : TopCat.{u}) [Subsingleton Z] (m : ℕ) :
      IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) (m + 1)).obj G).obj Z) :=
    have : TotallyDisconnectedSpace Z := ⟨fun _ _ _ ↦ Set.subsingleton_of_subsingleton⟩
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ _ _ _ (Nat.succ_ne_zero m)
  have hcone (m : ℕ) :
      IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) (m + 1)).obj G).obj
        (reducedCone.obj Y).right) := by
    let C := (reducedCone.obj Y).right
    have hm : Continuous fun p : unitInterval × unitInterval ↦ p.1 * p.2 :=
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd)).subtype_mk
          fun p ↦ unitInterval.mul_mem p.1.2 p.2.2
    let c : C ⟶ TopCat.of PUnit.{u + 1} := TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
    let p : TopCat.of PUnit.{u + 1} ⟶ C :=
      TopCat.ofHom (ContinuousMap.const _ (reducedCone.obj Y).pt)
    let H : TopCat.Homotopy (c ≫ p) (𝟙 C) :=
      { toFun q := Quot.lift (fun r : Y.right × unitInterval ↦
            (Quot.mk _ (r.1, q.1 * r.2) : C))
          (fun r r' h ↦ Quot.sound ⟨h.1.imp id (fun e ↦ by rw [e, mul_zero]),
            h.2.imp id (fun e ↦ by rw [e, mul_zero])⟩) q.2
        continuous_toFun := isQuotientMap_quot_mk.continuous_lift_prod_right
          (continuous_quot_mk.comp ((continuous_fst.comp continuous_snd).prodMk
            (hm.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))))
        map_zero_left q := by
          induction q using Quot.ind with | mk r => ?_
          change (Quot.mk _ (r.1, 0 * r.2) : C) = Quot.mk _ (Y.pt, 0)
          rw [zero_mul]
          exact Quot.sound ⟨.inr rfl, .inr rfl⟩
        map_one_left q := by
          induction q using Quot.ind with | mk r => ?_
          change (Quot.mk _ (r.1, 1 * r.2) : C) = Quot.mk _ r
          rw [one_mul] }
    let F := (singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj G
    exact (IsZero.iff_id_eq_zero _).2 <| (HomologicalComplex.homologyMap_id _ _).symm.trans <|
      (congrArg (HomologicalComplex.homologyMap · (m + 1)) (F.map_id C).symm).trans <|
        (H.congr_homologyMap_singularChainComplexFunctor G (m + 1)).symm.trans <|
          (congrArg (HomologicalComplex.homologyMap · (m + 1)) (F.map_comp c p)).trans <|
            (HomologicalComplex.homologyMap_comp _ _ _).trans <|
              (congrArg (· ≫ _) ((hpt _ m).eq_of_tgt _ 0)).trans zero_comp
  have hSE (X : TopCat.{u}) (A : Set X) : (TopCat.pairChains X A G).ShortExact :=
    have : Mono (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of A ⟶ X) :=
      (TopCat.mono_iff_injective _).2 Subtype.val_injective
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := Functor.map_mono ((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj G) _
      epi_g := coequalizer.π_epi }
  have hδ : IsIso (TopCat.pairBoundary _ (reducedConeBase Y) G (k + 1)) :=
    have hS := hSE _ (reducedConeBase Y)
    have : Mono (hS.δ (k + 2) (k + 1) rfl) :=
      (hS.homology_exact₃ (k + 2) (k + 1) rfl).mono_g ((hcone (k + 1)).eq_of_src _ _)
    have : Epi (hS.δ (k + 2) (k + 1) rfl) :=
      (hS.homology_exact₁ (k + 2) (k + 1) rfl).epi_f ((hcone k).eq_of_tgt _ _)
    isIso_of_mono_of_epi (hS.δ (k + 2) (k + 1) rfl)
  have hj : IsIso (HomologicalComplex.homologyMap
      (TopCat.pairChains (suspension.obj Y).right {(suspension.obj Y).pt} G).g (k + 2)) :=
    have hS := hSE _ {(suspension.obj Y).pt}
    have : Mono (HomologicalComplex.homologyMap
        (TopCat.pairChains (suspension.obj Y).right {(suspension.obj Y).pt} G).g (k + 2)) :=
      (hS.homology_exact₂ (k + 2)).mono_g ((hpt (TopCat.of _) (k + 1)).eq_of_src _ _)
    have : Epi (HomologicalComplex.homologyMap
        (TopCat.pairChains (suspension.obj Y).right {(suspension.obj Y).pt} G).g (k + 2)) :=
      (hS.homology_exact₃ (k + 2) (k + 1) rfl).epi_f ((hpt (TopCat.of _) k).eq_of_tgt _ _)
    isIso_of_mono_of_epi _
  ((singularHomologyFunctor _ (k + 1)).obj G).map (toConeBase Y) ≫
    @inv _ _ _ _ (TopCat.pairBoundary _ (reducedConeBase Y) G (k + 1)) hδ ≫
    TopCat.pairMap (A := reducedConeBase Y) (B := {(suspension.obj Y).pt}) G
      (reducedConeToSuspension.app Y).right (by
        rintro _ ⟨y, rfl⟩
        exact Quot.sound (r := fun p q : Y.right × unitInterval ↦
          SuspensionCollapsed Y.pt p ∧ SuspensionCollapsed Y.pt q) (a := (y, 1))
          (b := (Y.pt, 0)) ⟨.inr (.inr rfl), .inl rfl⟩) (k + 2) ≫
    @inv _ _ _ _ (HomologicalComplex.homologyMap
      (TopCat.pairChains (suspension.obj Y).right {(suspension.obj Y).pt} G).g (k + 2)) hj

end PointedTopCat

namespace RelHomotopyGroup

variable {n : ℕ} [NeZero n] {X : Type u} [TopologicalSpace X] {A : Set X} {a : A}

def hurewiczRep (f : {f // IsPairMap n A a f}) :
    (TopCat.pairChains (TopCat.of X) A (ModuleCat.of ℤ (ULift.{u} ℤ))).X₃.homology n :=
  (TopCat.pairMap _ (TopCat.ofHom (f.1.comp ⟨ULift.down, continuous_uliftDown⟩))
    (fun z hz ↦ f.2.2 z.down hz) n).hom (uliftDiskFundamentalClass.{u} n)

def hurewicz (c : RelHomotopyGroup n A a) :
    (TopCat.pairChains (TopCat.of X) A (ModuleCat.of ℤ (ULift.{u} ℤ))).X₃.homology n :=
  have hsset {A B X Y : TopCat.{u}} {f g : X ⟶ Y} {f' g' : A ⟶ B} (i : A ⟶ X) (j : B ⟶ Y)
      (H : TopCat.Homotopy f g) (H' : TopCat.Homotopy f' g')
      (hH : ∀ t a, j (H' (t, a)) = H (t, i a)) :
      TopCat.toSSet.map i ▷ _ ≫ H.toSSet.h = H'.toSSet.h ≫ TopCat.toSSet.map j := by
    have e : i ▷ TopCat.I ≫ H.h = H'.h ≫ j := by
      ext p
      exact (hH _ _).symm
    dsimp only [TopCat.Homotopy.toSSet]
    rw [← whisker_exchange_assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
      ← Functor.map_comp, e, Functor.map_comp]
    simp only [Category.assoc]
  have hsimp {A B X Y : SSet.{u}} {f g : X ⟶ Y} {f' g' : A ⟶ B} (i : A ⟶ X) (j : B ⟶ Y)
      (H : SSet.Homotopy f g) (H' : SSet.Homotopy f' g') (hH : i ▷ _ ≫ H.h = H'.h ≫ j)
      {p : ℕ} (k : Fin (p + 1)) :
      i.app _ ≫ H.toSimplicialObjectHomotopy.h k =
        H'.toSimplicialObjectHomotopy.h k ≫ j.app _ := by
    ext x
    change (SSet.yonedaEquiv.symm (i.app _ x) ▷ Δ[1] ≫ H.h).app _ _ =
      j.app _ ((SSet.yonedaEquiv.symm x ▷ Δ[1] ≫ H'.h).app _ _)
    rw [← SSet.yonedaEquiv_symm_comp, comp_whiskerRight, Category.assoc, hH]
    rfl
  have hneg {P P' Q Q' : ModuleCat.{u} ℤ} {m : ℕ} (a : P ⟶ P') (b : Q' ⟶ Q) (c : Fin m → ℤ)
      (u : Fin m → (P' ⟶ Q)) (v : Fin m → (P ⟶ Q')) (h : ∀ k, a ≫ u k = v k ≫ b) :
      a ≫ (-∑ k, c k • u k) = (-∑ k, c k • v k) ≫ b := by
    simp only [Preadditive.comp_neg, Preadditive.neg_comp, Preadditive.comp_sum,
      Preadditive.sum_comp, Preadditive.comp_zsmul, Preadditive.zsmul_comp, h]
  have hchain (R : ModuleCat.{u} ℤ) {A B X Y : TopCat.{u}} {f g : X ⟶ Y} {f' g' : A ⟶ B}
      (i : A ⟶ X) (j : B ⟶ Y) (H : TopCat.Homotopy f g) (H' : TopCat.Homotopy f' g')
      (hH : ∀ t a, j (H' (t, a)) = H (t, i a)) (p q : ℕ) :
      (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj R).map i).f p ≫
          (H.singularChainComplexFunctorObjMap R).hom p q =
        (H'.singularChainComplexFunctorObjMap R).hom p q ≫
          (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj R).map j).f q := by
    by_cases hpq : p + 1 = q
    · subst hpq
      have e := hsset i j H H' hH
      change (sigmaConst.obj R).map ((TopCat.toSSet.map i).app _) ≫
          SimplicialObject.Homotopy.ToChainHomotopy.hom
            (H.toSSet.toSimplicialObjectHomotopy.whiskerRight (sigmaConst.obj R)) p (p + 1) =
        SimplicialObject.Homotopy.ToChainHomotopy.hom
            (H'.toSSet.toSimplicialObjectHomotopy.whiskerRight (sigmaConst.obj R)) p (p + 1) ≫
          (sigmaConst.obj R).map ((TopCat.toSSet.map j).app _)
      rw [SimplicialObject.Homotopy.ToChainHomotopy.hom_eq,
        SimplicialObject.Homotopy.ToChainHomotopy.hom_eq]
      refine hneg _ _ _ _ _ fun k ↦ ?_
      change (sigmaConst.obj R).map _ ≫ (sigmaConst.obj R).map _ =
        (sigmaConst.obj R).map _ ≫ (sigmaConst.obj R).map _
      rw [← Functor.map_comp, ← Functor.map_comp, hsimp _ _ _ _ e]
    · rw [(H.singularChainComplexFunctorObjMap R).zero p q hpq,
        (H'.singularChainComplexFunctorObjMap R).zero p q hpq, comp_zero, zero_comp]
  have hinv {X Y : TopCat.{u}} {A : Set X} {B : Set Y} (G : ModuleCat.{u} ℤ) {f g : X ⟶ Y}
      (hf : Set.MapsTo f.hom A B) (hg : Set.MapsTo g.hom A B) (H : TopCat.Homotopy f g)
      (hH : ∀ t, ∀ a ∈ A, H (t, a) ∈ B) (n : ℕ) :
      TopCat.pairMap G f hf n = TopCat.pairMap G g hg n := by
    let ιA : TopCat.of A ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    let ιB : TopCat.of B ⟶ Y := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
    let H' : TopCat.Homotopy (TopCat.ofHom ⟨fun a ↦ ⟨f.hom a.1, hf a.2⟩,
        (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩ : TopCat.of A ⟶ TopCat.of B)
        (TopCat.ofHom ⟨fun a ↦ ⟨g.hom a.1, hg a.2⟩,
          (g.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩ :
            TopCat.of A ⟶ TopCat.of B) :=
      { toFun p := ⟨H (p.1, p.2.1), hH p.1 p.2.1 p.2.2⟩
        continuous_toFun := (H.continuous.comp (continuous_fst.prodMk
          (continuous_subtype_val.comp continuous_snd))).subtype_mk _
        map_zero_left a := Subtype.ext (H.apply_zero a.1)
        map_one_left a := Subtype.ext (H.apply_one a.1) }
    have hnat := hchain G ιA ιB H H' fun _ _ ↦ rfl
    let hX := H.singularChainComplexFunctorObjMap G
    let S := TopCat.pairChains X A G
    let T := TopCat.pairChains Y B G
    have hSe : ∀ p, Epi (S.g.f p) := fun p ↦ by
      change Epi ((cokernel.π S.f).f p)
      infer_instance
    have hS : ∀ p, IsColimit (CokernelCofork.ofπ (S.g.f p)
        (by rw [← HomologicalComplex.comp_f, S.zero, HomologicalComplex.zero_f])) := fun p ↦ by
      haveI : Mono ιA := (TopCat.mono_iff_injective _).2 Subtype.val_injective
      have hSx : S.ShortExact :=
        { exact := ShortComplex.cokernelSequence_exact _
          mono_f := Functor.map_mono ((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj G) _
          epi_g := (inferInstance : Epi (cokernel.π _)) }
      haveI : Epi (S.map (HomologicalComplex.eval _ _ p)).g := hSe p
      exact ((hSx.map_of_exact (HomologicalComplex.eval _ _ p)).exact).gIsCokernel
    let hbar (p q : ℕ) : S.X₃.X p ⟶ T.X₃.X q :=
      Cofork.IsColimit.desc (hS p) (hX.hom p q ≫ T.g.f q)
        (((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T.g.f q) (hnat p q)).trans
          ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
            ((HomologicalComplex.comp_f T.f T.g q).symm.trans
              ((congrArg (HomologicalComplex.Hom.f · q) T.zero).trans
                (HomologicalComplex.zero_f _ _ q)))).trans comp_zero)))).trans zero_comp.symm)
    have hfac (p q : ℕ) : S.g.f p ≫ hbar p q = hX.hom p q ≫ T.g.f q :=
      Cofork.IsColimit.π_desc (hS p)
    have hfac' (p q : ℕ) {Z : ModuleCat ℤ} (k : T.X₃.X q ⟶ Z) :
        S.g.f p ≫ hbar p q ≫ k = hX.hom p q ≫ T.g.f q ≫ k :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ k) (hfac p q)).trans
        (Category.assoc _ _ _))
    let cm (φ : X ⟶ Y) (hφ : Set.MapsTo φ.hom A B) : S.X₃ ⟶ T.X₃ :=
      cokernel.map S.f T.f
        (((singularChainComplexFunctor _).obj G).map
          (TopCat.ofHom ⟨fun a ↦ ⟨φ.hom a.1, hφ a.2⟩,
            (φ.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩ :
              TopCat.of A ⟶ TopCat.of B))
        (((singularChainComplexFunctor _).obj G).map φ) (by
          have h : ιA ≫ φ = (TopCat.ofHom ⟨fun a ↦ ⟨φ.hom a.1, hφ a.2⟩,
              (φ.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩ :
                TopCat.of A ⟶ TopCat.of B) ≫ ιB := rfl
          exact ((((singularChainComplexFunctor _).obj G).map_comp _ _).symm.trans
            (congrArg ((singularChainComplexFunctor _).obj G).map h)).trans
              (((singularChainComplexFunctor _).obj G).map_comp _ _))
    have hmap (φ : X ⟶ Y) (hφ : Set.MapsTo φ.hom A B) (p : ℕ) :
        S.g.f p ≫ (cm φ hφ).f p =
          (((singularChainComplexFunctor _).obj G).map φ).f p ≫ T.g.f p :=
      (HomologicalComplex.comp_f _ _ p).symm.trans ((congrArg (HomologicalComplex.Hom.f · p)
        (cokernel.π_desc _ _ _)).trans (HomologicalComplex.comp_f _ _ p))
    change HomologicalComplex.homologyMap (cm f hf) n =
      HomologicalComplex.homologyMap (cm g hg) n
    refine Homotopy.homologyMap_eq
      { hom := hbar
        zero := fun p q hpq ↦ Cofork.IsColimit.hom_ext (hS p)
          ((hfac p q).trans ((congrArg (· ≫ T.g.f q) (hX.zero p q hpq)).trans
            (zero_comp.trans comp_zero.symm)))
        comm := fun p ↦ (cancel_epi (S.g.f p)).1 ?_ } n
    change S.g.f p ≫ (cm f hf).f p =
      S.g.f p ≫ (S.X₃.d p _ ≫ hbar _ p + hbar p _ ≫ T.X₃.d _ p + (cm g hg).f p)
    rw [hmap, Preadditive.comp_add, Preadditive.comp_add, hmap, ← Category.assoc, S.g.comm,
      Category.assoc, hfac, hfac']
    exact (congrArg (· ≫ T.g.f p) (hX.comm p)).trans ((Preadditive.add_comp _ _ _ _ _ _).trans
      (congrArg₂ (· + ·) ((Preadditive.add_comp _ _ _ _ _ _).trans (congrArg₂ (· + ·)
        (Category.assoc _ _ _) ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (T.g.comm _ _).symm)))) rfl))
  Quot.lift hurewiczRep (fun _ _ h ↦ congrArg
    (fun φ ↦ ModuleCat.Hom.hom φ (uliftDiskFundamentalClass.{u} n))
    (hinv _ _ _ (h.some.toHomotopy.compContinuousMap ⟨ULift.down, continuous_uliftDown⟩)
      (fun t z hz ↦ (h.some.prop t).2 z.down hz) n)) c

end RelHomotopyGroup
