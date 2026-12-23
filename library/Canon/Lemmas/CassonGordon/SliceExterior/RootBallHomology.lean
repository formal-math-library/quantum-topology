/-
The homology of the branched cover of the ball over a slice disc.
-/
import Canon.Lemmas.CassonGordon.SliceExterior.ExteriorRegular
import Canon.Lemmas.CassonGordon.SliceExterior.RootBallHomologyDeform
import Canon.Lemmas.CassonGordon.SliceExterior.RootBallHomologyTube
import Canon.Lemmas.CassonGordon.SliceExterior.RootDomain
import Canon.Lemmas.CassonGordon.SliceExterior.RootKernel
import Canon.Lemmas.SingularHomology.MayerVietorisSymmetric

/-!
# The homology of the branched cover of the ball

Let `n` be a power of a prime and `G` a cut function of a slice disc.  The roots of `G` over the
ball are covered by those off the disc, which deform into the roots over the exterior, and those
near the disc, which are contractible; the overlap is, up to homotopy, the circle of the phase of
the root.  So the roots over the ball are path connected, their two-cycles are torsion, their
first homology is finite, and together with the degree of the root it is the first homology of the
roots over the exterior.

## Main results

* `Knot.ConicalTube.CutFunction.pathConnectedSpace_rootBall`.
* `Knot.ConicalTube.CutFunction.exists_zsmul_eq_boundary_rootBall`.
* `Knot.ConicalTube.CutFunction.finite_integralH1_rootBall`.
* `Knot.ConicalTube.CutFunction.bijective_map_rootExteriorBallIncl_prod_phase`.
-/

open Set Metric Function CategoryTheory AlgebraicTopology Knot.CassonGordon
open SingularHomology (integralH1 IsCoverSquare subspaceHomologyIncl univHomologyEquiv)
open scoped Manifold Topology

noncomputable section

namespace Knot.ConicalTube.CutFunction

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {E : ConicalTube K}
  (G : CutFunction E) (n : ℕ) [NeZero n]

/-- The roots over the exterior in those over the ball. -/
def rootExteriorBallIncl : C(↥(G.rootExterior n), ↥(G.rootBall n)) :=
  ⟨inclusion fun _ h => (G.rootExterior_subset_punctured n (NeZero.ne n) h).1,
    continuous_inclusion _⟩

/-- The phase of the root over the exterior. -/
def rootExteriorPhase : C(↥(G.rootExterior n), Circle) :=
  rootPhase (K := G.exterior) (G := G.toFun) (n := n) fun _ => G.apply_ne_zero_of_mem_exterior

/-- The roots over the exterior among those over the ball off the disc. -/
def rootExteriorOffIncl : C(↥(G.rootExterior n), ↥(G.offDisc n)) :=
  ⟨fun q => ⟨G.rootExteriorBallIncl n q,
      (G.rootExterior_subset_punctured n (NeZero.ne n) q.2).2⟩,
    (G.rootExteriorBallIncl n).continuous.subtype_mk _⟩

theorem offDiscPhase_comp_rootExteriorOffIncl :
    (G.offDiscPhase n).comp (G.rootExteriorOffIncl n) = G.rootExteriorPhase n :=
  rfl

/-- The roots over the ball off the disc deform into those over the exterior. -/
theorem exists_offDiscHomotopyEquiv :
    ∃ e : ContinuousMap.HomotopyEquiv ↥(G.rootExterior n) ↥(G.offDisc n),
      e.toFun = G.rootExteriorOffIncl n := by
  obtain ⟨e, he⟩ := G.exists_rootExteriorHomotopyEquiv n (NeZero.ne n)
  let σ : ↥(G.rootPunctured n) ≃ₜ ↥(G.offDisc n) :=
    { toFun := fun q => ⟨⟨q.1, q.2.1⟩, q.2.2⟩
      invFun := fun q => ⟨q.1.1, q.1.2, q.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  refine ⟨e.trans σ.toHomotopyEquiv, ?_⟩
  show (σ : C(↥(G.rootPunctured n), ↥(G.offDisc n))).comp e.toFun = _
  rw [he]
  rfl

/-- The roots off the disc and near it cover the ball. -/
theorem isCoverSquare :
    IsCoverSquare (G.offDisc n ∩ G.nearDisc n) (G.offDisc n) (G.nearDisc n) univ := by
  refine ⟨G.isOpen_offDisc n, G.isOpen_nearDisc n, rfl, eq_univ_of_forall fun q => ?_⟩
  by_cases h : q.1.2 = 0
  · refine Or.inr ?_
    show ‖G.toFun q.1.1‖ < 1 / 8
    rw [← q.2.2, h, zero_pow (NeZero.ne n), norm_zero]
    norm_num
  · exact Or.inl h

/-- The phase of the cut function is bijective on the first homology of the exterior. -/
theorem bijective_map_domainPhase :
    Bijective (integralH1.map (domainPhase (K := G.exterior) G.contDiff.continuous
      fun _ => G.apply_ne_zero_of_mem_exterior)) := by
  rw [show domainPhase (K := G.exterior) G.contDiff.continuous
      (fun _ => G.apply_ne_zero_of_mem_exterior) = G.phase from ContinuousMap.ext fun y =>
    Subtype.ext (by
      show G.toFun y.1 / (‖G.toFun y.1‖ : ℂ) = ‖G.toFun y.1‖⁻¹ • G.toFun y.1
      rw [Complex.real_smul, Complex.ofReal_inv]
      ring)]
  exact G.bijective_map_phase

/-- The inclusion of the part off the disc, on homology. -/
theorem univHomologyEquiv_incl_offDisc {M : ModuleCat.{0} ℤ} (k : ℕ)
    (u : SingularHomology.subspaceHomology M (G.offDisc n) k) :
    univHomologyEquiv M k (subspaceHomologyIncl M (G.isCoverSquare n).left_subset k u) =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj M).map (TopCat.ofHom
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(G.offDisc n), ↥(G.rootBall n))))).hom u := by
  have e : (SingularHomology.subspaceInclusion (G.isCoverSquare n).left_subset :
        TopCat.of ↥(G.offDisc n) ⟶ _) ≫
      (TopCat.isoOfHomeo (Homeomorph.Set.univ ↥(G.rootBall n))).hom =
      TopCat.ofHom
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(G.offDisc n), ↥(G.rootBall n))) := rfl
  have h1 := congrArg (fun φ => ModuleCat.Hom.hom
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj M).map φ) u) e
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  exact h1

/-- The first homology of the overlap goes injectively into that off the disc. -/
theorem eq_zero_of_incl_left_eq_zero
    (z : integralH1 ↥(G.offDisc n ∩ G.nearDisc n))
    (hz : subspaceHomologyIncl (ModuleCat.of ℤ (ULift.{0} ℤ)) (G.isCoverSquare n).subset_left 1 z =
      0) : z = 0 := by
  refine (G.bijective_map_nearPhase n).1
    ((?_ : _ = (0 : integralH1 Circle)).trans (map_zero _).symm)
  rw [nearPhase, SingularHomology.integralH1.map_comp_apply]
  exact (congrArg (integralH1.map (G.offDiscPhase n)) hz).trans (map_zero _)

/-- Classes of positive degree of the roots over the ball come from the roots over the exterior,
when the overlap injects one degree below. -/
theorem surjective_map_rootExteriorBallIncl_of_injective (k : ℕ)
    (hk : ∀ z, subspaceHomologyIncl (ModuleCat.of ℤ (ULift.{0} ℤ))
      (G.isCoverSquare n).subset_left k z = 0 → z = 0) :
    Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (G.rootExteriorBallIncl n))).hom := by
  intro y
  let M : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let h := G.isCoverSquare n
  have := G.contractibleSpace_nearDisc n
  have : Subsingleton (SingularHomology.subspaceHomology M (G.nearDisc n) (k + 1)) :=
    subsingleton_singularHomology_of_contractibleSpace M k.succ_ne_zero _
  obtain ⟨u, v, huv⟩ := (h.bd_eq_zero_iff M k ((univHomologyEquiv M (k + 1)).symm y)).1
    (hk _ (h.incl_left_bd M k _))
  rw [Subsingleton.elim v 0, map_zero, sub_zero] at huv
  have h1 := (univHomologyEquiv_incl_offDisc G n (k + 1) u).symm.trans
    ((congrArg (univHomologyEquiv M (k + 1)) huv).trans (LinearEquiv.apply_symm_apply _ _))
  obtain ⟨e, he⟩ := G.exists_offDiscHomotopyEquiv n
  obtain ⟨x, hx⟩ := (singularHomologyLinearEquivOfHomotopyEquiv M (k + 1) e).surjective u
  refine ⟨x, ?_⟩
  rw [show G.rootExteriorBallIncl n =
    (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(G.offDisc n), ↥(G.rootBall n))).comp e.toFun
      from by rw [he]; rfl, TopCat.ofHom_comp, Functor.map_comp, ModuleCat.hom_comp,
    LinearMap.comp_apply]
  refine Eq.trans ?_ h1
  rw [← hx]
  rfl

variable {n}

/-- **The roots over the ball are path connected.** -/
theorem pathConnectedSpace_rootBall : PathConnectedSpace ↥(G.rootBall n) := by
  have := G.pathConnectedSpace_exterior
  have hv := rootPhase_pow (n := n) G.contDiff.continuous
    (fun _ => G.apply_ne_zero_of_mem_exterior)
  have : CompactSpace ↥G.exterior := isCompact_iff_compactSpace.1 G.isCompact_exterior
  have : CompactSpace ↥(rootDomain G.exterior G.toFun n) :=
    isCompact_iff_compactSpace.1 (isCompact_rootDomain G.contDiff.continuous G.isCompact_exterior)
  have : CompactSpace ↥(G.rootExterior n) :=
    isCompact_iff_compactSpace.1 (isCompact_rootDomain G.contDiff.continuous G.isCompact_exterior)
  have : PathConnectedSpace ↥(G.rootExterior n) := pathConnectedSpace_rootCover hv
    (bijective_domainProj_rootPhase (n := n) G.contDiff.continuous
      fun _ => G.apply_ne_zero_of_mem_exterior) G.bijective_map_domainPhase.2
  obtain ⟨e, -⟩ := G.exists_offDiscHomotopyEquiv n
  obtain ⟨w₀⟩ : Nonempty ↥(G.rootExterior n) := inferInstance
  refine ⟨⟨(e.toFun w₀).1⟩, ?_⟩
  have hA : ∀ a : ↥(G.offDisc n), Joined a.1 (e.toFun w₀).1 := fun a => by
    obtain ⟨F⟩ := e.right_inv
    exact ⟨(((F.evalAt a).symm.trans
      ((PathConnectedSpace.somePath (e.invFun a) w₀).map e.toFun.continuous))).map
        continuous_subtype_val⟩
  have hall : ∀ q, Joined q (e.toFun w₀).1 := fun q => by
    have hq : q ∈ G.offDisc n ∪ G.nearDisc n := by
      rw [(G.isCoverSquare n).union_eq]
      exact mem_univ q
    rcases hq with hq | hq
    · exact hA ⟨q, hq⟩
    · have := G.contractibleSpace_nearDisc n
      have := G.pathConnectedSpace_offDisc_inter_nearDisc n
      obtain ⟨q₀⟩ : Nonempty ↥(G.offDisc n ∩ G.nearDisc n) := inferInstance
      exact Joined.trans ⟨(PathConnectedSpace.somePath (⟨q, hq⟩ : ↥(G.nearDisc n))
        ⟨q₀.1, q₀.2.2⟩).map continuous_subtype_val⟩ (hA ⟨q₀.1, q₀.2.1⟩)
  exact fun x y => (hall x).trans (hall y).symm

theorem map_rootExteriorBallIncl (x : integralH1 ↥(G.rootExterior n)) :
    integralH1.map (G.rootExteriorBallIncl n) x =
      integralH1.map (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(G.offDisc n), ↥(G.rootBall n))) (integralH1.map (G.rootExteriorOffIncl n) x) := by
  rw [show G.rootExteriorBallIncl n = (⟨Subtype.val, continuous_subtype_val⟩ :
      C(↥(G.offDisc n), ↥(G.rootBall n))).comp (G.rootExteriorOffIncl n) from
    ContinuousMap.ext fun _ => rfl, SingularHomology.integralH1.map_comp_apply]

theorem map_rootExteriorPhase (x : integralH1 ↥(G.rootExterior n)) :
    integralH1.map (G.rootExteriorPhase n) x =
      integralH1.map (G.offDiscPhase n) (integralH1.map (G.rootExteriorOffIncl n) x) := by
  rw [← offDiscPhase_comp_rootExteriorOffIncl, SingularHomology.integralH1.map_comp_apply]

theorem map_offDiscPhase_incl (z : integralH1 ↥(G.offDisc n ∩ G.nearDisc n)) :
    integralH1.map (G.offDiscPhase n) (subspaceHomologyIncl (ModuleCat.of ℤ (ULift.{0} ℤ))
      (G.isCoverSquare n).subset_left 1 z) = integralH1.map (G.nearPhase n) z :=
  (SingularHomology.integralH1.map_comp_apply (G.offDiscPhase n) _ z).symm

theorem map_val_incl_eq_zero (z : integralH1 ↥(G.offDisc n ∩ G.nearDisc n)) :
    integralH1.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(G.offDisc n), ↥(G.rootBall n)))
      (subspaceHomologyIncl (ModuleCat.of ℤ (ULift.{0} ℤ))
        (G.isCoverSquare n).subset_left 1 z) = 0 := by
  let M : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let h := G.isCoverSquare n
  have := G.contractibleSpace_nearDisc n
  have : Subsingleton (SingularHomology.subspaceHomology M (G.nearDisc n) 1) :=
    subsingleton_singularHomology_of_contractibleSpace M one_ne_zero _
  refine (univHomologyEquiv_incl_offDisc G n 1 _).symm.trans ?_
  rw [(h.incl_eq_incl_iff M 1 _ (subspaceHomologyIncl M h.subset_right 1 z)).2 ⟨z, rfl, rfl⟩,
    Subsingleton.elim (subspaceHomologyIncl M h.subset_right 1 z) 0, map_zero, map_zero]

/-- A class over the exterior that dies over the ball and has degree zero is zero. -/
theorem eq_zero_of_map_eq_zero {x : integralH1 ↥(G.rootExterior n)}
    (hx : integralH1.map (G.rootExteriorBallIncl n) x = 0)
    (hv : integralH1.map (G.rootExteriorPhase n) x = 0) : x = 0 := by
  let M : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  obtain ⟨e, he⟩ := G.exists_offDiscHomotopyEquiv n
  have hj : Injective (integralH1.map (G.rootExteriorOffIncl n)) := by
    rw [← he]
    exact (singularHomologyLinearEquivOfHomotopyEquiv M 1 e).injective
  rw [map_rootExteriorBallIncl] at hx
  rw [map_rootExteriorPhase] at hv
  have h1 : subspaceHomologyIncl M (G.isCoverSquare n).left_subset 1
      (integralH1.map (G.rootExteriorOffIncl n) x) =
      subspaceHomologyIncl M (G.isCoverSquare n).right_subset 1 0 := by
    refine ((univHomologyEquiv M 1).injective (((univHomologyEquiv_incl_offDisc G n 1
      (integralH1.map (G.rootExteriorOffIncl n) x)).trans hx).trans
        (map_zero (univHomologyEquiv M 1)).symm)).trans (map_zero _).symm
  obtain ⟨z, hz, -⟩ := ((G.isCoverSquare n).incl_eq_incl_iff M 1 _ 0).1 h1
  rw [← hz, map_offDiscPhase_incl] at hv
  have hz0 : z = 0 := (G.bijective_map_nearPhase n).1 (hv.trans (map_zero _).symm)
  subst hz0
  exact hj ((hz.symm.trans (map_zero _)).trans (map_zero _).symm)

/-- **The first homology of the roots over the exterior is that of those over the ball times
the degree of the root.** -/
theorem bijective_map_rootExteriorBallIncl_prod_phase :
    Bijective fun x => (integralH1.map (G.rootExteriorBallIncl n) x,
      integralH1.map (G.rootExteriorPhase n) x) := by
  refine ⟨fun x x' h => sub_eq_zero.1 (G.eq_zero_of_map_eq_zero
    ((map_sub _ x x').trans (sub_eq_zero.2 (congrArg Prod.fst h)))
    ((map_sub _ x x').trans (sub_eq_zero.2 (congrArg Prod.snd h)))), ?_⟩
  rintro ⟨y, c⟩
  let M : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  obtain ⟨e, he⟩ := G.exists_offDiscHomotopyEquiv n
  have hj : Surjective (integralH1.map (G.rootExteriorOffIncl n)) := by
    rw [← he]
    exact (singularHomologyLinearEquivOfHomotopyEquiv M 1 e).surjective
  have := G.pathConnectedSpace_offDisc_inter_nearDisc n
  obtain ⟨x₀, hx₀⟩ := G.surjective_map_rootExteriorBallIncl_of_injective n 0
    (fun z hz => SingularHomology.injective_map_zero_of_pathConnectedSpace M _
      (hz.trans (map_zero _).symm)) y
  obtain ⟨z, hz⟩ :=
    (G.bijective_map_nearPhase n).2 (c - integralH1.map (G.rootExteriorPhase n) x₀)
  obtain ⟨x₁, hx₁⟩ := hj (subspaceHomologyIncl M (G.isCoverSquare n).subset_left 1 z)
  refine ⟨x₀ + x₁, Prod.ext ?_ ?_⟩
  · show integralH1.map (G.rootExteriorBallIncl n) (x₀ + x₁) = y
    rw [map_add, map_rootExteriorBallIncl G x₁, hx₁, map_val_incl_eq_zero, add_zero]
    exact hx₀
  · show integralH1.map (G.rootExteriorPhase n) (x₀ + x₁) = c
    rw [map_add, map_rootExteriorPhase G x₁, hx₁, map_offDiscPhase_incl, hz, add_sub_cancel]

variable {p e : ℕ} (hp : p.Prime) (hn : n = p ^ e)
include hp hn

/-- **The first homology of the roots over the ball is finite.** -/
theorem finite_integralH1_rootBall : Finite (integralH1 ↥(G.rootBall n)) := by
  have : CompactSpace ↥G.exterior := isCompact_iff_compactSpace.1 G.isCompact_exterior
  have := G.pathConnectedSpace_exterior
  have : CompactSpace ↥(rootDomain G.exterior G.toFun n) :=
    isCompact_iff_compactSpace.1 (isCompact_rootDomain G.contDiff.continuous G.isCompact_exterior)
  have : CompactSpace ↥(G.rootExterior n) :=
    isCompact_iff_compactSpace.1 (isCompact_rootDomain G.contDiff.continuous G.isCompact_exterior)
  have hfin : Finite (LinearMap.ker (integralH1.map (G.rootExteriorPhase n))) :=
    finite_ker_map_root G.convexModel_exterior G.bijective_map_domainPhase
      (rootPhase_pow G.contDiff.continuous fun _ => G.apply_ne_zero_of_mem_exterior)
      (bijective_domainProj_rootPhase G.contDiff.continuous
        fun _ => G.apply_ne_zero_of_mem_exterior) hp hn
  refine Finite.of_surjective
    (fun x : LinearMap.ker (integralH1.map (G.rootExteriorPhase n)) =>
      integralH1.map (G.rootExteriorBallIncl n) x.1) fun y => ?_
  obtain ⟨x, hx⟩ := G.bijective_map_rootExteriorBallIncl_prod_phase.2 (y, 0)
  exact ⟨⟨x, LinearMap.mem_ker.2 (congrArg Prod.snd hx)⟩, congrArg Prod.fst hx⟩

/-- **The two-cycles of the roots over the ball are torsion.** -/
theorem exists_zsmul_eq_boundary_rootBall {z : singularChain ↥(G.rootBall n) 2}
    (hz : singularChainBoundary ↥(G.rootBall n) 2 z = 0) :
    ∃ (j : ℤ) (B : singularChain ↥(G.rootBall n) 3),
      j ≠ 0 ∧ singularChainBoundary ↥(G.rootBall n) 3 B = j • z := by
  have := G.pathConnectedSpace_exterior
  have : CompactSpace ↥G.exterior := isCompact_iff_compactSpace.1 G.isCompact_exterior
  have : CompactSpace ↥(rootDomain G.exterior G.toFun n) :=
    isCompact_iff_compactSpace.1 (isCompact_rootDomain G.contDiff.continuous G.isCompact_exterior)
  have : CompactSpace ↥(G.rootExterior n) :=
    isCompact_iff_compactSpace.1 (isCompact_rootDomain G.contDiff.continuous G.isCompact_exterior)
  obtain ⟨x, hx⟩ := G.surjective_map_rootExteriorBallIncl_of_injective n 1
    (G.eq_zero_of_incl_left_eq_zero n)
    (cycleClass ℤ (singularChainComplexB ℤ ↥(G.rootBall n)) 2
      ((singularChainLinearEquivFinsupp ℤ ↥(G.rootBall n) 2).symm z))
  obtain ⟨y, hy, rfl⟩ := exists_cycleClass ℤ (K := singularChainComplexB ℤ ↥(G.rootExterior n)) 2 x
  set w := singularChainLinearEquivFinsupp ℤ ↥(G.rootExterior n) 2 y with hwdef
  have hw : singularChainBoundary ↥(G.rootExterior n) 2 w = 0 :=
    (LinearMap.congr_fun (singularChainBoundary_comp_singularChainLinearEquivFinsupp
      (X := ↥(G.rootExterior n)) 1) y).trans
      ((congrArg (singularChainLinearEquivFinsupp ℤ ↥(G.rootExterior n) 1)
        ((isCycle_succ_iff ℤ 1 y).1 hy)).trans (map_zero _))
  obtain ⟨j, B, hj, hB⟩ := exists_zsmul_eq_boundary_of_rootCover G.convexModel_exterior
    G.bijective_map_domainPhase (fun k hk => G.subsingleton_homology_exterior hk)
    (rootPhase_pow G.contDiff.continuous fun _ => G.apply_ne_zero_of_mem_exterior)
    (bijective_domainProj_rootPhase G.contDiff.continuous
      fun _ => G.apply_ne_zero_of_mem_exterior) hp hn hw
  have hy' : y = (singularChainLinearEquivFinsupp ℤ ↥(G.rootExterior n) 2).symm w :=
    (LinearEquiv.symm_apply_apply _ y).symm
  obtain ⟨a, ha⟩ := (cycleClass_symm_eq_iff z (singularChainPush 2 (G.rootExteriorBallIncl n) w) hz
    (by rw [singularChainBoundary_singularChainPush, hw, map_zero])).1
    (hx.symm.trans (by rw [hy']; exact homologyMap_cycleClass_symm _ w hw))
  refine ⟨j, j • a + singularChainPush 3 (G.rootExteriorBallIncl n) B, hj, ?_⟩
  have h3 : singularChainBoundary ↥(G.rootBall n) 3
      (singularChainPush 3 (G.rootExteriorBallIncl n) B) =
      singularChainPush 2 (G.rootExteriorBallIncl n) (j • w) :=
    (singularChainBoundary_singularChainPush 3 (G.rootExteriorBallIncl n) B).trans
      (congrArg (singularChainPush 2 (G.rootExteriorBallIncl n)) hB)
  rw [map_add, map_zsmul, ha, h3, map_zsmul, smul_sub, sub_add_cancel]

end Knot.ConicalTube.CutFunction

end
