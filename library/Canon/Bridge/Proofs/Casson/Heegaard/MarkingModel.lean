/-
The sense of the product of the commutators of generators that fit a torus in the surface.
-/
import Canon.Bridge.Proofs.Casson.Heegaard.MarkingTorus
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Other.Proofs.Lemmas.Manifold.BasePointPath
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.AdaptedMarking.TorusGenerators

/-!
# The sense of the commutator word in a surface

Let the first two generators of a surface be the circles of a punctured torus in it and let the
others be conjugates of loops off the far part of the torus. A map of degree one to the torus
shows that in the surface less the point opposite the puncture the word of the surface does not
run once counterclockwise about the point, in the chart of the torus.

## Main definitions

* `Bridge.torusCollapse`: the map to the torus.

## Main results

* `Bridge.not_representsLoop_torusChart`
-/

noncomputable section

open Set Filter Topology Metric Function
open scoped unitInterval
open FundamentalGroup (RepresentsLoop fromPath fundamentalGroupMulEquivOfPath)
open Path.Homotopic.Quotient (mk)
open Canon.CassonHeegaard (torusBase torusChart farTorus diagonalArc)

namespace Bridge

variable {S : Type*} [TopologicalSpace S] {ι : Circle × Circle → S}

/-- The map to the torus that pinches both coordinates on the torus and is constant off it. -/
def torusCollapseFun (ι : Circle × Circle → S) : S → Circle × Circle :=
  Function.extend (fun z : ({1}ᶜ : Set (Circle × Circle)) => ι z)
    (fun z => (pinch z.1.1, pinch z.1.2)) fun _ => (Circle.exp Real.pi, Circle.exp Real.pi)

/-- Where both coordinates are on the right, both are pinched to `-1`. -/
theorem pinch_prod_eq {z : Circle × Circle} (h1 : 0 ≤ (z.1 : ℂ).re) (h2 : 0 ≤ (z.2 : ℂ).re) :
    (pinch z.1, pinch z.2) = (Circle.exp Real.pi, Circle.exp Real.pi) :=
  Prod.ext (pinch_eq_of_re_nonneg h1) (pinch_eq_of_re_nonneg h2)

variable (hι : IsOpenEmbedding fun z : ({1}ᶜ : Set (Circle × Circle)) => ι z)
include hι

/-- The values on the torus. -/
theorem torusCollapseFun_apply {z : Circle × Circle} (hz : z ≠ 1) :
    torusCollapseFun ι (ι z) = (pinch z.1, pinch z.2) :=
  hι.injective.extend_apply (fun z : ({1}ᶜ : Set (Circle × Circle)) => (pinch z.1.1, pinch z.1.2)) _
    ⟨z, hz⟩

variable [T2Space S]

/-- It is continuous. -/
theorem continuous_torusCollapseFun : Continuous (torusCollapseFun ι) := by
  set K : Set (Circle × Circle) := {z | (z.1 : ℂ).re ≤ 0 ∨ (z.2 : ℂ).re ≤ 0}
  have hK1 : K ⊆ {1}ᶜ := by
    rintro z hz rfl
    rcases hz with h | h <;> simp at h <;> linarith
  have h1 : Continuous fun z : Circle × Circle => (z.1 : ℂ).re := by fun_prop
  have h2 : Continuous fun z : Circle × Circle => (z.2 : ℂ).re := by fun_prop
  have hK : IsCompact K :=
    ((isClosed_le h1 continuous_const).union (isClosed_le h2 continuous_const)).isCompact
  have hKc : IsClosed (ι '' K) := (hK.image_of_continuousOn
    ((continuousOn_iff_continuous_domRestrict.2 hι.continuous).mono hK1)).isClosed
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ range fun z : ({1}ᶜ : Set (Circle × Circle)) => ι z
  · obtain ⟨z, rfl⟩ := hx
    rw [← hι.continuousAt_iff]
    refine ContinuousAt.congr ?_ (Eventually.of_forall fun w =>
      (torusCollapseFun_apply hι w.2).symm)
    fun_prop
  · refine (continuousAt_const (y := (Circle.exp Real.pi, Circle.exp Real.pi))).congr ?_
    have hxK : x ∈ (ι '' K)ᶜ := fun ⟨z, hz, h⟩ => hx ⟨⟨z, hK1 hz⟩, h⟩
    filter_upwards [hKc.isOpen_compl.mem_nhds hxK] with y hy
    by_cases hy' : y ∈ range fun z : ({1}ᶜ : Set (Circle × Circle)) => ι z
    · obtain ⟨z, rfl⟩ := hy'
      have hzK : (z : Circle × Circle) ∉ K := fun h => hy ⟨_, h, rfl⟩
      simp only [K, mem_ofPred_eq, not_or, not_le] at hzK
      rw [torusCollapseFun_apply hι z.2, pinch_prod_eq hzK.1.le hzK.2.le]
    · exact (Function.extend_apply' (fun z : ({1}ᶜ : Set (Circle × Circle)) =>
        (pinch z.1.1, pinch z.1.2)) (fun _ => (Circle.exp Real.pi, Circle.exp Real.pi)) y hy').symm

/-- The map to the torus, bundled. -/
def torusCollapse : C(S, Circle × Circle) :=
  ⟨torusCollapseFun ι, continuous_torusCollapseFun hι⟩

/-- Only the point opposite the puncture goes to `(1, 1)`. -/
theorem eq_base_of_torusCollapse_eq_one {x : S} (h : torusCollapse hι x = 1) :
    x = ι torusBase := by
  by_cases hx : x ∈ range fun z : ({1}ᶜ : Set (Circle × Circle)) => ι z
  · obtain ⟨z, rfl⟩ := hx
    rw [show torusCollapse hι (ι z) = _ from torusCollapseFun_apply hι z.2, Prod.ext_iff] at h
    exact congrArg ι (Prod.ext (pinch_eq_one_iff.1 h.1) (pinch_eq_one_iff.1 h.2))
  · refine absurd ?_ exp_pi_ne_one
    exact (Function.extend_apply' (fun z : ({1}ᶜ : Set (Circle × Circle)) =>
      (pinch z.1.1, pinch z.1.2))
      (fun _ => (Circle.exp Real.pi, Circle.exp Real.pi)) x hx).symm.trans
      h

/-- Off the far torus it is constant. -/
theorem torusCollapse_of_notMem_farTorus {x : S} (hx : x ∉ ι '' {z | (z, 0) ∈ farTorus}) :
    torusCollapse hι x = (Circle.exp Real.pi, Circle.exp Real.pi) := by
  by_cases hr : x ∈ range fun z : ({1}ᶜ : Set (Circle × Circle)) => ι z
  · obtain ⟨z, rfl⟩ := hr
    have hz : ((z : Circle × Circle), (0 : ℝ)) ∉ farTorus := fun h => hx ⟨_, h, rfl⟩
    simp only [farTorus, mem_ofPred_eq, true_and, not_forall, not_not] at hz
    obtain ⟨v, hv, hvz⟩ := hz
    have hcos : ∀ a : ℝ, a ^ 2 ≤ 9 / 4 → 0 ≤ Real.cos a := fun a ha => by
      have h := abs_le_of_sq_le_sq' (show a ^ 2 ≤ (3 / 2) ^ 2 by linarith) (by norm_num)
      exact Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    refine (torusCollapseFun_apply hι z.2).trans (pinch_prod_eq ?_ ?_) <;> rw [← hvz] <;>
      rw [Circle.re_exp] <;> refine hcos _ ?_ <;> nlinarith [sq_nonneg v.1, sq_nonneg v.2]
  · exact Function.extend_apply' (fun z : ({1}ᶜ : Set (Circle × Circle)) =>
      (pinch z.1.1, pinch z.1.2)) (fun _ => (Circle.exp Real.pi, Circle.exp Real.pi)) x hr

/-- In generators that fit the torus, the word of the surface does not run once counterclockwise
about the point opposite the puncture. -/
theorem not_representsLoop_torusChart {g : ℕ} (hg : 0 < g)
    [PathConnectedSpace ({ι torusBase}ᶜ : Set S)]
    {a b : Fin g → FundamentalGroup S (ι torusBase)}
    (hpq : ∀ i : Fin g, (i : ℕ) = 0 → ∃ p q : Path (ι torusBase) (ι torusBase),
      fromPath (mk p) = a i ∧ fromPath (mk q) = b i ∧
      (∀ t : I, p t = ι (Circle.exp (Real.pi + 2 * Real.pi * t), Circle.exp Real.pi)) ∧
      ∀ t : I, q t = ι (Circle.exp Real.pi, Circle.exp (Real.pi + 2 * Real.pi * t)))
    (hout : ∀ i : Fin g, (i : ℕ) ≠ 0 → ∀ j : Fin 2,
      ∃ (x : S) (w : Path (ι torusBase) x) (c : Path x x),
        (∀ t, w t = ι (diagonalArc t).1) ∧ (∀ t, c t ∉ ι '' {z | (z, 0) ∈ farTorus}) ∧
        fromPath (mk ((w.trans c).trans w.symm)) = ![a i, b i] j)
    {x : ({ι torusBase}ᶜ : Set S)}
    (θ : FreeGroup (Fin g × Fin 2) →* FundamentalGroup ({ι torusBase}ᶜ : Set S) x)
    (c : Path (ι torusBase) (x : S))
    (hθ : ∀ j, FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(({ι torusBase}ᶜ : Set S), S)) x
        (θ (FreeGroup.of j)) = fundamentalGroupMulEquivOfPath c (![a j.1, b j.1] j.2))
    (hP : IsOpenEmbedding (ι ∘ torusChart)) (hP0 : (ι ∘ torusChart) 0 = ι torusBase) :
    ¬ RepresentsLoop (θ (Canon.SurfaceWord.orientableWord g)) (planeCircle hP hP0) := by
  intro hR
  set incl : C(({ι torusBase}ᶜ : Set S), S) := ⟨Subtype.val, continuous_subtype_val⟩
  set κ := torusCollapse hι
  let κ' : C(({ι torusBase}ᶜ : Set S), ({1}ᶜ : Set (Circle × Circle))) :=
    ⟨fun z => ⟨κ z, fun h => z.2 (eq_base_of_torusCollapse_eq_one hι h)⟩,
      (κ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  -- a point that goes to the base point
  have hre : 0 ≤ ((Circle.exp 1 : Circle) : ℂ).re := by
    rw [Circle.re_exp]; exact Real.cos_one_pos.le
  have hz1 : ((Circle.exp 1, Circle.exp 1) : Circle × Circle) ≠ 1 := fun h => by
    have := congrArg (fun u : Circle => (u : ℂ).re) (Prod.ext_iff.1 h).1
    simp only [Circle.re_exp, Prod.fst_one, Circle.coe_one, Complex.one_re] at this
    exact absurd this (by linarith [Real.cos_one_le] : Real.cos 1 ≠ 1)
  have hκz : κ (ι (Circle.exp 1, Circle.exp 1)) = (Circle.exp Real.pi, Circle.exp Real.pi) :=
    (torusCollapseFun_apply hι hz1).trans (pinch_prod_eq hre hre)
  let z₀ : ({ι torusBase}ᶜ : Set S) := ⟨ι (Circle.exp 1, Circle.exp 1), fun h => by
    rw [mem_singleton_iff.1 h,
      show κ (ι torusBase) = _ from torusCollapseFun_apply hι exp_pi_ne_one,
      torusBase, show pinch (Circle.exp Real.pi) = 1 from pinch_eq_one_iff.2 rfl] at hκz
    exact exp_pi_ne_one hκz.symm⟩
  let w₀ : Path x z₀ := PathConnectedSpace.somePath _ _
  set χ : FreeGroup (Fin g × Fin 2) →* FundamentalGroup ({1}ᶜ : Set (Circle × Circle)) (κ' z₀) :=
    (FundamentalGroup.map κ' z₀).comp ((fundamentalGroupMulEquivOfPath w₀).toMonoidHom.comp θ)
  let C : Fin g × Fin 2 → FundamentalGroup (Circle × Circle) (κ (z₀ : S)) := fun j =>
    FundamentalGroup.map κ _
      (fundamentalGroupMulEquivOfPath (c.trans (w₀.map incl.continuous)) (![a j.1, b j.1] j.2))
  have hval : ∀ j, FundamentalGroup.map torusIncl (κ' z₀) (χ (FreeGroup.of j)) = C j := fun j => by
    refine (Canon.fundamentalGroup_map_comp torusIncl κ' _).symm.trans ?_
    refine (Canon.fundamentalGroup_map_comp κ incl _).trans (congrArg (FundamentalGroup.map κ _) ?_)
    refine (Canon.map_equivOfPath incl w₀ _).trans ?_
    rw [hθ]
    exact (Canon.equivOfPath_trans c _ _).symm
  -- the free loops of the first pair
  have hcirc : ∀ (u : C(Circle, ({1}ᶜ : Set (Circle × Circle))))
      (p : Path (ι torusBase) (ι torusBase))
      (T : C(Circle, Circle × Circle)),
      (∀ t : I, p t = ι (u (Circle.exp (2 * Real.pi * t)))) →
      (κ.comp ⟨fun z => ι (u z), hι.continuous.comp u.continuous⟩).Homotopic T →
      RepresentsLoop (FundamentalGroup.map κ _ (fundamentalGroupMulEquivOfPath
        (c.trans (w₀.map incl.continuous)) (fromPath (mk p)))) T := fun u p T hp hT =>
    (((FundamentalGroup.representsLoop_mulEquivOfPath_iff _).2
      (FundamentalGroup.representsLoop_fromPath p _ fun t => (hp t).symm)).map κ).of_homotopic hT
  have hconst : (ContinuousMap.const Circle (1 : Circle)).Homotopic
      (ContinuousMap.const Circle (Circle.exp Real.pi)) :=
    ⟨{ toFun := fun p => Circle.exp (p.1 * Real.pi)
       continuous_toFun := by fun_prop
       map_zero_left := fun _ => by simp
       map_one_left := fun _ => by simp }⟩
  have hne : ∀ z : Circle, ((Circle.exp Real.pi * z, Circle.exp Real.pi) : Circle × Circle) ≠ 1 ∧
      ((Circle.exp Real.pi, Circle.exp Real.pi * z) : Circle × Circle) ≠ 1 := fun z =>
    ⟨fun h => Circle.exp_pi_ne_one (Prod.ext_iff.1 h).2,
      fun h => Circle.exp_pi_ne_one (Prod.ext_iff.1 h).1⟩
  obtain ⟨p, q, hp, hq, hpt, hqt⟩ := hpq ⟨0, hg⟩ rfl
  have hA : RepresentsLoop (C (⟨0, hg⟩, 0))
      ⟨fun z => (Circle.exp Real.pi * z, Circle.exp Real.pi), by fun_prop⟩ := by
    show RepresentsLoop (FundamentalGroup.map κ _ (fundamentalGroupMulEquivOfPath _ (a ⟨0, hg⟩))) _
    rw [← hp]
    refine hcirc ⟨fun z => ⟨_, (hne z).1⟩, by fun_prop⟩ p _
      (fun t => by rw [hpt, Circle.exp_add]; rfl) ?_
    refine Eq.mp (congrArg (fun k => ContinuousMap.Homotopic k _) ?_)
      (homotopic_pinch.prodMk hconst)
    refine ContinuousMap.ext fun z => ((torusCollapseFun_apply hι (hne z).1).trans ?_).symm
    show _ = (pinch (Circle.exp Real.pi * z), (1 : Circle))
    exact Prod.ext rfl (pinch_eq_one_iff.2 rfl : pinch (Circle.exp Real.pi) = 1)
  have hB : RepresentsLoop (C (⟨0, hg⟩, 1))
      ⟨fun z => (Circle.exp Real.pi, Circle.exp Real.pi * z), by fun_prop⟩ := by
    show RepresentsLoop (FundamentalGroup.map κ _ (fundamentalGroupMulEquivOfPath _ (b ⟨0, hg⟩))) _
    rw [← hq]
    refine hcirc ⟨fun z => ⟨_, (hne z).2⟩, by fun_prop⟩ q _
      (fun t => by rw [hqt, Circle.exp_add]; rfl) ?_
    refine Eq.mp (congrArg (fun k => ContinuousMap.Homotopic k _) ?_)
      (hconst.prodMk homotopic_pinch)
    refine ContinuousMap.ext fun z => ((torusCollapseFun_apply hι (hne z).2).trans ?_).symm
    show _ = ((1 : Circle), pinch (Circle.exp Real.pi * z))
    exact Prod.ext (pinch_eq_one_iff.2 rfl : pinch (Circle.exp Real.pi) = 1) rfl
  have hrest : ∀ i : Fin g, (i : ℕ) ≠ 0 → ∀ k, C (i, k) = 1 := fun i hi k => by
    obtain ⟨y, w, l, -, hl, hwl⟩ := hout i hi k
    have h : RepresentsLoop (C (i, k)) (ContinuousMap.const Circle (κ y)) := by
      show RepresentsLoop (FundamentalGroup.map κ _
        (fundamentalGroupMulEquivOfPath _ (![a i, b i] k))) _
      rw [← hwl, Canon.map_equivOfPath, FundamentalGroup.representsLoop_mulEquivOfPath_iff,
        FundamentalGroup.representsLoop_const_iff]
      refine ⟨⟨w.map κ.continuous⟩, ?_⟩
      have hlm : l.map κ.continuous = Path.refl (κ y) := Path.ext (funext fun t => by
        show κ (l t) = κ y
        rw [torusCollapse_of_notMem_farTorus hι (hl t)]
        conv_rhs => rw [← l.source, torusCollapse_of_notMem_farTorus hι (hl 0)])
      show fromPath (mk (((w.trans l).trans w.symm).map κ.continuous)) = 1
      rw [Path.map_trans, Path.map_trans, hlm, ← Path.map_symm]
      refine congrArg fromPath ?_
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl,
        Path.Homotopic.Quotient.trans_symm]
      rfl
    exact ((FundamentalGroup.representsLoop_const_iff _).1 h).2
  -- the circle about the point
  have h0 : torusPlane 0 = (1 : Circle × Circle) := by
    simpa using torusPlane_conj_zero
  have hR' : RepresentsLoop (χ (Canon.SurfaceWord.orientableWord g))
      (planeCircle isOpenEmbedding_torusPlane h0) := by
    refine (congrArg (RepresentsLoop _) ?_).mp
      ((((FundamentalGroup.representsLoop_mulEquivOfPath_iff w₀).2 hR)).map κ')
    refine ContinuousMap.ext fun z => Subtype.ext ?_
    refine (torusCollapseFun_apply hι (Canon.CassonHeegaard.ne_one_of_mem_outerTorus
      (Canon.CassonHeegaard.torusChart_mem_outerTorus _))).trans ?_
    exact Prod.ext (pinch_exp_pi_add_arctan _) (pinch_exp_pi_add_arctan _)
  -- at the base point of the torus
  have key : ∀ (x₁ : ({1}ᶜ : Set (Circle × Circle))), x₁ = torusPoint →
      ∀ χ : FreeGroup (Fin g × Fin 2) →* FundamentalGroup ({1}ᶜ : Set (Circle × Circle)) x₁,
      RepresentsLoop (FundamentalGroup.map torusIncl x₁ (χ (FreeGroup.of (⟨0, hg⟩, 0))))
        ⟨fun z => (Circle.exp Real.pi * z, Circle.exp Real.pi), by fun_prop⟩ →
      RepresentsLoop (FundamentalGroup.map torusIncl x₁ (χ (FreeGroup.of (⟨0, hg⟩, 1))))
        ⟨fun z => (Circle.exp Real.pi, Circle.exp Real.pi * z), by fun_prop⟩ →
      (∀ i : Fin g, (i : ℕ) ≠ 0 → ∀ k,
        FundamentalGroup.map torusIncl x₁ (χ (FreeGroup.of (i, k))) = 1) →
      ¬ RepresentsLoop (χ (Canon.SurfaceWord.orientableWord g))
        (planeCircle isOpenEmbedding_torusPlane h0) := by
    rintro x₁ rfl χ h₁ h₂ h₃
    exact not_representsLoop_torusPlane hg h0 χ h₁ h₂ h₃
  exact key (κ' z₀) (Subtype.ext hκz) χ (by rw [hval]; exact hA) (by rw [hval]; exact hB)
    (fun i hi k => (hval _).trans (hrest i hi k)) hR'

end Bridge
