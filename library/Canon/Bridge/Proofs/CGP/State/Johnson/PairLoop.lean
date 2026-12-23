/-
Loops running once round one simple closed curve.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hurewicz
import Canon.Other.Proofs.Manifold.Torsion.EulerStructure
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Loops round a simple closed curve

A loop without a double point other than its end points whose image lies on a simple closed curve
runs once round it, in one of the two directions, so its homology class is plus or minus that of
the curve.

## Main results

* `Canon.loopCycleClass_eq_or_eq_neg`
-/

noncomputable section

open Set Function
open scoped unitInterval

namespace Canon

variable {X : Type} [TopologicalSpace X] {ψ : ℝ → X}

omit [TopologicalSpace X] in
/-- A lift of a loop without double point increases by one or by minus one. -/
private theorem lift_one_sub_zero {θ : C(I, ℝ)} (hper : ∀ t, ψ (t + 1) = ψ t)
    (hinj : ∀ s t : I, ψ (θ s) = ψ (θ t) → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    {n : ℤ} (hn : θ 1 = θ 0 + n) : n = 1 ∨ n = -1 := by
  have hpers : Periodic ψ 1 := hper
  have hcont : Continuous fun t : ℝ => θ (projIcc 0 1 zero_le_one t) :=
    θ.continuous.comp continuous_projIcc
  have hval : ∀ s : I, θ (projIcc 0 1 zero_le_one (s : ℝ)) = θ s := fun s => by
    rw [projIcc_val]
  have h0 : θ (projIcc 0 1 zero_le_one (0 : ℝ)) = θ 0 := hval 0
  have h1 : θ (projIcc 0 1 zero_le_one (1 : ℝ)) = θ 1 := hval 1
  by_contra hcon
  rw [not_or] at hcon
  rcases eq_or_ne n 0 with rfl | hn0
  · -- a lift with equal ends takes some value at two inner times
    rw [Int.cast_zero, add_zero] at hn
    set m : I := ⟨1 / 2, by norm_num, by norm_num⟩
    have hne : θ m ≠ θ 0 := fun h => by
      rcases hinj m 0 (congrArg ψ h) with h' | ⟨h', -⟩ | ⟨h', -⟩ <;>
        simp [m, Subtype.ext_iff] at h'
    have hmem1 : (θ 0 + θ m) / 2 ∈ uIcc (θ 0) (θ m) := by
      rcases le_total (θ 0) (θ m) with h | h <;>
        simp [uIcc_of_le, uIcc_of_ge, h] <;> constructor <;> linarith
    obtain ⟨a, ha, hav⟩ : ∃ a ∈ uIcc (0 : ℝ) (1 / 2),
        θ (projIcc 0 1 zero_le_one a) = (θ 0 + θ m) / 2 := by
      refine intermediate_value_uIcc hcont.continuousOn ?_
      rw [h0, show θ (projIcc 0 1 zero_le_one (1 / 2 : ℝ)) = θ m from hval m]
      exact hmem1
    obtain ⟨b, hb, hbv⟩ : ∃ b ∈ uIcc (1 / 2 : ℝ) 1,
        θ (projIcc 0 1 zero_le_one b) = (θ 0 + θ m) / 2 := by
      refine intermediate_value_uIcc hcont.continuousOn ?_
      rw [h1, hn, show θ (projIcc 0 1 zero_le_one (1 / 2 : ℝ)) = θ m from hval m, uIcc_comm]
      exact hmem1
    rw [uIcc_of_le (by norm_num)] at ha hb
    have ha' : a ∈ Icc (0 : ℝ) 1 := ⟨ha.1, by linarith [ha.2]⟩
    have hb' : b ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb.1], hb.2⟩
    rw [projIcc_of_mem _ ha'] at hav
    rw [projIcc_of_mem _ hb'] at hbv
    rcases hinj ⟨a, ha'⟩ ⟨b, hb'⟩ (by rw [hav, hbv]) with h | ⟨h, -⟩ | ⟨h, -⟩
    · have hab : a = b := congrArg Subtype.val h
      have : a = 1 / 2 := le_antisymm ha.2 (hab ▸ hb.1)
      rw [show (⟨a, ha'⟩ : I) = m from Subtype.ext this] at hav
      exact hne (by linarith)
    · rw [show (⟨a, ha'⟩ : I) = 0 from h] at hav
      exact hne (by linarith)
    · linarith [ha.2, (show a = 1 from congrArg Subtype.val h)]
  · -- a lift moving by more than one passes the start
    obtain ⟨k, hk, hkne, hkne'⟩ : ∃ k : ℤ, θ 0 + k ∈ uIcc (θ 0) (θ 1) ∧ k ≠ 0 ∧ k ≠ n := by
      rcases hn0.lt_or_gt with h | h
      · refine ⟨-1, ?_, by norm_num, fun h' => hcon.2 h'.symm⟩
        have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
        rw [hn, uIcc_of_ge (by linarith)]
        push_cast
        constructor <;> linarith
      · refine ⟨1, ?_, by norm_num, fun h' => hcon.1 h'.symm⟩
        have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        rw [hn, uIcc_of_le (by linarith)]
        push_cast
        constructor <;> linarith
    obtain ⟨s, hs, hsv⟩ : ∃ s ∈ uIcc (0 : ℝ) 1, θ (projIcc 0 1 zero_le_one s) = θ 0 + k := by
      refine intermediate_value_uIcc hcont.continuousOn ?_
      rw [h0, h1]
      exact hk
    have hψ : ψ (θ (projIcc 0 1 zero_le_one s)) = ψ (θ 0) := by
      rw [hsv]
      simpa using hpers.int_mul k (θ 0)
    rcases hinj _ 0 hψ with h | ⟨h, -⟩ | ⟨h, -⟩
    · rw [h] at hsv
      exact hkne (by exact_mod_cast (by linarith : (k : ℝ) = 0))
    · rw [h] at hsv
      exact hkne (by exact_mod_cast (by linarith : (k : ℝ) = 0))
    · rw [h, hn] at hsv
      exact hkne' (by exact_mod_cast (by linarith : (k : ℝ) = n))

/-- **A loop round a simple closed curve.**  For a curve `ψ` of period one without other double
points, a loop without double point on its image has the class of one turn of `ψ` or its
negative. -/
theorem loopCycleClass_eq_or_eq_neg [T2Space X] (hψ : Continuous ψ) (hper : ∀ t, ψ (t + 1) = ψ t)
    (hinj : ∀ s t, ψ s = ψ t → ∃ m : ℤ, t = s + m) {x y : X} (c : Path x x)
    (hc : ∀ s : I, c s = ψ s) (p : Path y y)
    (hp : ∀ s t, p s = p t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    (hsub : range p ⊆ range ψ) :
    loopCycleClass p = loopCycleClass c ∨ loopCycleClass p = -loopCycleClass c := by
  -- the curve is an embedded circle, which gives the loop a lift
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  let Ψ : AddCircle (1 : ℝ) → X := (show Periodic ψ 1 from hper).lift
  have hΨ : ∀ t : ℝ, Ψ t = ψ t := fun t => rfl
  have hΨc : Continuous Ψ := continuous_quot_lift _ hψ
  have hΨi : Injective Ψ := by
    intro u v huv
    induction u using QuotientAddGroup.induction_on with
    | _ a =>
      induction v using QuotientAddGroup.induction_on with
      | _ b =>
        rw [hΨ, hΨ] at huv
        obtain ⟨m, rfl⟩ := hinj a b huv
        refine (QuotientAddGroup.eq_iff_sub_mem.2 ?_)
        exact ⟨-m, by simp⟩
  have hemb := hΨc.isClosedEmbedding hΨi
  have hmem : ∀ s, p s ∈ range Ψ := fun s => by
    obtain ⟨t, ht⟩ := hsub ⟨s, rfl⟩
    exact ⟨t, (hΨ t).trans ht⟩
  let d : C(I, AddCircle (1 : ℝ)) :=
    ⟨fun s => hemb.isEmbedding.toHomeomorph.symm ⟨p s, hmem s⟩,
      hemb.isEmbedding.toHomeomorph.symm.continuous.comp (p.continuous.subtype_mk _)⟩
  have hd : ∀ s, Ψ (d s) = p s := fun s =>
    congrArg Subtype.val (hemb.isEmbedding.toHomeomorph.apply_symm_apply ⟨p s, hmem s⟩)
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (d 0)
  have hcov : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.isCoveringMap_coe 1
  obtain ⟨θ, ⟨hθc, hθ0⟩⟩ : ∃ θ : C(I, ℝ), (∀ s, (θ s : AddCircle (1 : ℝ)) = d s) ∧ θ 0 = a :=
    ⟨hcov.liftPath d a ha.symm, fun s => congrFun (hcov.liftPath_lifts d a ha.symm) s,
      hcov.liftPath_zero d a ha.symm⟩
  have hθ : ∀ s, ψ (θ s) = p s := fun s => by rw [← hΨ, hθc, hd]
  obtain ⟨n, hn⟩ := hinj (θ 0) (θ 1) (by rw [hθ, hθ, p.source, p.target])
  -- classes of the images of paths of the line
  let line : ∀ a b : ℝ, Path a b := fun a b =>
    { toFun := fun s => a + (s : ℝ) * (b - a)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  let F : ℝ → ℝ → (singularChainComplex X).opcycles 1 := fun a b =>
    Hurewicz.pathClass ((line a b).map hψ)
  have hF : ∀ {a b : ℝ} (q : Path a b), Hurewicz.pathClass (q.map hψ) = F a b := fun q =>
    Hurewicz.pathClass_homotopic ((SimplyConnectedSpace.paths_homotopic q (line _ _)).map ⟨ψ, hψ⟩)
  have hadd : ∀ a b e, F a e = F a b + F b e := fun a b e => by
    rw [← hF ((line a b).trans (line b e)), Path.map_trans, Hurewicz.pathClass_trans]
  have hcongr : ∀ {a b a' b' : X} (q : Path a b) (q' : Path a' b'), (∀ s, q s = q' s) →
      Hurewicz.pathClass q = Hurewicz.pathClass q' := fun {a b a' b'} q q' h => by
    obtain rfl : a = a' := by simpa using h 0
    obtain rfl : b = b' := by simpa using h 1
    rw [Path.ext (funext h)]
  have hshift : ∀ a b, F (a + 1) (b + 1) = F a b := fun a b => hcongr _ _ fun s => by
    change ψ (a + 1 + (s : ℝ) * (b + 1 - (a + 1))) = ψ (a + (s : ℝ) * (b - a))
    rw [← hper (a + (s : ℝ) * (b - a))]
    congr 1
    ring
  have hturn : ∀ a, F a (a + 1) = F 0 1 := fun a => by
    have h := hadd 0 a (a + 1)
    rw [hadd 0 1 (a + 1), show F 1 (a + 1) = F 0 a by simpa using hshift 0 a] at h
    rw [add_comm] at h
    exact (add_left_cancel h).symm
  have hpF : Hurewicz.pathClass p = F (θ 0) (θ 1) := by
    let q : Path (θ 0) (θ 1) := ⟨θ, rfl, rfl⟩
    rw [← hF q]
    exact hcongr _ _ fun s => (hθ s).symm
  have hcF : Hurewicz.pathClass c = F 0 1 := hcongr _ _ fun s => by
    change c s = ψ (0 + (s : ℝ) * (1 - 0))
    rw [hc]
    simp
  rcases lift_one_sub_zero hper (fun s t h => hp s t (by rwa [hθ, hθ] at h)) hn with rfl | rfl
  · refine Or.inl (EulerChain.homologyClassHom_injective ?_)
    rw [homologyClassHom_loopCycleClass, homologyClassHom_loopCycleClass, hpF, hcF, hn,
      Int.cast_one, hturn]
  · refine Or.inr (EulerChain.homologyClassHom_injective ?_)
    rw [map_neg, homologyClassHom_loopCycleClass, homologyClassHom_loopCycleClass, hpF, hcF, hn]
    have h := hadd (θ 0) (θ 0 + ((-1 : ℤ) : ℝ)) (θ 0)
    rw [← hturn (θ 0 + ((-1 : ℤ) : ℝ)), eq_neg_iff_add_eq_zero,
      show θ 0 + ((-1 : ℤ) : ℝ) + 1 = θ 0 by push_cast; ring, ← h]
    have h0 := hadd (θ 0) (θ 0) (θ 0)
    exact left_eq_add.1 h0

end Canon
