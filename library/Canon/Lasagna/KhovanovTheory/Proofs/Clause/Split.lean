/-
Monoidality of the lasagna algebra of an evaluation on split diagrams.
-/
import Canon.Lasagna.KhovanovTheory
import Canon.Lemmas.Lasagna.GlTwo.DiagramTheory
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.RegularValue
import Canon.Lemmas.Lasagna.GlTwo.Reading.Standard

/-!
# The Künneth map of split diagrams

If the evaluation of a two-ball diagram is bijective in every homological degree, all pairs of
degrees with that sum together, then its multiplication on all bidegrees together is bijective.
Quantum degrees need not be followed: the sum of all bidegrees of a link is the sum of its homology
in all degrees.  The hypothesis holds when the evaluation is the value of a reading that has only
regular heights at some parameter.

## Main results

* `Lasagna.GlTwo.DiagramTheory.bijective_totalEvaluate`.
* `Lasagna.GlTwo.DiagramTheory.bijective_totalEvaluate_of_regular`.
* `Lasagna.GlTwo.DiagramTheory.bijective_totalEvaluate_of_standard`: the case of the standard
  value.
-/

open scoped DirectSum TensorProduct

noncomputable section

namespace Lasagna.GlTwo.DiagramTheory

/-- The pair of bidegrees `p` at `false` and `q` at `true`, formed componentwise so that the
homological degrees do not depend on the quantum ones. -/
def pairDeg (p q : ℤ × ℤ) : Bool → ℤ × ℤ := fun b =>
  (bif b then q.1 else p.1, bif b then q.2 else p.2)

theorem exists_pairDeg (d : Bool → ℤ × ℤ) : ∃ p q, d = pairDeg p q :=
  ⟨d false, d true, funext fun b => by cases b <;> rfl⟩

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {A : SpaceTheory k} {B : SphereTheory A} (W : DiagramTheory B)

theorem isInternal_spherePart (K : SphereLink) (h : ℤ) :
    DirectSum.IsInternal fun q : ℤ => B.part (W.round K) h (-q - W.framing K) := by
  have hB := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
    (B.part_isInternal' (W.round K) h)
  have hinj : Function.Injective fun q : ℤ => -q - W.framing K := fun a b e => by
    simp only at e
    omega
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨hB.1.comp hinj, ?_⟩
  rw [← hB.2]
  exact Equiv.iSup_comp (g := fun j => B.part (W.round K) h j)
    (Equiv.ofBijective _ ⟨hinj, fun j => ⟨-j - W.framing K, by ring⟩⟩)

/-- A class in one homological degree, split into its bidegrees. -/
def gather (K : SphereLink) (h : ℤ) :
    B.space (W.round K) h →ₗ[k] ⨁ p : ℤ × ℤ, W.spherePart K p :=
  DirectSum.toModule k ℤ _ (fun q => DirectSum.lof k _ (fun p => W.spherePart K p) (h, q)) ∘ₗ
    (LinearEquiv.ofBijective
      (DirectSum.coeLinearMap fun q : ℤ => B.part (W.round K) h (-q - W.framing K))
      (W.isInternal_spherePart K h)).symm.toLinearMap

theorem gather_coe (K : SphereLink) (p : ℤ × ℤ) (x : W.spherePart K p) :
    W.gather K p.1 (x : B.space (W.round K) p.1) =
      DirectSum.lof k _ (fun p => W.spherePart K p) p x := by
  have h : (LinearEquiv.ofBijective
      (DirectSum.coeLinearMap fun q : ℤ => B.part (W.round K) p.1 (-q - W.framing K))
      (W.isInternal_spherePart K p.1)).symm x =
        DirectSum.lof k ℤ (fun q => B.part (W.round K) p.1 (-q - W.framing K)) p.2 x := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_of
      (fun q => B.part (W.round K) p.1 (-q - W.framing K)) p.2 x).symm
  rw [gather, LinearMap.comp_apply]
  erw [h]
  erw [DirectSum.toModule_lof]

/-- Bidegrees put together by homological degree. -/
def forgetQuantum (K : SphereLink) :
    (⨁ p : ℤ × ℤ, W.spherePart K p) →ₗ[k] ⨁ h : ℤ, B.space (W.round K) h :=
  DirectSum.toModule k _ _ fun p =>
    DirectSum.lof k ℤ (fun h => B.space (W.round K) h) p.1 ∘ₗ (W.spherePart K p).subtype

theorem forgetQuantum_injective (K : SphereLink) : Function.Injective (W.forgetQuantum K) := by
  have h : DirectSum.toModule k ℤ _ (W.gather K) ∘ₗ W.forgetQuantum K = LinearMap.id := by
    refine DirectSum.linearMap_ext k fun p => LinearMap.ext fun x => ?_
    simp [forgetQuantum, W.gather_coe]
  exact Function.LeftInverse.injective (g := DirectSum.toModule k ℤ _ (W.gather K))
    (LinearMap.congr_fun h)

/-- Maps that agree on every homogeneous class are equal. -/
theorem eq_of_eqOn_spherePart {K : SphereLink} {h : ℤ} {M : Type*} [AddCommGroup M] [Module k M]
    {f g : B.space (W.round K) h →ₗ[k] M}
    (e : ∀ (q : ℤ) (x : W.spherePart K (h, q)), f x = g x) : f = g := by
  refine LinearMap.ext fun x => ?_
  refine Submodule.iSup_induction (fun q : ℤ => B.part (W.round K) h (-q - W.framing K))
    (motive := fun y => f y = g y)
    ((W.isInternal_spherePart K h).submodule_iSup_eq_top.symm ▸ Submodule.mem_top)
    (fun q y hy => e q ⟨y, hy⟩) (by simp) fun y z hy hz => by simp [hy, hz]

variable {L : Bool → SphereLink}

/-- Two labels of chosen bidegrees, as the labels of the two balls. -/
def pairLabel {p q : ℤ × ℤ} (x : W.spherePart (L false) p) (y : W.spherePart (L true) q) :
    ∀ b, W.spherePart (L b) (pairDeg p q b) := fun b =>
  match b with
  | false => x
  | true => y

/-- The tensor of two homogeneous labels. -/
def pairTensor (p q : ℤ × ℤ) :
    W.spherePart (L false) p →ₗ[k] W.spherePart (L true) q →ₗ[k]
    ⨂[k] b, W.spherePart (L b) (pairDeg p q b) := by
  refine LinearMap.mk₂ k (fun x y => PiTensorProduct.tprod k (W.pairLabel x y)) ?_ ?_ ?_ ?_
  all_goals
    have hx : ∀ (x : W.spherePart (L false) p) (y : W.spherePart (L true) q),
        W.pairLabel x y = Function.update (W.pairLabel 0 y) false x := fun x y =>
      funext fun b => by cases b <;> rfl
    have hy : ∀ (x : W.spherePart (L false) p) (y : W.spherePart (L true) q),
        W.pairLabel x y = Function.update (W.pairLabel x 0) true y := fun x y =>
      funext fun b => by cases b <;> rfl
  · intro x x' y
    rw [hx (x + x'), hx x, hx x', MultilinearMap.map_update_add]
  · intro c x y
    rw [hx (c • x), hx x, MultilinearMap.map_update_smul]
  · intro x y y'
    rw [hy x (y + y'), hy x y, hy x y', MultilinearMap.map_update_add]
  · intro c x y
    rw [hy x (c • y), hy x y, MultilinearMap.map_update_smul]

/-- The labels of all bidegrees of two given homological degrees. -/
def pairGather (a b : ℤ) :
    B.space (W.round (L false)) a →ₗ[k] B.space (W.round (L true)) b →ₗ[k]
    ⨁ d : Bool → ℤ × ℤ, ⨂[k] i, W.spherePart (L i) (d i) :=
  (DirectSum.toModule k _ _ fun p => LinearMap.flip (DirectSum.toModule k _ _ fun q =>
    LinearMap.flip ((W.pairTensor (L := L) p q).compr₂
      (DirectSum.lof k _ (fun d : Bool → ℤ × ℤ => ⨂[k] i, W.spherePart (L i) (d i))
        (pairDeg p q))))).compl₁₂ (W.gather (L false) a) (W.gather (L true) b)

theorem pairGather_coe (p q : ℤ × ℤ) (x : W.spherePart (L false) p)
    (y : W.spherePart (L true) q) :
    W.pairGather p.1 q.1 (x : B.space (W.round (L false)) p.1) y =
      DirectSum.lof k _ (fun d : Bool → ℤ × ℤ => ⨂[k] i, W.spherePart (L i) (d i))
        (pairDeg p q) (PiTensorProduct.tprod k (W.pairLabel x y)) := by
  simp [pairGather, gather_coe, pairTensor]

/-- The labels of two balls in homological degrees `a` and `m - a`, split into their bidegrees. -/
def pairSplit (a m : ℤ) : (⨂[k] i : Bool, B.space (W.round (L i)) (cond i (m - a) a)) →ₗ[k]
    ⨁ d : Bool → ℤ × ℤ, ⨂[k] i, W.spherePart (L i) (d i) :=
  PiTensorProduct.lift
    { toFun := fun v => W.pairGather a (m - a) (v false) (v true)
      map_update_add' := fun v i x y => by cases i <;> simp
      map_update_smul' := fun v i c x => by cases i <;> simp }

/-- **An evaluation bijective in every homological degree gives a bijective multiplication.** -/
theorem bijective_totalEvaluate {T : SphereLink} (E : Lasagna.Diagram L T)
    (hval : ∀ m : ℤ, Function.Bijective (DirectSum.toModule k ℤ (B.space (W.round T) m)
      fun a : ℤ => PiTensorProduct.lift (W.value E (fun b => cond b (m - a) a) (sum_cond a m)))) :
    Function.Bijective (W.toTheory.totalEvaluate E) := by
  -- the inverse direction, on the sum that the hypothesis gives
  let R : (⨁ m : ℤ, ⨁ a : ℤ, ⨂[k] i : Bool, B.space (W.round (L i)) (cond i (m - a) a)) →ₗ[k]
      ⨁ d : Bool → ℤ × ℤ, ⨂[k] i, W.spherePart (L i) (d i) :=
    DirectSum.toModule k ℤ _ fun m => DirectSum.toModule k ℤ _ fun a => W.pairSplit a m
  let F : (⨁ d : Bool → ℤ × ℤ, ⨂[k] i, W.spherePart (L i) (d i)) →ₗ[k]
      ⨁ h : ℤ, B.space (W.round T) h := W.forgetQuantum T ∘ₗ W.toTheory.totalEvaluate E
  have hF : ∀ (d : Bool → ℤ × ℤ) (v : ∀ i, W.spherePart (L i) (d i)) (m : ℤ)
      (e : ∑ i, (d i).1 = m),
      F (DirectSum.lof k _ (fun d : Bool → ℤ × ℤ => ⨂[k] i, W.spherePart (L i) (d i)) d
          (PiTensorProduct.tprod k v)) =
        DirectSum.lof k ℤ (fun h => B.space (W.round T) h) m
          (W.value E (fun i => (d i).1) e fun i => (v i : B.space (W.round (L i)) (d i).1)) := by
    intro d v m e
    obtain rfl := e.symm.trans (sum_fst E d)
    simp only [F]
    erw [LinearMap.comp_apply]
    rw [Theory.totalEvaluate]
    erw [DirectSum.toModule_lof, LinearMap.comp_apply, PiTensorProduct.lift.tprod]
    rw [forgetQuantum]
    erw [DirectSum.toModule_lof]
    rfl
  let K : (⨁ m : ℤ, ⨁ a : ℤ, ⨂[k] i : Bool, B.space (W.round (L i)) (cond i (m - a) a)) ≃ₗ[k]
      ⨁ m : ℤ, B.space (W.round T) m :=
    DFinsupp.mapRange.linearEquiv fun m => LinearEquiv.ofBijective _ (hval m)
  have hKR : F ∘ₗ R = K.toLinearMap := by
    refine DirectSum.linearMap_ext k fun m => DirectSum.linearMap_ext k fun a =>
      PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
    let f₁ : B.space (W.round (L false)) a →ₗ[k] B.space (W.round (L true)) (m - a) →ₗ[k]
        B.space (W.round T) m :=
      LinearMap.mk₂ k
        (fun x y => W.value E (fun b => cond b (m - a) a) (sum_cond a m)
          (Function.update (Function.update v false x) true y))
        (fun x x' y => by
          rw [Function.update_comm (by decide : false ≠ true),
            Function.update_comm (by decide : false ≠ true),
            Function.update_comm (by decide : false ≠ true), MultilinearMap.map_update_add])
        (fun c x y => by
          rw [Function.update_comm (by decide : false ≠ true),
            Function.update_comm (by decide : false ≠ true), MultilinearMap.map_update_smul])
        (fun x y y' => by rw [MultilinearMap.map_update_add])
        (fun c x y => by rw [MultilinearMap.map_update_smul])
    have key : (W.pairGather a (m - a)).compr₂ F =
        f₁.compr₂ (DirectSum.lof k ℤ (fun h => B.space (W.round T) h) m) := by
      refine W.eq_of_eqOn_spherePart fun q x => W.eq_of_eqOn_spherePart fun r y => ?_
      rw [LinearMap.compr₂_apply, W.pairGather_coe (a, q) (m - a, r) x y,
        hF _ _ m (sum_cond a m), LinearMap.compr₂_apply]
      exact congrArg _ (congrArg _ (funext fun b => by cases b <;> simp <;> rfl))
    have h := LinearMap.congr_fun (LinearMap.congr_fun key (v false)) (v true)
    simp only [LinearMap.compr₂_apply, f₁, LinearMap.mk₂_apply, Function.update_eq_self] at h
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, R, DirectSum.toModule_lof,
      pairSplit, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk, h, K, LinearEquiv.coe_coe]
    erw [DFinsupp.mapRange.linearEquiv_apply, DFinsupp.mapRange_single]
    refine congrArg _ ?_
    show _ = DirectSum.toModule k ℤ _ (fun a : ℤ =>
      PiTensorProduct.lift (W.value E (fun b => cond b (m - a) a) (sum_cond a m))) _
    rw [DirectSum.toModule_lof, PiTensorProduct.lift.tprod]
  -- every tensor of homogeneous labels is reached
  have hR : Function.Surjective R := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    intro z _
    induction z using DirectSum.induction_on with
    | zero => exact zero_mem _
    | add z w hz hw => exact add_mem (hz trivial) (hw trivial)
    | of d t =>
      induction t using PiTensorProduct.induction_on with
      | smul_tprod r v =>
        obtain ⟨p, q, rfl⟩ := exists_pairDeg d
        rw [← DirectSum.lof_eq_of k, map_smul]
        refine Submodule.smul_mem _ r ?_
        obtain ⟨x, y, rfl⟩ : ∃ (x : W.spherePart (L false) p) (y : W.spherePart (L true) q),
            v = W.pairLabel x y :=
          ⟨v false, v true, funext fun b => by cases b <;> rfl⟩
        rw [← W.pairGather_coe p q x y]
        generalize (y : B.space (W.round (L true)) q.1) = y
        generalize (x : B.space (W.round (L false)) p.1) = x
        revert y
        obtain ⟨m, hm⟩ : ∃ m, q.1 = m - p.1 := ⟨q.1 + p.1, by ring⟩
        rw [hm]
        intro y
        refine ⟨DirectSum.lof k ℤ _ m (DirectSum.lof k ℤ
          (fun a => ⨂[k] i : Bool, B.space (W.round (L i)) (cond i (m - a) a)) p.1
          (PiTensorProduct.tprod k fun i => match i with
            | false => x
            | true => y)), ?_⟩
        simp [R, pairSplit]
      | add t t' ht ht' => rw [map_add]; exact add_mem (ht trivial) (ht' trivial)
  have hR' : Function.Bijective R :=
    ⟨Function.Injective.of_comp (f := F) (by rw [← LinearMap.coe_comp, hKR]; exact K.injective),
      hR⟩
  have hF' : Function.Bijective F := by
    rw [← Function.Bijective.of_comp_iff _ hR', ← LinearMap.coe_comp, hKR]
    exact K.bijective
  refine ⟨fun z w e => hF'.1 (congrArg (W.forgetQuantum T) e), fun y => ?_⟩
  obtain ⟨z, hz⟩ := hF'.2 (W.forgetQuantum T y)
  exact ⟨z, W.forgetQuantum_injective T hz⟩

/-- **An evaluation that is the value of a reading with only regular heights at some parameter
gives a bijective multiplication.** -/
theorem bijective_totalEvaluate_of_regular (Bp : BallProduct A)
    (hround : ∀ K, W.round K = mirrorRound K) {T : SphereLink} {E : Lasagna.Diagram L T}
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (Ψ : Reading P E) (p₀ p : P) (hh : (Ψ.centre false p).2 = (Ψ.centre true p).2)
    (hreg : ∀ J t, (p, t) ∈ (Ψ.toConed.toCapped.family J).dom →
      (Ψ.toConed.toCapped.family J).IsRegular (p, t))
    (hval : ∀ (h : Bool → ℤ) (m : ℤ) (e : ∑ i, h i = m),
      HEq (W.value E h e) (Ψ.sphereValue B Bp p₀ e)) :
    Function.Bijective (W.toTheory.totalEvaluate E) := by
  refine W.bijective_totalEvaluate E fun m => ?_
  have key : ∀ (R : SphereLink → RoundLink), R = mirrorRound →
      ∀ (val : ∀ (h : Bool → ℤ), ∑ i, h i = m →
        MultilinearMap k (fun i => B.space (R (L i)) (h i)) (B.space (R T) m)),
      (∀ h e, HEq (val h e) (Ψ.sphereValue B Bp p₀ e)) →
      Function.Bijective (DirectSum.toModule k ℤ (B.space (R T) m) fun a : ℤ =>
        PiTensorProduct.lift (val (fun b => cond b (m - a) a) (sum_cond a m))) := by
    intro R hR val hv
    subst hR
    have h := fun a : ℤ => (eq_of_heq (hv _ (sum_cond a m))).trans
      (Ψ.sphereValue_eq B Bp p₀ p (d := fun b => cond b (m - a) a) (sum_cond a m))
    simp only [h]
    exact Ψ.ends.sphereValue_bijective_of_regular B Bp hreg hh orderRank_injective m
  exact key W.round (funext hround) (fun h e => W.value E h e) fun h e => hval h m e

/-- **If the evaluation is the standard value and some reading with the standard value has only
regular heights at a parameter, the multiplication is bijective.** -/
theorem bijective_totalEvaluate_of_standard (Bp : BallProduct A)
    (hround : ∀ K, W.round K = mirrorRound K) {T : SphereLink} {E : Lasagna.Diagram L T}
    (hstd : ∀ (h : Bool → ℤ) (m : ℤ) (e : ∑ i, h i = m),
      HEq (W.value E h e) (standardValue E B Bp e))
    (hΨ : ∃ Ψ : Reading ℝ E, (Ψ.centre false 1).2 = (Ψ.centre true 1).2 ∧
      (∀ J t, (1, t) ∈ (Ψ.toConed.toCapped.family J).dom →
        (Ψ.toConed.toCapped.family J).IsRegular (1, t)) ∧
      ∀ {d : Bool → ℤ} {m : ℤ} (e : ∑ i, d i = m),
        Ψ.sphereValue B Bp 0 e = standardValue E B Bp e) :
    Function.Bijective (W.toTheory.totalEvaluate E) := by
  obtain ⟨Ψ, hh, hreg, hv⟩ := hΨ
  exact W.bijective_totalEvaluate_of_regular Bp hround Ψ 0 1 hh hreg fun h m e =>
    (hstd h m e).trans (heq_of_eq (hv e).symm)

end Lasagna.GlTwo.DiagramTheory

end
