import Canon.Lemmas.ConfigurationSpace.DiscBraidIso
import Canon.Lemmas.ConfigurationSpace.RotationLoop
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Algebra.Group.Opposite

/-!
# The fundamental group of unordered configurations of the plane is the Artin braid group

Sending Artin's generators to the rotation loops is a homomorphism onto the fundamental group;
it is injective, because the mapping class of a motion of the punctures is a homotopy invariant
and the Artin braid group is the braid group of the punctured disc.

## Main results

* `ConfigurationSpace.exists_hom_bijective`: the isomorphism, for the product of Mathlib's
  fundamental group, in which the right factor is run first.
* `ConfigurationSpace.exists_hom_bijective_op`: the same for the product in which the left factor
  is run first.
-/

open Set
open scoped unitInterval

namespace ConfigurationSpace

variable {n : ℕ}

/-- The squeeze never increases norms. -/
theorem norm_squeeze_le {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (z : ℂ) : ‖squeeze r s z‖ ≤ ‖z‖ := by
  have h0 := squeezeFactor_pos hr hr1 (norm_nonneg z)
  have h1 : squeezeFactor r ‖z‖ ≤ 1 := sub_le_self _
    (div_nonneg (sq_nonneg _) (mul_nonneg (add_nonneg (le_max_left _ _) (by linarith))
      (hr.le.trans (le_max_right _ _))))
  rw [squeeze, norm_smul, Real.norm_eq_abs]
  refine mul_le_of_le_one_left (norm_nonneg z) (abs_le.2 ⟨?_, ?_⟩)
  · nlinarith [mul_nonneg hs.1 h0.le, hs.2]
  · nlinarith [mul_nonneg hs.1 (sub_nonneg.2 h1)]

/-- Motions in the disc whose motions in the plane are homotopic are homotopic in the disc. -/
theorem homotopic_of_map_ofDisc {x y : Braid.DiscConf n} (hx : ∀ k, ‖x.1 k‖ ≤ coreRadius n)
    (hy : ∀ k, ‖y.1 k‖ ≤ coreRadius n) {γ δ : Path x y}
    (h : (γ.map (ofDisc n).continuous).Homotopic (δ.map (ofDisc n).continuous)) :
    γ.Homotopic δ := by
  have hend : ∀ Q : Braid.DiscConf n, (∀ k, ‖Q.1 k‖ ≤ coreRadius n) → ∀ (s : I) k,
      squeeze (coreRadius n) s (Q.1 k) = Q.1 k := fun Q hQ s k => squeeze_of_le _ (hQ k)
  have key : ∀ ε : Path x y, ε.Homotopic
      (((ε.map (ofDisc n).continuous).map (toDisc n).continuous).cast
        (toDisc_ofDisc x hx).symm (toDisc_ofDisc y hy).symm) := fun ε => by
    refine ⟨{
      toFun := fun p => ⟨fun k => squeeze (coreRadius n) p.1 ((ε p.2).1 k),
        fun _ _ h => (ε p.2).2.1 (squeeze_injective (coreRadius_pos n) (coreRadius_lt_one n)
          p.1.2 h),
        fun k => (norm_squeeze_le (coreRadius_pos n) (coreRadius_lt_one n) p.1.2 _).trans_lt
          ((ε p.2).2.2 k)⟩
      continuous_toFun := continuous_induced_rng.2 (continuous_pi fun k =>
        (continuous_squeeze (coreRadius_pos n) (coreRadius_lt_one n)).comp
          ((continuous_subtype_val.comp continuous_fst).prodMk
            ((continuous_apply k).comp (continuous_subtype_val.comp
              (ε.continuous.comp continuous_snd)))))
      map_zero_left := fun t => Subtype.ext (funext fun k => squeeze_zero _ _)
      map_one_left := fun t => Subtype.ext (funext fun k => rfl)
      prop' := fun s t ht => Subtype.ext (funext fun k => ?_) }⟩
    rcases ht with rfl | rfl
    · show squeeze _ _ ((ε 0).1 k) = (ε 0).1 k
      rw [ε.source, hend x hx]
    · show squeeze _ _ ((ε 1).1 k) = (ε 1).1 k
      rw [ε.target, hend y hy]
  refine (key γ).trans (Path.Homotopic.trans ?_ (key δ).symm)
  obtain ⟨H⟩ := h
  exact ⟨{
    toFun := fun p => toDisc n (H p)
    continuous_toFun := (toDisc n).continuous.comp H.continuous
    map_zero_left := fun t => congrArg (toDisc n) (H.apply_zero t)
    map_one_left := fun t => congrArg (toDisc n) (H.apply_one t)
    prop' := fun s t ht => congrArg (toDisc n) (H.eq_fst s ht) }⟩

/-- A motion whose loop is trivial ends with the labels it started with, and is null
homotopic. -/
theorem eq_of_motionToLoop_eq_one {α β : Equiv.Perm (Fin n)}
    (γ : Path (Braid.stdConf n α) (Braid.stdConf n β))
    (h : motionToLoop (Path.Homotopic.Quotient.mk γ) = 1) :
    Braid.stdMotionClass n α β (Path.Homotopic.Quotient.mk γ) = 1 := by
  have cov := UnorderedConfigurationSpace.isCoveringMap_mk (ι := Fin n) (M := ℂ)
  rw [motionToLoop_mk] at h
  obtain ⟨H⟩ := Path.Homotopic.Quotient.eq.1
    (h.trans (Path.Homotopic.Quotient.mk_refl (basePoint n)).symm)
  let Γ : C(I, TopCat.configurationSpace (Fin n) ℂ) :=
    ⟨fun t => ofDisc n (γ t), (ofDisc n).continuous.comp γ.continuous⟩
  let c : C(I, TopCat.configurationSpace (Fin n) ℂ) :=
    ContinuousMap.const I (ofDisc n (Braid.stdConf n α))
  have h0 : Γ 0 = c 0 := congrArg (ofDisc n) γ.source
  have hrel : Γ.HomotopicRel c {0, 1} := by
    refine (cov.homotopicRel_iff_comp ⟨(0 : I), Or.inl rfl, h0⟩).2 ⟨{
      toFun := H
      continuous_toFun := H.continuous
      map_zero_left := fun t => H.apply_zero t
      map_one_left := fun t => (H.apply_one t).trans (forget_stdConf α).symm
      prop' := fun s t ht => H.eq_fst s ht }⟩
  have h1 : Γ 1 = c 1 := hrel.some.fst_eq_snd (Or.inr rfl)
  have hconf : Braid.stdConf n α = Braid.stdConf n β := Subtype.ext <| by
    have := congrArg Subtype.val h1
    change (γ 1).1 = (Braid.stdConf n α).1 at this
    rw [γ.target] at this
    exact this.symm
  have hαβ : α = β := Equiv.ext fun k => by
    have := congrFun (congrArg Subtype.val hconf) k
    rw [Braid.stdConf_apply, Braid.stdConf_apply] at this
    exact Fin.val_injective ((Braid.standardCoord_strictMono n).injective
      (Complex.ofReal_injective this))
  subst hαβ
  have hom : γ.Homotopic (Path.refl _) := by
    refine homotopic_of_map_ofDisc (norm_stdConf_le α) (norm_stdConf_le α) ⟨{
      toFun := hrel.some
      continuous_toFun := hrel.some.continuous
      map_zero_left := fun t => hrel.some.apply_zero t
      map_one_left := fun t => hrel.some.apply_one t
      prop' := fun s t ht => hrel.some.eq_fst s ht }⟩
  rw [Path.Homotopic.Quotient.eq.2 hom, Braid.stdMotionClass_mk, Braid.motionClass_refl]

/-- The homomorphism from the Artin braid group to the fundamental group that sends the
generators to the rotations. -/
noncomputable def toLoops (n : ℕ) : Braid.BraidGroup n →*
    FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ) (basePoint n) :=
  Braid.BraidGroup.lift (rotation n) rotation_comm rotation_braid

/-- The value at a generator. -/
theorem toLoops_σ (i : Fin (n - 1)) : toLoops n (Braid.BraidGroup.σ i) = rotation n i :=
  Braid.BraidGroup.lift_σ _ _ _ i

/-- Every braid is the class of a motion that gives its loop and, in the disc, its mapping
class. -/
theorem exists_motion (f : Braid.BraidGroup n →* Braid.DiscBraidGroup (Braid.standardPunctures n))
    (hf : ∀ i, f (Braid.BraidGroup.σ i) = QuotientGroup.mk (Braid.halfTwist n i))
    (b : Braid.BraidGroup n) (α : Equiv.Perm (Fin n)) :
    ∃ (β : Equiv.Perm (Fin n))
      (q : Path.Homotopic.Quotient (Braid.stdConf n α) (Braid.stdConf n β)),
      motionToLoop q = toLoops n b ∧ Braid.stdMotionClass n α β q = f b ∧
        β = Braid.BraidGroup.toPerm n b * α := by
  obtain ⟨w, rfl⟩ : ∃ w, Braid.BraidGroup.mk n w = b := PresentedGroup.mk_surjective _ b
  induction w using FreeGroup.induction_on generalizing α with
  | C1 =>
    refine ⟨α, Path.Homotopic.Quotient.refl _, ?_, ?_, by simp⟩
    · simp [motionToLoop_refl]
    · rw [map_one, map_one, ← Path.Homotopic.Quotient.mk_refl, Braid.stdMotionClass_mk,
        Braid.motionClass_refl]
  | of i =>
    refine ⟨_, Path.Homotopic.Quotient.mk (Braid.rotPath n i true α), ?_, ?_,
      congrArg (· * α) (Braid.BraidGroup.toPerm_σ i).symm⟩
    · exact (motionToLoop_rotPath i α).trans (toLoops_σ i).symm
    · rw [Braid.stdMotionClass_mk, Braid.motionClass_rotPath]
      exact (hf i).symm
  | inv_of i _ =>
    refine ⟨_, Path.Homotopic.Quotient.mk (Braid.rotPath n i false α), ?_, ?_, ?_⟩
    · rw [motionToLoop_rotPath_false, map_inv, map_inv]
      exact congrArg Inv.inv (toLoops_σ i).symm
    · rw [Braid.stdMotionClass_mk, Braid.motionClass_rotPath, map_inv, map_inv]
      exact congrArg Inv.inv (hf i).symm
    · rw [map_inv, map_inv]
      exact congrArg (· * α) ((congrArg Inv.inv (Braid.BraidGroup.toPerm_σ i)).trans
        (Equiv.swap_inv _ _)).symm
  | mul v w hv hw =>
    obtain ⟨β, q, h1, h2, h5⟩ := hw α
    obtain ⟨δ, q', h3, h4, h6⟩ := hv β
    refine ⟨δ, q.trans q', ?_, ?_, by rw [h6, h5, map_mul, map_mul, mul_assoc]⟩
    · rw [motionToLoop_trans, map_mul, map_mul, h1, h3]
    · rw [Braid.stdMotionClass_trans, map_mul, map_mul, h2, h4]

/-- Every rotation word gives an element of the range. -/
theorem motionToLoop_mem_range {α β : Equiv.Perm (Fin n)}
    {q : Path.Homotopic.Quotient (Braid.stdConf n α) (Braid.stdConf n β)}
    (h : Braid.IsRotWord n α β q) : motionToLoop q ∈ (toLoops n).range := by
  induction h with
  | refl α => rw [motionToLoop_refl]; exact one_mem _
  | cons α β i b q _ ih =>
    rw [motionToLoop_trans]
    refine mul_mem ih ?_
    cases b
    · rw [motionToLoop_rotPath_false, ← toLoops_σ]
      exact inv_mem ⟨_, rfl⟩
    · rw [motionToLoop_rotPath, ← toLoops_σ]
      exact ⟨_, rfl⟩

/-- **The braid group is the fundamental group of the unordered configurations**, the generators
going to the rotations; the product of loops runs the right factor first. -/
theorem exists_hom_bijective (n : ℕ) :
    ∃ φ : Braid.BraidGroup n →*
        FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ) (basePoint n),
      Function.Bijective φ ∧ ∀ i, φ (Braid.BraidGroup.σ i) = rotation n i := by
  obtain ⟨f, hf, hσ⟩ := Braid.exists_braidGroup_hom_bijective n
  refine ⟨toLoops n, ⟨(injective_iff_map_eq_one _).2 fun b hb => ?_, fun g => ?_⟩, toLoops_σ⟩
  · obtain ⟨β, q, h1, h2, -⟩ := exists_motion f hσ b 1
    induction q using Path.Homotopic.Quotient.ind with
    | mk γ =>
      exact hf.1 (by rw [map_one, ← h2]; exact eq_of_motionToLoop_eq_one γ (h1.trans hb))
  · obtain ⟨β, q, hq, rfl⟩ := exists_motionToLoop_eq g
    exact motionToLoop_mem_range hq

/-- The isomorphism for the product of loops that runs the left factor first. -/
theorem exists_hom_bijective_op (n : ℕ) :
    ∃ φ : Braid.BraidGroup n →*
        (FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ) (basePoint n))ᵐᵒᵖ,
      Function.Bijective φ ∧ (∀ i, φ (Braid.BraidGroup.σ i) = MulOpposite.op (rotation n i)) ∧
        ∀ b, ∃ b', toLoops n b' = (φ b).unop ∧
          Braid.BraidGroup.toPerm n b' = (Braid.BraidGroup.toPerm n b)⁻¹ := by
  obtain ⟨φ, hφ, hσ⟩ := exists_hom_bijective n
  let rev : Braid.BraidGroup n →* (Braid.BraidGroup n)ᵐᵒᵖ :=
    Braid.BraidGroup.lift (fun i => MulOpposite.op (Braid.BraidGroup.σ i))
      (fun i j h => MulOpposite.unop_injective (by
        simpa using (Braid.BraidGroup.σ_comm h).symm))
      (fun i j h => MulOpposite.unop_injective (by
        simpa [mul_assoc] using Braid.BraidGroup.σ_braid h))
  have hrev : ∀ i, rev (Braid.BraidGroup.σ i) = MulOpposite.op (Braid.BraidGroup.σ i) :=
    fun i => Braid.BraidGroup.lift_σ _ _ _ i
  have hinv : ∀ b, (rev (rev b).unop).unop = b := by
    intro b
    obtain ⟨w, rfl⟩ : ∃ w, Braid.BraidGroup.mk n w = b := PresentedGroup.mk_surjective _ b
    induction w using FreeGroup.induction_on with
    | C1 => simp
    | of i =>
      show (rev (rev (Braid.BraidGroup.σ i)).unop).unop = _
      rw [hrev, MulOpposite.unop_op, hrev, MulOpposite.unop_op]
      rfl
    | inv_of i h =>
      simp only [map_inv, MulOpposite.unop_inv, h]
    | mul v w hv hw => simp [hv, hw]
  have hbij : Function.Bijective rev := ⟨fun a b hab => by rw [← hinv a, hab, hinv b],
    fun c => ⟨(rev c.unop).unop, MulOpposite.unop_injective (hinv c.unop)⟩⟩
  have hφ' : φ = toLoops n :=
    PresentedGroup.ext fun i => (hσ i).trans (toLoops_σ i).symm
  have hperm : ∀ b, Braid.BraidGroup.toPerm n (rev b).unop =
      (Braid.BraidGroup.toPerm n b)⁻¹ := by
    intro b
    obtain ⟨w, rfl⟩ : ∃ w, Braid.BraidGroup.mk n w = b := PresentedGroup.mk_surjective _ b
    induction w using FreeGroup.induction_on with
    | C1 => simp
    | of i =>
      show Braid.BraidGroup.toPerm n (rev (Braid.BraidGroup.σ i)).unop =
        (Braid.BraidGroup.toPerm n (Braid.BraidGroup.σ i))⁻¹
      rw [hrev, MulOpposite.unop_op, Braid.BraidGroup.toPerm_σ]
      exact (Equiv.swap_inv _ _).symm
    | inv_of i h => simp only [map_inv, MulOpposite.unop_inv, h]
    | mul v w hv hw => simp [hv, hw]
  refine ⟨(MonoidHom.op φ).comp rev, ?_, fun i => ?_,
    fun b => ⟨(rev b).unop, by rw [hφ']; rfl, hperm b⟩⟩
  · exact ((MulOpposite.op_injective.comp (hφ.1.comp MulOpposite.unop_injective)).comp hbij.1 :
      Function.Injective _) |> fun h => ⟨h, (MulOpposite.op_surjective.comp
        (hφ.2.comp MulOpposite.unop_surjective)).comp hbij.2⟩
  · simp [hrev, hσ]

end ConfigurationSpace
