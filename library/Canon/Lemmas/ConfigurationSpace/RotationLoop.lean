import Canon.Lemmas.Braid.DiscMotion.BraidGroupHom
import Canon.Lemmas.ConfigurationSpace.Covering
import Canon.Lemmas.ConfigurationSpace.Squeeze

/-!
# The rotation loops of unordered configurations of points of the plane

In the space of unordered configurations of `n` points of the plane, at the base point of the
standard punctures, the rotation of two neighbouring punctures gives a loop. These loops satisfy
Artin's relations and generate the fundamental group.

## Main definitions

* `ConfigurationSpace.basePoint n`: the configuration of the standard punctures.
* `ConfigurationSpace.motionToLoop`: the element of the fundamental group of a homotopy class of
  motions between labellings of the standard punctures.
* `ConfigurationSpace.rotation n i`: the element of the loop of the `i`-th rotation.

## Main results

* `ConfigurationSpace.rotation_comm`, `ConfigurationSpace.rotation_braid`: the relations.
* `ConfigurationSpace.exists_motionToLoop_eq`: every element is that of a product of rotations.
-/

open Set
open scoped unitInterval

namespace ConfigurationSpace

variable {n : ℕ}

/-- Forgetting the labels of a configuration of points of the disc. -/
noncomputable def forget (n : ℕ) :
    C(Braid.DiscConf n, UnorderedConfigurationSpace (Fin n) ℂ) :=
  (⟨UnorderedConfigurationSpace.mk, UnorderedConfigurationSpace.continuous_mk⟩ :
    C(TopCat.configurationSpace (Fin n) ℂ, UnorderedConfigurationSpace (Fin n) ℂ)).comp (ofDisc n)

/-- Configurations of the disc with the same points give the same unordered configuration. -/
theorem forget_eq {P Q : Braid.DiscConf n} (τ : Equiv.Perm (Fin n))
    (h : Q.1 = P.1 ∘ τ) :
    forget n P = forget n Q :=
  UnorderedConfigurationSpace.mk_eq_mk_iff.2 ⟨τ, h⟩

/-- The configuration of the standard punctures. -/
noncomputable def basePoint (n : ℕ) : UnorderedConfigurationSpace (Fin n) ℂ :=
  forget n (Braid.stdConf n 1)

/-- Every labelling of the standard punctures gives the base point. -/
theorem forget_stdConf (α : Equiv.Perm (Fin n)) :
    forget n (Braid.stdConf n α) = basePoint n :=
  (forget_eq α (funext fun k => by simp [Braid.stdConf_apply])).symm

/-- The loop of a motion between labellings of the standard punctures. -/
noncomputable def forgetPath {α β : Equiv.Perm (Fin n)}
    (γ : Path (Braid.stdConf n α) (Braid.stdConf n β)) : Path (basePoint n) (basePoint n) :=
  (γ.map (forget n).continuous).cast (forget_stdConf α).symm (forget_stdConf β).symm

/-- The element of the fundamental group of a homotopy class of motions between labellings of the
standard punctures. -/
noncomputable def motionToLoop {α β : Equiv.Perm (Fin n)}
    (q : Path.Homotopic.Quotient (Braid.stdConf n α) (Braid.stdConf n β)) :
    FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ) (basePoint n) :=
  FundamentalGroup.fromPath
    ((q.map (forget n)).cast (forget_stdConf α).symm (forget_stdConf β).symm)

/-- The value on the class of a motion. -/
theorem motionToLoop_mk {α β : Equiv.Perm (Fin n)}
    (γ : Path (Braid.stdConf n α) (Braid.stdConf n β)) :
    motionToLoop (Path.Homotopic.Quotient.mk γ) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (forgetPath γ)) :=
  rfl

/-- A constant motion gives the unit. -/
theorem motionToLoop_refl (α : Equiv.Perm (Fin n)) :
    motionToLoop (Path.Homotopic.Quotient.refl (Braid.stdConf n α)) = 1 := by
  rw [← Path.Homotopic.Quotient.mk_refl, motionToLoop_mk]
  refine congrArg FundamentalGroup.fromPath
    ((congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))).trans
      (Path.Homotopic.Quotient.mk_refl (basePoint n)))
  exact forget_stdConf α

/-- A product of motions gives the product, the later motion on the left. -/
theorem motionToLoop_trans {α β δ : Equiv.Perm (Fin n)}
    (q : Path.Homotopic.Quotient (Braid.stdConf n α) (Braid.stdConf n β))
    (q' : Path.Homotopic.Quotient (Braid.stdConf n β) (Braid.stdConf n δ)) :
    motionToLoop (q.trans q') = motionToLoop q' * motionToLoop q := by
  induction q using Path.Homotopic.Quotient.ind with
  | mk γ =>
    induction q' using Path.Homotopic.Quotient.ind with
    | mk γ' =>
      rw [← Path.Homotopic.Quotient.mk_trans, motionToLoop_mk, motionToLoop_mk, motionToLoop_mk,
        FundamentalGroup.mul_def]
      refine (congrArg Path.Homotopic.Quotient.mk ?_).trans
        (Path.Homotopic.Quotient.mk_trans (forgetPath γ) (forgetPath γ'))
      refine Path.ext (funext fun t => ?_)
      show forget n ((γ.trans γ') t) = ((forgetPath γ).trans (forgetPath γ')) t
      simp only [Path.trans_apply]
      split_ifs <;> rfl

/-- Renaming the last labelling does not change the element. -/
theorem motionToLoop_cast {α β δ : Equiv.Perm (Fin n)}
    (γ : Path (Braid.stdConf n α) (Braid.stdConf n β))
    (e : Braid.stdConf n δ = Braid.stdConf n β) :
    motionToLoop (Path.Homotopic.Quotient.mk (γ.cast rfl e)) =
      motionToLoop (Path.Homotopic.Quotient.mk γ) :=
  rfl

/-- The loop of a rotation does not depend on the labels. -/
theorem forgetPath_rotPath (i : Fin (n - 1)) (b : Bool) (α : Equiv.Perm (Fin n)) :
    forgetPath (Braid.rotPath n i b α) = forgetPath (Braid.rotPath n i b 1) :=
  Path.ext (funext fun t => (forget_eq (P := Braid.rotPath n i b 1 t) α
    (funext fun k => by simp [Braid.rotPath_apply])).symm)

/-- The element of the `i`-th rotation, counterclockwise. -/
noncomputable def rotation (n : ℕ) (i : Fin (n - 1)) :
    FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ) (basePoint n) :=
  motionToLoop (Path.Homotopic.Quotient.mk (Braid.rotPath n i true 1))

/-- Every labelled counterclockwise rotation gives the rotation. -/
theorem motionToLoop_rotPath (i : Fin (n - 1)) (α : Equiv.Perm (Fin n)) :
    motionToLoop (Path.Homotopic.Quotient.mk (Braid.rotPath n i true α)) = rotation n i := by
  rw [rotation, motionToLoop_mk, motionToLoop_mk, forgetPath_rotPath]

/-- Half a turn backwards is the end of a turn forwards, with the two points exchanged. -/
theorem rotPoint_false (i : Fin (n - 1)) (j : Fin n) (s : ℝ) :
    Braid.rotPoint n i false j s =
      Braid.rotPoint n i true (Braid.BraidGroup.adjSwap n i j) (1 - s) := by
  have h := Braid.rotPoint_one n i true (Braid.BraidGroup.adjSwap n i j)
  rw [Braid.BraidGroup.adjSwap, Equiv.swap_apply_self] at h
  rw [← Braid.BraidGroup.adjSwap] at h
  simp only [Braid.rotPoint, cond_true, cond_false, mul_one] at h ⊢
  rw [← h, DiscTwist.rotate_rotate]
  congr 1
  ring

/-- A clockwise rotation gives the inverse of the rotation. -/
theorem motionToLoop_rotPath_false (i : Fin (n - 1)) (α : Equiv.Perm (Fin n)) :
    motionToLoop (Path.Homotopic.Quotient.mk (Braid.rotPath n i false α)) = (rotation n i)⁻¹ := by
  rw [rotation, motionToLoop_mk, motionToLoop_mk, forgetPath_rotPath, FundamentalGroup.inv_def]
  refine (congrArg Path.Homotopic.Quotient.mk ?_).trans
    (Path.Homotopic.Quotient.mk_symm (forgetPath (Braid.rotPath n i true 1)))
  refine Path.ext (funext fun t => ?_)
  refine (forget_eq (P := Braid.rotPath n i true 1 (unitInterval.symm t))
    (Q := Braid.rotPath n i false 1 t) (Braid.BraidGroup.adjSwap n i) (funext fun k => ?_)).symm
  simp [Braid.rotPath_apply, rotPoint_false, unitInterval.coe_symm_eq]

/-- Two rotations of disjoint pairs, at two times. -/
noncomputable def doubleRotation (n : ℕ) (i j : Fin (n - 1)) : C(I × I, Braid.DiscConf n) :=
  ⟨fun p => ⟨fun k => DiscTwist.rotate (Braid.standardMid n j) (2 / ((n : ℝ) + 1))
      (Real.pi * p.2) (Braid.rotPoint n i true k p.1),
    fun _ _ h => Braid.rotPoint_injective n i true p.1 (Braid.rotate_injective' _ _ _ h),
    fun k => Braid.norm_rotate_lt (by positivity)
      (Braid.norm_standardMid_add_le j.isLt (Braid.two_div_le_three_div n)) _
      (Braid.norm_rotPoint_lt n i true k p.1)⟩,
    continuous_induced_rng.2 (continuous_pi fun k =>
      DiscTwist.continuous_rotate_comp _ continuous_const (by fun_prop)
        ((Braid.continuous_rotPoint n i true k).comp (by fun_prop)) fun _ => by positivity)⟩

/-- Twists about the midpoints of two pairs of punctures without a common puncture commute. -/
theorem rotate_rotate_comm (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) (a b : ℝ) (z : ℂ) :
    DiscTwist.rotate (Braid.standardMid n j) (2 / ((n : ℝ) + 1)) b
        (DiscTwist.rotate (Braid.standardMid n i) (2 / ((n : ℝ) + 1)) a z) =
      DiscTwist.rotate (Braid.standardMid n i) (2 / ((n : ℝ) + 1)) a
        (DiscTwist.rotate (Braid.standardMid n j) (2 / ((n : ℝ) + 1)) b z) := by
  have hρ : (0 : ℝ) < 2 / ((n : ℝ) + 1) := by positivity
  refine (DiscTwist.rotate_comm hρ hρ ?_ a b z).symm
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hij : (i.val : ℝ) + 2 ≤ (j.val : ℝ) := by exact_mod_cast h
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Braid.standardMid,
    Braid.standardMid, ← sub_div, abs_div, abs_of_pos hn, ← add_div,
    div_le_div_iff_of_pos_right hn, abs_of_nonpos (by linarith)]
  linarith

/-- **Commutation.** Rotations of pairs without a common puncture commute. -/
theorem rotation_comm (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    rotation n i * rotation n j = rotation n j * rotation n i := by
  set α := Braid.BraidGroup.adjSwap n i
  set β := Braid.BraidGroup.adjSwap n j
  have e : Braid.stdConf n (α * (β * 1)) = Braid.stdConf n (β * (α * 1)) := by
    rw [← mul_assoc, ← mul_assoc, Braid.BraidGroup.adjSwap_comm n i j h]
  have H : ((Braid.rotPath n j true 1).trans (Braid.rotPath n i true (β * 1))).Homotopic
      (((Braid.rotPath n i true 1).trans (Braid.rotPath n j true (α * 1))).cast rfl e) := by
    let u : I → I := fun t => Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ))
    let v : I → I := fun t => Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) - 1)
    have hfix : ∀ (i : Fin (n - 1)) (k : Fin n), Braid.rotPoint n i true k 0 =
        (Braid.standardCoord n k : ℂ) := fun i k => Braid.rotPoint_zero n i true k
    have hswap : ∀ (i : Fin (n - 1)) (k : Fin n), Braid.rotPoint n i true k 1 =
        (Braid.standardCoord n (Braid.BraidGroup.adjSwap n i k) : ℂ) :=
      fun i k => Braid.rotPoint_one n i true k
    have hl : ∀ t k, ((Braid.rotPath n j true 1).trans (Braid.rotPath n i true (β * 1)) t).1 k =
        (doubleRotation n i j (v t, u t)).1 k := by
      intro t k
      show _ = DiscTwist.rotate _ _ _ (Braid.rotPoint n i true k (v t))
      rw [Braid.rotPoint, rotate_rotate_comm i j h]
      rw [Path.trans_apply]
      split_ifs with ht
      · have hv : (v t : ℝ) = 0 := by
          simp [v, Set.projIcc_of_le_left (zero_le_one (α := ℝ))
            (by linarith : 2 * (t : ℝ) - 1 ≤ 0)]
        have hu : (u t : ℝ) = 2 * (t : ℝ) := by
          simp [u, Set.projIcc_of_mem (zero_le_one (α := ℝ))
            (⟨mul_nonneg zero_le_two t.2.1, by linarith⟩ : 2 * (t : ℝ) ∈ Icc (0 : ℝ) 1)]
        rw [hv, mul_zero, DiscTwist.rotate_zero, hu]
        rfl
      · have hu : (u t : ℝ) = 1 := by
          simp [u, Set.projIcc_of_right_le (zero_le_one (α := ℝ))
            (by linarith : (1 : ℝ) ≤ 2 * (t : ℝ))]
        have hv : (v t : ℝ) = 2 * (t : ℝ) - 1 := by
          simp [v, Set.projIcc_of_mem (zero_le_one (α := ℝ))
            (⟨by linarith, by linarith [t.2.2]⟩ : 2 * (t : ℝ) - 1 ∈ Icc (0 : ℝ) 1)]
        have h1 := hswap j k
        simp only [Braid.rotPoint, cond_true, mul_one] at h1
        rw [hu, show Real.pi * (1 : ℝ) = Real.pi from mul_one _, h1, hv]
        simp [Braid.rotPath_apply, Braid.rotPoint, β]
    have hr : ∀ t k, ((Braid.rotPath n i true 1).trans (Braid.rotPath n j true (α * 1)) t).1 k =
        (doubleRotation n i j (u t, v t)).1 k := by
      intro t k
      show _ = DiscTwist.rotate _ _ _ (Braid.rotPoint n i true k (u t))
      rw [Path.trans_apply]
      split_ifs with ht
      · have hv : (v t : ℝ) = 0 := by
          simp [v, Set.projIcc_of_le_left (zero_le_one (α := ℝ))
            (by linarith : 2 * (t : ℝ) - 1 ≤ 0)]
        have hu : (u t : ℝ) = 2 * (t : ℝ) := by
          simp [u, Set.projIcc_of_mem (zero_le_one (α := ℝ))
            (⟨mul_nonneg zero_le_two t.2.1, by linarith⟩ : 2 * (t : ℝ) ∈ Icc (0 : ℝ) 1)]
        rw [hv, mul_zero, DiscTwist.rotate_zero, hu]
        simp [Braid.rotPath_apply]
      · have hu : (u t : ℝ) = 1 := by
          simp [u, Set.projIcc_of_right_le (zero_le_one (α := ℝ))
            (by linarith : (1 : ℝ) ≤ 2 * (t : ℝ))]
        have hv : (v t : ℝ) = 2 * (t : ℝ) - 1 := by
          simp [v, Set.projIcc_of_mem (zero_le_one (α := ℝ))
            (⟨by linarith, by linarith [t.2.2]⟩ : 2 * (t : ℝ) - 1 ∈ Icc (0 : ℝ) 1)]
        rw [hu, hswap i k, hv]
        simp [Braid.rotPath_apply, Braid.rotPoint, α]
    let G : I × I → I × I := fun p =>
      (Set.projIcc 0 1 zero_le_one ((1 - (p.1 : ℝ)) * v p.2 + p.1 * u p.2),
        Set.projIcc 0 1 zero_le_one ((1 - (p.1 : ℝ)) * u p.2 + p.1 * v p.2))
    have hu0 : u 0 = 0 ∧ v 0 = 0 := ⟨by simp [u], by
      simp [v, Set.projIcc_of_le_left (zero_le_one (α := ℝ)) (by norm_num : (-1 : ℝ) ≤ 0)]⟩
    have hu1 : u 1 = 1 ∧ v 1 = 1 := ⟨by
      simp [u, Set.projIcc_of_right_le (zero_le_one (α := ℝ)) (by norm_num : (1 : ℝ) ≤ 2)],
      by norm_num [v, Set.projIcc_right]⟩
    refine ⟨{
      toFun := fun p => doubleRotation n i j (G p)
      continuous_toFun := (doubleRotation n i j).continuous.comp (by fun_prop)
      map_zero_left := fun t => ?_
      map_one_left := fun t => ?_
      prop' := fun s t ht => ?_ }⟩
    · refine Subtype.ext (funext fun k => ?_)
      rw [show ((Braid.rotPath n j true 1).trans
        (Braid.rotPath n i true (β * 1))).toContinuousMap t =
        (Braid.rotPath n j true 1).trans (Braid.rotPath n i true (β * 1)) t from rfl, hl t k]
      simp [G]
    · refine Subtype.ext (funext fun k => ?_)
      refine Eq.trans ?_ (hr t k).symm
      simp [G]
    · refine Subtype.ext (funext fun k => ?_)
      refine Eq.trans ?_ (hl t k).symm
      rcases ht with rfl | rfl
      · simp [G, hu0]
      · simp [G, hu1]
  have := congrArg motionToLoop (Path.Homotopic.Quotient.eq.2 H)
  rwa [motionToLoop_cast, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    motionToLoop_trans, motionToLoop_trans, motionToLoop_rotPath, motionToLoop_rotPath,
    motionToLoop_rotPath, motionToLoop_rotPath] at this

/-- **The braid relation** of two neighbouring rotations. -/
theorem rotation_braid (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    rotation n i * rotation n j * rotation n i = rotation n j * rotation n i * rotation n j := by
  have := congrArg motionToLoop (Path.Homotopic.Quotient.eq.2
    (Braid.rotPath_braid_homotopic n i j h true 1 (Braid.stdConf_adjSwap_braid n i j h 1)))
  simp only [motionToLoop_cast, Path.Homotopic.Quotient.mk_trans, motionToLoop_trans,
    motionToLoop_rotPath] at this
  exact this

/-- **Generation.** Every element of the fundamental group is that of a product of rotations. -/
theorem exists_motionToLoop_eq
    (g : FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ) (basePoint n)) :
    ∃ (β : Equiv.Perm (Fin n))
      (q : Path.Homotopic.Quotient (Braid.stdConf n 1) (Braid.stdConf n β)),
      Braid.IsRotWord n 1 β q ∧ motionToLoop q = g := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  have cov := UnorderedConfigurationSpace.isCoveringMap_mk (ι := Fin n) (M := ℂ)
  let x : TopCat.configurationSpace (Fin n) ℂ := ofDisc n (Braid.stdConf n 1)
  obtain ⟨Γ, hΓ, hΓ0⟩ := cov.exists_path_lifts γ.toContinuousMap x γ.source
  have hend : UnorderedConfigurationSpace.mk (Γ 1) = UnorderedConfigurationSpace.mk x :=
    (congrFun hΓ 1).trans γ.target
  obtain ⟨β, hβ⟩ := UnorderedConfigurationSpace.mk_eq_mk_iff.1 hend.symm
  have h1 : Γ 1 = ofDisc n (Braid.stdConf n β) := Subtype.ext (hβ.trans (funext fun k => by
    simp [x, ofDisc, Braid.stdConf_apply]))
  let Γ' : Path (ofDisc n (Braid.stdConf n 1)) (ofDisc n (Braid.stdConf n β)) := ⟨Γ, hΓ0, h1⟩
  let D : Path (Braid.stdConf n 1) (Braid.stdConf n β) :=
    (Γ'.map (toDisc n).continuous).cast (toDisc_ofDisc _ (norm_stdConf_le 1)).symm
      (toDisc_ofDisc _ (norm_stdConf_le β)).symm
  refine ⟨β, Path.Homotopic.Quotient.mk D, Braid.isRotWord_of_path n 1 β D, ?_⟩
  rw [motionToLoop_mk]
  refine Path.Homotopic.Quotient.eq.2 ?_
  obtain ⟨H⟩ := homotopic_map_toDisc Γ' (norm_stdConf_le 1) (norm_stdConf_le β)
  refine ⟨{
    toFun := fun p => UnorderedConfigurationSpace.mk (H (unitInterval.symm p.1, p.2))
    continuous_toFun := UnorderedConfigurationSpace.continuous_mk.comp
      (H.continuous.comp (by fun_prop))
    map_zero_left := fun t => ?_
    map_one_left := fun t => ?_
    prop' := fun s t ht => ?_ }⟩
  · simp only [unitInterval.symm_zero, H.apply_one]
    rfl
  · simp only [unitInterval.symm_one, H.apply_zero]
    exact congrFun hΓ t
  · show UnorderedConfigurationSpace.mk (H (unitInterval.symm s, t)) = forgetPath D t
    rw [H.eq_snd _ ht]
    rfl

end ConfigurationSpace
