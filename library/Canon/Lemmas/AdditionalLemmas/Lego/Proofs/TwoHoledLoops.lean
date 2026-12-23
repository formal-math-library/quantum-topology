/-
The closed seam and the curves of a torus with two holes as loops.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TwoHoledPaths

/-!
# Loops in a torus with two holes

A torus with two holes is the union of two pairs of pants, glued along the holes by the mirror.  The
seams between the holes form a closed curve, which is freely homotopic to the path from one pair of
pants to the other and back.  What a map does to a hole can be read off from a loop at the boundary.

## Main results

* `AdditionalLemmas.Lego.homotopic_of_mk_eq`: loops which a path carries to each other.
* `AdditionalLemmas.Lego.IsDouble.exists_seamLoop`: the closed seam.
* `AdditionalLemmas.Lego.IsDouble.exists_holeLoop`: the holes.
* `AdditionalLemmas.Lego.homotopic_of_mapClass_rightTail`: images of the holes.
-/

noncomputable section

open Set Function Surface Surface.Planar StableMappingClass
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → classOf
open Path.Homotopic.Quotient (mk_trans mk_symm trans_assoc trans_symm symm_trans_eq symm_symm_eq
  trans_symm_trans symm_trans_trans refl_trans trans_refl)

namespace AdditionalLemmas.Lego

open PantsPaths hiding mem_closedPants

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- Loops which a path carries to each other are freely homotopic. -/
theorem homotopic_of_mk_eq {p : Path x x} {q : Path y y} {γ δ : C(Circle, X)}
    (hγ : ∀ t : unitInterval, γ (Circle.exp (2 * Real.pi * t)) = p t)
    (hδ : ∀ t : unitInterval, δ (Circle.exp (2 * Real.pi * t)) = q t) (P : Quotient x y)
    (h : classOf p = P.trans ((classOf q).trans P.symm)) : γ.Homotopic δ := by
  obtain ⟨r, rfl⟩ := Path.Homotopic.Quotient.mk_surjective P
  obtain ⟨l, hl⟩ := FundamentalGroup.exists_circleMap (r.trans (q.trans r.symm))
  refine (FundamentalGroup.homotopic_of_path_homotopic (Path.Homotopic.Quotient.eq.1 ?_) hγ
    hl).trans (FundamentalGroup.homotopic_of_conj r q hl hδ)
  rw [h, mk_trans, mk_trans, mk_symm]

variable {F : Bool → C(closedPants, X)}

/-- **The closed seam** of two pairs of pants. -/
theorem IsDouble.exists_seamLoop (hF : IsDouble F) (e : ∀ i, F i right = F (!i) left) :
    ∃ ζ : C(Circle, X), Injective ζ ∧ range ζ = ⋃ i, F i '' {z | (z : ℂ) ∈ longitude} ∧
      ∃ (p : Path (F true left) (F true left)) (P : Quotient (F true outer) (F true left)),
        (∀ t : unitInterval, ζ (Circle.exp (2 * Real.pi * t)) = p t) ∧
          (crossing (F true) (F false) (e true)).trans (crossing (F false) (F true) (e false)) =
            P.trans ((classOf p).trans P.symm) := by
  let p : Path (F true left) (F false left) :=
    (leftRight.map (F true).continuous).cast rfl (e true).symm
  let q : Path (F false left) (F true left) :=
    (leftRight.map (F false).continuous).cast rfl (e false).symm
  obtain ⟨ζ, hζ⟩ := FundamentalGroup.exists_circleMap (p.trans q)
  have hlr : ∀ t : unitInterval, (leftRight t : ℂ) = -1 + 2 * t - Complex.I / 2 := fun t => by
    refine (seam_apply (p := left) (q := right) isPantsArc_leftRight t).trans ?_
    rw [coe_left, coe_right]
    push_cast
    ring
  -- the two parts of the closed seam
  have hlow : ∀ {t : unitInterval} (h : (t : ℝ) ≤ 1 / 2),
      (p.trans q) t = F true (leftRight ⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2
        ⟨t.2.1, h⟩⟩) := fun {t} h => by
    rw [Path.trans_apply, dif_pos h]
    rfl
  have hup : ∀ {t : unitInterval} (h : ¬ (t : ℝ) ≤ 1 / 2),
      (p.trans q) t = F false (leftRight ⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2
        ⟨(not_le.1 h).le, t.2.2⟩⟩) := fun {t} h => by
    rw [Path.trans_apply, dif_neg h]
    rfl
  have hinj : ∀ {a b : unitInterval}, leftRight a = leftRight b → (a : ℝ) = b := fun {a b} h => by
    have := congrArg (fun z : closedPants => (z : ℂ).re) h
    simp only [hlr] at this
    simpa using this
  have hcross : ∀ {s t : unitInterval}, (s : ℝ) ≤ 1 / 2 → ¬ (t : ℝ) ≤ 1 / 2 →
      (p.trans q) s = (p.trans q) t → (s : ℝ) = 0 ∧ (t : ℝ) = 1 := fun {s t} hs ht h => by
    rw [hlow hs, hup ht, hF.apply_eq_iff] at h
    obtain ⟨-, h1, h2⟩ := h.resolve_left (by simp)
    have h3 := congrArg (fun z : closedPants => (z : ℂ).re) h2
    simp only [mirrorMap, ContinuousMap.coe_mk, hlr, mirror] at h3
    simp [map_ofNat] at h3
    rcases h1 with h1 | h1 <;> rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm,
      Complex.normSq_apply, hlr] at h1 <;> simp at h1
    · have h4 : (4 * (s : ℝ) - 2) ^ 2 = 0 := by linarith
      have h5 := pow_eq_zero_iff two_ne_zero |>.1 h4
      exact (ht (by linarith)).elim
    · have h4 : (4 * (s : ℝ)) ^ 2 = 0 := by linarith
      have h5 := pow_eq_zero_iff two_ne_zero |>.1 h4
      constructor <;> linarith
  refine ⟨ζ, fun z w hzw => ?_, ?_, p.trans q,
    mapClass (F true) rfl rfl (classOf leftOuter).symm, hζ, ?_⟩
  · obtain ⟨s, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq z
    obtain ⟨t, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq w
    rw [hζ, hζ] at hzw
    by_cases hs : (s : ℝ) ≤ 1 / 2 <;> by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [hlow hs, hlow ht] at hzw
      have := hinj (hF.injective _ hzw)
      simp only [mul_eq_mul_left_iff, OfNat.ofNat_ne_zero, or_false] at this
      rw [this]
    · obtain ⟨h0, h1⟩ := hcross hs ht hzw
      simp [h0, h1]
    · obtain ⟨h0, h1⟩ := hcross ht hs hzw.symm
      simp [h0, h1]
    · rw [hup hs, hup ht] at hzw
      have := hinj (hF.injective _ hzw)
      simp only [sub_left_inj, mul_eq_mul_left_iff, OfNat.ofNat_ne_zero, or_false] at this
      rw [this]
  · have hr : range leftRight = {z : closedPants | (z : ℂ) ∈ longitude} := by
      ext z
      rw [mem_ofPred_eq, longitude, ← Path.range_segment leftPoint rightPoint]
      exact ⟨fun ⟨t, h⟩ => ⟨t, congrArg Subtype.val h⟩, fun ⟨t, h⟩ => ⟨t, Subtype.ext h⟩⟩
    have h1 : range ζ = range (p.trans q) := by
      refine Subset.antisymm (range_subset_iff.2 fun z => ?_) (range_subset_iff.2 fun t =>
        ⟨_, hζ t⟩)
      obtain ⟨t, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq z
      exact ⟨t, (hζ t).symm⟩
    rw [h1, Path.trans_range, ← hr]
    simp only [← range_comp]
    exact (iSup_bool_eq (f := fun i => range (F i ∘ leftRight))).symm
  · have h1 : classOf (p.trans q) = (mapClass (F true) rfl (e true) (classOf leftRight)).trans
        (mapClass (F false) rfl (e false) (classOf leftRight)) := mk_trans p q
    have h2 : ∀ i, mapClass (F i) (e i) rfl (classOf rightOuter) =
        (mapClass (F i) rfl (e i) (classOf leftRight)).symm.trans
          (mapClass (F i) rfl rfl (classOf leftOuter)) := fun i => by
      rw [← mk_leftRight_trans, mapClass_trans _ rfl (e i) rfl, symm_trans_trans]
    rw [h1, crossing, crossing, h2 true, h2 false, mapClass_symm]
    simp only [symm_trans_eq, symm_symm_eq, trans_assoc, trans_symm_trans]

/-- **The right hole** of a pair of pants as a loop. -/
theorem IsDouble.exists_holeLoop (hF : IsDouble F) (i : Bool) : ∃ ρ : C(Circle, X), Injective ρ ∧
    range ρ = F i '' {z | ‖(z : ℂ) - 1‖ = 1 / 2} ∧
      ∀ t : unitInterval, ρ (Circle.exp (2 * Real.pi * t)) = F i (rightLoop t) := by
  obtain ⟨ρ, hρ⟩ := FundamentalGroup.exists_circleMap (rightLoop.map (F i).continuous)
  have hr : ∀ t : unitInterval, (rightLoop t : ℂ) =
      1 + (right - 1) * Circle.exp (2 * Real.pi * t) := fun t => rfl
  have h0 : (right : ℂ) - 1 ≠ 0 := fun h => by
    have := norm_right
    rw [h] at this
    norm_num at this
  refine ⟨ρ, fun z w hzw => ?_, ?_, hρ⟩
  · obtain ⟨s, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq z
    obtain ⟨t, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq w
    rw [hρ, hρ] at hzw
    have := congrArg Subtype.val (hF.injective _ hzw)
    rw [hr, hr] at this
    exact Subtype.ext (mul_left_cancel₀ h0 (add_left_cancel this))
  · refine Subset.antisymm (range_subset_iff.2 fun z => ?_) ?_
    · obtain ⟨t, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq z
      refine ⟨rightLoop t, ?_, (hρ t).symm⟩
      rw [mem_ofPred_eq, hr, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, norm_right]
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨t, ht⟩ := FundamentalGroup.exists_unitInterval_exp_eq
        (Circle.exp (Complex.arg ((z - 1) / (right - 1))))
      refine ⟨Circle.exp (2 * Real.pi * t), (hρ t).trans (congrArg (F i) (Subtype.ext ?_))⟩
      have h1 := Complex.norm_mul_exp_arg_mul_I (((z : ℂ) - 1) / (right - 1))
      rw [norm_div, norm_right, hz, div_self (by norm_num), Complex.ofReal_one, one_mul] at h1
      rw [hr, ht, Circle.coe_exp, h1, mul_div_cancel₀ _ h0, add_sub_cancel]

/-- What a map does to the right hole of a pair of pants. -/
theorem homotopic_of_mapClass_rightTail {G : C(closedPants, X)} {h : C(X, X)} {ρ δ : C(Circle, X)}
    {q : Path y y} (hρ : ∀ t : unitInterval, ρ (Circle.exp (2 * Real.pi * t)) = G (rightLoop t))
    (hδ : ∀ t : unitInterval, δ (Circle.exp (2 * Real.pi * t)) = q t) (hx : h (G outer) = x)
    (P : Quotient x y)
    (e : mapClass h hx hx (rightTail G) = P.trans ((classOf q).trans P.symm)) :
    (h.comp ρ).Homotopic δ := by
  refine homotopic_of_mk_eq (p := (rightLoop.map G.continuous).map h.continuous)
    (fun t => congrArg h (hρ t)) hδ
    ((mapClass h rfl hx (mapClass G rfl rfl (classOf rightOuter))).trans P) ?_
  have k : mapClass h rfl rfl (mapClass G rfl rfl (classOf rightLoop)) =
      (mapClass h rfl hx (mapClass G rfl rfl (classOf rightOuter))).trans
        ((mapClass h hx hx (rightTail G)).trans
          (mapClass h rfl hx (mapClass G rfl rfl (classOf rightOuter))).symm) := by
    rw [rightTail, mapClass_trans _ rfl rfl, mapClass_trans _ rfl rfl, mapClass_symm,
      mapClass_trans _ hx rfl, mapClass_trans _ rfl rfl, mapClass_symm]
    simp only [trans_assoc, trans_symm_trans, trans_symm, trans_refl]
  refine Eq.trans k ?_
  rw [e, symm_trans_eq]
  simp only [trans_assoc]

end AdditionalLemmas.Lego
