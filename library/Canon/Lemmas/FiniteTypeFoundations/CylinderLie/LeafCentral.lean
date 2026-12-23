/-
Functions of pure braids in which some strands count only by linking.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.ForgetStrands
import Canon.Lemmas.Braid.Magnus.GradedLieEquiv

/-!
# Strands that count only by linking

A function of pure braids may depend on some strands, the leaves, only through their linking.
So it does when the twists of the right legs may be conjugated anywhere and, for each left leg,
its twists times twists of right legs may be inserted at the top with any conjugation by the
other strands: two braids with one image after the leaves are forgotten and one image in the
abelianisation then have one value.

## Main results

* `FiniteTypeFoundations.PureBraid.eq_of_forget`: such a function sees the leaves by linking.
-/

open Braid Braid.PureBraidGroup
open scoped commutatorElement

noncomputable section

namespace FiniteTypeFoundations.PureBraid

variable {n : ℕ} {β : Type*} (Φ : ↥(PureBraidGroup n) → β)

/-- What may be deleted wherever it occurs. -/
private def deletable : Subgroup ↥(PureBraidGroup n) where
  carrier := {d | ∀ u t, Φ (u * d * t) = Φ (u * t)}
  mul_mem' {d e} hd he u t := by
    rw [show u * (d * e) * t = u * d * (e * t) by group, hd, ← mul_assoc, he]
  one_mem' u t := by rw [mul_one]
  inv_mem' {d} hd u t := by
    rw [← hd (u * d⁻¹) t]
    group

private instance : (deletable Φ).Normal where
  conj_mem d hd g u t := by
    rw [show u * (g * d * g⁻¹) * t = u * g * d * (g⁻¹ * t) by group, hd]
    group

/-- **The leaves count only by linking.** -/
theorem eq_of_forget (U : Set (Fin n)) (W : Finset (Fin n))
    (r : ↥(PureBraidGroup n) →* ↥(PureBraidGroup n))
    (hr : ∀ a b : Fin n, ∀ x : ↥(PureBraidGroup n), (x : BraidGroup n) = A a b →
      r x = if a ∈ W ∨ b ∈ W then 1 else x)
    (hright : ∀ q ∈ U, ∀ (s : Fin n) (f u t : ↥(PureBraidGroup n)),
      Φ (u * (f * pureA q s * f⁻¹) * t) = Φ (u * pureA q s * t))
    (hleft : ∀ p ∈ W, p ∉ U → ∀ s : Fin n,
      ∃ ρ ∈ Subgroup.closure {x | ∃ q ∈ U, ∃ b, x = pureA q b},
        ∀ h, r h = h → ∀ w, Φ (h * (pureA p s * ρ) * h⁻¹ * w) = Φ w)
    {x y : ↥(PureBraidGroup n)} (hxy : r x = r y) (hlink : x⁻¹ * y ∈ pureLCS n 1) :
    Φ x = Φ y := by
  let π := QuotientGroup.mk' (deletable Φ)
  have hπ : ∀ u v, π u = π v → Φ u = Φ v := fun u v h => by
    have hd : u⁻¹ * v ∈ deletable Φ := QuotientGroup.eq.1 h
    have h' := hd u 1
    rwa [mul_one, mul_one, mul_inv_cancel_left, eq_comm] at h'
  let Z : Subgroup ↥(PureBraidGroup n) :=
    (Subgroup.center (↥(PureBraidGroup n) ⧸ deletable Φ)).comap π
  -- twists of right legs are central
  have hU : ∀ q ∈ U, ∀ s, pureA q s ∈ Z := fun q hq s => by
    refine Subgroup.mem_center_iff.2 fun g => ?_
    obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective (deletable Φ) g
    have hd : f * pureA q s * f⁻¹ * (pureA q s)⁻¹ ∈ deletable Φ := fun u t => by
      have h := hright q hq s f u ((pureA q s)⁻¹ * t)
      rw [show u * pureA q s * ((pureA q s)⁻¹ * t) = u * t by group] at h
      rw [← h]
      group
    have h1 := (QuotientGroup.eq_one_iff _).2 hd
    change π (f * pureA q s * f⁻¹ * (pureA q s)⁻¹) = 1 at h1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h1
    exact h1
  choose! ρ hρU hρ using hleft
  -- the conjugates inserted at the top generate a normal subgroup of the quotient
  let S : Set (↥(PureBraidGroup n) ⧸ deletable Φ) :=
    {g | ∃ h p, r h = h ∧ p ∈ W ∧ p ∉ U ∧ ∃ s, g = π (h * (pureA p s * ρ p s) * h⁻¹)}
  have hρZ : ∀ p ∈ W, p ∉ U → ∀ s, π (ρ p s) ∈ Subgroup.center _ := fun p hp hp' s => by
    have hle : Subgroup.closure {x | ∃ q ∈ U, ∃ b, x = pureA q b} ≤ Z := by
      rw [Subgroup.closure_le]
      rintro _ ⟨q, hq, b, rfl⟩
      exact hU q hq b
    exact hle (hρU p hp hp' s)
  have hS : (Subgroup.closure S).Normal := by
    refine ⟨fun d hd g => ?_⟩
    suffices hg : g ∈ Subgroup.normalizer (Subgroup.closure S : Set _) from
      (Subgroup.mem_normalizer_iff.1 hg d).1 hd
    obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective (deletable Φ) g
    have hf : f ∈ (Subgroup.normalizer (Subgroup.closure S : Set _)).comap π := by
      have hle : (⊤ : Subgroup ↥(PureBraidGroup n)) ≤
          (Subgroup.normalizer (Subgroup.closure S : Set _)).comap π := by
        rw [← closure_pureA, Subgroup.closure_le]
        rintro _ ⟨a, b, -, rfl⟩
        have hcen : ∀ z, π z ∈ Subgroup.center _ →
            π z ∈ Subgroup.normalizer (Subgroup.closure S : Set _) := fun z hz =>
          Subgroup.mem_normalizer_iff.2 fun k => by
            rw [show π z * k * (π z)⁻¹ = k by
              rw [← Subgroup.mem_center_iff.1 hz k, mul_inv_cancel_right]]
        have hmem : ∀ p ∈ W, ∀ s, π (pureA p s) ∈
            Subgroup.normalizer (Subgroup.closure S : Set _) := fun p hp s => by
          by_cases hp' : p ∈ U
          · exact hcen _ (hU p hp' s)
          · rw [show pureA p s = pureA p s * ρ p s * (ρ p s)⁻¹ by group, map_mul, map_inv]
            refine mul_mem (Subgroup.le_normalizer (Subgroup.subset_closure
              ⟨1, p, map_one r, hp, hp', s, by simp⟩)) (inv_mem (hcen _ (hρZ p hp hp' s)))
        show π (pureA a b) ∈ Subgroup.normalizer (Subgroup.closure S : Set _)
        by_cases h : a ∈ W ∨ b ∈ W
        · rcases h with h | h
          · exact hmem a h b
          · rw [show pureA a b = pureA b a from Subtype.ext (A_symm a b)]
            exact hmem b h a
        · have hfix : r (pureA a b) = pureA a b := by rw [hr a b _ rfl, if_neg h]
          have hconj : ∀ h₀, r h₀ = h₀ → ∀ k ∈ Subgroup.closure S,
              π h₀ * k * (π h₀)⁻¹ ∈ Subgroup.closure S := fun h₀ h₀fix k hk => by
            have hle' : Subgroup.closure S ≤
                (Subgroup.closure S).comap (MulAut.conj (π h₀)).toMonoidHom := by
              rw [Subgroup.closure_le]
              rintro _ ⟨h, p, hh, hp, hp', s, rfl⟩
              refine Subgroup.subset_closure ⟨h₀ * h, p, by rw [map_mul, h₀fix, hh], hp, hp', s,
                ?_⟩
              simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← map_inv, ← map_mul]
              exact congrArg π (by group)
            exact hle' hk
          refine Subgroup.mem_normalizer_iff.2 fun k => ⟨hconj _ hfix k, fun hk => ?_⟩
          have h := hconj _ (show r (pureA a b)⁻¹ = (pureA a b)⁻¹ by rw [map_inv, hfix]) _ hk
          rwa [show π (pureA a b)⁻¹ * (π (pureA a b) * k * (π (pureA a b))⁻¹) *
            (π (pureA a b)⁻¹)⁻¹ = k by rw [map_inv]; group] at h
      exact hle (Subgroup.mem_top f)
    exact hf
  -- at the top they are invisible, so they are trivial in the quotient
  have hbot : ∀ p ∈ W, p ∉ U → ∀ s, pureA p s * ρ p s ∈ deletable Φ := by
    intro p hp hp' s u t
    have hmem : π (u * (pureA p s * ρ p s) * u⁻¹) ∈ Subgroup.closure S := by
      rw [map_mul, map_mul, map_inv]
      exact hS.conj_mem _ (Subgroup.subset_closure ⟨1, p, map_one r, hp, hp', s, by simp⟩) _
    have hinv : ∀ g ∈ Subgroup.closure S, ∀ v w, π v = g * π w → Φ v = Φ w := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem g hg =>
        obtain ⟨h, p, hh, hp, hp', s, rfl⟩ := hg
        intro v w e
        rw [← map_mul] at e
        exact (hπ _ _ e).trans (hρ p hp hp' s h hh w)
      | one => exact fun v w e => hπ _ _ (e.trans (one_mul _))
      | mul g g' _ _ ih ih' =>
        intro v w e
        obtain ⟨w', hw'⟩ := QuotientGroup.mk'_surjective (deletable Φ) (g' * π w)
        exact (ih v w' (by rw [e, mul_assoc]; exact congrArg _ hw'.symm)).trans (ih' w' w hw')
      | inv g _ ih =>
        intro v w e
        exact (ih w v (by rw [e, mul_inv_cancel_left])).symm
    exact hinv _ hmem _ _ (by rw [← map_mul]; exact congrArg π (by group))
  have hWZ : ∀ p ∈ W, ∀ s, pureA p s ∈ Z := fun p hp s => by
    by_cases hp' : p ∈ U
    · exact hU p hp' s
    · have h1 : π (pureA p s * ρ p s) = 1 := (QuotientGroup.eq_one_iff _).2 (hbot p hp hp' s)
      rw [map_mul, mul_eq_one_iff_eq_inv] at h1
      show π (pureA p s) ∈ Subgroup.center _
      rw [h1]
      exact inv_mem (hρZ p hp hp' s)
  -- so the leaves' part is central
  have hsplit : ∀ z, z * (r z)⁻¹ ∈ Z := by
    have hZ : Z.Normal := inferInstanceAs ((Subgroup.center _).comap π).Normal
    have e : QuotientGroup.mk' Z = (QuotientGroup.mk' Z).comp r := hom_ext fun a b => by
      rw [MonoidHom.comp_apply, hr a b _ rfl]
      split_ifs with h
      · rw [map_one, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        rcases h with h | h
        · exact hWZ a h b
        · rw [show (⟨A a b, A_mem a b⟩ : ↥(PureBraidGroup n)) = pureA b a from
            Subtype.ext (A_symm a b)]
          exact hWZ b h a
      · rfl
    intro z
    have h := DFunLike.congr_fun e z
    rw [← QuotientGroup.eq_one_iff (N := Z)]
    change QuotientGroup.mk' Z (z * (r z)⁻¹) = 1
    rw [map_mul, map_inv, h, MonoidHom.comp_apply, mul_inv_cancel]
  let χ : ↥(PureBraidGroup n) →* ↥(Subgroup.center (↥(PureBraidGroup n) ⧸ deletable Φ)) :=
    MonoidHom.mk' (fun z => ⟨π (z * (r z)⁻¹), hsplit z⟩) fun a b => Subtype.ext (by
      show π (a * b * (r (a * b))⁻¹) = π (a * (r a)⁻¹) * π (b * (r b)⁻¹)
      have hc : π (b * (r b)⁻¹) * π (r a)⁻¹ = π (r a)⁻¹ * π (b * (r b)⁻¹) :=
        (Subgroup.mem_center_iff.1 (hsplit b) _).symm
      rw [map_mul r, mul_inv_rev, show a * b * ((r b)⁻¹ * (r a)⁻¹) = a * (b * (r b)⁻¹ * (r a)⁻¹)
        by group, map_mul, map_mul _ (b * (r b)⁻¹), hc, ← mul_assoc, ← map_mul])
  have hker : x⁻¹ * y ∈ χ.ker := by
    have h : pureLCS n 1 ≤ χ.ker := by
      rw [pureLCS, Subgroup.top_lowerCentralSeries_one]
      let _ : CommGroup ↥(Subgroup.center (↥(PureBraidGroup n) ⧸ deletable Φ)) :=
        { mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.1 b.2 a) }
      exact Abelianization.commutator_subset_ker χ
    exact h hlink
  have hr1 : r (x⁻¹ * y) = 1 := by rw [map_mul, map_inv, hxy, inv_mul_cancel]
  have e : π (x⁻¹ * y * (r (x⁻¹ * y))⁻¹) = 1 := congrArg Subtype.val hker
  rw [hr1, inv_one, mul_one, map_mul, map_inv, inv_mul_eq_one] at e
  exact hπ x y e

end FiniteTypeFoundations.PureBraid

end
