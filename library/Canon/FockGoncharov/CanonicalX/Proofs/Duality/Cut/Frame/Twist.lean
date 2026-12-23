import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Parts
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.TwistStep

/-!
# Twisting the positive classes of a frame

Repeated periods of the members of a list of positive classes, one after the other, fix all of
them and move the exponents of their face: at an edge where a member has positive shear the
exponents become as large as wished, at one where it has negative shear as small as wished. At
the edges where no member has shear and in the pairings with the other classes nothing changes.
For a frame this gives the thresholds of the nodes and of the bands with positive classes.

## Main results

* `pos_of_isPositiveList`: the members are positive on the face of the list.
* `exists_twists`: the twists of the members of a positive list.
* `IsFrame.exists_twisted`: the thresholds after the twists.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph StableChart AtomicX Stable

variable {E : Type*} [DecidableEq E] [Fintype E]

omit [DecidableEq E] in
/-- The members of a positive list are positive on its face. -/
theorem pos_of_isPositiveList : ∀ {S : Finset (E → ℤ)} {A : List (E → ℤ)}, IsPositiveList S A →
    ∀ x ∈ A, ∀ m ∈ face S A, 0 < pairing x m := by
  intro S A
  induction A generalizing S with
  | nil => simp
  | cons y A ih =>
    intro h x hx m hm
    rcases List.mem_cons.1 hx with rfl | hx
    · obtain ⟨⟨n, hn, hpos⟩, -⟩ := h
      have := (mem_top.1 (face_subset _ A hm)).2 n hn
      omega
    · exact ih h.2 x hx m hm

omit [Fintype E] in
/-- A point with one leg and another point with a common edge in their shears: at the edges
where the second has positive shear the leg vector of the first is not negative, provided that
such shears are equal. -/
theorem legVector_sign {Δ : TrivalentRibbonGraph E} {a y : E → ℤ} {l : E × Bool} {M : ℤ}
    (h : OneLeg Δ a l M) {e : E}
    (hy : shear Δ a e ≠ 0 → shear Δ y e ≠ 0 → shear Δ a = shear Δ y) :
    (0 < shear Δ y e → 0 ≤ legVector Δ l e) ∧ (shear Δ y e < 0 → legVector Δ l e ≤ 0) := by
  have he : shear Δ a e = M * legVector Δ l e := by rw [h.shear_eq_smul]; simp
  rcases eq_or_ne (shear Δ a e) 0 with h0 | h0
  · rw [h0, zero_eq_mul, or_iff_right h.pos.ne'] at he
    simp [he]
  · refine ⟨fun hs => ?_, fun hs => ?_⟩
    · rw [← congrFun (hy h0 hs.ne') e, he] at hs
      exact (pos_of_mul_pos_right hs h.pos.le).le
    · rw [← congrFun (hy h0 hs.ne) e, he] at hs
      by_contra hc
      nlinarith [h.pos]

variable {Γ : TrivalentRibbonGraph E} {f : FractionRing (MvPolynomial E ℤ)}

/-- **The twists of the members of a positive list.** They fix the chart and the members; on the
face an exponent keeps its pairings with the compatible points, moves by at least `B` at the
edges where a twisted member has shear and is unchanged at the others. -/
theorem exists_twists (hf : f ∈ goodLaurent (aAtlas Γ)) (Δ : TrivalentRibbonGraph E)
    {A : List (E → ℤ)} (hA : ∀ x ∈ A, ∀ y ∈ A, Compatible Δ x y)
    (hleg : ∀ x ∈ A, (∃ l M, OneLeg Δ x l M) ∧ HasNonnegCorners Δ x ∧
      ∀ z : E → ℤ, (∀ e, x e = 0 → z e = 0) → shear Δ z = 0 → z = 0)
    (hsep : ∀ x ∈ A, ∀ y ∈ A, ∀ e, shear Δ x e ≠ 0 → shear Δ y e ≠ 0 → shear Δ x = shear Δ y)
    (B : ℕ) :
    ∀ Q : List (E → ℤ), (∀ x ∈ Q, x ∈ A) → ∀ (w : List E) (P : LPoly E), flips Γ w = Δ →
      evalLP (aAtlas Γ w) P = f → (∀ x ∈ Q, ∀ m ∈ face P.coeff.support A, 0 < pairing x m) →
      ∃ (u : List E) (φ : (E → ℤ) → E → ℤ), flips Δ u = Δ ∧
        (∀ b, (∀ x ∈ A, Compatible Δ x b) → tropAChart Δ b u = b) ∧
        ∀ R : LPoly E, evalLP (aAtlas Γ (w ++ u)) R = f →
          face R.coeff.support A = (face P.coeff.support A).image φ ∧
          ∀ m ∈ face P.coeff.support A,
            (∀ b, (∀ x ∈ A, Compatible Δ x b) → pairing b (φ m) = pairing b m) ∧
            ∀ e, ((∀ x ∈ Q, shear Δ x e = 0) → φ m e = m e) ∧
              (∀ x ∈ Q, 0 < shear Δ x e → (B : ℤ) ≤ φ m e) ∧
              ∀ x ∈ Q, shear Δ x e < 0 → φ m e ≤ -B := by
  intro Q
  induction Q with
  | nil =>
    intro _ w P hw hP _
    refine ⟨[], id, rfl, fun _ _ => rfl, fun R hR => ?_⟩
    rw [List.append_nil] at hR
    obtain rfl : R = P := evalLP_injective (algebraicIndependent_aAtlas Γ w) (hR.trans hP.symm)
    exact ⟨Finset.image_id.symm, fun m _ => ⟨fun _ _ => rfl, fun e =>
      ⟨fun _ => rfl, by simp, by simp⟩⟩⟩
  | cons a Q ih =>
    intro hQ w P hw hP hpos
    obtain ⟨u₁, φ₁, hfl₁, hfix₁, hR₁⟩ := ih (fun x hx => hQ x (List.mem_cons_of_mem _ hx)) w P hw
      hP fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    obtain ⟨P₁, hP₁⟩ := exists_evalLP_aAtlas Γ hf (w ++ u₁)
    obtain ⟨hface₁, hm₁⟩ := hR₁ P₁ hP₁
    have hw₁ : flips Γ (w ++ u₁) = Δ := by rw [flips_append, hw, hfl₁]
    have haA : a ∈ A := hQ a List.mem_cons_self
    obtain ⟨⟨l, M, hl⟩, hcor, hrig⟩ := hleg a haA
    obtain ⟨u₂, k, hk, hfl₂, hfix₂, hR₂⟩ := exists_twist_face hf hP₁ haA
      (fun b hb => hw₁.symm ▸ hA a haA b hb) (hw₁.symm ▸ hl) (hw₁.symm ▸ hcor) (hw₁.symm ▸ hrig)
      (B + ∑ m ∈ face P₁.coeff.support A, ∑ e, (m e).natAbs)
    rw [hw₁] at hfl₂ hfix₂ hR₂
    refine ⟨u₁ ++ u₂, fun m => φ₁ m + (k * pairing a (φ₁ m)) • legVector Δ l,
      by rw [flips_append, hfl₁, hfl₂], fun b hb => ?_, fun R hR => ?_⟩
    · rw [tropAChart_append, hfl₁, hfix₁ b hb, hfix₂ b (hb a haA)]
    have hmem := hR₂ R (by rwa [List.append_assoc])
    have hperp := hl.pairing_legVector (compatible_self Δ a)
    have himage : face R.coeff.support A =
        (face P₁.coeff.support A).image fun m => m + (k * pairing a m) • legVector Δ l := by
      ext n
      rw [hmem, Finset.mem_image]
      constructor
      · intro h
        refine ⟨_, h, ?_⟩
        rw [pairing_sub_right, pairing_smul_right, hperp, mul_zero, sub_zero, sub_add_cancel]
      · rintro ⟨m, hm, rfl⟩
        rwa [pairing_add_right, pairing_smul_right, hperp, mul_zero, add_zero,
          add_sub_cancel_right]
    refine ⟨by rw [himage, hface₁, Finset.image_image]; rfl, fun m hm => ?_⟩
    obtain ⟨hb₁, he₁⟩ := hm₁ m hm
    have hmem₁ : φ₁ m ∈ face P₁.coeff.support A := hface₁ ▸ Finset.mem_image_of_mem _ hm
    have hval : 0 < pairing a (φ₁ m) := by
      rw [hb₁ a fun x hx => hA x hx a haA]
      exact hpos a List.mem_cons_self m hm
    refine ⟨fun b hb => ?_, fun e => ?_⟩
    · rw [pairing_add_right, pairing_smul_right, hl.pairing_legVector (hb a haA), mul_zero,
        add_zero, hb₁ b hb]
    have hsh : shear Δ a e = M * legVector Δ l e := by rw [hl.shear_eq_smul]; simp
    obtain ⟨h0, hp, hn⟩ := he₁ e
    have hbound : ((φ₁ m e).natAbs : ℤ) + B ≤ k := by
      have h1 := Finset.single_le_sum (f := fun e => (φ₁ m e).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ e)
      have h2 := Finset.single_le_sum (f := fun m : E → ℤ => ∑ e, (m e).natAbs)
        (fun _ _ => Nat.zero_le _) hmem₁
      omega
    have hkv : k ≤ k * pairing a (φ₁ m) := le_mul_of_one_le_right (by omega) hval
    obtain ⟨hlo, hup⟩ : -((φ₁ m e).natAbs : ℤ) ≤ φ₁ m e ∧ φ₁ m e ≤ (φ₁ m e).natAbs :=
      ⟨by omega, Int.le_natAbs⟩
    have hk0 : 0 ≤ k * pairing a (φ₁ m) := le_trans (by omega) hkv
    have hMpos := hl.pos
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, List.forall_mem_cons]
    refine ⟨fun h => ?_, ⟨fun h => ?_, fun x hx h => ?_⟩, ⟨fun h => ?_, fun x hx h => ?_⟩⟩
    · rw [h0 h.2, (mul_eq_zero.1 (hsh.symm.trans h.1)).resolve_left hMpos.ne', mul_zero, add_zero]
    · rw [hsh] at h
      have h1 : 1 ≤ legVector Δ l e := pos_of_mul_pos_right h hMpos.le
      nlinarith [mul_le_mul_of_nonneg_left h1 hk0]
    · have h1 := (legVector_sign hl (hsep a haA x (hQ x (List.mem_cons_of_mem _ hx)) e)).1 h
      nlinarith [hp x hx h, mul_nonneg hk0 h1]
    · rw [hsh] at h
      have h1 : legVector Δ l e ≤ -1 := by
        by_contra hc
        nlinarith [mul_nonneg hMpos.le (by omega : (0 : ℤ) ≤ legVector Δ l e)]
      nlinarith [mul_le_mul_of_nonneg_left h1 hk0]
    · have h1 := (legVector_sign hl (hsep a haA x (hQ x (List.mem_cons_of_mem _ hx)) e)).2 h
      nlinarith [hn x hx h, mul_nonpos_of_nonneg_of_nonpos hk0 h1]

/-- Classes with shear at a common edge have the same shear. -/
theorem IsFrame.shear_eq_of_common {Δ : TrivalentRibbonGraph E} {L : List (E × E)}
    {T : List (Tree E)} {N : (E → ℤ) → Prop} (hF : IsFrame Δ L T N) {x y : E → ℤ}
    (hx : x ∈ classes L T) (hy : y ∈ classes L T) {e : E} (hex : shear Δ x e ≠ 0)
    (hey : shear Δ y e ≠ 0) : shear Δ x = shear Δ y := by
  have node : ∀ {v v' : E → ℤ} {q p₁ p₂ : E × Bool} {t₁ t₂ : Branch E},
      (q, Branch.node p₁ p₂ t₁ t₂) ∈ parts T → v = (Branch.node p₁ p₂ t₁ t₂).vec →
      shear Δ v e ≠ 0 → v' ∈ classes L T → shear Δ v' e ≠ 0 → v' = v := by
    intro v v' q p₁ p₂ t₁ t₂ hs hv he hv' he'
    subst hv
    rw [shear_vec (hF.part hs).1, tie] at he
    have hk : e = p₁.1 ∨ e = p₂.1 := by
      by_contra h
      rw [not_or] at h
      simp [h.1, h.2] at he
    by_contra hne
    exact he' (hF.shear_eq_zero hs hk hv' hne)
  have band : ∀ {v : E → ℤ}, v ∈ classes L T → shear Δ v e ≠ 0 →
      (∃ q p₁ p₂ t₁ t₂, (q, Branch.node p₁ p₂ t₁ t₂) ∈ parts T ∧
        v = (Branch.node p₁ p₂ t₁ t₂).vec) ∨
      ∃ p ∈ L, v = bandClass p.1 p.2 ∧ (e = p.1 ∨ e = p.2) := by
    intro v hv he
    have key : ∀ p ∈ L, v = bandClass p.1 p.2 → e = p.1 ∨ e = p.2 := by
      intro p hp h
      by_contra hc
      rw [not_or] at hc
      exact he (h ▸ hF.shear_bandClass_eq hp hc.1 hc.2)
    rcases List.mem_append.1 hv with hv | hv
    · obtain ⟨⟨q, s⟩, hs, rfl⟩ := List.mem_map.1 hv
      obtain ⟨-, ho, -⟩ := hF.part hs
      cases s with
      | loop l => exact ho.elim
      | band a b h =>
        exact Or.inr ⟨_, ho, bandClass_comm _ _, key _ ho (bandClass_comm _ _)⟩
      | node p₁ p₂ t₁ t₂ => exact Or.inl ⟨_, _, _, _, _, hs, rfl⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
      exact Or.inr ⟨p, hp, rfl, key p hp rfl⟩
  rcases band hx hex with ⟨q, p₁, p₂, t₁, t₂, hs, rfl⟩ | ⟨p, hp, rfl, hpe⟩
  · rw [node hs rfl hex hy hey]
  rcases band hy hey with ⟨q, p₁, p₂, t₁, t₂, hs, rfl⟩ | ⟨p', hp', rfl, hpe'⟩
  · rw [node hs rfl hey hx hex]
  rw [hF.bands.eq_of_mem hp hp' (by rcases hpe with rfl | rfl <;> tauto)]

/-- **The thresholds after twisting the positive classes of a frame.** The word fixes the chart
and the points compatible with the positive classes. On the face of the positive list every class
keeps its value, a node whose class is in the list gets the thresholds, a band whose class is in
it has no positive entry at its first edge, and the entries at the edges without shear of the
list do not change. -/
theorem IsFrame.exists_twisted (hf : f ∈ goodLaurent (aAtlas Γ)) {w : List E} {P : LPoly E}
    (hP : evalLP (aAtlas Γ w) P = f) {L : List (E × E)} {T : List (Tree E)}
    {N : (E → ℤ) → Prop} (hF : IsFrame (flips Γ w) L T N)
    (hcomp : ∀ x ∈ classes L T, ∀ y ∈ classes L T, Compatible (flips Γ w) x y)
    (hleg : ∀ x ∈ classes L T, (∃ l M, OneLeg (flips Γ w) x l M) ∧
      HasNonnegCorners (flips Γ w) x ∧
      ∀ z : E → ℤ, (∀ e, x e = 0 → z e = 0) → shear (flips Γ w) z = 0 → z = 0)
    {A : List (E → ℤ)} (hA : ∀ x ∈ A, x ∈ classes L T) (hpos : IsPositiveList P.coeff.support A) :
    ∃ (u : List E) (φ : (E → ℤ) → E → ℤ), flips (flips Γ w) u = flips Γ w ∧
      (∀ x, (∀ y ∈ A, Compatible (flips Γ w) y x) → tropAChart (flips Γ w) x u = x) ∧
      ∀ R : LPoly E, evalLP (aAtlas Γ (w ++ u)) R = f →
        face R.coeff.support A = (face P.coeff.support A).image φ ∧
        ∀ m ∈ face P.coeff.support A,
          (∀ x ∈ classes L T, pairing x (φ m) = pairing x m) ∧
          (∀ e, (∀ x ∈ A, shear (flips Γ w) x e = 0) → φ m e = m e) ∧
          (∀ (q x y : E × Bool) (tx ty : Branch E), (q, Branch.node x y tx ty) ∈ parts T →
            (Branch.node x y tx ty).vec ∈ A →
              0 ≤ φ m x.1 ∧ φ m y.1 + pairing ty.vec (φ m) ≤ 0) ∧
          ∀ p ∈ L, bandClass p.1 p.2 ∈ A → φ m p.1 ≤ 0 := by
  obtain ⟨u, φ, hfl, hfix, hR⟩ := exists_twists hf (flips Γ w) (A := A)
    (fun x hx y hy => hcomp x (hA x hx) y (hA y hy)) (fun x hx => hleg x (hA x hx))
    (fun x hx y hy e => hF.shear_eq_of_common (hA x hx) (hA y hy))
    (∑ n ∈ face P.coeff.support A, ((classes L T).map fun x => (pairing x n).natAbs).sum)
    A (fun _ h => h) w P rfl hP (pos_of_isPositiveList hpos)
  refine ⟨u, φ, hfl, hfix, fun R hRf => ⟨(hR R hRf).1, fun m hm => ?_⟩⟩
  obtain ⟨hb, he⟩ := (hR R hRf).2 m hm
  have hval : ∀ x ∈ classes L T, pairing x (φ m) = pairing x m := fun x hx =>
    hb x fun y hy => hcomp y (hA y hy) x hx
  refine ⟨hval, fun e h => (he e).1 h, fun q x y tx ty hs hvec => ?_, fun p hp hvec => ?_⟩
  · obtain ⟨ht, ⟨-, otx, oty⟩, -⟩ := hF.part hs
    have hmem : ty.vec ∈ classes L T := List.mem_append_left _ (List.mem_map.2 ⟨_,
      (IsFrame.mem_parts_children (fun c hc => ⟨(hF.tree c hc).2.2.2.1, (hF.tree c hc).2.2.2.2.1⟩)
        hs otx oty).2, rfl⟩)
    have hne : x.1 ≠ y.1 := fun h => by
      obtain ⟨l, M, hl⟩ := (hleg _ (hA _ hvec)).1
      have h1 := hl.shear_self
      rw [shear_vec ht, tie, h, sub_self, smul_zero, Pi.zero_apply] at h1
      exact hl.pos.ne h1
    have hx : 0 < shear (flips Γ w) (Branch.node x y tx ty).vec x.1 := by
      rw [shear_vec ht, tie]
      simp [hne]
    have hy : shear (flips Γ w) (Branch.node x y tx ty).vec y.1 < 0 := by
      rw [shear_vec ht, tie]
      simp [hne.symm]
    have h1 := (he x.1).2.1 _ hvec hx
    have h2 := (he y.1).2.2 _ hvec hy
    have h3 := hval _ hmem
    have h4 := List.le_sum_of_mem (List.mem_map_of_mem
      (f := fun x => (pairing x m).natAbs) hmem)
    have h5 := Finset.single_le_sum
      (f := fun n => ((classes L T).map fun x => (pairing x n).natAbs).sum)
      (fun _ _ => Nat.zero_le _) hm
    omega
  · have hband := hF.bands.2 p hp
    have hneg : shear (flips Γ w) (bandClass p.1 p.2) p.1 < 0 := by
      rw [(hband.shear_eq _).2, pairing_beforeEnds]
      simp [bandClass, hband.ne.symm, hband.leg_ne]
    have := (he p.1).2.2 _ hvec hneg
    omega

end ConjectureProofs.FGDuality.Cut
