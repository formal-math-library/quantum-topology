/-
A planar surface tubed at one strand, with all strands but that one and another filled.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.TubeTurn
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Genus0.LastStep

/-!
# Two strands of a planar surface

With all strands but `i` and `j` filled, the group of a planar surface is free on loops `u`, `u'`
along the ends of the strand `i` and `c` along an end of the strand `j`, and `c * u * u'` goes
along its other end.  As the tubed surface is orientable, the loop over the tube at `j` takes one
end to the other with their orientations, so its group has the relator `u * u' * ⁅c, t⁆`.

## Main results

* `CyclicSurgery.prod_ofFn_three`
* `CyclicSurgery.Split.exists_planarGenerators`
-/

open Set Function Topology FundamentalGroup Surface
open Manifold3.CyclicSurgery
open scoped commutatorElement

noncomputable section

namespace CyclicSurgery

/-- A product of which all factors but the first and two later ones are trivial. -/
theorem prod_ofFn_three {G : Type*} [Monoid G] {m : ℕ} (f : Fin m → G) {a b c : Fin m}
    (ha : (a : ℕ) = 0) (hab : a < b) (hbc : b < c)
    (hf : ∀ k, k ≠ a → k ≠ b → k ≠ c → f k = 1) :
    (List.ofFn f).prod = f a * f b * f c := by
  have key1 : ∀ {n : ℕ} (g : Fin n → G) (p : Fin n), (∀ k, k ≠ p → g k = 1) →
      (List.ofFn g).prod = g p := by
    intro n
    induction n with
    | zero => exact fun g p => p.elim0
    | succ n ih =>
      intro g p hg
      rw [List.ofFn_succ, List.prod_cons]
      induction p using Fin.cases with
      | zero =>
        rw [List.prod_eq_one, mul_one]
        intro x hx
        obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
        exact hg _ (Fin.succ_ne_zero k)
      | succ p =>
        rw [hg 0 (Fin.succ_ne_zero p).symm, one_mul, ih (fun k => g k.succ) p
          fun k hk => hg _ fun h => hk (Fin.succ_injective _ h)]
  have key2 : ∀ {n : ℕ} (g : Fin n → G) (p q : Fin n), p < q →
      (∀ k, k ≠ p → k ≠ q → g k = 1) → (List.ofFn g).prod = g p * g q := by
    intro n
    induction n with
    | zero => exact fun g p => p.elim0
    | succ n ih =>
      intro g p q hpq hg
      rw [List.ofFn_succ, List.prod_cons]
      induction q using Fin.cases with
      | zero => exact absurd hpq (Fin.not_lt_zero p)
      | succ q =>
        induction p using Fin.cases with
        | zero => rw [key1 (fun k => g k.succ) q fun k hk =>
            hg _ (Fin.succ_ne_zero k) fun h => hk (Fin.succ_injective _ h)]
        | succ p =>
          rw [hg 0 (Fin.succ_ne_zero p).symm (Fin.succ_ne_zero q).symm, one_mul,
            ih (fun k => g k.succ) p q (Fin.succ_lt_succ_iff.1 hpq) fun k hkp hkq =>
              hg _ (fun h => hkp (Fin.succ_injective _ h))
                fun h => hkq (Fin.succ_injective _ h)]
  cases m with
  | zero => exact a.elim0
  | succ n =>
    obtain rfl : a = 0 := Fin.ext ha
    rw [List.ofFn_succ, List.prod_cons, mul_assoc]
    obtain ⟨b, rfl⟩ := Fin.eq_succ_of_ne_zero (hab.ne' : b ≠ 0)
    obtain ⟨c, rfl⟩ := Fin.eq_succ_of_ne_zero ((hab.trans hbc).ne' : c ≠ 0)
    rw [key2 (fun k => f k.succ) b c (Fin.succ_lt_succ_iff.1 hbc) fun k hkb hkc =>
      hf _ (Fin.succ_ne_zero k) (fun h => hkb (Fin.succ_injective _ h))
        fun h => hkc (Fin.succ_injective _ h)]

namespace Split

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] (S : Split M)
  (hor : Canon.IsOrientableManifold 3 M) (hbd : range S.torus = TopManifold.boundary 3 M)
  (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
  [PathConnectedSpace S.surface] (x₀ : S.surface)
  (hplanar : Surface.IsOfType S.surface 0 (2 * S.num) 0)

include hor hbd hflat hplanar in
/-- **Two strands of a planar surface.**  `θ` takes `inl 0`, `inl 1` to loops along the ends of
the strand `i` and `inr ()` to one along the lower end of `j`; `t` runs once over the tube at
`j`. -/
theorem exists_planarGenerators {i j : ℕ} (hi : i < S.num) (hj : j < S.num) (hij : i ≠ j) :
    let K₂ := S.circleKernel x₀ (filledCircles (((Finset.range S.num).erase i).erase j))
    let K₁ := S.circleKernel x₀ (filledCircles ((Finset.range S.num).erase i))
    let I := FundamentalGroup.map (S.intoTubed (2 * j + 1)) x₀
    ∃ θ : FreeGroup (Fin 2 ⊕ Unit) →* FundamentalGroup S.surface x₀,
      K₂.comap θ = ⊥ ∧ θ.range ⊔ K₂ = ⊤ ∧
      (∀ x, ∃ k ∈ filledCircles {i}, ∃ δ : ℤˣ,
        RepresentsLoop (θ (FreeGroup.of (Sum.inl x)) ^ (δ : ℤ)) (S.surfaceCircle k)) ∧
      (∃ δ : ℤˣ, RepresentsLoop (θ (FreeGroup.of (Sum.inr ())) ^ (δ : ℤ))
        (S.surfaceCircle (2 * j + 1))) ∧
      (∀ n : ℤ, θ (FreeGroup.of (Sum.inl 0)) ^ n ∈ K₁ → n = 0) ∧
      Subgroup.zpowers (θ (FreeGroup.of (Sum.inl 0))) ⊔ K₁ = ⊤ ∧
      ∃ t, I.range ⊔ Subgroup.zpowers t = ⊤ ∧
        I (θ (FreeGroup.of (Sum.inl 0) * FreeGroup.of (Sum.inl 1))) *
            ⁅I (θ (FreeGroup.of (Sum.inr ()))), t⁆ ∈
          S.circleKernel (S.intoTubed (2 * j + 1) x₀)
            (filledCircles (((Finset.range S.num).erase i).erase j)) := by
  intro K₂ K₁ I
  have hsurf : IsPathConnected S.surface := isPathConnected_iff_pathConnectedSpace.2 ‹_›
  obtain ⟨g, hg, hb⟩ := S.exists_isOfType_surface hor hbd hsurf hflat
  obtain rfl : g = 0 := hg.genus_unique hplanar
  obtain ⟨m, hm⟩ : ∃ m, 2 * S.num = m + 1 := ⟨2 * S.num - 1, by omega⟩
  have hm0 : 0 < m := by omega
  let l := 2 * j + 1
  obtain ⟨Φ, hΦ⟩ := S.exists_pairBasis (l := l) hg hb hm x₀
  set idx : Fin (m + 1) → ℕ := fun u => l + 2 * S.num - (u : ℕ) with hidx
  have hidxinj : ∀ u v, idx u ≡ idx v [MOD 2 * S.num] → u = v := fun u v h => by
    have hu := u.2
    have hv := v.2
    simp only [hidx, Nat.modEq_iff_dvd] at h
    push_cast [show (u : ℕ) ≤ l + 2 * S.num by omega,
      show (v : ℕ) ≤ l + 2 * S.num by omega] at h
    obtain ⟨d, hd⟩ := h
    rcases lt_trichotomy d 0 with hd0 | rfl | hd0
    · exfalso; nlinarith
    · exact Fin.ext (by omega)
    · exfalso; nlinarith
  -- the indices of the ends of the strand `i`
  have hfree : ∀ {p q : ℕ} (k : ℕ), (p = 1 ∨ p = 2) → (q = 1 ∨ q = 2) →
      k ≡ 2 * i + p [MOD 2 * S.num] → ¬ k ≡ 2 * j + q [MOD 2 * S.num] := fun k hp hq h h' =>
    hij ((filledCircles_modEq hi hj hp hq).1 (h.symm.trans h')).1
  have hend : ∀ {p : ℕ}, (p = 1 ∨ p = 2) → ∃ k : Fin m, (k : ℕ) ≠ 0 ∧
      2 * i + p ≡ idx k.castSucc [MOD 2 * S.num] := fun {p} hp => by
    obtain ⟨u, hu⟩ := S.exists_index (l := l) hm (2 * i + p)
    have hlast : u ≠ Fin.last m := fun h =>
      hfree _ hp (Or.inr rfl) hu.symm ((S.index_cases hm u).2.2 h)
    obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 hlast
    exact ⟨k, fun h => hfree _ hp (Or.inl rfl) hu.symm
      ((S.index_cases (l := l) hm k.castSucc).1.2 (Fin.ext h)), hu⟩
  obtain ⟨ka, kb, hka, hab, hmem, hcov⟩ : ∃ ka kb : Fin m, (ka : ℕ) ≠ 0 ∧ ka < kb ∧
      (∀ x ∈ ({ka, kb} : Set (Fin m)), ∃ k ∈ filledCircles {i},
        k ≡ idx x.castSucc [MOD 2 * S.num]) ∧
      ∀ k ∈ filledCircles {i}, k ≡ idx ka.castSucc [MOD 2 * S.num] ∨
        k ≡ idx kb.castSucc [MOD 2 * S.num] := by
    obtain ⟨k₁, hk₁, h₁⟩ := hend (Or.inl rfl)
    obtain ⟨k₂, hk₂, h₂⟩ := hend (Or.inr rfl)
    have hne : k₁ ≠ k₂ := fun h => by
      simpa using ((filledCircles_modEq hi hi (Or.inl rfl) (Or.inr rfl)).1
        (h₁.trans (h ▸ h₂.symm))).2
    have hF : ∀ {q : ℕ}, (q = 1 ∨ q = 2) → 2 * i + q ∈ filledCircles {i} := fun hq =>
      ⟨i, Finset.mem_singleton_self i, hq.imp (fun h => by rw [h]) fun h => by rw [h]⟩
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨k₁, k₂, hk₁, h, ?_, ?_⟩
      · rintro x (rfl | rfl)
        exacts [⟨_, hF (Or.inl rfl), h₁⟩, ⟨_, hF (Or.inr rfl), h₂⟩]
      · rintro k ⟨i', hi', rfl | rfl⟩ <;> obtain rfl := Finset.mem_singleton.1 hi'
        exacts [Or.inl h₁, Or.inr h₂]
    · refine ⟨k₂, k₁, hk₂, h, ?_, ?_⟩
      · rintro x (rfl | rfl)
        exacts [⟨_, hF (Or.inr rfl), h₂⟩, ⟨_, hF (Or.inl rfl), h₁⟩]
      · rintro k ⟨i', hi', rfl | rfl⟩ <;> obtain rfl := Finset.mem_singleton.1 hi'
        exacts [Or.inr h₁, Or.inl h₂]
  set c₀ : Fin m := ⟨0, hm0⟩ with hc₀
  have hca : c₀ < ka := Nat.pos_of_ne_zero hka
  have hidx0 : idx c₀.castSucc ≡ l [MOD 2 * S.num] := (S.index_cases hm _).1.2 rfl
  have hidxm : idx (Fin.last m) ≡ l + 1 [MOD 2 * S.num] := (S.index_cases hm _).2.2 rfl
  -- what the filled strands kill
  have hkill : ∀ u, (∃ k ∈ filledCircles (((Finset.range S.num).erase i).erase j),
      k ≡ idx u [MOD 2 * S.num]) ↔
      u ≠ Fin.last m ∧ u ≠ c₀.castSucc ∧ u ≠ ka.castSucc ∧ u ≠ kb.castSucc := fun u => by
    constructor
    · rintro ⟨k, ⟨i', hi', hk⟩, hku⟩
      obtain ⟨hj', hi'⟩ := Finset.mem_erase.1 hi'
      obtain ⟨hii, hr⟩ := Finset.mem_erase.1 hi'
      have hne : ∀ {p i'' q : ℕ}, i'' < S.num → i' ≠ i'' → (p = 1 ∨ p = 2) → (q = 1 ∨ q = 2) →
          k = 2 * i' + p → ¬ k ≡ 2 * i'' + q [MOD 2 * S.num] := fun hlt hne hp hq hkp h =>
        hne ((filledCircles_modEq (Finset.mem_range.1 hr) hlt hp hq).1 (hkp ▸ h)).1
      have hj0 : ∀ {q}, (q = 1 ∨ q = 2) → ¬ k ≡ 2 * j + q [MOD 2 * S.num] := fun hq =>
        hk.elim (hne hj hj' (Or.inl rfl) hq) (hne hj hj' (Or.inr rfl) hq)
      have hi0 : ∀ k' ∈ filledCircles {i}, ¬ k ≡ k' [MOD 2 * S.num] := by
        rintro k' ⟨i'', hi'', rfl | rfl⟩ <;> obtain rfl := Finset.mem_singleton.1 hi''
        · exact hk.elim (hne hi hii (Or.inl rfl) (Or.inl rfl))
            (hne hi hii (Or.inr rfl) (Or.inl rfl))
        · exact hk.elim (hne hi hii (Or.inl rfl) (Or.inr rfl))
            (hne hi hii (Or.inr rfl) (Or.inr rfl))
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
      · exact hj0 (Or.inr rfl) (hku.trans hidxm)
      · exact hj0 (Or.inl rfl) (hku.trans hidx0)
      · obtain ⟨k', hk', h'⟩ := hmem ka (Or.inl rfl)
        exact hi0 k' hk' (hku.trans h'.symm)
      · obtain ⟨k', hk', h'⟩ := hmem kb (Or.inr rfl)
        exact hi0 k' hk' (hku.trans h'.symm)
    · rintro ⟨hm', h0', ha', hb'⟩
      obtain ⟨k, ⟨i', hi', hk⟩, hku⟩ := exists_filledCircles_modEq S.num_pos (idx u)
      refine ⟨k, ⟨i', Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, hi'⟩⟩, hk⟩, hku.symm⟩
      · rintro rfl
        rcases hk with rfl | rfl
        · exact h0' (hidxinj _ _ (hku.trans hidx0.symm))
        · exact hm' (hidxinj _ _ (hku.trans hidxm.symm))
      · rintro rfl
        rcases hcov k ⟨i', Finset.mem_singleton_self i', hk⟩ with h | h
        · exact ha' (hidxinj _ _ (hku.trans h))
        · exact hb' (hidxinj _ _ (hku.trans h))
  -- the basis and its retraction
  let θ' : FreeGroup (Fin 2 ⊕ Unit) →* FreeGroup ((Fin 0 ⊕ Fin 0) ⊕ Fin m) :=
    FreeGroup.lift (Sum.elim ![FreeGroup.of (Sum.inr ka), FreeGroup.of (Sum.inr kb)]
      fun _ => FreeGroup.of (Sum.inr c₀))
  let θ : FreeGroup (Fin 2 ⊕ Unit) →* FundamentalGroup S.surface x₀ :=
    Φ.symm.toMonoidHom.comp θ'
  let ψ : FreeGroup ((Fin 0 ⊕ Fin 0) ⊕ Fin m) →* FreeGroup (Fin 2 ⊕ Unit) :=
    FreeGroup.lift (Sum.elim (fun a => a.elim Fin.elim0 Fin.elim0) fun k =>
      if k = c₀ then FreeGroup.of (Sum.inr ()) else if k = ka then FreeGroup.of (Sum.inl 0)
      else if k = kb then FreeGroup.of (Sum.inl 1) else 1)
  have hψθ : ∀ w, ψ (θ' w) = w := DFunLike.congr_fun (show ψ.comp θ' = MonoidHom.id _ from
    FreeGroup.ext_hom _ _ fun x => by
      rcases x with x | x
      · fin_cases x <;> simp [ψ, θ', hca.ne', (hca.trans hab).ne', hab.ne']
      · simp [ψ, θ'])
  have hψlast : ψ (peripheralWord 0 m (Fin.last m)) =
      (FreeGroup.of (Sum.inr ()) * FreeGroup.of (Sum.inl 0) * FreeGroup.of (Sum.inl 1))⁻¹ := by
    rw [peripheralWord_last, map_inv, map_mul, map_list_prod, List.map_ofFn,
      show surfaceRelator 0 = 1 by simp [surfaceRelator], map_one, map_one, one_mul,
      prod_ofFn_three _ (a := c₀) (b := ka) (c := kb) rfl hca hab fun k h0 ha hb => by
        simp [ψ, h0, ha, hb]]
    simp [ψ, hca.ne', (hca.trans hab).ne', hab.ne']
  have hψK : K₂ ≤ (ψ.comp Φ.toMonoidHom).ker :=
    S.circleKernel_le_of_words hm hΦ ψ fun u hu => by
      obtain ⟨hm', h0', ha', hb'⟩ := (hkill u).1 hu
      obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 hm'
      simp [ψ, show k ≠ c₀ from fun h => h0' (h ▸ rfl), show k ≠ ka from fun h => ha' (h ▸ rfl),
        show k ≠ kb from fun h => hb' (h ▸ rfl)]
  have hbot : K₂.comap θ = ⊥ := (Subgroup.eq_bot_iff_forall _).2 fun w hw => by
    rw [← hψθ w]
    simpa [θ] using MonoidHom.mem_ker.1 (hψK hw)
  -- the circles
  have hrep : ∀ u, ∃ δ : ℤˣ, RepresentsLoop (Φ.symm (peripheralWord 0 m u) ^ (δ : ℤ))
      (S.surfaceCircle (idx u)) := fun u => by
    obtain ⟨δ, y, hy, hΦy⟩ := hΦ u
    exact ⟨δ, by rwa [← map_zpow, ← hΦy, Φ.symm_apply_apply]⟩
  have hcong : ∀ {k k' : ℕ}, k ≡ k' [MOD 2 * S.num] → S.surfaceCircle k = S.surfaceCircle k' :=
    fun h => S.eq_surfaceCircle (fun _ => rfl) (S.circle_eq_of_modEq h)
  have hquot : ∀ w, (θ (ψ w))⁻¹ * Φ.symm w ∈ K₂ := fun w => by
    refine QuotientGroup.eq.1 (DFunLike.congr_fun (show
      (QuotientGroup.mk' K₂).comp (θ.comp ψ) = (QuotientGroup.mk' K₂).comp Φ.symm.toMonoidHom from
        FreeGroup.ext_hom _ _ fun a => ?_) w)
    rcases a with a | k
    · exact a.elim (fun a => a.elim0) fun a => a.elim0
    · by_cases h0 : k = c₀
      · subst h0; simp [θ, θ', ψ]
      by_cases ha : k = ka
      · subst ha; simp [θ, θ', ψ, h0]
      by_cases hb : k = kb
      · subst hb; simp [θ, θ', ψ, h0, ha]
      obtain ⟨δ, hδ⟩ := hrep k.castSucc
      obtain ⟨k', hk', hkk⟩ := (hkill k.castSucc).2 ⟨(Fin.castSucc_lt_last k).ne,
        fun h => h0 (Fin.castSucc_injective _ h), fun h => ha (Fin.castSucc_injective _ h),
        fun h => hb (Fin.castSucc_injective _ h)⟩
      have h := S.mem_circleKernel_of_representsLoop hk' (S.surfaceCircle k') (fun _ => rfl)
        (show RepresentsLoop _ (S.surfaceCircle k') from hcong hkk ▸ hδ)
      rw [peripheralWord_castSucc] at h
      have h' := zpow_mem h (δ : ℤ)
      rw [← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one] at h'
      show (θ (ψ _) : _ ⧸ K₂) = Φ.symm _
      rw [show ψ (FreeGroup.of (Sum.inr k)) = 1 by simp [ψ, h0, ha, hb], map_one]
      exact ((QuotientGroup.eq_one_iff _).2 h').symm
  have htop : θ.range ⊔ K₂ = ⊤ := eq_top_iff.2 fun y _ => by
    rw [← mul_inv_cancel_left (θ (ψ (Φ y))) y]
    exact mul_mem (Subgroup.mem_sup_left ⟨_, rfl⟩)
      (Subgroup.mem_sup_right (by simpa using hquot (Φ y)))
  have hu : ∀ x, ∃ k ∈ filledCircles {i}, ∃ δ : ℤˣ,
      RepresentsLoop (θ (FreeGroup.of (Sum.inl x)) ^ (δ : ℤ)) (S.surfaceCircle k) := fun x => by
    obtain ⟨k, hk, hku⟩ := hmem (![ka, kb] x) (by fin_cases x <;> simp)
    obtain ⟨δ, hδ⟩ := hrep (![ka, kb] x).castSucc
    rw [peripheralWord_castSucc] at hδ
    refine ⟨k, hk, δ, hcong hku ▸ ?_⟩
    fin_cases x <;> simpa [θ, θ'] using hδ
  obtain ⟨δ₀, hδ₀⟩ := hrep c₀.castSucc
  rw [hcong hidx0, peripheralWord_castSucc] at hδ₀
  have hc : RepresentsLoop (θ (FreeGroup.of (Sum.inr ())) ^ (δ₀ : ℤ)) (S.surfaceCircle l) := by
    simpa [θ, θ'] using hδ₀
  obtain ⟨δm, hδm⟩ := hrep (Fin.last m)
  rw [hcong hidxm] at hδm
  set P : FreeGroup (Fin 2 ⊕ Unit) :=
    FreeGroup.of (Sum.inr ()) * FreeGroup.of (Sum.inl 0) * FreeGroup.of (Sum.inl 1)
  have hlast : θ P⁻¹ ^ (δm : ℤ) * (Φ.symm (peripheralWord 0 m (Fin.last m)) ^ (δm : ℤ))⁻¹ ∈ K₂ :=
    by
    have h := hquot (peripheralWord 0 m (Fin.last m) ^ (δm : ℤ))
    rw [map_zpow, hψlast, map_zpow, map_zpow] at h
    have h' := inv_mem (Subgroup.Normal.conj_mem inferInstance _ h (θ P⁻¹ ^ (δm : ℤ)))
    convert h' using 1
    group
  -- one strand more
  have hK₂₁ : K₂ ≤ K₁ := S.circleKernel_mono x₀ fun k ⟨i', hi', hk⟩ =>
    ⟨i', Finset.mem_of_mem_erase hi', hk⟩
  have hj₁ : j ∈ (Finset.range S.num).erase i :=
    Finset.mem_erase.2 ⟨hij.symm, Finset.mem_range.2 hj⟩
  have hc₁ : θ (FreeGroup.of (Sum.inr ())) ∈ K₁ := by
    have h := zpow_mem (S.mem_circleKernel_of_representsLoop
      (L := filledCircles ((Finset.range S.num).erase i)) ⟨j, hj₁, Or.inl rfl⟩
      (S.surfaceCircle l) (fun _ => rfl) hc) (δ₀ : ℤ)
    rwa [← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one] at h
  have hP₁ : θ P ∈ K₁ := by
    have h := mul_mem (hK₂₁ hlast) (S.mem_circleKernel_of_representsLoop
      (L := filledCircles ((Finset.range S.num).erase i)) (l := l + 1) ⟨j, hj₁, Or.inr rfl⟩
      (S.surfaceCircle (l + 1)) (fun _ => rfl) hδm)
    rw [inv_mul_cancel_right] at h
    have h' := zpow_mem h (δm : ℤ)
    rw [← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one, map_inv] at h'
    exact inv_mem_iff.1 h'
  have hgen : Subgroup.zpowers (θ (FreeGroup.of (Sum.inl 0))) ⊔ K₁ = ⊤ := by
    refine eq_top_iff.2 (htop.ge.trans (sup_le ?_ (hK₂₁.trans le_sup_right)))
    rw [MonoidHom.range_eq_map, ← FreeGroup.closure_range_of, MonoidHom.map_closure,
      Subgroup.closure_le]
    rintro _ ⟨_, ⟨x | x, rfl⟩, rfl⟩
    · fin_cases x
      · exact Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
      · show θ (FreeGroup.of (Sum.inl 1)) ∈ _
        rw [show θ (FreeGroup.of (Sum.inl 1)) = (θ (FreeGroup.of (Sum.inl 0)))⁻¹ *
            ((θ (FreeGroup.of (Sum.inr ())))⁻¹ * θ P) by simp only [P, map_mul]; group]
        exact mul_mem (Subgroup.mem_sup_left (inv_mem (Subgroup.mem_zpowers _)))
          (Subgroup.mem_sup_right (mul_mem (inv_mem hc₁) hP₁))
    · exact Subgroup.mem_sup_right hc₁
  have htor : ∀ n : ℤ, θ (FreeGroup.of (Sum.inl 0)) ^ n ∈ K₁ → n = 0 := fun n hn => by
    let χ : FreeGroup (Fin 2 ⊕ Unit) →* Multiplicative ℤ :=
      FreeGroup.lift (Sum.elim ![.ofAdd 1, .ofAdd (-1)] 1)
    have hle : K₁ ≤ ((χ.comp ψ).comp Φ.toMonoidHom).ker :=
      S.circleKernel_le_of_words hm hΦ _ fun u hu => by
        rw [MonoidHom.comp_apply]
        by_cases hm' : u = Fin.last m
        · subst hm'
          rw [hψlast]
          simp [χ, P]
        obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 hm'
        have hne : k ≠ ka ∧ k ≠ kb := by
          obtain ⟨k', ⟨i', hi', hk'⟩, hku⟩ := hu
          obtain ⟨hii, hr⟩ := Finset.mem_erase.1 hi'
          refine ⟨?_, ?_⟩ <;> rintro rfl
          · obtain ⟨k'', ⟨i'', hi'', hk''⟩, h''⟩ := hmem _ (Or.inl rfl)
            obtain rfl := Finset.mem_singleton.1 hi''
            rcases hk' with rfl | rfl <;> rcases hk'' with rfl | rfl <;>
              exact hii ((filledCircles_modEq (Finset.mem_range.1 hr) hi (by simp) (by simp)).1
                (hku.trans h''.symm)).1
          · obtain ⟨k'', ⟨i'', hi'', hk''⟩, h''⟩ := hmem _ (Or.inr rfl)
            obtain rfl := Finset.mem_singleton.1 hi''
            rcases hk' with rfl | rfl <;> rcases hk'' with rfl | rfl <;>
              exact hii ((filledCircles_modEq (Finset.mem_range.1 hr) hi (by simp) (by simp)).1
                (hku.trans h''.symm)).1
        by_cases h0 : k = c₀ <;> simp [ψ, χ, h0, hne.1, hne.2]
    simpa [θ, hψθ, χ, ← ofAdd_zsmul] using MonoidHom.mem_ker.1 (hle hn)
  refine ⟨θ, hbot, htop, hu, ⟨δ₀, hc⟩, htor, hgen, ?_⟩
  -- once over the tube
  obtain ⟨a, a', τ, ha, ha', hτ, hτtop⟩ := S.exists_tube_turn hsurf l x₀
  obtain ⟨s, rfl⟩ := isConj_iff.1 (hc.isConj ha)
  obtain ⟨s', rfl⟩ := isConj_iff.1 (hδm.isConj ha')
  change τ * I _ * τ⁻¹ = I _ at hτ
  let K := S.circleKernel (S.intoTubed l x₀)
    (filledCircles (((Finset.range S.num).erase i).erase j))
  have hI₂ : ∀ y ∈ K₂, I y ∈ K := fun y hy =>
    S.map_circleKernel_le_of_subset (subset_union_left : S.surface ⊆ S.tubedAt l) x₀ _
      ⟨y, hy, rfl⟩
  let q := QuotientGroup.mk' K
  have hlastI : q (I (θ P)) ^ (-(δm : ℤ)) =
      q (I (Φ.symm (peripheralWord 0 m (Fin.last m)) ^ (δm : ℤ))) := by
    have h : q (I (θ P⁻¹ ^ (δm : ℤ))) =
        q (I (Φ.symm (peripheralWord 0 m (Fin.last m)) ^ (δm : ℤ))) :=
      mul_inv_eq_one.1 (by
        rw [← map_inv, ← map_inv, ← map_mul, ← map_mul]
        exact (QuotientGroup.eq_one_iff _).2 (hI₂ _ hlast))
    rwa [map_inv θ, inv_zpow', map_zpow I, map_zpow q] at h
  -- in the abelian group of the torus the exponents agree
  obtain ⟨hab0, -, htor0⟩ := S.exists_planar_tubed hor hbd hflat x₀ hplanar l
  set K₀ := S.circleKernel (S.intoTubed l x₀) (S.otherCircles l)
  have hsub : filledCircles (((Finset.range S.num).erase i).erase j) ⊆
      filledCircles ((Finset.range S.num).erase j) := fun k ⟨i', hi', hk⟩ =>
    ⟨i', by rw [Finset.erase_right_comm] at hi'; exact Finset.mem_of_mem_erase hi', hk⟩
  have hKK₀ : K ≤ K₀ := (S.circleKernel_mono _ hsub).trans (S.circleKernel_otherCircles _ hj).ge
  let q₀ := QuotientGroup.mk' K₀
  have hq₀ : ∀ y z : FundamentalGroup (S.tubedAt l) (S.intoTubed l x₀),
      q₀ y * q₀ z = q₀ z * q₀ y := fun y z => by
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).2 (hab0 y z)
  have hu₀ : ∀ x, q₀ (I (θ (FreeGroup.of (Sum.inl x)))) = 1 := fun x => by
    obtain ⟨k, ⟨i', hi', hk⟩, δ, hδ⟩ := hu x
    obtain rfl := Finset.mem_singleton.1 hi'
    have h := zpow_mem (S.mem_circleKernel_of_representsLoop
      (L := filledCircles ((Finset.range S.num).erase j))
      ⟨i', Finset.mem_erase.2 ⟨hij, Finset.mem_range.2 hi⟩, hk⟩
      (S.surfaceCircle k) (fun _ => rfl) hδ) (δ : ℤ)
    rw [← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one] at h
    refine (QuotientGroup.eq_one_iff _).2 ((S.circleKernel_otherCircles _ hj).ge ?_)
    exact S.map_circleKernel_le_of_subset (subset_union_left : S.surface ⊆ S.tubedAt l) x₀ _
      ⟨_, h, rfl⟩
  simp only [map_mul, map_inv] at hτ
  obtain rfl : δm = -δ₀ := by
    have hconj : ∀ y z, q₀ (y * z * y⁻¹) = q₀ z := fun y z => by
      rw [map_mul, map_mul, map_inv, hq₀ y, mul_inv_cancel_right]
    have h := congrArg q₀ hτ
    rw [hconj, hconj, hconj] at h
    have hlast₀ : q₀ (I (θ P)) ^ (-(δm : ℤ)) =
        q₀ (I (Φ.symm (peripheralWord 0 m (Fin.last m)) ^ (δm : ℤ))) := by
      have h' := congrArg (QuotientGroup.map K K₀ (MonoidHom.id _) hKK₀) hlastI
      rw [map_zpow] at h'
      exact h'
    rw [← hlast₀, map_zpow I, map_zpow q₀] at h
    simp only [P, map_mul, hu₀, mul_one] at h
    have h' : I (θ (FreeGroup.of (Sum.inr ())) ^ (δ₀ : ℤ)) ^ ((δ₀ : ℤ) * (δ₀ + δm)) ∈ K₀ := by
      refine (QuotientGroup.eq_one_iff _).1 ?_
      show q₀ _ = 1
      rw [map_zpow, map_zpow I, map_zpow q₀, ← zpow_mul, ← mul_assoc, ← Units.val_mul,
        Int.units_mul_self, Units.val_one, one_mul, zpow_add, ← h, ← zpow_add, neg_add_cancel,
        zpow_zero]
    have h'' := htor0 _ hc _ h'
    rcases Int.units_eq_one_or δ₀ with rfl | rfl <;>
      rcases Int.units_eq_one_or δm with rfl | rfl <;> simp at h'' ⊢
  set cc := q (I (θ (FreeGroup.of (Sum.inr ()))))
  set T' : _ ⧸ K := (q (I s))⁻¹ * q τ * q (I s')
  have hturn : T' * q (I (θ P)) * T'⁻¹ = cc := by
    have h := congrArg q hτ
    simp only [map_mul, map_inv] at h
    rw [← hlastI, map_zpow I, map_zpow q, Units.val_neg, neg_neg] at h
    have h' : (T' * q (I (θ P)) * T'⁻¹) ^ (δ₀ : ℤ) = cc ^ (δ₀ : ℤ) := by
      rw [conj_zpow]
      calc _ = (q (I s))⁻¹ * (q τ * (q (I s') * q (I (θ P)) ^ (δ₀ : ℤ) * (q (I s'))⁻¹) *
            (q τ)⁻¹) * q (I s) := by simp only [T']; group
        _ = _ := by rw [h]; group; rfl
    have h'' := congrArg (· ^ (δ₀ : ℤ)) h'
    rwa [← zpow_mul, ← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one,
      zpow_one] at h''
  have key : ∀ T c u v : FundamentalGroup (S.tubedAt l) (S.intoTubed l x₀) ⧸ K,
      T * (c * u * v) * T⁻¹ = c → u * v * ⁅c, (T * c)⁻¹⁆ = 1 := fun T c u v h => by
    have h' : T⁻¹ * c * T = c * u * v := calc
      _ = T⁻¹ * (T * (c * u * v) * T⁻¹) * T := by rw [h]
      _ = _ := by group
    rw [show u * v * ⁅c, (T * c)⁻¹⁆ = u * v * (T⁻¹ * c * T)⁻¹ * c by
      rw [commutatorElement_def]; group, h']
    group
  refine ⟨((I s)⁻¹ * τ * I s' * I (θ (FreeGroup.of (Sum.inr ()))))⁻¹, ?_,
    (QuotientGroup.eq_one_iff _).1 ?_⟩
  · refine eq_top_iff.2 (hτtop.ge.trans (sup_le le_sup_left (Subgroup.zpowers_le.2 ?_)))
    set H := I.range ⊔ Subgroup.zpowers ((I s)⁻¹ * τ * I s' * I (θ (FreeGroup.of (Sum.inr ()))))⁻¹
    have hI : ∀ y, I y ∈ H := fun y => Subgroup.mem_sup_left ⟨y, rfl⟩
    have ht : (I s)⁻¹ * τ * I s' * I (θ (FreeGroup.of (Sum.inr ()))) ∈ H :=
      inv_mem_iff.1 (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
    have := mul_mem (mul_mem (mul_mem (hI s) ht) (inv_mem (hI (θ (FreeGroup.of (Sum.inr ()))))))
      (inv_mem (hI s'))
    convert this using 1
    group
  · show q _ = 1
    simp only [P, map_mul] at hturn
    rw [map_mul, map_commutatorElement, map_inv]
    simp only [map_mul, map_inv]
    exact key T' cc _ _ hturn

end Split

end CyclicSurgery

end
