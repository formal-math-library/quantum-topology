/-
Broken limits of curves with multiplicities.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Currents
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CylinderWeight
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Ends
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Levels
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Regular
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Subsequences

/-!
# Broken limits

A sequence of curves with multiplicities in the symplectisation of a closed contact manifold with
nondegenerate Reeb orbits, which have local limits and bounded energy and tend to orbit sets far up
and far down, has a subsequence that converges to a broken current.

## Main results

* `EmbeddedContact.exists_forall_eventually_eq`: discs that see the multiplicities of cylinders.
* `EmbeddedContact.exists_isBrokenLimit`: broken limits exist.
* `EmbeddedContact.IsNondegenerateBelow.exists_isBrokenLimit`: the same if only the short orbits are
  nondegenerate.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Manifold3 FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {o : Manifold.Orientation (𝓡 3) M} {m : ℝ × M → ℕ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- `IsHolomorphicMap.raise` in every universe. -/
private theorem isHolomorphicMap_raise_aux {U : Set ℂ} {φ : ℂ → ℝ × M}
    (h : IsHolomorphicMap X U φ) (s : ℝ) : IsHolomorphicMap X U fun z => raise s (φ z) := by
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (raise s : ℝ × M → ℝ × M) :=
    ((contDiff_id.add contDiff_const).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have h3 (z : ℂ) : pairDeriv (fun z => raise s (φ z)) z = pairDeriv φ z :=
    funext fun h => Prod.ext (DFunLike.congr_fun (heightDeriv_shift (planeMap ∅ φ) s z) h) rfl
  exact ⟨h2.comp_contMDiffOn h.1, fun z hz v => by
    have h1 (v : ℂ) : curveDeriv (planeMap ∅ fun z => raise s (φ z)) z v =
        curveDeriv (planeMap ∅ φ) z v := congrFun (h3 z) v
    rw [h1, h1]
    exact h.2 z hz v⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- `IsWeightedCurve.comp_raise` in every universe. -/
private theorem isWeightedCurve_comp_raise_aux (hm : IsWeightedCurve X univ m) (s : ℝ) :
    IsWeightedCurve X univ (m ∘ raise s) := fun p _ => by
  have hs (q : ℝ × M) : raise (-s) (raise s q) = q := Prod.ext (add_neg_cancel_right _ _) rfl
  have hs' (q : ℝ × M) : raise s (raise (-s) q) = q := Prod.ext (neg_add_cancel_right _ _) rfl
  have hr : Continuous fun p : ℝ × ℝ × M => raise p.1 p.2 :=
    (continuous_snd.fst.add continuous_fst).prodMk continuous_snd.snd
  obtain ⟨n, φ, k, h1, h2, h3, h4, h5⟩ := hm (raise s p) (mem_univ _)
  refine ⟨n, fun j z => raise (-s) (φ j z), k,
    fun j => ⟨(h1 j).1, ?_, isHolomorphicMap_raise_aux (h1 j).2.2 _⟩,
    (Function.LeftInverse.injective hs').comp_injOn h2,
    fun j z hz => ⟨fun h => (h3 j z hz).1 ?_, ?_⟩, fun U hU => ?_, h5⟩
  · exact (congrArg _ (h1 j).2.1).trans (hs p)
  · rw [← h, hs']
  · rw [Function.comp_apply, hs', (h3 j z hz).2]
  · filter_upwards [((hr.comp (Continuous.prodMk_right s)).tendsto p).eventually
      (h4 U hU)] with q hq hq0
    obtain ⟨j, z, hz, h7⟩ := hq hq0
    exact ⟨j, z, hz, (congrArg _ h7).trans (hs q)⟩

/-- Finitely many sequences that tend to infinity do so faster than some other one. -/
theorem exists_tendsto_sub {ι : Type*} [Finite ι] {f : ι → ℕ → ℝ}
    (hf : ∀ i, Tendsto (f i) atTop atTop) :
    ∃ B : ℕ → ℝ, Tendsto B atTop atTop ∧ ∀ i, Tendsto (fun n => f i n - B n) atTop atTop := by
  have := Fintype.ofFinite ι
  let g (n : ℕ) (o : Option ι) : ℝ := o.elim n fun i => f i n / 2
  have hg (o : Option ι) : Tendsto (fun n => g n o) atTop atTop := by
    cases o with
    | none => exact tendsto_natCast_atTop_atTop
    | some i => exact (hf i).atTop_div_const two_pos
  refine ⟨fun n => Finset.univ.inf' ⟨none, Finset.mem_univ _⟩ (g n), tendsto_atTop.2 fun b => ?_,
    fun i => tendsto_atTop_mono (fun n => ?_) (hg (some i))⟩
  · filter_upwards [eventually_all.2 fun o => (hg o).eventually_ge_atTop b] with n hn
    exact Finset.le_inf' _ _ fun o _ => hn o
  · have h := Finset.inf'_le (g n) (Finset.mem_univ (some i))
    change f i n / 2 ≤ _
    have h' : g n (some i) = f i n / 2 := rfl
    linarith

section Limits

variable [T2Space M] [CompactSpace M]

/-- **Discs across cylinders**: for finitely many closed orbits there are discs that see the
multiplicities of the cylinders over them. -/
theorem exists_forall_eventually_eq (hα : IsContactForm o α) (hX : IsTamedStructure α X) {L : ℝ}
    (hn : IsNondegenerateBelow α L) {F : Finset (Set M)} (hF : ∀ C ∈ F, C ∈ reebOrbits α) :
    ∃ (D : F → ℂ → ℝ × M) (s : F → ℤ), (∀ C, s C ≠ 0) ∧
      ∀ (Z : ℕ → Set (ℝ × M)) (c : ℕ → (ℂ → ℝ × M) → ℤ) (a : ℕ → ℝ) (q : Set M →₀ ℕ),
        (∀ n, IsDiscCount (Z n) (c n)) → q.support ⊆ F →
        TendstoCurve α X univ Z c a (cylinderWeight q) →
          ∀ᶠ n in atTop, ∀ C, c n (fun z => raise (a n) (D C z)) = s C * q C := by
  classical
  have h1 (C : Set M) (hC : C ∈ F) : ∃ K Φ, Ends.IsFibredChart α X 1 C K Φ ∧
      ∀ p : ℝ × ℝ × ℂ, ‖p.2.2‖ < 1 → ∀ C' ∈ F, C' ≠ C → (Φ p).2 ∉ C' := by
    have hU : IsOpen (⋃ C' ∈ F.erase C, C')ᶜ := (isOpen_compl_iff.2
      ((F.erase C).finite_toSet.isClosed_biUnion fun C' hC' =>
        (isCompact_of_mem_reebOrbits hα (hF C' (Finset.mem_of_mem_erase hC'))).isClosed))
    obtain ⟨K, Φ, h2, h3, -⟩ := Ends.exists_isFibredChart hX hα hn (hF C hC) 1 hU fun x hx h => by
      obtain ⟨C', hC', hx'⟩ := mem_iUnion₂.1 h
      exact Finset.ne_of_mem_erase hC'
        (eq_of_mem_reebOrbits hα (hF C' (Finset.mem_of_mem_erase hC')) (hF C hC) hx' hx)
    exact ⟨K, Φ, h2, fun p hp C' hC' hne h => h3 p hp
      (mem_iUnion₂.2 ⟨C', Finset.mem_erase.2 ⟨hne, hC'⟩, h⟩)⟩
  choose K Φ h2 h3 using fun C : F => h1 C C.2
  refine ⟨fun C z => Φ C (0, 0, (1 / 2 : ℝ) * z), fun C => intersectionSign α
    (fun z : ℂ => Φ C (z.re, z.im, 0)) (fun z : ℂ => Φ C (0, 0, (1 / 2 : ℝ) * z)) 0 0,
    fun C => (h2 C).intersectionSign_ne_zero hα, fun Z c a q hc hqF hZ => ?_⟩
  exact eventually_all.2 fun C => (h2 C).eventually_eq hα (fun C' hC' => hF C' (hqF hC'))
    (fun C' hC' hne p hp => h3 C p hp C' (hqF hC') hne) hc hZ

variable {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ}

/-- **Broken limits** of curves, if the short closed orbits are nondegenerate. -/
theorem IsNondegenerateBelow.exists_isBrokenLimit {L L' : ℝ} (hn : IsNondegenerateBelow α L')
    (hL' : L < L') (hα : IsContactForm o α) (hX : IsTamedStructure α X)
    (hc : ∀ n, IsDiscCount (Z n) (c n)) {e : ℕ → ℝ → ℝ} {p q : Set M →₀ ℕ} (hpL : action α p < L')
    (hL : ∀ n s, |e n s| ≤ L)
    (hmono : ∀ ε > 0, ∀ᶠ n in atTop, ∀ s t, s ≤ t → e n s ≤ e n t + ε)
    (hlim : ∀ (φ : ℕ → ℕ) (a : ℕ → ℝ), StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ w, IsWeightedCurve X univ w ∧ TendstoCurve α X univ (Z ∘ φ ∘ ψ) (c ∘ φ ∘ ψ) (a ∘ ψ) w)
    (he : ∀ (φ : ℕ → ℕ) (a : ℕ → ℝ) (w : ℝ × M → ℕ), StrictMono φ → IsWeightedCurve X univ w →
      TendstoCurve α X univ (Z ∘ φ) (c ∘ φ) a w →
      ((∀ b, Tendsto (fun n => e (φ n) (a n + b) - e (φ n) (a n)) atTop (𝓝 0)) →
        ∃ q, IsOrbitSet α q ∧ w = cylinderWeight q) ∧
      ∀ q, IsOrbitSet α q → w = cylinderWeight q →
        Tendsto (fun n => e (φ n) (a n)) atTop (𝓝 (action α q)))
    (hp : IsOrbitSet α p ∧ ∃ b₀ : ℕ → ℝ, ∀ b : ℕ → ℝ, (∀ n, b₀ n ≤ b n) →
      TendstoCurve α X univ Z c b (cylinderWeight p))
    (hq : IsOrbitSet α q ∧ ∃ b₀ : ℕ → ℝ, ∀ b : ℕ → ℝ, (∀ n, b n ≤ b₀ n) →
      TendstoCurve α X univ Z c b (cylinderWeight q)) :
    ∃ (φ : ℕ → ℕ) (k : ℕ) (a : ℕ → Fin k → ℝ) (𝒞 : Fin k → Set (ℝ × M) →₀ ℕ)
      (r : Fin (k + 1) → Set M →₀ ℕ), StrictMono φ ∧ r 0 = q ∧ r (Fin.last k) = p ∧
        IsBrokenLimit α X (Z ∘ φ) (c ∘ φ) a 𝒞 r ∧
          ∀ i, ∃ v, IsResolution α X (r i.succ) (r i.castSucc) (𝒞 i) v := by
  classical
  obtain ⟨hp, b₁, hb₁⟩ := hp
  obtain ⟨hq, b₀, hb₀⟩ := hq
  -- the line moves the multiplicities
  let _ : AddAction ℝ (ℝ × M → ℕ) :=
    { vadd s w := w ∘ raise s
      zero_vadd w := funext fun x => congrArg w (Prod.ext (add_zero x.1) rfl)
      add_vadd s t w := funext fun x => congrArg w (raise_raise t s x).symm }
  -- discs across the cylinders over the short orbits
  have hF := hn.finite_setOf_isReebOrbit hα (add_div_two_lt_right.2 hL')
  let F : Finset (Set M) := hF.toFinset ∪ (p.support ∪ q.support)
  have hFr (C : Set M) (hC : C ∈ F) : C ∈ reebOrbits α := by
    rcases Finset.mem_union.1 hC with h | h
    · obtain ⟨γ, T, hγ, -, rfl⟩ := hF.mem_toFinset.1 h
      exact ⟨γ, T, hγ, rfl⟩
    · exact (Finset.mem_union.1 h).elim (hp C) (hq C)
  obtain ⟨D, s, hs, hD⟩ := exists_forall_eventually_eq hα hX hn hFr
  let near (r : {r // IsOrbitSet α r}) (n : ℕ) (t : ℝ) : Prop :=
    r.1.support ⊆ F ∧ ∀ C : F, c n (fun z => raise t (D C z)) = s C * r.1 C
  have hnear {φ : ℕ → ℕ} {a : ℕ → ℝ} {r : {r // IsOrbitSet α r}} (hr : r.1.support ⊆ F)
      (h : TendstoCurve α X univ (Z ∘ φ) (c ∘ φ) a (cylinderWeight r.1)) :
      ∀ᶠ n in atTop, ∀ r', near r' (φ n) (a n) ↔ r' = r := by
    filter_upwards [hD _ _ a r.1 (fun n => hc (φ n)) hr h] with n h1 r'
    refine ⟨fun h2 => Subtype.ext (Finsupp.ext fun C => ?_), fun h2 => h2 ▸ ⟨hr, h1⟩⟩
    by_cases hC : C ∈ F
    · exact Nat.cast_injective (mul_left_cancel₀ (hs ⟨C, hC⟩)
        ((h2.2 ⟨C, hC⟩).symm.trans (h1 ⟨C, hC⟩)))
    · rw [Finsupp.notMem_support_iff.1 fun h => hC (hr h),
        Finsupp.notMem_support_iff.1 fun h => hC (h2.1 h)]
  have hend {r : Set M →₀ ℕ} (hr : IsOrbitSet α r) {φ : ℕ → ℕ} (hφ : StrictMono φ) {a : ℕ → ℝ}
      (hw : IsWeightedCurve X univ (cylinderWeight r))
      (h : TendstoCurve α X univ (Z ∘ φ) (c ∘ φ) a (cylinderWeight r)) : r.support ⊆ F := by
    have h1 : action α r ≤ L := le_of_tendsto ((he φ a _ hφ hw h).2 r hr rfl)
      (.of_forall fun n => (le_abs_self _).trans (hL _ _))
    intro C hC
    obtain ⟨γ, T, hγ, rfl⟩ := hr C hC
    refine Finset.mem_union_left _ (hF.mem_toFinset.2 ⟨γ, T, hγ, ?_, rfl⟩)
    linarith [sInf_period_eq hα hγ ▸ sInf_period_le_action (α := α) hC]
  -- far up and far down
  have hfar {r : Set M →₀ ℕ} (hr : IsOrbitSet α r) (hrF : r.support ⊆ F) {P : ℕ → ℝ → Prop}
      (hP : ∀ n, ∃ t, P n t) (h : ∀ b : ℕ → ℝ, (∀ n, P n (b n)) →
        TendstoCurve α X univ Z c b (cylinderWeight r)) :
      ∀ᶠ n in atTop, ∀ t, P n t → near ⟨r, hr⟩ n t := by
    have h1 (n : ℕ) : ∃ t, P n t ∧ (near ⟨r, hr⟩ n t → ∀ t, P n t → near ⟨r, hr⟩ n t) := by
      by_cases h2 : ∀ t, P n t → near ⟨r, hr⟩ n t
      · exact (hP n).imp fun t ht => ⟨ht, fun _ => h2⟩
      · push Not at h2
        exact h2.imp fun t ht => ⟨ht.1, fun h3 => (ht.2 h3).elim⟩
    choose b hb hb' using h1
    filter_upwards [hnear (φ := id) (r := ⟨r, hr⟩) hrF (h b hb)] with n hn
    exact hb' n ((hn _).2 rfl)
  obtain ⟨φ, k, a, w, r, hφ, hr0, hrk, hrA, hw, hsub, hbetween⟩ := exists_levels
    (Q := {r // IsOrbitSet α r}) (cyl := fun r => cylinderWeight r.1) (near := near)
    (lim := fun φ a w => IsWeightedCurve X univ w ∧ TendstoCurve α X univ (Z ∘ φ) (c ∘ φ) a w)
    (A := fun r => action α r.1) (p := ⟨p, hp⟩) (m := ⟨q, hq⟩)
    (fun φ a w h ψ hψ => ⟨h.1, h.2.comp hψ⟩)
    (fun φ a w h b s hb => ⟨isWeightedCurve_comp_raise_aux h.1 s,
      h.2.add (fun n => hc (φ n)) h.1.isClosed hb⟩)
    hlim (fun s r => rfl) hL hmono
    (fun φ a w hφ h h' =>
      let ⟨r, hr, h⟩ := (he φ a w hφ h.1 h.2).1 h'
      ⟨⟨r, hr⟩, h⟩)
    (fun φ a r hφ h => (he φ a _ hφ h.1 h.2).2 r.1 r.2 rfl)
    (((hn.finite_setOf_action_le hα hL').image (action α)).subset fun t ⟨⟨r, hr⟩, ht⟩ =>
      ⟨r, ⟨r.2, hr.le.trans ht.2⟩, hr⟩)
    (fun φ a r hφ h => hnear (hend r.2 hφ h.1 h.2) h.2)
    ((hfar hp (Finset.subset_union_left.trans Finset.subset_union_right)
      (P := fun n t => b₁ n ≤ t) (fun n => ⟨b₁ n, le_rfl⟩) hb₁).mono fun n =>
        (eventually_ge_atTop (b₁ n)).mono)
    ((hfar hq (Finset.subset_union_right.trans Finset.subset_union_right)
      (P := fun n t => t ≤ b₀ n) (fun n => ⟨b₀ n, le_rfl⟩) hb₀).mono fun n =>
        (eventually_le_atBot (b₀ n)).mono)
  have hb (ψ : ℕ → ℕ) (b : ℕ → ℝ) (j : Fin (k + 1)) (hψ : StrictMono ψ)
      (h1 : ∀ i : Fin k, i.castSucc < j → Tendsto (fun n => b n - a (ψ n) i) atTop atTop)
      (h2 : ∀ i : Fin k, j ≤ i.castSucc → Tendsto (fun n => a (ψ n) i - b n) atTop atTop) :
      TendstoCurve α X univ (Z ∘ φ ∘ ψ) (c ∘ φ ∘ ψ) b (cylinderWeight (r j).1) :=
    tendstoCurve_of_subseq fun χ hχ => by
      obtain ⟨ξ, hξ, v, hv⟩ := hlim (φ ∘ ψ ∘ χ) (b ∘ χ) (hφ.comp (hψ.comp hχ))
      have h3 := (hχ.comp hξ).tendsto_atTop
      have h4 := hbetween (ψ ∘ χ ∘ ξ) (b ∘ χ ∘ ξ) j v (hψ.comp (hχ.comp hξ))
        (fun i hi => (h1 i hi).comp h3) (fun i hi => (h2 i hi).comp h3) hv
      exact ⟨ξ, hξ, h4 ▸ hv.2⟩
  have hends (i : Fin k) : HasCurveEnds α X (w i) 1 (r i.succ).1 ∧
      HasCurveEnds α X (w i) (-1) (r i.castSucc).1 := by
    obtain ⟨B, hB, hB'⟩ := exists_tendsto_sub (ι := {i' // i' ≠ i})
      (f := fun i' n => |a n i' - a n i|) fun i' => by
        rcases lt_or_gt_of_ne i'.2 with h | h
        · exact tendsto_atTop_mono (fun n => neg_sub (a n i') (a n i) ▸ neg_le_abs _) (hsub _ _ h)
        · exact tendsto_atTop_mono (fun n => le_abs_self _) (hsub _ _ h)
    have hr (j : Fin (k + 1)) : action α (r j).1 < L' :=
      (hrA.monotone (Fin.le_last j)).trans_lt (by rwa [Function.comp_apply, hrk])
    refine ⟨(hw i).1.hasCurveEnds hα hX (fun n => hc (φ n)) hn (hw i).2 (r i.succ).2 (hr _) hB
      fun b hb0 hbB => hb id _ i.succ strictMono_id (fun i' hi' => ?_) fun i' hi' => ?_,
      (hw i).1.hasCurveEnds hα hX (fun n => hc (φ n)) hn (hw i).2 (r i.castSucc).2 (hr _) hB
      fun b hb0 hbB => hb id _ i.castSucc strictMono_id (fun i' hi' => ?_) fun i' hi' => ?_⟩
    · have h1 : Tendsto (fun n => a n i - a n i' + b n) atTop atTop := by
        rcases (Fin.castSucc_lt_succ_iff.1 hi').eq_or_lt with rfl | h
        · simpa using hb0
        · exact (hsub _ _ h).atTop_add_atTop hb0
      exact h1.congr fun n => by simp; exact sub_add_eq_add_sub _ _ _
    · have h1 := Fin.succ_le_castSucc_iff.1 hi'
      refine tendsto_atTop_mono' _ ?_ (hB' ⟨i', h1.ne'⟩)
      filter_upwards [(hsub _ _ h1).eventually_ge_atTop 0] with n hn
      have := hbB n
      simp only [abs_of_nonneg hn, id_eq, Units.val_one, Int.cast_one, one_mul]
      linarith
    · have h1 := Fin.castSucc_lt_castSucc_iff.1 hi'
      refine tendsto_atTop_mono' _ ?_ (hB' ⟨i', h1.ne⟩)
      filter_upwards [(hsub _ _ h1).eventually_ge_atTop 0] with n hn
      have := hbB n
      simp [abs_sub_comm (a n i'), abs_of_nonneg hn]
      linarith
    · have h1 : Tendsto (fun n => a n i' - a n i + b n) atTop atTop := by
        rcases (Fin.castSucc_le_castSucc_iff.1 hi').eq_or_lt with rfl | h
        · simpa using hb0
        · exact (hsub _ _ h).atTop_add_atTop hb0
      exact h1.congr fun n => by simp; ring
  choose 𝒞 v h1 h2 h3 using fun i =>
    (hw i).1.exists_isResolution hX.toIsInvariantStructure (hends i).1 (hends i).2
  exact ⟨φ, k, a, 𝒞, fun j => (r j).1, hφ, congrArg Subtype.val hr0, congrArg Subtype.val hrk,
    { isTamedCurrent := fun i => (h1 i).isTamedCurrent
      action_lt := fun i => hrA i.castSucc_lt_succ
      tendsto_sub := hsub
      tendstoCurve := fun i => (hw i).2.congr hX.toIsInvariantStructure (hw i).1 (h2 i) (h3 i)
      tendstoCurve_between := fun ψ b j hψ => hb ψ b j hψ }, fun i => ⟨v i, h1 i⟩⟩

/-- **Broken limits** of curves. -/
theorem exists_isBrokenLimit (hα : IsContactForm o α) (hX : IsTamedStructure α X)
    (hc : ∀ n, IsDiscCount (Z n) (c n)) (hn : IsNondegenerateReeb α) {e : ℕ → ℝ → ℝ} {L : ℝ}
    {p q : Set M →₀ ℕ} (hL : ∀ n s, |e n s| ≤ L)
    (hmono : ∀ ε > 0, ∀ᶠ n in atTop, ∀ s t, s ≤ t → e n s ≤ e n t + ε)
    (hlim : ∀ (φ : ℕ → ℕ) (a : ℕ → ℝ), StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ w, IsWeightedCurve X univ w ∧ TendstoCurve α X univ (Z ∘ φ ∘ ψ) (c ∘ φ ∘ ψ) (a ∘ ψ) w)
    (he : ∀ (φ : ℕ → ℕ) (a : ℕ → ℝ) (w : ℝ × M → ℕ), StrictMono φ → IsWeightedCurve X univ w →
      TendstoCurve α X univ (Z ∘ φ) (c ∘ φ) a w →
      ((∀ b, Tendsto (fun n => e (φ n) (a n + b) - e (φ n) (a n)) atTop (𝓝 0)) →
        ∃ q, IsOrbitSet α q ∧ w = cylinderWeight q) ∧
      ∀ q, IsOrbitSet α q → w = cylinderWeight q →
        Tendsto (fun n => e (φ n) (a n)) atTop (𝓝 (action α q)))
    (hp : IsOrbitSet α p ∧ ∃ b₀ : ℕ → ℝ, ∀ b : ℕ → ℝ, (∀ n, b₀ n ≤ b n) →
      TendstoCurve α X univ Z c b (cylinderWeight p))
    (hq : IsOrbitSet α q ∧ ∃ b₀ : ℕ → ℝ, ∀ b : ℕ → ℝ, (∀ n, b n ≤ b₀ n) →
      TendstoCurve α X univ Z c b (cylinderWeight q)) :
    ∃ (φ : ℕ → ℕ) (k : ℕ) (a : ℕ → Fin k → ℝ) (𝒞 : Fin k → Set (ℝ × M) →₀ ℕ)
      (r : Fin (k + 1) → Set M →₀ ℕ), StrictMono φ ∧ r 0 = q ∧ r (Fin.last k) = p ∧
        IsBrokenLimit α X (Z ∘ φ) (c ∘ φ) a 𝒞 r ∧
          ∀ i, ∃ v, IsResolution α X (r i.succ) (r i.castSucc) (𝒞 i) v :=
  (isNondegenerateBelow_of_isNondegenerateReeb hn (max L (action α p) + 1)).exists_isBrokenLimit
    (lt_add_of_le_of_pos (le_max_left _ _) one_pos) hα hX hc
    (lt_add_of_le_of_pos (le_max_right _ _) one_pos) hL hmono hlim he hp hq

end Limits

end EmbeddedContact
