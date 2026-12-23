/-
Every 2-morphism cell is invertible once the handles are.
-/
import Canon.Lemmas.Bordism.Torus.SlabHandle
import Canon.Lemmas.Bordism.Torus.SlabPerturb

/-!
# Every 2-morphism cell is invertible once the handles are

A cell of the level `(1, 1)` given by a manifold with a structure and two functions is, up to a
path, a vertical composite of slabs whose second function has at most one critical point, so its
value is an invertible 2-morphism when the handles have invertible values.

## Main results

* `HigherBord.StructuredSubset.invVert_cell_of_handles`: this conclusion.
-/

open Bundle Set Function Filter Metric CategoryTheory Simplicial Opposite HigherCat
  HigherCat.TwoFold
open scoped ContDiff Topology

namespace HigherBord

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

namespace StructuredSubset

/-- A Morse cell is invertible, by induction on the number of critical values between the outer
values of the second function. -/
private theorem invVert_of_morse (hC : IsSymmetricMonoidalComplete C)
    (hH : HasInvertibleHandles C Z) {N : StructuredSubset F E n V} {s t : V → ℝ}
    (hs : ContDiff ℝ ∞ s) (ht : ContDiff ℝ ∞ t) {x y : Fin (1 + 1) →o ℝ} {δ : ℝ}
    (hT : N.IsTame s t x y δ) {S : Finset V} (hinj : Set.InjOn t S)
    (hS : ∀ p ∈ S, p ∈ N.carrier ∧ x 0 + δ < s p ∧ s p < x 1 - δ)
    (hreg : ∀ v ∈ N.closedBox s t x y δ, v ∉ S → N.IsSubmersiveAt t v)
    (hchart : ∀ p ∈ S, ∃ (D : GraphChart n N.carrier p) (w : Fin n → ℝ),
      (∀ i, w i = 1 ∨ w i = -1) ∧ ∀ u ∈ ball 0 D.radius, t (D.param u) = t p + ∑ i, w i * u i ^ 2)
    (m : ℕ) : ∀ (y₀ y₁ : ℝ) (hy : y₀ ≤ y₁) (r : ℝ) (hr : 0 < r), r ≤ δ → y 0 ≤ y₀ → y₁ ≤ y 1 →
      (∀ p ∈ S, r < |t p - y₀| ∧ r < |t p - y₁|) →
      (S.filter fun p => y₀ < t p ∧ t p < y₁).card ≤ m →
      ∀ h' : N.Fits (pairMap s t) (Cuts.around x (Cuts.two y₀ y₁ hy) hr),
        InvVert C Z (N.cell _ (contDiff_pairMap hs ht) _ h') := by
  have hsub : ∀ {b : ℕ} (y' : Fin (b + 1) →o ℝ) (r : ℝ), r ≤ δ → y 0 ≤ y' 0 →
      y' (Fin.last b) ≤ y 1 → N.closedBox s t x y' r ⊆ N.closedBox s t x y δ :=
    fun y' r hr h₀ h₁ v hv => ⟨hv.1, ⟨by linarith [hv.2.1.1], by linarith [hv.2.1.2]⟩,
      ⟨by linarith [hv.2.2.1], show t v ≤ y 1 + δ by linarith [hv.2.2.2]⟩⟩
  have hin : ∀ {y₀ y₁ r : ℝ}, ∀ p ∈ S, r < |t p - y₀| → r < |t p - y₁| → y₀ - r ≤ t p →
      t p ≤ y₁ + r → y₀ ≤ y₁ → 0 ≤ r → y₀ < t p ∧ t p < y₁ := by
    intro y₀ y₁ r p _ h₀ h₁ h₂ h₃ _ hr
    rcases lt_abs.1 h₀ with h₀ | h₀ <;> rcases lt_abs.1 h₁ with h₁ | h₁ <;>
      constructor <;> linarith
  have htame : ∀ {b : ℕ} (y' : Fin (b + 1) →o ℝ) (r : ℝ), r ≤ δ → y 0 ≤ y' 0 →
      y' (Fin.last b) ≤ y 1 → (∀ p ∈ S, ∀ j, r < |t p - y' j|) → N.IsTame s t x y' r :=
    fun y' r hr h₀ h₁ hy' => hT.mono hs.continuous ht.continuous (hsub y' r hr h₀ h₁)
      (fun j v hv hj => hT.jointly v (hsub y' r hr h₀ h₁ hv) ⟨j, hj.trans hr⟩)
      fun j v hv hj => hreg v (hsub y' r hr h₀ h₁ hv) fun hvS =>
        absurd hj (not_le.2 (hy' v hvS j))
  induction m with
  | zero =>
    intro y₀ y₁ hy r hr hrδ h₀ h₁ havoid hcard h'
    refine N.invVert_cell_pairMap_of_submersive hC hs ht h' fun v hv hb => ?_
    obtain ⟨hbs, hbt⟩ := Cuts.inBox_around_iff.1 hb
    refine hreg v (hsub (Cuts.two y₀ y₁ hy) r hrδ h₀ h₁
      ⟨hv, Ioo_subset_Icc_self hbs, Ioo_subset_Icc_self hbt⟩) fun hvS => ?_
    have hmem : v ∈ S.filter fun p => y₀ < t p ∧ t p < y₁ := Finset.mem_filter.2
      ⟨hvS, hin v hvS (havoid v hvS).1 (havoid v hvS).2 (le_of_lt hbt.1) (le_of_lt hbt.2) hy hr.le⟩
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)] at hmem
    exact absurd hmem (Finset.notMem_empty _)
  | succ m ih =>
    intro y₀ y₁ hy r hr hrδ h₀ h₁ havoid hcard h'
    set P := S.filter fun p => y₀ < t p ∧ t p < y₁ with hP
    by_cases hle : P.card ≤ m
    · exact ih y₀ y₁ hy r hr hrδ h₀ h₁ havoid hle h'
    obtain ⟨p, hp, hmax⟩ := P.exists_max_image t (Finset.card_pos.1 (by omega))
    obtain ⟨hpS, hp₀, hp₁⟩ := Finset.mem_filter.1 hp
    have T : N.IsTame s t x (Cuts.two y₀ y₁ hy) r :=
      htame _ r hrδ h₀ h₁ fun q hq => Fin.forall_fin_two.2 (havoid q hq)
    by_cases hone : ∀ q ∈ P, q = p
    · obtain ⟨D, w, hw, hD⟩ := hchart p hpS
      obtain ⟨-, hs₀, hs₁⟩ := hS p hpS
      refine T.invVert_of_criticalPoint hC hH hs ht hr ⟨by linarith, by linarith⟩ ⟨?_, ?_⟩
        (fun v hv hvp => hreg v (hsub _ r hrδ h₀ h₁ hv) fun hvS => hvp (hone v ?_)) D w hw hD
      · show y₀ + r < t p
        have := (lt_abs.1 (havoid p hpS).1)
        rcases this with h | h <;> linarith
      · show t p < y₁ - r
        rcases lt_abs.1 (havoid p hpS).2 with h | h <;> linarith
      · exact Finset.mem_filter.2 ⟨hvS, hin v hvS (havoid v hvS).1 (havoid v hvS).2
          hv.2.2.1 hv.2.2.2 hy hr.le⟩
    push Not at hone
    obtain ⟨q₀, hq₀, hq₀p⟩ := hone
    classical
    obtain ⟨q, hq, hqmax⟩ := (P.erase p).exists_max_image t
      ⟨q₀, Finset.mem_erase.2 ⟨hq₀p, hq₀⟩⟩
    obtain ⟨hqp, hqP⟩ := Finset.mem_erase.1 hq
    obtain ⟨hqS, hq₁, hq₂⟩ := Finset.mem_filter.1 hqP
    have hqlt : t q < t p :=
      (hmax q hqP).lt_of_ne fun he => hqp (hinj hqS hpS he)
    set z := (t q + t p) / 2 with hz
    obtain ⟨r', hr', hr'r, hr'z⟩ : ∃ r', 0 < r' ∧ r' ≤ r ∧ r' < (t p - t q) / 2 :=
      ⟨min r ((t p - t q) / 4), lt_min hr (by linarith), min_le_left _ _,
        (min_le_right _ _).trans_lt (by linarith)⟩
    have hzS : ∀ u ∈ S, r' < |t u - z| := fun u hu => by
      by_cases huP : u ∈ P
      · rcases eq_or_ne u p with rfl | hup
        · exact lt_abs.2 (Or.inl (by linarith))
        · have := hqmax u (Finset.mem_erase.2 ⟨hup, huP⟩)
          exact lt_abs.2 (Or.inr (by linarith))
      · have : t u ≤ y₀ ∨ y₁ ≤ t u := by
          by_contra hcon
          push Not at hcon
          exact huP (Finset.mem_filter.2 ⟨hu, hcon⟩)
        rcases this with h | h
        · exact lt_abs.2 (Or.inr (by linarith))
        · exact lt_abs.2 (Or.inl (by linarith))
    have hav' : ∀ u ∈ S, r' < |t u - y₀| ∧ r' < |t u - y₁| := fun u hu =>
      ⟨lt_of_le_of_lt hr'r (havoid u hu).1, lt_of_le_of_lt hr'r (havoid u hu).2⟩
    have hy₀z : y₀ ≤ z := by linarith
    have hzy₁ : z ≤ y₁ := by linarith
    have T₃ : N.IsTame s t x (Cuts.three y₀ z y₁ hy₀z hzy₁) r' :=
      htame _ r' (hr'r.trans hrδ) h₀ h₁ fun u hu j => by
        fin_cases j
        exacts [(hav' u hu).1, hzS u hu, (hav' u hu).2]
    have T' : N.IsTame s t x (Cuts.two y₀ y₁ hy) r' :=
      htame _ r' (hr'r.trans hrδ) h₀ h₁ fun u hu => Fin.forall_fin_two.2 (hav' u hu)
    refine (invVert_congr hC (T.piZero_mk_cell_eq hs ht hr' hr'r hr (T'.fits hs ht hr'))).2 ?_
    refine N.invVert_cell_of_vertical hs ht hr' hC hy₀z hzy₁ (T₃.fits hs ht hr') ?_ ?_ _
    · refine ih y₀ z hy₀z r' hr' (hr'r.trans hrδ) h₀ (hzy₁.trans h₁)
        (fun u hu => ⟨(hav' u hu).1, hzS u hu⟩) ?_
      refine Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card ?_) hcard)
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun u hu => ?_, fun he => ?_⟩
      · obtain ⟨huS, hu₁, hu₂⟩ := Finset.mem_filter.1 hu
        exact Finset.mem_filter.2 ⟨huS, hu₁, lt_of_lt_of_le hu₂ hzy₁⟩
      · have : p ∈ S.filter fun u => y₀ < t u ∧ t u < z := he ▸ hp
        linarith [(Finset.mem_filter.1 this).2.2]
    · refine ih z y₁ hzy₁ r' hr' (hr'r.trans hrδ) (h₀.trans hy₀z) h₁
        (fun u hu => ⟨hzS u hu, (hav' u hu).2⟩) ?_
      refine Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card ?_) hcard)
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun u hu => ?_, fun he => ?_⟩
      · obtain ⟨huS, hu₁, hu₂⟩ := Finset.mem_filter.1 hu
        exact Finset.mem_filter.2 ⟨huS, lt_of_le_of_lt hy₀z hu₁, hu₂⟩
      · have : q ∈ S.filter fun u => z < t u ∧ t u < y₁ := he ▸ hqP
        linarith [(Finset.mem_filter.1 this).2.1]

/-- **Every 2-morphism cell is invertible once the handles are.** -/
theorem invVert_cell_of_handles (hC : IsSymmetricMonoidalComplete C)
    (hH : HasInvertibleHandles C Z) (N : StructuredSubset F E n V) {f : V → Fin (1 + 1) → ℝ}
    (hf : ContDiff ℝ ∞ f) {I : Cuts 1 1} (h : N.Fits f I) :
    InvVert C Z (N.cell f hf I h) := by
  obtain ⟨x, y, δ, hδ, hT, he⟩ := N.exists_isTame hf h
  rw [invVert_congr hC he]
  obtain ⟨t', ht', δ', hδ', hT', S, he', hinj, hS, hreg, hchart⟩ :=
    hT.exists_morse (contDiff_pi.1 hf 0) (contDiff_pi.1 hf 1) hδ
  rw [invVert_congr hC he']
  have hy : Cuts.two (y 0) (y 1) (y.monotone (Fin.zero_le _)) = y :=
    OrderHom.ext _ _ (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  have key := invVert_of_morse hC hH (contDiff_pi.1 hf 0) ht' hT' hinj
    (fun p hp => ⟨(hS p hp).1, (hS p hp).2.1, (hS p hp).2.2.1⟩) hreg hchart _ (y 0) (y 1)
    (y.monotone (Fin.zero_le _)) δ' hδ' le_rfl le_rfl le_rfl
    (fun p hp => ⟨lt_abs.2 (Or.inl (by linarith [(hS p hp).2.2.2.1])),
      lt_abs.2 (Or.inr (by linarith [(hS p hp).2.2.2.2]))⟩) le_rfl
  simp only [hy] at key
  exact key (hT'.fits (contDiff_pi.1 hf 0) ht' hδ')

end StructuredSubset

end HigherBord
