/-
Holomorphic curves of nearby structures and their limits near a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.ChartDiscs
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Sums
import Canon.Lemmas.EmbeddedContact.SheetedEnd.ValueCounts
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Official
import Canon.Lemmas.EmbeddedContact.WeightedCurve.OneCurve

/-!
# Values of nearby curves

Holomorphic curves of nearby structures tend to a current. Near a closed orbit they are graphs of
functions with several values, and these values are near those of the limit, as many as the
multiplicities say.

## Main results

* `EmbeddedContact.TendstoCurrent.eventually_exists_equiv`
-/

open Filter Function Manifold3 Metric Set Topology FarFloer.Taubes EmbeddedContact.Ends
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space}

/-- The points near a point off the limit are off the curves. -/
theorem TendstoCurve.eventually_notMem_prod {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ}
    {m : ℝ × M → ℕ} (h : TendstoCurve α X univ Z c (fun _ => 0) m) (hm : IsClosed {p | m p ≠ 0})
    {p : ℝ × M} (hp : m p = 0) : ∀ᶠ q in atTop ×ˢ 𝓝 p, q.2 ∉ Z q.1 := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨L, hL, hpL, hLm⟩ := exists_compact_subset hm.isOpen_compl (not_not.2 hp)
  have h1 := h.eventually_notMem L hL (subset_univ _) fun p hp => not_not.1 (hLm hp)
  filter_upwards [h1.prod_mk (mem_interior_iff_mem_nhds.1 hpL)] with q hq
  simpa [raise] using hq.1 q.2 hq.2

variable [T2Space M] [CompactSpace M]
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {L : ℝ}
  {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} {P N : Set M →₀ ℕ} {𝒟 : Set (ℝ × M) →₀ ℕ}
  {v : ℕ → Parametrisation M} {C U : Set M} {σ : ℤˣ} {θ : ℝ}
  {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ : ℝ × ℝ × ℂ → ℝ × M}
  {K' : ℕ → ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ' : ℕ → ℝ × ℝ × ℂ → ℝ × M}
  {S : Set ℝ} {r : ℝ} {n k : ℕ} {y : ℝ × ℝ → Fin n → ℂ} {y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ}

omit [CompactSpace M] in
/-- The points near a point off the limit are off the curves, in charts. -/
theorem TendstoCurrent.eventually_notMem_image (hα : IsContactForm o α)
    (h : TendstoCurrent α J α' X' v P N 𝒟) (hΦ : TendstoChart α J σ C θ U K Φ α' X' K' Φ')
    {p : ℝ × ℝ × ℂ} (hp : ‖p.2.2‖ < 1) (h0 : currentWeight 𝒟 (Φ p) = 0) :
    ∀ᶠ q : ℕ × ℝ × ℝ × ℂ in atTop ×ˢ 𝓝 p, Φ' q.1 q.2 ∉ (v q.1).image := by
  obtain ⟨c, -, hc⟩ := h.exists_isBrokenLimit
  exact (tendsto_fst.prodMk (hΦ.tendsto p hp)).eventually
    ((hc.tendstoCurve 0).eventually_notMem_prod ((hc.isTamedCurrent 0).isClosed hα) h0)

/-- Near a point of the base the values of the curves are near those of the limit. -/
theorem TendstoCurrent.eventually_exists_equiv_near (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hJ : IsCompatibleStructure α J) (hs : IsNearSequence o α J L α' X')
    (h : TendstoCurrent α J α' X' v P N 𝒟) (hΦ : TendstoChart α J σ C θ U K Φ α' X' K' Φ')
    (hS : IsOpen S) (hy : IsSheetedOn K S y y')
    (hμ : HasValues (fun p => currentWeight 𝒟 (Φ p)) S 1 y k) {x₀ : ℝ × ℝ} (hx₀ : x₀.1 ∈ S)
    (hi : Injective (y x₀)) (hk : k ≠ 0 → ∀ i, y x₀ i ≠ 0) (hr0 : 0 < r) (hr : r < 1)
    (hyr : ∀ i, ‖y x₀ i‖ < r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : ℕ × ℝ × ℝ in atTop ×ˢ 𝓝 x₀, ∀ (l : ℕ) (Y : ℝ × ℝ → Fin l → ℂ)
      (Y' : ℝ × ℝ → Fin l → ℝ × ℝ →L[ℝ] ℂ) (S' : Set ℝ), IsOpen S' → IsSheetedOn (K' q.1) S' Y Y' →
      HasValues (fun p => currentWeight (.single (v q.1).image 1) (Φ' q.1 p)) S' r Y 0 →
      q.2.1 ∈ S' → Injective (Y q.2) →
        ∃ e : Fin n ⊕ Fin k ≃ Fin l, ∀ i, ‖Y q.2 (e i) - Sum.elim (y x₀) 0 i‖ < ε := by
  classical
  obtain ⟨c, hc, hc𝒟⟩ := h.exists_isBrokenLimit
  have hZ := hc𝒟.tendstoCurve 0
  have hcl := (hc𝒟.isTamedCurrent 0).isClosed hα
  have hXJ := isTamedStructure_complexStructure hα hJ
  let G : Fin n ⊕ Fin k → ℂ := Sum.elim (y x₀) 0
  let V : Finset ℂ := Finset.univ.image G
  have hGV (i : Fin n ⊕ Fin k) : G i ∈ V := Finset.mem_image_of_mem G (Finset.mem_univ i)
  have hyV (i : Fin n) : y x₀ i ∈ V := hGV (.inl i)
  have h0V (hk : k ≠ 0) : (0 : ℂ) ∈ V := hGV (.inr ⟨0, Nat.pos_of_ne_zero hk⟩)
  have hVr (a : ℂ) (ha : a ∈ V) : ‖a‖ < r := by
    obtain ⟨i | i, -, rfl⟩ := Finset.mem_image.1 ha
    exacts [hyr i, by simpa [G] using hr0]
  -- small discs about the values
  obtain ⟨ρ, ⟨hρε, hρr, hρV⟩, hρ⟩ : ∃ ρ : ℝ, (ρ < ε ∧ (∀ a ∈ V, ‖a‖ + ρ < r) ∧
      ∀ a ∈ V, ∀ b ∈ V, a ≠ b → 2 * ρ < ‖a - b‖) ∧ 0 < ρ := by
    have h1 {f : ℝ → ℝ} (hf : Continuous f) {b : ℝ} (hb : f 0 < b) : ∀ᶠ ρ in 𝓝[>] 0, f ρ < b :=
      nhdsWithin_le_nhds ((hf.tendsto 0).eventually_lt_const hb)
    refine (((h1 continuous_id hε).and (((eventually_all_finset V).2 fun a ha =>
      h1 (f := fun ρ => ‖a‖ + ρ) (by fun_prop) (by simpa using hVr a ha)).and
        ((eventually_all_finset V).2 fun a _ => (eventually_all_finset V).2 fun b _ =>
          eventually_imp_distrib_left.2 fun hab => h1 (f := fun ρ => 2 * ρ) (by fun_prop) ?_))).and
            self_mem_nhdsWithin).exists
    simpa using sub_ne_zero.2 hab
  have hV0 (z : ℂ) (hz : ‖z‖ < 1) (hzV : z ∉ V) : currentWeight 𝒟 (Φ (x₀.1, x₀.2, z)) = 0 := by
    refine ((hμ x₀ hx₀ hi).2 z hz).trans ?_
    have h1 (i : Fin n) : y x₀ i ≠ z := fun h1 => hzV (h1 ▸ hyV i)
    simp only [h1, ofPred_false, ncard_empty, zero_add, ite_eq_right_iff]
    rintro rfl
    by_contra h2
    exact hzV (h0V h2)
  have hsep {a b z : ℂ} (ha : a ∈ V) (hb : b ∈ V) (hab : a ≠ b) (hz : ‖z - b‖ ≤ ρ) :
      ρ < ‖z - a‖ := by
    have h1 := hρV a ha b hb hab
    have h2 := norm_sub_le_norm_sub_add_norm_sub a z b
    rw [norm_sub_rev a z] at h2
    linarith
  -- there are no points off these discs
  have hclose : ∀ᶠ q : ℕ × ℝ × ℝ in atTop ×ˢ 𝓝 x₀, ∀ z ∈ closedBall (0 : ℂ) r ∩
      {z | ∀ a ∈ V, ρ ≤ ‖z - a‖}, Φ' q.1 (q.2.1, q.2.2, z) ∉ (v q.1).image := by
    refine eventually_forall_of_isCompact ((isCompact_closedBall _ _).inter_right ?_)
      (P := fun p : (ℕ × ℝ × ℝ) × ℂ => Φ' p.1.1 (p.1.2.1, p.1.2.2, p.2) ∉ (v p.1.1).image)
      fun z hz => ?_
    · have h1 : {z : ℂ | ∀ a ∈ V, ρ ≤ ‖z - a‖} = ⋂ a ∈ V, {z | ρ ≤ ‖z - a‖} := by
        ext
        simp
      rw [h1]
      exact isClosed_biInter fun a _ => isClosed_le continuous_const (by fun_prop)
    · have hz1 : ‖z‖ < 1 := (mem_closedBall_zero_iff.1 hz.1).trans_lt hr
      have hzV : z ∉ V := fun h1 => (hz.2 z h1).not_gt (by simpa using hρ)
      have h3 : Tendsto (fun p : (ℕ × ℝ × ℝ) × ℂ => (p.1.1, p.1.2.1, p.1.2.2, p.2))
          ((atTop ×ˢ 𝓝 x₀) ×ˢ 𝓝 z) (atTop ×ˢ 𝓝 (x₀.1, x₀.2, z)) := by
        refine (tendsto_fst.comp tendsto_fst).prodMk ?_
        have h4 : Continuous fun p : (ℝ × ℝ) × ℂ => (p.1.1, p.1.2, p.2) := by fun_prop
        have h5 : Tendsto (fun p : (ℕ × ℝ × ℝ) × ℂ => (p.1.2, p.2)) ((atTop ×ˢ 𝓝 x₀) ×ˢ 𝓝 z)
            (𝓝 (x₀, z)) := (tendsto_snd.comp tendsto_fst).prodMk_nhds tendsto_snd
        exact (h4.tendsto _).comp h5
      exact h3.eventually (h.eventually_notMem_image hα hΦ hz1 (hV0 z hz1 hzV))
  -- the intersections of these discs with the curves
  have hne {a b : ℂ} (ha : a ∈ V) (hb : b ∈ V) : ‖b - a‖ ≠ ρ := by
    obtain rfl | hab := eq_or_ne a b
    · simpa using hρ.ne
    · exact (hsep ha hb hab (by simpa using hρ.le)).ne'
  have hlt {a b : ℂ} (ha : a ∈ V) (hb : b ∈ V) : ‖b - a‖ < ρ ↔ b = a := by
    refine ⟨fun h1 => ?_, fun h1 => by simpa [h1] using hρ⟩
    by_contra h2
    exact (hsep ha hb (Ne.symm h2) (by simpa using hρ.le)).not_gt h1
  have hcount (a : ℂ) (ha : a ∈ V) : ∀ᶠ q : ℕ × ℝ × ℝ in atTop ×ˢ 𝓝 x₀,
      c q.1 (fun z => Φ' q.1 (q.2.1, q.2.2, a + ρ * z)) = ({i | G i = a}.ncard : ℕ) := by
    have ha1 : ‖a‖ + ρ < 1 := (hρr a ha).trans hr
    have h1 := HasValues.eventually_count_eq hΦ.toIsFibredChart hXJ (fun n => (hc n).2) hZ hy hS hμ
      le_rfl hx₀ hi hk (w := a) hρ ha1 (fun i => hne ha (hyV i))
      fun hk0 => by simpa using hne ha (h0V hk0)
    have h2 := hΦ.eventually_count_eq (x₀ := x₀) (fun n => (hc n).2) hρ.le ha1 fun z hz => by
      have h2 : ‖(a + ρ * z) - a‖ = ρ := by
        rw [add_sub_cancel_left, norm_mul, hz, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hρ.le]
      have h3 : ‖a + ρ * z‖ < 1 := by linarith [norm_le_norm_add_norm_sub' (a + ρ * z) a]
      exact (tendsto_fst.prodMk ((hΦ.contMDiff.continuous.tendsto _).comp tendsto_snd)).eventually
        (hZ.eventually_notMem_prod hcl (hV0 _ h3 fun h4 => hne ha h4 h2))
    filter_upwards [h2, tendsto_fst.eventually h1] with q h2 h1
    simp only [raise, add_zero, Prod.mk.eta] at h1
    rw [h2, h1]
    congr 1
    simp only [hlt ha (hyV _)]
    have h3 : (if ‖a‖ < ρ then k else 0) = if a = 0 then k else 0 := by
      obtain rfl | hk0 := eq_or_ne k 0
      · simp
      · exact if_congr (by simpa [eq_comm] using hlt ha (h0V hk0)) rfl rfl
    have h4 : {i | G i = a} = Sum.inl '' {i | y x₀ i = a} ∪ Sum.inr '' {_j : Fin k | a = 0} := by
      ext (i | j)
      · simp [G]
      · simp [G, eq_comm]
    have h5 : {_j : Fin k | a = 0}.ncard = if a = 0 then k else 0 := by
      split_ifs with h5 <;> simp [h5, ncard_univ]
    rw [h3, h4, ncard_union_eq (by simp [disjoint_left]), ncard_image_of_injective _
      Sum.inl_injective, ncard_image_of_injective _ Sum.inr_injective, h5]
  filter_upwards [hclose, (eventually_all_finset V).2 hcount] with q hclose hcount
  intro l Y Y' S' hS' hY hYv hq hYi
  have hβ (j : Fin l) : ∃ b ∈ V, ‖Y q.2 j - b‖ < ρ := by
    by_contra! h1
    refine hclose (Y q.2 j) ⟨mem_closedBall_zero_iff.2 ((hYv _ hq hYi).1 j).le, h1⟩ ?_
    have h2 := hYv.apply_eq_one hq hYi (i := j) fun _ => rfl
    simpa [currentWeight_ne_zero_iff] using h2.trans_ne one_ne_zero
  choose β hβV hβ using hβ
  have hβa {a : ℂ} (ha : a ∈ V) (j : Fin l) : ‖Y q.2 j - a‖ < ρ ↔ β j = a := by
    refine ⟨fun h1 => ?_, fun h1 => h1 ▸ hβ j⟩
    by_contra h2
    exact (hsep ha (hβV j) (Ne.symm h2) (hβ j).le).not_gt h1
  have hcard (a : ℂ) : Nat.card {i // G i = a} = Nat.card {j // β j = a} := by
    by_cases ha : a ∈ V
    · have h1 := (HasValues.eventually_count_eq (hΦ.forall_isFibredChart q.1)
        (hs.isTamedStructure q.1) (fun _ => (hc q.1).2)
        ((h.isTamedCurve q.1).tendstoCurve_single (hs.isContactForm q.1) he
          (hs.isTamedStructure q.1) (hc q.1).1 (hc q.1).2) hY hS' hYv hr.le hq hYi (by simp)
        (w := a) hρ (hρr a ha) (fun j h1 => ?_) (by simp)).exists
      · obtain ⟨-, h1⟩ := h1
        simp only [raise, add_zero, Prod.mk.eta, ite_self] at h1
        rw [hcount a ha] at h1
        have h2 : {i | G i = a}.ncard = {j | ‖Y q.2 j - a‖ < ρ}.ncard := by exact_mod_cast h1
        simp only [hβa ha] at h2
        exact h2
      · obtain h2 | h2 := eq_or_ne a (β j)
        · exact ((hβa ha j).2 h2.symm).ne h1
        · exact (hsep ha (hβV j) h2 (hβ j).le).ne' h1
    · have h1 : IsEmpty {i // G i = a} := ⟨fun i => ha (i.2 ▸ hGV i)⟩
      have h2 : IsEmpty {j // β j = a} := ⟨fun j => ha (j.2 ▸ hβV j)⟩
      simp
  let E := Equiv.ofFiberEquiv fun a => (Finite.card_eq.1 (hcard a)).some
  refine ⟨E, fun i => ?_⟩
  have h1 : β (E i) = G i := Equiv.ofFiberEquiv_map _ i
  rw [show Sum.elim (y x₀) 0 i = β (E i) from h1.symm]
  exact (hβ _).trans hρε

/-- Symmetric functions of the values are continuous where the values are different. -/
theorem Ends.IsSheetedOn.continuousAt_comp (h : IsSheetedOn K S y y') {x : ℝ × ℝ} (hx : x.1 ∈ S)
    (hi : Injective (y x)) {F : (Fin n → ℂ) → ℂ} (hF : Continuous F)
    (hFσ : ∀ (σ : Equiv.Perm (Fin n)) v, F (v ∘ σ) = F v) : ContinuousAt (fun x => F (y x)) x := by
  obtain ⟨f, hf, -, -, h1⟩ := h.exists_localSheets hx hi
  have h2 : ContinuousAt (fun x => F fun i => f i x) x :=
    hF.continuousAt.comp (continuousAt_pi.2 fun i => (hf i).continuousAt)
  exact h2.congr (h1 (fun v _ _ => F v) fun σ v _ => funext fun _ => hFσ σ v).symm

/-- **The values of the curves** are near those of the limit, uniformly at heights in a compact
set. So symmetric functions of them are near each other. -/
theorem TendstoCurrent.eventually_exists_equiv (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hJ : IsCompatibleStructure α J) (hs : IsNearSequence o α J L α' X')
    (h : TendstoCurrent α J α' X' v P N 𝒟) (hΦ : TendstoChart α J σ C θ U K Φ α' X' K' Φ')
    (hS : IsOpen S) (hy : IsSheetedOn K S y y')
    (hμ : HasValues (fun p => currentWeight 𝒟 (Φ p)) S 1 y k) {T : Set ℝ} (hT : IsCompact T)
    (hTS : T ⊆ S) {r₀ : ℝ} (hr₀ : k ≠ 0 → 0 < r₀) (hr0 : 0 < r) (hr : r < 1)
    (hyT : ∀ x : ℝ × ℝ, x.1 ∈ T → Injective (y x) ∧ ∀ i, r₀ < ‖y x i‖ ∧ ‖y x i‖ < r)
    {F : (Fin n → ℂ) → ℂ} (hF : Continuous F)
    (hFσ : ∀ (σ : Equiv.Perm (Fin n)) v, F (v ∘ σ) = F v)
    (hF0 : ∀ x : ℝ × ℝ, x.1 ∈ T → F (y x) ≠ 0) :
    ∀ᶠ m in atTop, ∀ (l : ℕ) (Y : ℝ × ℝ → Fin l → ℂ) (Y' : ℝ × ℝ → Fin l → ℝ × ℝ →L[ℝ] ℂ)
      (S' : Set ℝ), IsOpen S' → IsSheetedOn (K' m) S' Y Y' →
      HasValues (fun p => currentWeight (.single (v m).image 1) (Φ' m p)) S' r Y 0 →
      ∀ x : ℝ × ℝ, x.1 ∈ T → x.1 ∈ S' → Injective (Y x) → ∃ e : Fin n ⊕ Fin k ≃ Fin l,
        (∀ i, r₀ < ‖Y x (e (.inl i))‖) ∧ (∀ j, ‖Y x (e (.inr j))‖ < r₀) ∧
        ‖F (fun i => Y x (e (.inl i))) - F (y x)‖ < ‖F (y x)‖ := by
  have h1 := eventually_forall_of_isCompact (l := atTop) (hT.prod (isCompact_Icc (a := (0 : ℝ))
    (b := 1))) (P := fun q : ℕ × ℝ × ℝ => ∀ (l : ℕ) (Y : ℝ × ℝ → Fin l → ℂ)
      (Y' : ℝ × ℝ → Fin l → ℝ × ℝ →L[ℝ] ℂ) (S' : Set ℝ), IsOpen S' → IsSheetedOn (K' q.1) S' Y Y' →
      HasValues (fun p => currentWeight (.single (v q.1).image 1) (Φ' q.1 p)) S' r Y 0 →
      q.2.1 ∈ S' → Injective (Y q.2) → ∃ e : Fin n ⊕ Fin k ≃ Fin l,
        (∀ i, r₀ < ‖Y q.2 (e (.inl i))‖) ∧ (∀ j, ‖Y q.2 (e (.inr j))‖ < r₀) ∧
        ‖F (fun i => Y q.2 (e (.inl i))) - F (y q.2)‖ < ‖F (y q.2)‖) fun x hx => ?_
  · filter_upwards [h1] with m hm l Y Y' S' hS' hY hYv x hxT hxS' hYi
    obtain ⟨t, ht, h2⟩ := Function.Periodic.exists_mem_Ico₀ (f := fun t => (y (x.1, t), Y (x.1, t)))
      (fun t => Prod.ext (hy.map_add_one x.1 t).1 (hY.map_add_one x.1 t).1) one_pos x.2
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    have h5 := hm (x.1, t) ⟨hxT, Ico_subset_Icc_self ht⟩ l Y Y' S' hS' hY hYv hxS'
    simp only [← h3, ← h4, Prod.mk.eta] at h5
    exact h5 hYi
  · obtain ⟨hi, hyx⟩ := hyT x hx.1
    have hFx := norm_pos_iff.2 (hF0 x hx.1)
    obtain ⟨ε, ⟨hε1, hε2, hε3⟩, hε⟩ : ∃ ε : ℝ, ((∀ i, r₀ + ε < ‖y x i‖) ∧ (k ≠ 0 → ε < r₀) ∧
        ∀ v : Fin n → ℂ, (∀ i, ‖v i - y x i‖ < ε) → ‖F v - F (y x)‖ < ‖F (y x)‖ / 4) ∧ 0 < ε := by
      have h1 {f : ℝ → ℝ} (hf : Continuous f) {b : ℝ} (hb : f 0 < b) : ∀ᶠ ρ in 𝓝[>] 0, f ρ < b :=
        nhdsWithin_le_nhds ((hf.tendsto 0).eventually_lt_const hb)
      refine (((eventually_all.2 fun i => h1 (f := fun ε => r₀ + ε) (by fun_prop)
        (by simpa using (hyx i).1)).and ((eventually_imp_distrib_left.2 fun hk =>
          h1 continuous_id (hr₀ hk)).and ?_)).and self_mem_nhdsWithin).exists
      obtain ⟨δ, hδ, h2⟩ :=
        Metric.continuousAt_iff.1 hF.continuousAt (‖F (y x)‖ / 4) (by positivity)
      filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε v hv
      rw [← dist_eq_norm]
      refine h2 ((dist_pi_lt_iff hδ).2 fun i => ?_)
      rw [dist_eq_norm]
      exact (hv i).trans hε.2
    have h2 := h.eventually_exists_equiv_near hα he hJ hs hΦ hS hy hμ (hTS hx.1) hi
      (fun hk i => norm_pos_iff.1 ((hr₀ hk).trans (hyx i).1)) hr0 hr (fun i => (hyx i).2) hε
    have h3 : ∀ᶠ x' in 𝓝 x, ‖F (y x') - F (y x)‖ < ‖F (y x)‖ / 4 := by
      exact (tendsto_iff_norm_sub_tendsto_zero.1
        (hy.continuousAt_comp (hTS hx.1) hi hF hFσ).tendsto).eventually_lt_const (by positivity)
    filter_upwards [h2, tendsto_snd.eventually h3] with q h2 h3 l Y Y' S' hS' hY hYv hq hYi
    obtain ⟨e, he⟩ := h2 l Y Y' S' hS' hY hYv hq hYi
    refine ⟨e, fun i => ?_, fun j => ?_, ?_⟩
    · have h4 := he (.inl i)
      have h5 := norm_sub_norm_le (y x i) (Y q.2 (e (.inl i)))
      rw [norm_sub_rev] at h5
      simp only [Sum.elim_inl] at h4
      linarith [hε1 i]
    · have h4 := he (.inr j)
      simp only [Sum.elim_inr, Pi.zero_apply, sub_zero] at h4
      exact h4.trans (hε2 fun hk => (hk ▸ j).elim0)
    · have h4 := hε3 (fun i => Y q.2 (e (.inl i))) fun i => he (.inl i)
      have h5 := norm_sub_le_norm_sub_add_norm_sub
        (F fun i => Y q.2 (e (.inl i))) (F (y x)) (F (y q.2))
      have h6 := norm_sub_norm_le (F (y x)) (F (y q.2))
      rw [norm_sub_rev] at h3
      linarith

end EmbeddedContact
