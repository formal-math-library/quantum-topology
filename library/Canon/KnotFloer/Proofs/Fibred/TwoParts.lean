/-
Odd parts of the states of a side flow and their transfer along families of sides and signs.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Fingers.Back
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Isolation
import Mathlib.Data.Set.Card

/-!
# Two odd parts of the states of a side flow

Two states of a side flow are linked by a non-negative domain between them that is not zero.  An
odd part is a set of an odd number of states closed under links; a side has two parts when a flow
across it with an isolated state has two disjoint ones.  A transfer sends states to states
injectively so that links at an image come from links; along one, odd parts go to odd parts and
isolated states to isolated states.  Along a family of sides and signs that stay transverse every
flow has a transfer to one with as many zeros.

## Main definitions

* `FarFloer.FibredDetection.IsLinked`, `IsOddPart`, `HasTwoParts`
* `FarFloer.FibredDetection.IsTransfer`, `Transfers`, `Carries`

## Main results

* `FarFloer.FibredDetection.Transfers.hasTwoParts`
* `FarFloer.FibredDetection.carries_of_family`, `transfers_of_family`
-/

noncomputable section

open Set Filter Topology Function
open Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FarFloer.FibredDetection

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {h s h' s' h'' s'' : N → ℝ}

section

variable (F : SideFlow o h s)

/-- A non-negative domain that is not zero goes from one state to the other. -/
def IsLinked (x y : Set N) : Prop :=
  ∃ D : N → ℤ, (F.IsDomain x y D ∨ F.IsDomain y x D) ∧ (∀ q ∈ F.regular, 0 ≤ D q) ∧
    ∃ q ∈ F.regular, D q ≠ 0

/-- A set of an odd number of states closed under links. -/
structure IsOddPart (C : Set (Set N)) : Prop where
  /-- Its members are states. -/
  state : ∀ y ∈ C, F.IsState y
  /-- A state linked to a member is a member. -/
  closed : ∀ y ∈ C, ∀ z, F.IsState z → IsLinked F y z → z ∈ C
  /-- Its number of members is odd. -/
  odd : Odd C.ncard

end

variable {F : SideFlow o h s}

/-- An isolated state is linked to no state. -/
theorem not_isLinked_of_isIsolated {x y : Set N} (hx : F.IsIsolated x) (hy : F.IsState y) :
    ¬ IsLinked F x y := fun ⟨D, hD, hnn, q, hq, hne⟩ => hne (hx.2 y D hy hD hnn q hq)

/-- An isolated state is an odd part. -/
theorem isOddPart_singleton {x : Set N} (hx : F.IsIsolated x) : IsOddPart F {x} :=
  ⟨fun y hy => (mem_singleton_iff.1 hy).symm ▸ hx.1,
    fun y hy z hz hyz => absurd ((mem_singleton_iff.1 hy) ▸ hyz) (not_isLinked_of_isIsolated hx hz),
    by simp⟩

/-- A fibre of a function constant along links that has an odd number of states is an odd part. -/
theorem isOddPart_fibre {α : Type*} {g : Set N → α}
    (hg : ∀ y z, F.IsState y → F.IsState z → IsLinked F y z → g y = g z) {a : α}
    (hodd : Odd {y | F.IsState y ∧ g y = a}.ncard) : IsOddPart F {y | F.IsState y ∧ g y = a} :=
  ⟨fun _ hy => hy.1, fun y hy z hz hyz => ⟨hz, (hg y z hy.1 hz hyz).symm.trans hy.2⟩, hodd⟩

/-- A flow across the side with an isolated state has two disjoint odd parts. -/
def HasTwoParts (o : Manifold.Orientation (𝓡 3) N) (h s : N → ℝ) : Prop :=
  ∃ (F : SideFlow o h s) (C₁ C₂ : Set (Set N)),
    (∃ x, F.IsIsolated x) ∧ IsOddPart F C₁ ∧ IsOddPart F C₂ ∧ Disjoint C₁ C₂

/-- States go to states injectively, and a link at an image comes from a link. -/
structure IsTransfer (F : SideFlow o h s) (F' : SideFlow o h' s') (f : Set N → Set N) : Prop where
  /-- The image of a state is a state. -/
  state : ∀ y, F.IsState y → F'.IsState (f y)
  /-- Different states have different images. -/
  injOn : InjOn f {y | F.IsState y}
  /-- A state linked to an image is the image of a linked state. -/
  lift : ∀ x y', F.IsState x → F'.IsState y' → IsLinked F' (f x) y' →
    ∃ y, F.IsState y ∧ f y = y' ∧ IsLinked F x y

/-- Every flow of the first side has a transfer to a flow of the second. -/
def Transfers (o : Manifold.Orientation (𝓡 3) N) (h s h' s' : N → ℝ) : Prop :=
  ∀ F : SideFlow o h s, ∃ (F' : SideFlow o h' s') (f : Set N → Set N), IsTransfer F F' f

/-- Every flow of the first side has a transfer to a flow of the second with as many zeros. -/
def Carries (o : Manifold.Orientation (𝓡 3) N) (h s h' s' : N → ℝ) : Prop :=
  ∀ F : SideFlow o h s, ∃ (F' : SideFlow o h' s') (f : Set N → Set N),
    IsTransfer F F' f ∧ F'.size = F.size

/-- A carriage of flows gives transfers. -/
theorem Carries.transfers (H : Carries o h s h' s') : Transfers o h s h' s' := fun F => by
  obtain ⟨F', f, hf, -⟩ := H F
  exact ⟨F', f, hf⟩

namespace IsTransfer

variable {F' : SideFlow o h' s'} {f : Set N → Set N}

/-- Transfers compose. -/
theorem comp {F'' : SideFlow o h'' s''} {g : Set N → Set N} (hg : IsTransfer F' F'' g)
    (hf : IsTransfer F F' f) : IsTransfer F F'' (g ∘ f) := by
  refine ⟨fun y hy => hg.state _ (hf.state y hy),
    hg.injOn.comp hf.injOn fun y hy => hf.state y hy, fun x y'' hx hy'' hl => ?_⟩
  obtain ⟨y', hy', rfl, hl'⟩ := hg.lift _ _ (hf.state x hx) hy'' hl
  obtain ⟨y, hy, rfl, hl₀⟩ := hf.lift _ _ hx hy' hl'
  exact ⟨y, hy, rfl, hl₀⟩

/-- The image of an odd part is an odd part. -/
theorem image (hf : IsTransfer F F' f) {C : Set (Set N)} (hC : IsOddPart F C) :
    IsOddPart F' (f '' C) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hf.state y (hC.state y hy)
  · rintro _ ⟨y, hy, rfl⟩ z' hz' hl
    obtain ⟨z, hz, rfl, hl'⟩ := hf.lift y z' (hC.state y hy) hz' hl
    exact mem_image_of_mem f (hC.closed y hy z hz hl')
  · rw [(hf.injOn.mono fun y hy => hC.state y hy).ncard_image]
    exact hC.odd

/-- The image of an isolated state is isolated. -/
theorem isIsolated (hf : IsTransfer F F' f) {x : Set N} (hx : F.IsIsolated x) :
    F'.IsIsolated (f x) := by
  refine ⟨hf.state x hx.1, fun y' D hy' hD hnn q hq => by_contra fun hne => ?_⟩
  obtain ⟨y, hy, -, hl⟩ := hf.lift x y' hx.1 hy' ⟨D, hD, hnn, q, hq, hne⟩
  exact not_isLinked_of_isIsolated hx hy hl

end IsTransfer

namespace Transfers

/-- Transfers compose. -/
theorem trans (H₁ : Transfers o h s h' s') (H₂ : Transfers o h' s' h'' s'') :
    Transfers o h s h'' s'' := fun F => by
  obtain ⟨F', f, hf⟩ := H₁ F
  obtain ⟨F'', g, hg⟩ := H₂ F'
  exact ⟨F'', g ∘ f, hg.comp hf⟩

/-- Transfers carry two parts along. -/
theorem hasTwoParts (H : Transfers o h s h' s') (hP : HasTwoParts o h s) :
    HasTwoParts o h' s' := by
  obtain ⟨F, C₁, C₂, ⟨x, hx⟩, h₁, h₂, hd⟩ := hP
  obtain ⟨F', f, hf⟩ := H F
  exact ⟨F', f '' C₁, f '' C₂, ⟨f x, hf.isIsolated hx⟩, hf.image h₁, hf.image h₂,
    disjoint_image_image fun y hy z hz he => disjoint_left.1 hd hy
      ((hf.injOn (h₁.state y hy) (h₂.state z hz) he).symm ▸ hz)⟩

/-- Transfers carry isolated flows along. -/
theorem hasIsolatedFlow (H : Transfers o h s h' s') (hP : HasIsolatedFlow o h s) :
    HasIsolatedFlow o h' s' := by
  obtain ⟨F, x, hx⟩ := hP
  obtain ⟨F', f, hf⟩ := H F
  exact ⟨F', f x, hf.isIsolated hx⟩

end Transfers

/-- Carriages of flows compose. -/
theorem Carries.trans (H₁ : Carries o h s h' s') (H₂ : Carries o h' s' h'' s'') :
    Carries o h s h'' s'' := fun F => by
  obtain ⟨F', f, hf, h₁⟩ := H₁ F
  obtain ⟨F'', g, hg, h₂⟩ := H₂ F'
  exact ⟨F'', g ∘ f, hg.comp hf, h₂.trans h₁⟩

/-- The identity transfers a flow to one with the same field on the same side. -/
theorem isTransfer_ofEdge (F : SideFlow o h s) {h' s' : N → ℝ} (hpos : ∀ x, 0 < h x ↔ 0 < h' x)
    (hzero : ∀ x, h x = 0 ↔ h' x = 0)
    (hsign : ∀ x, h x = 0 → (0 < s x ↔ 0 < s' x) ∧ (s x = 0 ↔ s' x = 0))
    (hedge : ∃ c : N → ℝ, Continuous c ∧
      ∀ x, h' x = 0 → 0 < c x ∧ rateAlong F.field h' x = -(c x * s' x))
    (hrate : ∀ x, h' x = 0 → s' x = 0 → 0 < rateAlong F.field s' x) :
    IsTransfer F (F.ofEdge hpos hzero hsign hedge hrate) id := by
  refine ⟨fun y hy => (F.isState_ofEdge_iff hpos hzero hsign hedge hrate).2 hy,
    injOn_id _, fun x y' _ hy' hl => ?_⟩
  obtain ⟨D, hD, hnn, hne⟩ := hl
  rw [F.regular_ofEdge] at hnn hne
  exact ⟨y', (F.isState_ofEdge_iff hpos hzero hsign hedge hrate).1 hy', rfl, D,
    hD.imp (SideFlow.IsDomain.of_ofEdge F hpos hzero hsign hedge hrate)
      (SideFlow.IsDomain.of_ofEdge F hpos hzero hsign hedge hrate), hnn, hne⟩

/-- The image transfers a flow to its image under an orientation preserving diffeomorphism. -/
theorem isTransfer_map (F : SideFlow o h s) (Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (hΦ : o.Preserves o Φ)
    (hh : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) h) (hs : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) s) :
    IsTransfer F (F.map Φ hΦ hh hs) (Φ '' ·) := by
  refine ⟨fun y hy => (SideFlow.isState_map_iff Φ F hΦ hh hs).2 hy,
    Φ.injective.image_injective.injOn, fun x y' hx hy' ⟨D, hD, hnn, q, hq, hne⟩ => ?_⟩
  obtain ⟨y, rfl⟩ := Φ.surjective.image_surjective y'
  rw [SideFlow.regular_map] at hnn hq
  obtain ⟨r, hr, rfl⟩ := hq
  exact ⟨y, (SideFlow.isState_map_iff Φ F hΦ hh hs).1 hy', rfl, D ∘ Φ,
    hD.imp (SideFlow.IsDomain.of_map Φ F hΦ hh hs) (SideFlow.IsDomain.of_map Φ F hΦ hh hs),
    fun p hp => hnn _ (mem_image_of_mem Φ hp), r, hr, hne⟩

variable [T2Space N] [CompactSpace N]

/-- A diffeomorphism that takes the side and the signs on its edge to those of a second side and
sign carries flows. -/
theorem carries_of_diffeomorph (Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (hΦ : o.Preserves o Φ)
    (hh : Chartwise.IsCompactSide h) (hh' : Chartwise.IsCompactSide h')
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hs' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s')
    (ht : ∀ x, h x = 0 → s x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, s y)) x))
    (ht' : ∀ x, h' x = 0 → s' x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h' y, s' y)) x))
    (hpos : ∀ x, 0 < h' (Φ x) ↔ 0 < h x) (hzero : ∀ x, h' (Φ x) = 0 ↔ h x = 0)
    (hsign : ∀ x, h x = 0 → (0 < s' (Φ x) ↔ 0 < s x) ∧ (s' (Φ x) = 0 ↔ s x = 0)) :
    Carries o h s h' s' := fun F =>
  ⟨F.carry Φ hΦ hh hh' hs hs' ht ht' hpos hzero hsign, _,
    (isTransfer_ofEdge _ _ _ _ _ _).comp (isTransfer_map F Φ hΦ _ _), rfl⟩

/-- A diffeomorphism that takes the side and the signs on its edge to those of a second side and
sign gives transfers. -/
theorem transfers_of_diffeomorph (Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (hΦ : o.Preserves o Φ)
    (hh : Chartwise.IsCompactSide h) (hh' : Chartwise.IsCompactSide h')
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hs' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s')
    (ht : ∀ x, h x = 0 → s x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, s y)) x))
    (ht' : ∀ x, h' x = 0 → s' x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h' y, s' y)) x))
    (hpos : ∀ x, 0 < h' (Φ x) ↔ 0 < h x) (hzero : ∀ x, h' (Φ x) = 0 ↔ h x = 0)
    (hsign : ∀ x, h x = 0 → (0 < s' (Φ x) ↔ 0 < s x) ∧ (s' (Φ x) = 0 ↔ s x = 0)) :
    Transfers o h s h' s' :=
  (carries_of_diffeomorph Φ hΦ hh hh' hs hs' ht ht' hpos hzero hsign).transfers

/-- A state is determined by the regular values of a domain from it: when they all vanish the two
states are equal. -/
theorem eq_of_isDomain_eq_zero (F : SideFlow o h s) (hh : Chartwise.IsCompactSide h)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) {x y : Set N} (hx : F.IsState x) (hy : F.IsState y)
    {D : N → ℤ} (hD : F.IsDomain x y D) (h0 : ∀ q ∈ F.regular, D q = 0) : x = y := by
  classical
  obtain ⟨φ, hφ⟩ := exists_isFlowOf F.contMDiff_field
  have hiff : ∀ i j, ∀ q ∈ F.connection i j, q ∈ x ↔ q ∈ y := by
    intro i j q hq
    obtain ⟨e, v, hqe, he0, hsum, hev⟩ := F.exists_quadrants hh hs hφ hD hq
    have hv : ∀ b₀ b₁, v b₀ b₁ = 0 := by
      intro b₀ b₁
      set w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2
        ![bif b₀ then (1 : ℝ) else -1, bif b₁ then (1 : ℝ) else -1, 0] with hw
      have hct : Continuous fun t : ℝ => t • w := continuous_id.smul continuous_const
      have hlim : Tendsto (fun t : ℝ => t • w) (𝓝[>] 0) (𝓝 (e q)) := by
        rw [he0, ← zero_smul ℝ w]
        exact (hct.tendsto 0).mono_left nhdsWithin_le_nhds
      have htend : Tendsto (fun t : ℝ => e.symm (t • w)) (𝓝[>] 0) (𝓝 q) := by
        have h2 := (e.continuousAt_symm (e.map_source hqe)).tendsto.comp hlim
        rwa [e.left_inv hqe] at h2
      have htgt : ∀ᶠ t : ℝ in 𝓝[>] 0, t • w ∈ e.target :=
        hlim.eventually (e.open_target.mem_nhds (e.map_source hqe))
      obtain ⟨t, ⟨hr, hval, -⟩, htt, ht⟩ :=
        ((htend.eventually hev).and (htgt.and self_mem_nhdsWithin)).exists
      rw [e.right_inv htt] at hr hval
      have ht0 : (0 : ℝ) < t := ht
      have c0 : (t • w) 0 = t * (bif b₀ then (1 : ℝ) else -1) := by simp [hw]
      have c1 : (t • w) 1 = t * (bif b₁ then (1 : ℝ) else -1) := by simp [hw]
      have hreg : e.symm (t • w) ∈ F.regular := hr.2
        ⟨by rw [c0]; cases b₀ <;> simp [ht0.ne'], by rw [c1]; cases b₁ <;> simp [ht0.ne']⟩
      have h2 := (hval hreg).symm.trans (h0 _ hreg)
      rw [c0, c1] at h2
      cases b₀ <;> cases b₁ <;> simpa [ht0, not_lt.2 ht0.le] using h2
    simp only [hv, sub_zero, add_zero] at hsum
    by_cases h1 : q ∈ x <;> by_cases h2 : q ∈ y <;> simp [h1, h2] at hsum ⊢
  have hsub : ∀ {z : Set N}, F.IsState z → ∀ q ∈ z, ∃ i j, q ∈ F.connection i j := by
    rintro z ⟨σ, p, -, rfl⟩ q hq
    obtain ⟨i, hi⟩ := mem_iUnion.1 hq
    exact ⟨i, σ i, connectedComponentIn_subset _ _ hi⟩
  ext q
  constructor <;> intro hq
  · obtain ⟨i, j, hij⟩ := hsub hx q hq
    exact (hiff i j q hij).1 hq
  · obtain ⟨i, j, hij⟩ := hsub hy q hq
    exact (hiff i j q hij).2 hq

variable [PreconnectedSpace N] {H S : ℝ → N → ℝ}

/-- Two times between which some neighbourhood stays off the edge carry flows. -/
theorem carries_of_near
    (hH : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => H p.1 p.2)
    (hS : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => S p.1 p.2)
    {I : Set ℝ} (hI : Convex ℝ I) (hc : ∀ t ∈ I, Chartwise.IsCompactSide (H t))
    (ht : ∀ t ∈ I, ∀ x, H t x = 0 → S t x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (H t y, S t y)) x))
    {K : Set N} {x₀ : N} (hK : K ∈ 𝓝 x₀) (hKc : IsClosed K) {U : Set N} (hU : IsOpen U)
    (hKU : K ⊆ U) (hfree : ∀ t ∈ I, ∀ x ∈ U, H t x ≠ 0) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    Carries o (H a) (S a) (H b) (S b) := by
  let γ : ℝ → ℝ := fun r => a + r * (b - a)
  have hγI : ∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ I := fun r hr => by
    have := hI ha hb (sub_nonneg.2 hr.2) hr.1 (sub_add_cancel 1 r)
    simpa [γ, show a + r * (b - a) = (1 - r) * a + r * b by ring] using this
  have hγ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × N => ((γ p.1, p.2) : ℝ × N) :=
    ((show ContDiff ℝ ∞ γ by fun_prop).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hHs : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (H t) := fun t =>
    hH.comp (contMDiff_const.prodMk contMDiff_id)
  have hSs : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (S t) := fun t =>
    hS.comp (contMDiff_const.prodMk contMDiff_id)
  have hH' : Continuous fun p : ℝ × N => H (γ p.1) p.2 := (hH.comp hγ).continuous
  have hS' : Continuous fun p : ℝ × N => S (γ p.1) p.2 := (hS.comp hγ).continuous
  obtain ⟨e, hec, -, he0, heoff, heZ⟩ := exists_motion_of_family (M := N) (ι := Fin 2)
    (σ := ![fun p => H (γ p.1) p.2, fun p => S (γ p.1) p.2])
    (Z := ![{p | H (γ p.1) p.2 = 0}, {p | H (γ p.1) p.2 = 0 ∧ S (γ p.1) p.2 = 0}])
    (L := Uᶜ) (W := Kᶜ)
    (fun i => by fin_cases i <;> [exact hH.comp hγ; exact hS.comp hγ])
    (fun i => by
      fin_cases i
      · exact isClosed_eq hH' continuous_const
      · exact (isClosed_eq hH' continuous_const).inter (isClosed_eq hS' continuous_const))
    hU.isClosed_compl.isCompact hKc.isOpen_compl (compl_subset_compl.2 hKU)
    (fun i p hp hp1 hpU => by
      fin_cases i
      · exact hfree _ (hγI _ hp1) _ hpU hp
      · exact hfree _ (hγI _ hp1) _ hpU hp.1)
    (fun i p hp _ => by fin_cases i <;> [exact hp; exact hp.2])
    (fun r hr x _ v => by
      have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (H (γ r)) x :=
        (hHs _ x).mdifferentiableAt (by simp)
      by_cases hx : H (γ r) x = 0 ∧ S (γ r) x = 0
      · obtain ⟨w, hw0, hw1⟩ := (surjective_mfderiv_pair_iff hd
          ((hSs _ x).mdifferentiableAt (by simp))).1 (ht _ (hγI r hr) x hx.1 hx.2) (v 0) (v 1)
        exact ⟨w, fun i _ => by fin_cases i <;> [exact hw0; exact hw1]⟩
      by_cases hx0 : H (γ r) x = 0
      · let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (H (γ r)) x
        obtain ⟨w, hw⟩ := LinearMap.surjective (f := D.toLinearMap) (fun e =>
          (hc _ (hγI r hr)).regular x hx0
            (ContinuousLinearMap.ext fun u => LinearMap.congr_fun e u))
          (v 0)
        exact ⟨w, fun i hi => by fin_cases i <;> [exact hw; exact absurd hi hx]⟩
      · exact ⟨0, fun i hi => by fin_cases i <;> [exact absurd hi hx0; exact absurd hi hx]⟩)
    (fun i p hp _ => Eventually.of_forall fun q hq => by
      fin_cases i
      · exact hq 0 hp
      · exact ⟨hq 0 hp.1, hq 1 hp⟩)
  have hγ0 : γ 0 = a := by simp [γ]
  have hγ1 : γ 1 = b := by simp [γ]
  have hpres := preserves_of_eventually_eq_id o (e 1)
    (eventually_of_mem hK fun x hx => heoff 1 x (not_not_intro hx))
  have hcurve : ∀ x, Continuous fun r => (r, e r x) := fun x =>
    continuous_id.prodMk (hec.comp (continuous_id.prodMk continuous_const))
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hz : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x, H (γ r) (e r x) = 0 ↔ H a x = 0 := fun r hr x => by
    rw [← hγ0]
    exact heZ r hr 0 x
  have hz' : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x, H a x = 0 → (S (γ r) (e r x) = 0 ↔ S a x = 0) :=
    fun r hr x hx => by
    have h2 : (H (γ r) (e r x) = 0 ∧ S (γ r) (e r x) = 0) ↔ (H (γ 0) x = 0 ∧ S (γ 0) x = 0) :=
      heZ r hr 1 x
    rw [(hz r hr x).2 hx, hγ0, hx] at h2
    simpa using h2
  refine carries_of_diffeomorph (e 1) hpres (hc a ha) (hc b hb) (hSs a) (hSs b) (ht a ha)
    (ht b hb) (fun x => ?_) (fun x => hγ1 ▸ hz 1 h1m x) fun x hx =>
      ⟨?_, hγ1 ▸ hz' 1 h1m x hx⟩
  · have := pos_iff_of_zero_iff (g := fun r => H (γ r) (e r x))
      (hH'.comp (hcurve x)).continuousOn fun r hr => by rw [hz r hr x, he0, hγ0]
    simpa [hγ1, hγ0, he0] using this
  · have := pos_iff_of_zero_iff (g := fun r => S (γ r) (e r x))
      (hS'.comp (hcurve x)).continuousOn fun r hr => by rw [hz' r hr x hx, he0, hγ0]
    simpa [hγ1, hγ0, he0] using this

omit [PreconnectedSpace N] in
/-- On an empty manifold any two sides carry flows. -/
theorem carries_of_isEmpty [IsEmpty N] (hh : Chartwise.IsCompactSide h)
    (hh' : Chartwise.IsCompactSide h') (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hs' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s') : Carries o h s h' s' :=
  carries_of_diffeomorph (Diffeomorph.refl (𝓡 3) N ∞) (fun x => isEmptyElim x) hh hh' hs hs'
    (fun x => isEmptyElim x) (fun x => isEmptyElim x) (fun x => isEmptyElim x)
    (fun x => isEmptyElim x) (fun x => isEmptyElim x)

/-- **Carriage along a family.** A family of sides and signs that stay transverse carries flows
from its start to its end. -/
theorem carries_of_family
    (hH : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => H p.1 p.2)
    (hS : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => S p.1 p.2)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, Chartwise.IsCompactSide (H t))
    (ht : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H t x = 0 → S t x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (H t y, S t y)) x)) :
    Carries o (H 0) (S 0) (H 1) (S 1) := by
  refine (isPreconnected_Icc.induction₂
    (fun a b => Carries o (H a) (S a) (H b) (S b) ∧ Carries o (H b) (S b) (H a) (S a))
    (fun t₀ ht₀ => ?_) (fun _ _ _ _ _ _ h₁ h₂ => ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩)
    (fun _ _ _ _ h₁ => h₁.symm) (left_mem_Icc.2 (zero_le_one' ℝ))
    (right_mem_Icc.2 zero_le_one)).1
  have hSs : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (S t) := fun t =>
    hS.comp (contMDiff_const.prodMk contMDiff_id)
  rcases isEmpty_or_nonempty N with hN | hN
  · exact eventually_of_mem self_mem_nhdsWithin fun b hb =>
      ⟨carries_of_isEmpty (hc t₀ ht₀) (hc b hb) (hSs _) (hSs _),
        carries_of_isEmpty (hc b hb) (hc t₀ ht₀) (hSs _) (hSs _)⟩
  obtain ⟨x₀, hx₀⟩ := (dense_setOf_ne_zero (hc t₀ ht₀).regular).nonempty
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1
    ((isOpen_ne_fun hH.continuous continuous_const).mem_nhds
      (show (t₀, x₀) ∈ {p : ℝ × N | H p.1 p.2 ≠ 0} from hx₀))
  obtain ⟨U, hUB, hU, hxU⟩ := mem_nhds_iff.1 hB
  obtain ⟨K, hK, hKc, hKU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hxU)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hA
  have hI : Convex ℝ (Icc (0 : ℝ) 1 ∩ Metric.ball t₀ δ) :=
    (convex_Icc _ _).inter (convex_ball _ _)
  have hfree : ∀ t ∈ Icc (0 : ℝ) 1 ∩ Metric.ball t₀ δ, ∀ x ∈ U, H t x ≠ 0 :=
    fun t htm x hx => hAB (mk_mem_prod (hball htm.2) (hUB hx))
  refine mem_of_superset (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds t₀ hδ)) fun b hb => ?_
  exact ⟨carries_of_near hH hS hI (fun t h => hc t h.1) (fun t h => ht t h.1) hK hKc hU hKU hfree
      ⟨ht₀, Metric.mem_ball_self hδ⟩ hb,
    carries_of_near hH hS hI (fun t h => hc t h.1) (fun t h => ht t h.1) hK hKc hU hKU hfree hb
      ⟨ht₀, Metric.mem_ball_self hδ⟩⟩

/-- **Transfers along a family.** A family of sides and signs that stay transverse gives
transfers from its start to its end. -/
theorem transfers_of_family
    (hH : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => H p.1 p.2)
    (hS : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => S p.1 p.2)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, Chartwise.IsCompactSide (H t))
    (ht : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H t x = 0 → S t x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (H t y, S t y)) x)) :
    Transfers o (H 0) (S 0) (H 1) (S 1) :=
  (carries_of_family hH hS hc ht).transfers

end FarFloer.FibredDetection
