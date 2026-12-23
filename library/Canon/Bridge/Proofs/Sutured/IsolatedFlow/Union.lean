/-
Isolated flows on finitely many disjoint sides make one.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Basic
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.GradientField
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Side flows on disjoint sides

A side that falls into finitely many disjoint closed sides, each with an isolated flow for a
positive multiple of the function on the edge, has an isolated flow: the fields and heights are
glued by bump functions, an orbit in the open side stays in one of the pieces, so a state is a
family of states and a domain a family of domains.

## Main results

* `Canon.Sutured.hasIsolatedFlow_of_disjoint`
-/

noncomputable section

open Set Filter Topology Function Module
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The part of the open side in one of finitely many disjoint closed pieces is open. -/
theorem isOpen_pos_of_eventuallyEq {h : N → ℝ} (hh : Continuous h) {g : N → ℝ}
    (hloc : ∀ x, 0 ≤ g x → g =ᶠ[𝓝 x] h) : IsOpen {x | 0 < g x} := by
  refine isOpen_iff_mem_nhds.2 fun x (hx : 0 < g x) => ?_
  have hx' : 0 < h x := (hloc x hx.le).eq_of_nhds ▸ hx
  filter_upwards [hloc x hx.le, hh.continuousAt.eventually (lt_mem_nhds hx')] with y hy hy'
  exact hy.trans_gt hy'

omit [IsManifold (𝓡 3) ∞ N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- An orbit of the open side that tends to a point of one piece runs in that piece. -/
private theorem pos_of_tendsto {ι : Type*} {h : N → ℝ} {H : ι → N → ℝ}
    (hclosed : ∀ i, IsClosed {x | 0 ≤ H i x})
    (hdisj : Pairwise (Disjoint on fun i => {x | 0 ≤ H i x}))
    (hcover : ∀ x, 0 < h x → ∃ i, 0 < H i x) (hopen : ∀ i, IsOpen {x | 0 < H i x})
    {c : ℝ → N} {S : Set ℝ} {l : Filter ℝ} [l.NeBot] (hS : IsPreconnected S) (hl : S ∈ l)
    (hc : ContinuousOn c S) (hpos : ∀ t ∈ S, 0 < h (c t)) {p : N} {i : ι} (hp : 0 ≤ H i p)
    (hlim : Tendsto c l (𝓝 p)) : ∀ t ∈ S, 0 < H i (c t) := by
  intro t ht
  obtain ⟨j, hj⟩ := hcover _ (hpos t ht)
  have hall : c '' S ⊆ {x | 0 < H j x} := by
    refine (hS.image c hc).subset_left_of_subset_union (hopen j)
      (isOpen_biUnion fun k (_ : k ∈ ({k | k ≠ j} : Set ι)) => hopen k) ?_ ?_
      ⟨c t, mem_image_of_mem c ht, hj⟩
    · refine disjoint_iUnion₂_right.2 fun k hk => ?_
      exact (hdisj (Ne.symm hk)).mono (fun x (hx : 0 < H j x) => hx.le)
        fun x (hx : 0 < H k x) => hx.le
    · rintro - ⟨u, hu, rfl⟩
      obtain ⟨k, hk⟩ := hcover _ (hpos u hu)
      by_cases hkj : k = j
      · exact Or.inl (hkj ▸ hk)
      · exact Or.inr (mem_biUnion hkj hk)
  obtain rfl : j = i := by
    by_contra hne
    have hpj : p ∈ {x | 0 ≤ H j x} := (hclosed j).mem_of_tendsto hlim
      (mem_of_superset hl fun u hu => (show 0 < H j (c u) from hall (mem_image_of_mem c hu)).le)
    exact disjoint_left.1 (hdisj hne) hpj hp
  exact hj

omit [IsManifold (𝓡 3) ∞ N] in
private theorem rateAlong_congr {X Y : N → EuclideanSpace ℝ (Fin 3)} {u v : N → ℝ} {x : N}
    (hXY : X x = Y x) (huv : u =ᶠ[𝓝 x] v) : rateAlong X u x = rateAlong Y v x := by
  rw [rateAlong, rateAlong, huv.mfderiv_eq, hXY]
  rfl

omit [IsManifold (𝓡 3) ∞ N] in
private theorem rateAlong_const_mul {X : N → EuclideanSpace ℝ (Fin 3)} {u : N → ℝ} {x : N}
    (hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u x) (a : ℝ) :
    rateAlong X (fun y => a * u y) x = a * rateAlong X u x := by
  have h : (fun y => a * u y) = a • u := funext fun y => rfl
  rw [rateAlong, rateAlong, h, const_smul_mfderiv hu a]
  rfl

variable [T2Space N] [CompactSpace N] {o : Manifold.Orientation (𝓡 3) N}

/-- **Flows on disjoint sides make one.** If the side `0 ≤ h` falls into finitely many disjoint
closed pieces `0 ≤ H i`, next to which `H i` is `h`, and each has an isolated flow for a positive
multiple of `s`, then the side has one for `s`. -/
theorem hasIsolatedFlow_of_disjoint {ι : Type*} [Finite ι] {h s : N → ℝ} (hh : Continuous h)
    (hs : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) s) {H : ι → N → ℝ} {C : ι → ℝ}
    (hclosed : ∀ i, IsClosed {x | 0 ≤ H i x})
    (hdisj : Pairwise (Disjoint on fun i => {x | 0 ≤ H i x}))
    (hcover : {x | 0 ≤ h x} = ⋃ i, {x | 0 ≤ H i x})
    (hloc : ∀ i x, 0 ≤ H i x → H i =ᶠ[𝓝 x] h) (hC : ∀ i, 0 < C i)
    (hflow : ∀ i, HasIsolatedFlow o (H i) fun x => C i * s x) : HasIsolatedFlow o h s := by
  classical
  have := Fintype.ofFinite ι
  choose F x₀ hx₀ using hflow
  have hval : ∀ i x, 0 ≤ H i x → H i x = h x := fun i x hx => (hloc i x hx).eq_of_nhds
  have hmem : ∀ x, 0 ≤ h x → ∃ i, 0 ≤ H i x := fun x hx => mem_iUnion.1 (hcover.le hx)
  have hcover' : ∀ x, 0 < h x → ∃ i, 0 < H i x := fun x hx => by
    obtain ⟨i, hi⟩ := hmem x hx.le
    exact ⟨i, (hval i x hi).trans_gt hx⟩
  have hopen : ∀ i, IsOpen {x | 0 < H i x} := fun i => isOpen_pos_of_eventuallyEq hh (hloc i)
  have huniq : ∀ {i j x}, 0 ≤ H i x → 0 ≤ H j x → i = j := fun {i j x} hi hj => by
    by_contra hne
    exact disjoint_left.1 (hdisj hne) hi hj
  have hpos : ∀ {i x}, 0 < H i x → 0 < h x := fun {i x} hx => hval i x hx.le ▸ hx
  have hsplit : ∀ i, ∃ f : C^∞⟮𝓡 3, N; 𝓘(ℝ), ℝ⟯,
      (∀ᶠ x in 𝓝ˢ (⋃ j ∈ ({j | j ≠ i} : Set ι), {x | 0 ≤ H j x}), f x = 0) ∧
        (∀ᶠ x in 𝓝ˢ {x | 0 ≤ H i x}, f x = 1) := fun i => by
    obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 3)
      ((Set.toFinite ({j | j ≠ i} : Set ι)).isClosed_biUnion fun j _ => hclosed j) (hclosed i)
      (disjoint_iUnion₂_left.2 fun j hj => hdisj hj)
    exact ⟨f, hf0, hf1⟩
  choose f hf0 hf1 using hsplit
  have hf : ∀ i x, 0 ≤ H i x → ∀ᶠ y in 𝓝 x, ∀ j, f j y = if j = i then 1 else 0 := by
    intro i x hx
    refine eventually_all.2 fun j => ?_
    rcases eq_or_ne j i with rfl | hji
    · simpa using Filter.Eventually.filter_mono
        (nhds_le_nhdsSet (show x ∈ {x | 0 ≤ H j x} from hx)) (hf1 j)
    · simpa [hji] using Filter.Eventually.filter_mono
        (nhds_le_nhdsSet (mem_biUnion (t := fun k => {x | 0 ≤ H k x})
          (show i ∈ ({k | k ≠ j} : Set ι) from hji.symm) hx)) (hf0 j)
  set X : N → EuclideanSpace ℝ (Fin 3) := fun x => ∑ i, f i x • (F i).field x with hXdef
  set G : N → ℝ := fun x => ∑ i, f i x * (F i).height x with hGdef
  have hX : ∀ i x, 0 ≤ H i x → X =ᶠ[𝓝 x] (F i).field := fun i x hx => by
    filter_upwards [hf i x hx] with y hy
    simp [hXdef, hy]
  have hG : ∀ i x, 0 ≤ H i x → G =ᶠ[𝓝 x] (F i).height := fun i x hx => by
    filter_upwards [hf i x hx] with y hy
    simp [hGdef, hy]
  have hXv : ∀ i x, 0 ≤ H i x → X x = (F i).field x := fun i x hx => (hX i x hx).eq_of_nhds
  -- the discs at the zeros of one piece are read in that piece
  have hun : ∀ i p, 0 ≤ H i p →
      unstableIn h X p = unstableIn (H i) (F i).field p := fun i p hp => by
    refine Set.ext fun x =>
      ⟨fun ⟨c, hc, hcp, hc0, hlim⟩ => ?_, fun ⟨c, hc, hcp, hc0, hlim⟩ => ?_⟩
    · have hin := pos_of_tendsto hclosed hdisj hcover' hopen isPreconnected_Iic (Iic_mem_atBot 0)
        hc.continuousOn hcp hp hlim
      refine ⟨c, fun t ht => ?_, hin, hc0, hlim⟩
      simpa only [hXv i _ (hin t ht).le] using hc t ht
    · refine ⟨c, fun t ht => ?_, fun t ht => hpos (hcp t ht), hc0, hlim⟩
      simpa only [hXv i _ (hcp t ht).le] using hc t ht
  have hst : ∀ i p, 0 ≤ H i p →
      stableIn h X p = stableIn (H i) (F i).field p := fun i p hp => by
    refine Set.ext fun x =>
      ⟨fun ⟨c, hc, hcp, hc0, hlim⟩ => ?_, fun ⟨c, hc, hcp, hc0, hlim⟩ => ?_⟩
    · have hin := pos_of_tendsto hclosed hdisj hcover' hopen isPreconnected_Ici (Ici_mem_atTop 0)
        hc.continuousOn hcp hp hlim
      refine ⟨c, fun t ht => ?_, hin, hc0, hlim⟩
      simpa only [hXv i _ (hin t ht).le] using hc t ht
    · refine ⟨c, fun t ht => ?_, fun t ht => hpos (hcp t ht), hc0, hlim⟩
      simpa only [hXv i _ (hcp t ht).le] using hc t ht
  have hunH : ∀ {i p x}, x ∈ unstableIn (H i) (F i).field p → 0 < H i x :=
    fun {i p x} ⟨c, _, hcp, hc0, _⟩ => hc0 ▸ hcp 0 self_mem_Iic
  have hstH : ∀ {i p x}, x ∈ stableIn (H i) (F i).field p → 0 < H i x :=
    fun {i p x} ⟨c, _, hcp, hc0, _⟩ => hc0 ▸ hcp 0 self_mem_Ici
  set e : (Σ i, Fin (F i).size) ≃ Fin (Fintype.card (Σ i, Fin (F i).size)) :=
    Fintype.equivFin _ with hedef
  set lo : (Σ i, Fin (F i).size) → N := fun a => (F a.1).low a.2 with hlo
  set hi' : (Σ i, Fin (F i).size) → N := fun a => (F a.1).high a.2 with hhi
  have hlow : ∀ a, 0 ≤ H a.1 (lo a) := fun a => ((F a.1).low_zero a.2).1.le
  have hhigh : ∀ a, 0 ≤ H a.1 (hi' a) := fun a => ((F a.1).high_zero a.2).1.le
  have hcX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N) :=
    ContMDiff.sum_section (F := EuclideanSpace ℝ (Fin 3))
      (V := (TangentSpace (𝓡 3) : N → Type))
      (t := fun i x => (f i x • (F i).field x : TangentSpace (𝓡 3) x))
      fun i _ => (f i).contMDiff.smul_section (F i).contMDiff_field
  have hcG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G :=
    contMDiff_finsetSum fun i _ => (f i).contMDiff.mul (F i).contMDiff_height
  choose c hc hcpos using fun i => (F i).rate_edge
  let P : SideFlow o h s :=
  { field := X
    height := G
    size := Fintype.card (Σ i, Fin (F i).size)
    low := fun a => lo (e.symm a)
    high := fun a => hi' (e.symm a)
    contMDiff_field := hcX
    contMDiff_height := hcG
    injective := by
      have key : Injective (Sum.elim lo hi') := by
        rintro (⟨i, a⟩ | ⟨i, a⟩) (⟨j, b⟩ | ⟨j, b⟩) hab <;>
          simp only [Sum.elim_inl, Sum.elim_inr] at hab
        · obtain rfl := huniq (hlow ⟨i, a⟩) (hab ▸ hlow ⟨j, b⟩)
          have := (F i).injective (a₁ := .inl a) (a₂ := .inl b) hab
          simpa using this
        · obtain rfl := huniq (hlow ⟨i, a⟩) (hab ▸ hhigh ⟨j, b⟩)
          simpa using (F i).injective (a₁ := .inl a) (a₂ := .inr b) hab
        · obtain rfl := huniq (hhigh ⟨i, a⟩) (hab ▸ hlow ⟨j, b⟩)
          simpa using (F i).injective (a₁ := .inr a) (a₂ := .inl b) hab
        · obtain rfl := huniq (hhigh ⟨i, a⟩) (hab ▸ hhigh ⟨j, b⟩)
          have := (F i).injective (a₁ := .inr a) (a₂ := .inr b) hab
          simpa using this
      have := key.comp (Sum.map_injective.2 ⟨e.symm.injective, e.symm.injective⟩)
      rwa [Sum.elim_comp_map] at this
    low_zero := fun a => by
      obtain ⟨h0, hz, hneg⟩ := (F (e.symm a).1).low_zero (e.symm a).2
      exact ⟨hpos h0, hz.congr (hX _ _ h0.le), (hG _ _ h0.le).eq_of_nhds.trans_lt hneg⟩
    high_zero := fun a => by
      obtain ⟨h0, hz, hlt⟩ := (F (e.symm a).1).high_zero (e.symm a).2
      exact ⟨hpos h0, hz.congr (hX _ _ h0.le), (hG _ _ h0.le).eq_of_nhds.trans_gt hlt⟩
    zeros := fun x hx h0 => by
      obtain ⟨i, hi⟩ := hmem x hx
      rw [hXv i x hi] at h0
      rcases (F i).zeros x hi h0 with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact .inl ⟨e ⟨i, a⟩, congrArg lo (e.symm_apply_apply _)⟩
      · exact .inr ⟨e ⟨i, a⟩, congrArg hi' (e.symm_apply_apply _)⟩
    increases := fun x hx h0 => by
      obtain ⟨i, hi⟩ := hmem x hx
      rw [rateAlong_congr (hXv i x hi) (hG i x hi)]
      exact (F i).increases x hi (hXv i x hi ▸ h0)
    rate_edge := by
      refine ⟨fun x => ∑ i, f i x * (c i x * C i), continuous_finsetSum _ fun i _ =>
        (f i).contMDiff.continuous.mul ((hc i).mul continuous_const), fun x hx => ?_⟩
      obtain ⟨i, hi⟩ := hmem x hx.ge
      obtain ⟨hp, hr⟩ := hcpos i x ((hval i x hi).trans hx)
      have heq : (∑ j, f j x * (c j x * C j)) = c i x * C i := by
        simp [(hf i x hi).self_of_nhds]
      show 0 < (∑ j, f j x * (c j x * C j)) ∧
        rateAlong X h x = -((∑ j, f j x * (c j x * C j)) * s x)
      rw [heq]
      refine ⟨mul_pos hp (hC i), ?_⟩
      rw [rateAlong_congr (hXv i x hi) (hloc i x hi).symm, hr]
      ring
    rate_sign := fun x hx hsx => by
      obtain ⟨i, hi⟩ := hmem x hx.ge
      have := (F i).rate_sign x ((hval i x hi).trans hx) (by simp [hsx])
      rw [rateAlong_const_mul (hs x)] at this
      rw [rateAlong_congr (hXv i x hi) EventuallyEq.rfl]
      exact pos_of_mul_pos_right this (hC i).le
    height_edge := fun x hx => by
      obtain ⟨i, hi⟩ := hmem x hx.ge
      obtain ⟨h1, h2⟩ := (F i).height_edge x ((hval i x hi).trans hx)
      rw [(hG i x hi).eq_of_nhds, h1, h2]
      exact ⟨mul_pos_iff_of_pos_left (hC i), mul_eq_zero_iff_left (hC i).ne'⟩
    no_low_low := fun a b hab => by
      show Disjoint (unstableIn h X (lo (e.symm a))) (stableIn h X (lo (e.symm b)))
      rw [hun _ _ (hlow (e.symm a)), hst _ _ (hlow (e.symm b))]
      refine disjoint_left.2 fun x h1 h2 => ?_
      have hne := e.symm.injective.ne hab
      generalize e.symm a = a' at h1 hne
      generalize e.symm b = b' at h2 hne
      obtain ⟨i, a'⟩ := a'
      obtain ⟨j, b'⟩ := b'
      obtain rfl := huniq (hunH h1).le (hstH h2).le
      exact disjoint_left.1 ((F i).no_low_low a' b' fun h => hne (h ▸ rfl)) h1 h2
    no_high_high := fun a b hab => by
      show Disjoint (unstableIn h X (hi' (e.symm a))) (stableIn h X (hi' (e.symm b)))
      rw [hun _ _ (hhigh (e.symm a)), hst _ _ (hhigh (e.symm b))]
      refine disjoint_left.2 fun x h1 h2 => ?_
      have hne := e.symm.injective.ne hab
      generalize e.symm a = a' at h1 hne
      generalize e.symm b = b' at h2 hne
      obtain ⟨i, a'⟩ := a'
      obtain ⟨j, b'⟩ := b'
      obtain rfl := huniq (hunH h1).le (hstH h2).le
      exact disjoint_left.1 ((F i).no_high_high a' b' fun h => hne (h ▸ rfl)) h1 h2
    transverse := fun a b p hp => by
      obtain ⟨⟨i, a'⟩, rfl⟩ := e.surjective a
      obtain ⟨⟨j, b'⟩, rfl⟩ := e.surjective b
      simp only [Equiv.symm_apply_apply] at hp ⊢
      rw [hun i _ (hlow ⟨i, a'⟩), hst j _ (hhigh ⟨j, b'⟩)] at hp
      obtain rfl := huniq (hunH hp.1).le (hstH hp.2).le
      obtain ⟨d, hd, hpd, hd0, hb, hv, hsep⟩ := (F i).transverse a' b' p hp
      refine ⟨d, hd, hpd, hd0, hb, fun x hx => ⟨hpos (hv x hx).1, ?_⟩, fun x hx => ?_⟩
      · rw [hXv i x (hv x hx).1.le]
        exact (hv x hx).2
      obtain ⟨h1, h2, h3, h4⟩ := hsep x hx
      refine ⟨by rw [hun i _ (hlow ⟨i, a'⟩)]; exact h1,
        by rw [hst i _ (hhigh ⟨i, b'⟩)]; exact h2, fun k hk => ?_, fun k hk => ?_⟩
      · obtain ⟨⟨l, k'⟩, rfl⟩ := e.surjective k
        simp only [Equiv.symm_apply_apply]
        rw [hun l _ (hlow ⟨l, k'⟩)]
        intro hmem'
        obtain rfl := huniq (hv x hx).1.le (hunH hmem').le
        exact h3 k' (fun heq => hk (by rw [heq])) hmem'
      · obtain ⟨⟨l, k'⟩, rfl⟩ := e.surjective k
        simp only [Equiv.symm_apply_apply]
        rw [hst l _ (hhigh ⟨l, k'⟩)]
        intro hmem'
        obtain rfl := huniq (hv x hx).1.le (hstH hmem').le
        exact h4 k' (fun heq => hk (by rw [heq])) hmem' }
  have hconn : ∀ i a b, P.connection (e ⟨i, a⟩) (e ⟨i, b⟩) = (F i).connection a b := by
    intro i a b
    simp only [SideFlow.connection, P, Equiv.symm_apply_apply]
    rw [hun i _ (hlow ⟨i, a⟩), hst i _ (hhigh ⟨i, b⟩)]
  have hconn' : ∀ i j a b {q : N}, q ∈ P.connection (e ⟨i, a⟩) (e ⟨j, b⟩) → i = j := by
    intro i j a b q hq
    simp only [SideFlow.connection, P, Equiv.symm_apply_apply] at hq
    rw [hun i _ (hlow ⟨i, a⟩), hst j _ (hhigh ⟨j, b⟩)] at hq
    exact huniq (hunH hq.1).le (hstH hq.2).le
  have hreg : ∀ i, (F i).regular = P.regular ∩ {x | 0 < H i x} := by
    intro i
    refine Set.ext fun x => ⟨fun ⟨hx, hn⟩ => ⟨⟨hpos hx, fun hu => hn ?_⟩, hx⟩,
      fun ⟨⟨_, hn⟩, hx⟩ => ⟨hx, fun hu => hn ?_⟩⟩
    · rcases hu with hu | hu <;> obtain ⟨a, ha⟩ := mem_iUnion.1 hu <;>
        obtain ⟨⟨j, a⟩, rfl⟩ := e.surjective a <;>
        simp only [P, Equiv.symm_apply_apply] at ha
      · rw [hun j _ (hlow ⟨j, a⟩), hst j _ (hlow ⟨j, a⟩)] at ha
        obtain rfl : i = j := huniq hx.le (ha.elim hunH hstH).le
        exact .inl (mem_iUnion.2 ⟨a, ha⟩)
      · rw [hun j _ (hhigh ⟨j, a⟩), hst j _ (hhigh ⟨j, a⟩)] at ha
        obtain rfl : i = j := huniq hx.le (ha.elim hunH hstH).le
        exact .inr (mem_iUnion.2 ⟨a, ha⟩)
    · rcases hu with hu | hu <;> obtain ⟨a, ha⟩ := mem_iUnion.1 hu
      · refine .inl (mem_iUnion.2 ⟨e ⟨i, a⟩, ?_⟩)
        simp only [P, Equiv.symm_apply_apply]
        rwa [hun i _ (hlow ⟨i, a⟩), hst i _ (hlow ⟨i, a⟩)]
      · refine .inr (mem_iUnion.2 ⟨e ⟨i, a⟩, ?_⟩)
        simp only [P, Equiv.symm_apply_apply]
        rwa [hun i _ (hhigh ⟨i, a⟩), hst i _ (hhigh ⟨i, a⟩)]
  choose σ₀ p₀ hp₀ hx₀eq using fun i => (hx₀ i).1
  set q₀ : (Σ i, Fin (F i).size) → N := fun a => p₀ a.1 a.2 with hq₀
  have hxstate : P.IsState (⋃ i, x₀ i) := by
    refine ⟨(e.symm.trans (Equiv.sigmaCongrRight σ₀)).trans e,
      fun a => q₀ (e.symm a), fun a => ?_, ?_⟩
    · obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective a
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sigmaCongrRight_apply]
      rw [hconn]
      exact hp₀ i a
    · rw [← e.surjective.iUnion_comp, iUnion_sigma]
      simp only [hx₀eq, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sigmaCongrRight_apply,
        hconn, hq₀]
  refine ⟨P, ⋃ i, x₀ i, hxstate, fun y D hy hD hnn q hq => ?_⟩
  obtain ⟨i, hi⟩ := hcover' q hq.1
  obtain ⟨σ, p, hp, rfl⟩ := hy
  -- the state at the other end is a family of states
  have hsame : ∀ j a, (e.symm (σ (e ⟨j, a⟩))).1 = j := fun j a => by
    have := hp (e ⟨j, a⟩)
    obtain ⟨⟨k, b⟩, hkb⟩ := e.surjective (σ (e ⟨j, a⟩))
    rw [← hkb] at this ⊢
    simp [hconn' j k a b this]
  choose τ hτ using fun j a => show ∃ b, σ (e ⟨j, a⟩) = e ⟨j, b⟩ by
    obtain ⟨⟨k, b⟩, hkb⟩ := e.surjective (σ (e ⟨j, a⟩))
    have := hsame j a
    rw [← hkb, Equiv.symm_apply_apply] at this
    subst this
    exact ⟨b, hkb.symm⟩
  have hτbij : ∀ j, Bijective (τ j) := fun j => Finite.injective_iff_bijective.1 fun a b hab => by
    have h1 : σ (e ⟨j, a⟩) = σ (e ⟨j, b⟩) := by rw [hτ, hτ, hab]
    simpa using σ.injective h1
  set y := ⋃ a, connectedComponentIn (P.connection a (σ a)) (p a) with hydef
  set yi := ⋃ a, connectedComponentIn ((F i).connection a (τ i a)) (p (e ⟨i, a⟩)) with hyidef
  have hystate : (F i).IsState yi :=
    ⟨Equiv.ofBijective _ (hτbij i), fun a => p (e ⟨i, a⟩), fun a => by
      have := hp (e ⟨i, a⟩)
      rwa [hτ, hconn] at this, rfl⟩
  have hmem_y : ∀ r, 0 < H i r → (r ∈ y ↔ r ∈ yi) := by
    intro r hr
    simp only [hydef, hyidef, mem_iUnion]
    refine ⟨fun ⟨a, ha⟩ => ?_, fun ⟨a, ha⟩ => ⟨e ⟨i, a⟩, by rw [hτ, hconn]; exact ha⟩⟩
    obtain ⟨⟨j, a⟩, rfl⟩ := e.surjective a
    rw [hτ, hconn] at ha
    obtain rfl := huniq hr.le (hunH (connectedComponentIn_subset _ _ ha).1).le
    exact ⟨a, ha⟩
  have hmem_x : ∀ r, 0 < H i r → (r ∈ ⋃ j, x₀ j ↔ r ∈ x₀ i) := by
    intro r hr
    refine ⟨fun h' => ?_, fun h' => mem_iUnion.2 ⟨i, h'⟩⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h'
    obtain ⟨a, ha⟩ := mem_iUnion.1 ((hx₀eq j).le hj)
    obtain rfl := huniq hr.le (hunH (connectedComponentIn_subset _ _ ha).1).le
    exact hj
  have hsub : (F i).regular ⊆ P.regular := (hreg i).le.trans inter_subset_left
  -- a domain of the whole restricts to one of the piece
  have hdom : ∀ u v ui vi : Set N, (∀ r, 0 < H i r → (r ∈ u ↔ r ∈ ui)) →
      (∀ r, 0 < H i r → (r ∈ v ↔ r ∈ vi)) → P.IsDomain u v D → (F i).IsDomain ui vi D := by
    rintro u v ui vi hu hv ⟨h1, h2, h3⟩
    refine ⟨fun r hr => (h1 r (hsub hr)).filter_mono (nhdsWithin_mono r hsub),
      fun r hr hsr => (h2 r ((hval i r hr.ge).symm.trans hr)
        ((mul_eq_zero_iff_left (hC i).ne').1 hsr)).filter_mono (nhdsWithin_mono r hsub),
      fun a b r hr => ?_⟩
    have hr' : r ∈ P.connection (e ⟨i, a⟩) (e ⟨i, b⟩) := by rwa [hconn]
    obtain ⟨d, hd, hrd, hd0, ⟨B, hB, hBo⟩, hv', v', hv1, hv2⟩ := h3 _ _ r hr'
    have hri : 0 < H i r := hunH hr.1
    have hsrc : (d.restr {x | 0 < H i x}).source = d.source ∩ {x | 0 < H i x} :=
      d.restr_source' _ (hopen i)
    refine ⟨d.restr {x | 0 < H i x}, restr_mem_maximalAtlas _ hd (hopen i),
      hsrc.ge ⟨hrd, hri⟩, hd0, ⟨B, hB, hBo⟩, fun x hx => ?_, v', fun x hx h0 h1' => ?_, ?_⟩
    · obtain ⟨hxd, hxi⟩ := hsrc.le hx
      obtain ⟨g1, g2, g3⟩ := hv' x hxd
      simp only [P, Equiv.symm_apply_apply] at g2 g3
      rw [hun i _ (hlow ⟨i, a⟩)] at g2
      rw [hst i _ (hhigh ⟨i, b⟩)] at g3
      refine ⟨?_, g2, g3⟩
      rw [← hXv i x hxi.le]
      exact g1
    · exact hv1 x ⟨(hsrc.le hx.1).1, hsub hx.2⟩ h0 h1'
    · simpa only [hu r hri, hv r hri] using hv2
  refine ((hx₀ i).2 yi D hystate ?_ (fun r hr => hnn r (hsub hr)) q ((hreg i).ge ⟨hq, hi⟩))
  exact hD.imp (hdom _ _ _ _ hmem_x hmem_y) (hdom _ _ _ _ hmem_y hmem_x)

end Canon.Sutured
