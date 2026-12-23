/-
A transfer from one of finitely many disjoint sides to their union.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Cut
import Canon.KnotFloer.Proofs.Fibred.TwoParts

/-!
# Transfers to a union of sides

Flows on finitely many disjoint sides make a flow on their union, whose states are the families
of states and whose domains restrict to domains of the pieces.  When all pieces but one have
isolated flows, adding their isolated states is a transfer from the remaining piece to the union;
so is it from a child of a cut to the cut.

## Main results

* `FarFloer.FibredDetection.exists_disjointUnion`
* `FarFloer.FibredDetection.transfers_of_disjoint`
* `FarFloer.FibredDetection.transfers_child_cut`
-/

noncomputable section

open Set Filter Topology Function Module
open Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FarFloer.FibredDetection

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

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

omit [T2Space N] [CompactSpace N] in
/-- The points of a state lie in the open side. -/
theorem pos_of_mem_isState {h s : N → ℝ} (F : SideFlow o h s) {x : Set N} (hx : F.IsState x)
    {q : N} (hq : q ∈ x) : 0 < h q := by
  obtain ⟨σ, p, -, rfl⟩ := hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 hq
  obtain ⟨c, -, hpos, rfl, -⟩ := (connectedComponentIn_subset _ _ hi).1
  exact hpos 0 self_mem_Iic

/-- **The union of flows on disjoint sides.** Let the side `0 ≤ h` fall into finitely many
disjoint closed pieces `0 ≤ H i`, next to which `H i` is `h`, each with a flow for a positive
multiple of `s`.  A flow on the side has as states the families of their states, and its domains
restrict to theirs. -/
theorem exists_disjointUnion {ι : Type*} [Finite ι] {h s : N → ℝ} (hh : Continuous h)
    (hs : MDifferentiable (𝓡 3) 𝓘(ℝ, ℝ) s) {H : ι → N → ℝ} {C : ι → ℝ}
    (hclosed : ∀ i, IsClosed {x | 0 ≤ H i x})
    (hdisj : Pairwise (Disjoint on fun i => {x | 0 ≤ H i x}))
    (hcover : {x | 0 ≤ h x} = ⋃ i, {x | 0 ≤ H i x})
    (hloc : ∀ i x, 0 ≤ H i x → H i =ᶠ[𝓝 x] h) (hC : ∀ i, 0 < C i)
    (F : ∀ i, SideFlow o (H i) fun x => C i * s x) :
    ∃ P : SideFlow o h s, (∀ x, 0 < h x → ∃ i, 0 < H i x) ∧
      (∀ z : ι → Set N, (∀ i, (F i).IsState (z i)) → P.IsState (⋃ i, z i)) ∧
      ∀ i, (F i).regular = P.regular ∩ {x | 0 < H i x} ∧
        (∀ y, P.IsState y → (F i).IsState (y ∩ {x | 0 < H i x})) ∧
        ∀ u v D, P.IsDomain u v D →
          (F i).IsDomain (u ∩ {x | 0 < H i x}) (v ∩ {x | 0 < H i x}) D := by
  classical
  have := Fintype.ofFinite ι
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
  refine ⟨P, hcover', fun z hz => ?_, fun i => ⟨hreg i, fun y hy => ?_, ?_⟩⟩
  · choose σ₀ p₀ hp₀ hzeq using hz
    set q₀ : (Σ i, Fin (F i).size) → N := fun a => p₀ a.1 a.2 with hq₀
    refine ⟨(e.symm.trans (Equiv.sigmaCongrRight σ₀)).trans e,
      fun a => q₀ (e.symm a), fun a => ?_, ?_⟩
    · obtain ⟨⟨j, a⟩, rfl⟩ := e.surjective a
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sigmaCongrRight_apply]
      rw [hconn]
      exact hp₀ j a
    · rw [← e.surjective.iUnion_comp, iUnion_sigma]
      simp only [hzeq, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sigmaCongrRight_apply,
        hconn, hq₀]
  · obtain ⟨σ, p, hp, rfl⟩ := hy
    choose τ hτ using fun a => show ∃ b, σ (e ⟨i, a⟩) = e ⟨i, b⟩ by
      obtain ⟨⟨k, b⟩, hkb⟩ := e.surjective (σ (e ⟨i, a⟩))
      obtain rfl := hconn' i k a b (hkb.symm ▸ hp (e ⟨i, a⟩))
      exact ⟨b, hkb.symm⟩
    have hτbij : Bijective τ := Finite.injective_iff_bijective.1 fun a b hab => by
      simpa using σ.injective ((hτ a).trans ((congrArg (fun c => e ⟨i, c⟩) hab).trans (hτ b).symm))
    refine ⟨Equiv.ofBijective τ hτbij, fun a => p (e ⟨i, a⟩), fun a => ?_, ?_⟩
    · have := hp (e ⟨i, a⟩)
      rwa [hτ, hconn] at this
    · ext r
      simp only [mem_inter_iff, mem_iUnion, mem_ofPred_eq, Equiv.ofBijective_apply]
      constructor
      · rintro ⟨⟨a, ha⟩, hr⟩
        obtain ⟨⟨j, a⟩, rfl⟩ := e.surjective a
        have hs' := connectedComponentIn_subset _ _ ha
        obtain ⟨⟨k, b⟩, hkb⟩ := e.surjective (σ (e ⟨j, a⟩))
        rw [← hkb] at hs'
        obtain rfl := hconn' j k a b hs'
        rw [hconn] at hs'
        obtain rfl := huniq hr.le (hunH hs'.1).le
        exact ⟨a, by rwa [hτ, hconn] at ha⟩
      · rintro ⟨a, ha⟩
        exact ⟨⟨e ⟨i, a⟩, by rwa [hτ, hconn]⟩,
          hunH (connectedComponentIn_subset _ _ ha).1⟩
  · intro u v D hD
    have hsub : (F i).regular ⊆ P.regular := (hreg i).le.trans inter_subset_left
    obtain ⟨h1, h2, h3⟩ := hD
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
    · simpa only [mem_inter_iff, mem_ofPred_eq, hri, and_true] using hv2

/-- **A transfer to a union.** When all pieces but one have isolated flows, every flow of that
piece has a transfer to the whole side. -/
theorem transfers_of_disjoint {ι : Type*} [Finite ι] {h s : N → ℝ} (hh : Continuous h)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) {H : ι → N → ℝ} {C : ι → ℝ}
    (hside : ∀ i, Chartwise.IsCompactSide (H i))
    (hdisj : Pairwise (Disjoint on fun i => {x | 0 ≤ H i x}))
    (hcover : {x | 0 ≤ h x} = ⋃ i, {x | 0 ≤ H i x})
    (hloc : ∀ i x, 0 ≤ H i x → H i =ᶠ[𝓝 x] h) (hC : ∀ i, 0 < C i) (i₀ : ι)
    (hflow : ∀ i, i ≠ i₀ → HasIsolatedFlow o (H i) fun x => C i * s x) :
    Transfers o (H i₀) (fun x => C i₀ * s x) h s := by
  classical
  intro F₀
  choose G x₀ hx₀ using fun i =>
    show ∃ (G : SideFlow o (H i) fun x => C i * s x) (x : Set N), i ≠ i₀ → G.IsIsolated x by
      rcases eq_or_ne i i₀ with rfl | hi
      · exact ⟨F₀, ∅, fun h => absurd rfl h⟩
      · obtain ⟨G, x, hx⟩ := hflow i hi
        exact ⟨G, x, fun _ => hx⟩
  set F := update G i₀ F₀
  have hF₀ : F i₀ = F₀ := update_self ..
  have hx₀' : ∀ i, i ≠ i₀ → (F i).IsIsolated (x₀ i) := fun i hi => by
    rw [show F i = G i from update_of_ne hi ..]
    exact hx₀ i hi
  rw [← hF₀]
  obtain ⟨P, hpos, hjoin, hpart⟩ := exists_disjointUnion hh (hs.mdifferentiable (by simp))
    (fun i => (hside i).isCompact.isClosed) hdisj hcover hloc hC F
  set f : Set N → Set N := fun y => ⋃ i, update x₀ i₀ y i
  have hfstate : ∀ {y}, (F i₀).IsState y → ∀ i, (F i).IsState (update x₀ i₀ y i) := by
    intro y hy i
    rcases eq_or_ne i i₀ with rfl | hi
    · rwa [update_self]
    · rw [update_of_ne hi]
      exact (hx₀' i hi).1
  have hcap : ∀ {y}, (F i₀).IsState y → ∀ i, f y ∩ {x | 0 < H i x} = update x₀ i₀ y i := by
    refine fun {y} hy i => Subset.antisymm (fun q hq => ?_) fun q hq =>
      ⟨mem_iUnion.2 ⟨i, hq⟩, pos_of_mem_isState _ (hfstate hy i) hq⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hq.1
    obtain rfl : j = i := by_contra fun hne => disjoint_left.1 (hdisj hne)
      (show 0 ≤ H j q from (pos_of_mem_isState _ (hfstate hy j) hj).le)
      (show 0 ≤ H i q from hq.2.le)
    exact hj
  refine ⟨P, f, fun y hy => hjoin _ (hfstate hy), fun y hy z hz he => ?_,
    fun x y' hx hy' ⟨D, hD, hnn, q, hq, hne⟩ => ?_⟩
  · have h1 := hcap hy i₀
    rwa [show f y = f z from he, hcap hz i₀, update_self, update_self, eq_comm] at h1
  · have hdom : ∀ i, (F i).IsDomain (update x₀ i₀ x i) (y' ∩ {x | 0 < H i x}) D ∨
        (F i).IsDomain (y' ∩ {x | 0 < H i x}) (update x₀ i₀ x i) D := fun i => by
      rw [← hcap hx i]
      exact hD.imp ((hpart i).2.2 _ _ _) ((hpart i).2.2 _ _ _)
    have hnn' : ∀ i, ∀ r ∈ (F i).regular, 0 ≤ D r := fun i r hr =>
      hnn r ((hpart i).1.le hr).1
    have hzero : ∀ i, i ≠ i₀ → ∀ r ∈ (F i).regular, D r = 0 := fun i hi => by
      have h1 := hdom i
      rw [update_of_ne hi] at h1
      exact (hx₀' i hi).2 _ D ((hpart i).2.1 y' hy') h1 (hnn' i)
    refine ⟨y' ∩ {x | 0 < H i₀ x}, (hpart i₀).2.1 y' hy', ?_, D, ?_, hnn' i₀, ?_⟩
    · have hcap' : ∀ i, y' ∩ {x | 0 < H i x} = update x₀ i₀ (y' ∩ {x | 0 < H i₀ x}) i := by
        intro i
        rcases eq_or_ne i i₀ with rfl | hi
        · rw [update_self]
        · rw [update_of_ne hi]
          have hs' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => C i * s x := contMDiff_const.mul hs
          rcases hdom i with h1 | h1 <;> rw [update_of_ne hi] at h1
          · exact (eq_of_isDomain_eq_zero _ (hside i) hs' (hx₀' i hi).1 ((hpart i).2.1 y' hy') h1
              (hzero i hi)).symm
          · exact eq_of_isDomain_eq_zero _ (hside i) hs' ((hpart i).2.1 y' hy') (hx₀' i hi).1 h1
              (hzero i hi)
      simp only [f, ← hcap', ← inter_iUnion]
      refine inter_eq_left.2 fun r hr => mem_iUnion.2 ?_
      exact hpos r (pos_of_mem_isState _ hy' hr)
    · have h1 := hdom i₀
      rwa [update_self] at h1
    · obtain ⟨i, hi⟩ := hpos q hq.1
      rcases eq_or_ne i i₀ with rfl | hne₀
      · exact ⟨q, (hpart i).1.ge ⟨hq, hi⟩, hne⟩
      · exact absurd (hzero i hne₀ q ((hpart i).1.ge ⟨hq, hi⟩)) hne

/-- A piece with the same side as another, and the same signs on its edge, gives transfers. -/
private theorem transfers_congr {P Q : Piece N} (hside : P.side = Q.side)
    (hsign : ∀ x ∈ P.edge, (0 < Q.sign x ↔ 0 < P.sign x) ∧ (Q.sign x = 0 ↔ P.sign x = 0)) :
    Transfers o P.height P.sign Q.height Q.sign :=
  have hsig := signs_of_side P.isCompactSide Q.isCompactSide hside
  transfers_of_diffeomorph (Diffeomorph.refl (𝓡 3) N ∞) (fun x => o.preservesAt_id x)
    P.isCompactSide Q.isCompactSide P.contMDiff_sign Q.contMDiff_sign
    (fun x hx hs => P.transverse x hx (by simp [hs]))
    (fun x hx hs => Q.transverse x hx (by simp [hs]))
    (fun x => ((hsig x).2.2).symm) (fun x => ((hsig x).2.1).symm) hsign

/-- **A child to the cut.** When every child of a sheet for an admissible width has an isolated
flow, every flow of one of them has a transfer to the cut. -/
theorem transfers_child_cut {P P' : Piece N} {φ : N → ℂ} {ε : ℝ} (hφ : P.IsSheet φ)
    (hP' : P.IsChildOfWidth φ ε P')
    (H : ∀ P'', P.IsChildOfWidth φ ε P'' → HasIsolatedFlow o P''.height P''.sign) :
    Transfers o P'.height P'.sign (P.cutHeight φ ε) (P.cutSign φ) := by
  obtain ⟨m, Q, hQ, hd, hU, i₀, hi₀⟩ := hP'.exists_children_mem hφ
  have hε := hP'.1
  choose z hz using fun i => (Q i).isConnected.nonempty
  choose R hR hside C hC hsign using fun i =>
    hφ.exists_isChildOfWidth_scaled hε ((hQ i).cutHeight_nonneg (hz i))
  have hsides : ∀ i, (R i).side = (Q i).side := fun i => by
    obtain ⟨-, ⟨a, -, ha⟩, -⟩ := hQ i
    rw [hside, ha, connectedComponentIn_eq (ha.le (hz i))]
  have h₁ : Transfers o P'.height P'.sign (R i₀).height (R i₀).sign := by
    refine transfers_congr ((hsides i₀).trans (congrArg Piece.side hi₀)).symm fun x hx => ?_
    rw [hsign i₀, (hP'.2.2.2.1 x hx).1, (hP'.2.2.2.1 x hx).2]
    exact ⟨mul_pos_iff_of_pos_left (hC i₀), mul_eq_zero_iff_left (hC i₀).ne'⟩
  refine h₁.trans ?_
  rw [hsign i₀]
  refine transfers_of_disjoint (H := fun i => (R i).height) (C := C)
    (hε.2 ε ⟨hε.1, le_rfl⟩).1.contMDiff.continuous (Piece.contMDiff_cutSign hφ.contMDiff)
    (fun i => (R i).isCompactSide)
    (fun i j hij => show Disjoint (R i).side (R j).side by
      rw [hsides, hsides]
      exact hd hij)
    (hU.symm.trans (iUnion_congr fun i => (hsides i).symm))
    (fun i x hx => ?_) hC i₀ fun i _ => hsign i ▸ H (R i) (hR i)
  obtain ⟨-, -, ⟨U, hUo, hRU, heq⟩, -⟩ := hR i
  exact heq.eventuallyEq_of_mem (hUo.mem_nhds (hRU hx))

end FarFloer.FibredDetection
