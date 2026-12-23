/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.GeneralPoint
import Canon.Lemmas.DefectTQFT.Bord.MapLaws
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarOrientation

/-!
# A complex carried by two isomorphic complexes

When the vertices of a complex have places in two isomorphic complexes between which the
isomorphism is linear, its labels and orientations by the two carriers agree.

## Main definitions

* `DefectTQFT.StratifiedComplex.Iso.IsPlaced e K car car' q r`: the places.

## Main results

* `DefectTQFT.StratifiedComplex.Iso.IsPlaced.eq_of_isOrientedBy`.
-/

open Finset

noncomputable section

namespace DefectTQFT.StratifiedComplex

universe u

variable {n : ℕ} {L : Fin (n + 1) → Type u} {W W' K K' : StratifiedComplex L 0}
  {car car' : ℕ → Finset ℕ} {q r : ℕ → ℕ → ℝ}

/-- The vertices of `K` lie at `q` and `r` inside their carriers, and `e` is linear between. -/
structure Iso.IsPlaced (e : W.Iso W') (K : StratifiedComplex L 0) (car car' : ℕ → Finset ℕ)
    (q r : ℕ → ℕ → ℝ) : Prop where
  /-- A vertex has corresponding places inside its carriers. -/
  exists_point : ∀ x ∈ K.vertices, ∃ y : W.Space, y.1 = q x ∧ (e.toHomeomorph y).1 = r x ∧
    W.support (q x) = car x ∧ W'.support (r x) = car' x
  /-- The isomorphism is linear on every simplex. -/
  linear : ∀ s ∈ K.faces, ∀ a : ℕ → ℝ, (∀ x ∈ s, 0 ≤ a x) → ∑ x ∈ s, a x = 1 →
    ∃ y : W.Space, y.1 = ∑ x ∈ s, a x • q x ∧ (e.toHomeomorph y).1 = ∑ x ∈ s, a x • r x

/-- The coordinates of a place. -/
theorem Space.sum_support (y : W.Space) {c : Finset ℕ} (h : W.support y.1 = c) :
    (∑ v ∈ c, y.1 v = 1) ∧ ∀ v ∉ c, y.1 v = 0 := by
  have hzero : ∀ v ∉ c, y.1 v = 0 := fun v hv =>
    eq_zero_of_support_subset y h.subset hv
  refine ⟨?_, hzero⟩
  rw [← y.2.2.2.2]
  exact sum_subset (h ▸ filter_subset _ _) fun v _ hv => hzero v hv

/-- Weights on a listing of a simplex as weights on its vertices. -/
theorem exists_weights {s : Finset ℕ} {k : ℕ} (hs : s.card = k) (w : Fin k → ℝ) :
    ∃ a : ℕ → ℝ, (∀ p : ℕ → ℕ → ℝ,
        ∑ x ∈ s, a x • p x = ∑ i, w i • p (s.orderEmbOfFin hs i)) ∧
      ∑ x ∈ s, a x = ∑ i, w i ∧ ((∀ i, 0 ≤ w i) → ∀ x ∈ s, 0 ≤ a x) ∧
      ((∀ i, 0 < w i) → ∀ x ∈ s, 0 < a x) := by
  let a : ℕ → ℝ := Function.extend (s.orderEmbOfFin hs) w 0
  have ha : ∀ i, a (s.orderEmbOfFin hs i) = w i := fun i =>
    (s.orderEmbOfFin hs).injective.extend_apply _ _ i
  have hmem : ∀ x ∈ s, ∃ i, s.orderEmbOfFin hs i = x := fun x hx =>
    Set.mem_range.1 (by rw [range_orderEmbOfFin]; exact hx)
  have hconv : ∀ {β : Type} [AddCommMonoid β] (F : ℕ → β),
      ∑ x ∈ s, F x = ∑ i, F (s.orderEmbOfFin hs i) := fun F => by
    conv_lhs => rw [← image_orderEmbOfFin_univ s hs]
    exact sum_image fun i _ j _ hij => (s.orderEmbOfFin hs).injective hij
  refine ⟨a, fun p => by simp [hconv, ha], by simp [hconv, ha], fun hw x hx => ?_,
    fun hw x hx => ?_⟩
  all_goals obtain ⟨i, rfl⟩ := hmem x hx; exact ha i ▸ hw i

/-- Two signed numbers with a positive product have one sign. -/
theorem units_mul_sign {o o' : ℤˣ} {d d' : ℝ}
    (h : 0 < ((o : ℤ) : ℝ) * d * (((o' : ℤ) : ℝ) * d')) :
    (o : ℤ) * (SignType.sign d : ℤ) = (o' : ℤ) * (SignType.sign d' : ℤ) := by
  have hd : d ≠ 0 := fun h0 => by simp [h0] at h
  have hd' : d' ≠ 0 := fun h0 => by simp [h0] at h
  rcases Int.units_eq_one_or o with rfl | rfl <;> rcases Int.units_eq_one_or o' with rfl | rfl <;>
    rcases hd.lt_or_gt with hl | hl <;> rcases hd'.lt_or_gt with hl' | hl' <;>
    simp_all [sign_neg, sign_pos] <;> nlinarith

namespace Iso.IsPlaced

variable {e : W.Iso W'} (h : e.IsPlaced K car car' q r)
include h

theorem sum_q {x : ℕ} (hx : x ∈ K.vertices) :
    (∑ v ∈ car x, q x v = 1) ∧ ∀ v ∉ car x, q x v = 0 := by
  obtain ⟨y, hy, -, hs, -⟩ := h.exists_point x hx
  exact hy ▸ Space.sum_support y (hy.symm ▸ hs)

theorem sum_r {x : ℕ} (hx : x ∈ K.vertices) :
    (∑ v ∈ car' x, r x v = 1) ∧ ∀ v ∉ car' x, r x v = 0 := by
  obtain ⟨y, -, hy, -, hs⟩ := h.exists_point x hx
  exact hy ▸ Space.sum_support _ (hy.symm ▸ hs)

/-- A point inside a simplex lies inside both of its carriers. -/
theorem exists_inner {s : Finset ℕ} (hs : s ∈ K.faces) {a : ℕ → ℝ} (ha : ∀ x ∈ s, 0 < a x)
    (hsum : ∑ x ∈ s, a x = 1) :
    ∃ y : W.Space, y.1 = ∑ x ∈ s, a x • q x ∧ (e.toHomeomorph y).1 = ∑ x ∈ s, a x • r x ∧
      W.support y.1 = s.biUnion car ∧ W'.support (e.toHomeomorph y).1 = s.biUnion car' := by
  obtain ⟨y, hy, hy'⟩ := h.linear s hs a (fun x hx => (ha x hx).le) hsum
  have key : ∀ {X : StratifiedComplex L 0} {c : ℕ → Finset ℕ} {p : ℕ → ℕ → ℝ} (z : X.Space),
      z.1 = ∑ x ∈ s, a x • p x →
      (∀ x ∈ s, ∃ u : X.Space, u.1 = p x ∧ X.support (p x) = c x) →
      X.support z.1 = s.biUnion c := fun {X c p} z hz hp => by
    have hle : ∀ x ∈ s, ∀ v, 0 ≤ p x v := fun x hx v => by
      obtain ⟨u, hu, -⟩ := hp x hx
      exact hu ▸ u.2.1 v
    ext v
    have hzv : z.1 v = ∑ x ∈ s, a x * p x v := by simp [hz]
    rw [← ne_zero_iff_mem_support, hzv, ne_eq,
      sum_eq_zero_iff_of_nonneg fun x hx => mul_nonneg (ha x hx).le (hle x hx v), mem_biUnion]
    constructor
    · intro hne
      simp only [not_forall] at hne
      obtain ⟨x, hx, hxv⟩ := hne
      obtain ⟨u, hu, hc⟩ := hp x hx
      refine ⟨x, hx, hc ▸ hu ▸ (ne_zero_iff_mem_support u v).1 fun h0 => hxv ?_⟩
      rw [← hu, h0, mul_zero]
    · rintro ⟨x, hx, hxv⟩ hall
      obtain ⟨u, hu, hc⟩ := hp x hx
      have h0 := (mul_eq_zero.1 (hall x hx)).resolve_left (ha x hx).ne'
      rw [← hc, ← hu] at hxv
      exact (ne_zero_iff_mem_support u v).2 hxv (hu ▸ h0)
  refine ⟨y, hy, hy', key y hy fun x hx => ?_, key _ hy' fun x hx => ?_⟩
  all_goals obtain ⟨u, hu, hu', hc, hc'⟩ := h.exists_point x (mem_vertices_of_mem hs hx)
  exacts [⟨u, hu, hc⟩, ⟨_, hu', hc'⟩]

/-- A positive combination of the places of a listing lies inside both carriers. -/
theorem exists_inner_fin {s : Finset ℕ} (hs : s ∈ K.faces) {k : ℕ} (hsk : s.card = k)
    {w : Fin k → ℝ} (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) :
    ∃ y : W.Space, y.1 = ∑ i, w i • q (s.orderEmbOfFin hsk i) ∧
      (e.toHomeomorph y).1 = ∑ i, w i • r (s.orderEmbOfFin hsk i) ∧
      W.support y.1 = s.biUnion car ∧ W'.support (e.toHomeomorph y).1 = s.biUnion car' := by
  obtain ⟨a, hap, hasum, -, hpos⟩ := exists_weights hsk w
  obtain ⟨y, hy, hy', h1, h2⟩ := h.exists_inner hs (hpos hw) (hasum.trans hsum)
  exact ⟨y, hy.trans (hap q), hy'.trans (hap r), h1, h2⟩

/-- The two carriers of a simplex lie in strata with one label. -/
theorem label_biUnion {s : Finset ℕ} (hs : s ∈ K.faces) :
    W'.label (s.biUnion car') = W.label (s.biUnion car) := by
  have hc : (0 : ℝ) < s.card := Nat.cast_pos.2 (card_pos.2 (nonempty_of_mem_faces hs))
  obtain ⟨y, -, -, h1, h2⟩ := h.exists_inner hs (a := fun _ => (s.card : ℝ)⁻¹)
    (fun _ _ => inv_pos.2 hc) (by simp [hc.ne'])
  have := e.labelAt_eq y
  rwa [labelAt, labelAt, h1, h2] at this

/-- An independent tuple of places in a simplex has independent corresponding places. -/
theorem linearIndependent_right {s : Finset ℕ} (hs : s ∈ K.faces) {k : ℕ} (hsk : s.card = k)
    (hq : LinearIndependent ℝ fun i => q (s.orderEmbOfFin hsk i)) :
    LinearIndependent ℝ fun i => r (s.orderEmbOfFin hsk i) := by
  classical
  rw [Fintype.linearIndependent_iff] at hq ⊢
  intro c hc i
  refine hq c ?_ i
  have hk : 0 < k := hsk ▸ card_pos.2 (nonempty_of_mem_faces hs)
  have hmem : ∀ i, s.orderEmbOfFin hsk i ∈ s := orderEmbOfFin_mem s hsk
  choose u hu hu' _ _ using fun i => h.exists_point _ (mem_vertices_of_mem hs (hmem i))
  have hlin : ∀ w ∈ stdSimplex ℝ (Fin k), ∃ y : W.Space, y.1 = ∑ i, w i • (u i).1 ∧
      (e.toHomeomorph y).1 = ∑ i, w i • (e.toHomeomorph (u i)).1 := fun w hw => by
    obtain ⟨a, hap, hasum, hnn, -⟩ := exists_weights hsk w
    obtain ⟨y, hy, hy'⟩ := h.linear s hs a (hnn hw.1) (hasum.trans hw.2)
    exact ⟨y, by simp [hy, hap, hu], by simp [hy', hap, hu']⟩
  have := sum_smul_eq_zero_of_affine hk (fun i => e.toHomeomorph (u i)) (fun i => (u i).1)
    (fun w hw w' hw' hww => ?_) (a := c) (by simpa [hu'] using hc)
  · simpa [hu] using this
  · obtain ⟨y, hy, hy'⟩ := hlin w hw
    obtain ⟨z, hz, hz'⟩ := hlin w' hw'
    have hyz : y = z := e.toHomeomorph.injective (Subtype.ext (by rw [hy', hz', hww]))
    rw [← hy, ← hz, hyz]

variable {t t' : Finset ℕ}

/-- The two tuples of a simplex cover corresponding general points, with signs that compare as
the orientations of the simplices that they lie in. -/
theorem signedHit_mul_orient {s : Finset ℕ} (hs : s ∈ K.faces) (hst : s.biUnion car = t)
    (hst' : s.biUnion car' = t') (hsk : s.card = t.card) (hsk' : s.card = t'.card)
    (ht : W.IsTop t) (ht' : W'.IsTop t') {y : W.Space}
    (hy : IsGeneralPoint y.1 (q '' K.vertices) t.card)
    (hz : IsGeneralPoint (e.toHomeomorph y).1 (r '' K.vertices) t'.card)
    (σ : Finset ℕ → ℤˣ)
    (hhit : ∃ a : Fin t.card → ℝ, (∀ i, 0 < a i) ∧
      ∑ i, a i • q (s.orderEmbOfFin hsk i) = y.1) :
    (W.orient t : ℤ) * signedHit σ t y.1 q s =
      (W'.orient t' : ℤ) * signedHit σ t' (e.toHomeomorph y).1 r s := by
  obtain ⟨a, ha, hay⟩ := hhit
  have hmem : ∀ i, s.orderEmbOfFin hsk i ∈ K.vertices := fun i =>
    mem_vertices_of_mem hs (orderEmbOfFin_mem s hsk i)
  choose u hu hu' hc hc' using fun i => h.exists_point _ (hmem i)
  have hasum : ∑ i, a i = 1 := by
    have h1 := y.2.2.2.2
    rw [← hay] at h1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [sum_comm] at h1
    rw [← h1]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum, ← hu i, (u i).2.2.2.2, mul_one]
  obtain ⟨y', hy', hzsum, -, -⟩ := h.exists_inner_fin hs hsk ha hasum
  obtain rfl : y' = y := Subtype.ext (hy'.trans hay)
  replace hzsum := hzsum.symm
  have hkk : t'.card = t.card := hsk'.symm.trans hsk
  have hq0 : ∀ i, ∀ v ∉ t, q (s.orderEmbOfFin hsk i) v = 0 := fun i v hv =>
    (h.sum_q (hmem i)).2 v fun h' => hv (hst ▸ mem_biUnion.2 ⟨_, orderEmbOfFin_mem s hsk i, h'⟩)
  have hr0 : ∀ i, ∀ v ∉ t', r (s.orderEmbOfFin hsk i) v = 0 := fun i v hv =>
    (h.sum_r (hmem i)).2 v fun h' => hv (hst' ▸ mem_biUnion.2 ⟨_, orderEmbOfFin_mem s hsk i, h'⟩)
  have hd := frameDet_ne_zero_of_isGeneralPoint (t := t) rfl hy
    (p := fun i => q (s.orderEmbOfFin hsk i)) (fun i => Set.mem_image_of_mem q (hmem i)) hq0 hay
  have hd' := frameDet_ne_zero_of_isGeneralPoint (t := t') hkk (hkk ▸ hz)
    (p := fun i => r (s.orderEmbOfFin hsk i)) (fun i => Set.mem_image_of_mem r (hmem i)) hr0 hzsum
  have hpos := e.orientation_eq t t' t.card rfl hkk u ht ht'
    (fun i => by
      rw [hu i, hc i]
      exact fun v hv => hst ▸ mem_biUnion.2 ⟨_, orderEmbOfFin_mem s hsk i, hv⟩)
    (fun i => by
      rw [hu' i, hc' i]
      exact fun v hv => hst' ▸ mem_biUnion.2 ⟨_, orderEmbOfFin_mem s hsk i, hv⟩)
    (fun w hw => by
      obtain ⟨c, hcp, hcsum, hnn, -⟩ := exists_weights hsk w
      obtain ⟨z, hz1, hz2⟩ := h.linear s hs c (hnn hw.1) (hcsum.trans hw.2)
      exact ⟨z, by simp [hz1, hcp, hu], by simp [hz2, hcp, hu']⟩)
    (by simpa only [hu] using hd) (by simpa only [hu'] using hd')
  simp only [hu, hu'] at hpos
  rw [signedHit, signedHit, dif_pos hsk, dif_pos hsk', hitSign_of_exists ⟨a, ha, hay⟩]
  have hhit' : hitSign t' rfl (e.toHomeomorph y').1 (fun i => r (s.orderEmbOfFin hsk' i)) =
      (SignType.sign (frameDet t' hkk fun i => r (s.orderEmbOfFin hsk i)) : ℤ) := by
    have key : ∀ {m : ℕ} (hm : t'.card = m) (hs' : s.card = m),
        hitSign t' rfl (e.toHomeomorph y').1 (fun i => r (s.orderEmbOfFin hsk' i)) =
          hitSign t' hm (e.toHomeomorph y').1 fun i => r (s.orderEmbOfFin hs' i) := by
      intro m hm hs'
      subst hm
      rfl
    rw [key hkk hsk, hitSign_of_exists ⟨a, ha, hzsum⟩]
  rw [hhit']
  rw [mul_left_comm, units_mul_sign hpos, mul_left_comm]

/-- A complex with the same simplices, carried and oriented by the second complex, is equal. -/
theorem eq_of_isOrientedBy {E : Set (Finset ℕ)} (hc : W.IsCarried K car)
    (ho : W.IsOrientedBy K car) (hK : K.HasFacets E) (hc' : W'.IsCarried K' car')
    (ho' : W'.IsOrientedBy K' car') (hK' : K'.HasFacets E) (hfaces : K'.faces = K.faces)
    (htop : ∀ s ∈ E, ¬ W.IsTop (s.biUnion car)) : K' = K := by
  classical
  have hlab : K'.label = K.label := funext fun s => by
    by_cases hs : s ∈ K.faces
    · rw [hc'.label_eq s (hfaces ▸ hs), h.label_biUnion hs, hc.label_eq s hs]
    · have hs' : s ∉ K'.faces := hfaces ▸ hs
      rw [mem_faces, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
        at hs hs'
      rw [hs, hs']
  refine ext_of_isTop (congrFun hlab) fun s₀ hs₀top => ?_
  obtain ⟨x, hx, hxc⟩ := hs₀top
  rw [hlab] at hx
  have hs₀ : s₀ ∈ K.faces := mem_faces.2 (by rw [hx]; rfl)
  have hover : ∀ {X Y : StratifiedComplex L 0} {c : ℕ → Finset ℕ}, X.IsCarried Y c →
      ∀ {s : Finset ℕ}, s ∈ Y.faces → ∀ {x}, Y.label s = some x → s.card + 0 = x.1 + 1 →
      X.IsTop (s.biUnion c) ∧ s.card = (s.biUnion c).card := fun {X Y c} hXY {s} hs {x} hl hcd => by
    have h1 := hXY.card_le_biUnion s hs
    have h2 : X.label (s.biUnion c) = some x := (hXY.label_eq s hs).symm.trans hl
    have h3 := X.card_le h2
    exact ⟨⟨x, h2, by omega⟩, by omega⟩
  obtain ⟨ht, hsk₀⟩ := hover hc hs₀ hx hxc
  set t := s₀.biUnion car with htdef
  have hlabt : W.label t = some x := (hc.label_eq s₀ hs₀).symm.trans hx
  have hkx : t.card = x.1 + 1 := by omega
  have hk : NeZero t.card := ⟨by omega⟩
  let ε : Finset ℕ → ℤˣ := fun s => K'.orient s * K.orient s
  -- neighbours over `t` have one ratio
  have hconst : ∀ s, s ∈ K.simplicesOver car t → ε s = ε s₀ := fun s hs => by
    obtain ⟨hsf, hst, hsc⟩ := mem_simplicesOver.1 hs
    induction ho.connected t ht s₀ hs₀ s hsf rfl hsk₀ hst hsc with
    | refl => rfl
    | @tail a b _ hab ih =>
      obtain ⟨ha, hb, hat, hbt, hac, hbc, hf, hfu⟩ := hab
      rw [← ih (mem_simplicesOver.2 ⟨ha, hat, hac⟩) ha hat hac]
      have hfne : (a ∩ b).Nonempty := by
        rw [nonempty_iff_ne_empty]
        intro h0
        rw [h0, biUnion_empty] at hfu
        exact absurd (congrArg Finset.card hfu) (by rw [card_empty]; omega)
      have hff : a ∩ b ∈ K.faces := K.isSome_of_subset ha inter_subset_left hfne
      have hfl : K.label (a ∩ b) = some x := by rw [hc.label_eq _ hff, hfu, hlabt]
      obtain ⟨u, v, huv, hall, hsgn⟩ :=
        hK.exists_two (a ∩ b) (fun hE => htop _ hE (hfu.symm ▸ ht)) x hfl (by omega)
      obtain ⟨u', v', -, hall', hsgn'⟩ :=
        hK'.exists_two (a ∩ b) (fun hE => htop _ hE (hfu.symm ▸ ht)) x (hlab ▸ hfl) (by omega)
      have hcof : ∀ d, K'.IsCoface (a ∩ b) d ↔ K.IsCoface (a ∩ b) d := fun d => by
        rw [IsCoface, IsCoface, hlab]
      have hratio : ∀ d, K'.cofaceSign (a ∩ b) d =
          ε (insert d (a ∩ b)) * K.cofaceSign (a ∩ b) d := fun d => by
        have hset : ((a ∩ b).sort (· ≤ ·) ++ [d]).toFinset = insert d (a ∩ b) := by
          ext c; simp
        simp only [cofaceSign, natSign, hset, ε]
        rw [mul_assoc, ← mul_assoc (K.orient _), Int.units_mul_self, one_mul]
      have hsame : ε (insert u (a ∩ b)) = ε (insert v (a ∩ b)) := by
        have h' : K'.cofaceSign (a ∩ b) v = -K'.cofaceSign (a ∩ b) u := by
          rcases (hall' u).1 ((hcof u).2 ((hall u).2 (.inl rfl))) with hu | hu <;>
            rcases (hall' v).1 ((hcof v).2 ((hall v).2 (.inr rfl))) with hv | hv
          · exact absurd (hu.trans hv.symm) huv
          · rw [hu, hv, hsgn']
          · rw [hu, hv, hsgn', neg_neg]
          · exact absurd (hu.trans hv.symm) huv
        rw [hratio, hratio, hsgn, mul_neg, neg_inj] at h'
        exact (mul_right_cancel h').symm
      have hins : ∀ c, c ∈ K.faces → c.biUnion car = t → c.card = t.card → a ∩ b ⊆ c →
          ε c = ε (insert u (a ∩ b)) := fun c hcf hct hcc hsub => by
        obtain ⟨d, hd⟩ : ∃ d, c \ (a ∩ b) = {d} := card_eq_one.1 (by
          rw [card_sdiff_of_subset hsub]; omega)
        have hd' : insert d (a ∩ b) = c := by
          rw [← sdiff_union_of_subset hsub, hd, singleton_union]
        have hdn : d ∉ a ∩ b := fun h' =>
          (mem_sdiff.1 (hd.symm ▸ mem_singleton_self d)).2 h'
        rcases (hall d).1 ⟨hdn, by rw [hd', hc.label_eq c hcf, hct, hlabt, hfl]⟩ with rfl | rfl
        · rw [hd']
        · rw [hsame, hd']
      rw [hins a ha hat hac inter_subset_left, hins b hb hbt hbc inter_subset_right]
  -- a general point inside a simplex over `t`
  obtain ⟨a₀, ha₀, ha₀s, hgen₀, -⟩ := exists_isGeneralPoint (k := t.card)
    (q := fun i => Pi.single (t.orderEmbOfFin rfl i) (1 : ℝ))
    (r := fun i => Pi.single (t.orderEmbOfFin rfl i) (1 : ℝ))
    ((Pi.linearIndependent_single_one ℕ ℝ).comp _ (t.orderEmbOfFin rfl).injective)
    ((Pi.linearIndependent_single_one ℕ ℝ).comp _ (t.orderEmbOfFin rfl).injective)
    ((K.finite_vertices.image q)) ((K.finite_vertices.image r))
  set y₀ : ℕ → ℝ := ∑ i, a₀ i • Pi.single (t.orderEmbOfFin rfl i) (1 : ℝ) with hy₀
  have hy₀at : ∀ i, y₀ (t.orderEmbOfFin rfl i) = a₀ i := fun i => by
    rw [hy₀, Finset.sum_apply, sum_eq_single i (fun j _ hj => ?_) fun h' => (h' (mem_univ i)).elim]
    · simp
    · simp [(t.orderEmbOfFin rfl).injective.ne hj.symm]
  have hy₀off : ∀ v ∉ t, y₀ v = 0 := fun v hv => by
    rw [hy₀, Finset.sum_apply]
    refine sum_eq_zero fun i _ => ?_
    have : v ≠ t.orderEmbOfFin rfl i := fun h' => hv (h' ▸ orderEmbOfFin_mem t rfl i)
    simp [this]
  have hy₀in : ∀ v ∈ t, ∃ i, y₀ v = a₀ i := fun v hv => by
    obtain ⟨i, rfl⟩ : ∃ i, t.orderEmbOfFin rfl i = v :=
      Set.mem_range.1 (by rw [range_orderEmbOfFin]; exact hv)
    exact ⟨i, hy₀at i⟩
  have hsum₀ := ho.sum_hitSign t ht q (fun x hx => h.sum_q hx) y₀
    (fun v => ⟨fun hv => by_contra fun hvt => hv (hy₀off v hvt), fun hv => by
      obtain ⟨i, hi⟩ := hy₀in v hv; rw [hi]; exact (ha₀ i).ne'⟩)
    (fun v => (em (v ∈ t)).elim (fun hv => by
      obtain ⟨i, hi⟩ := hy₀in v hv; rw [hi]; exact (ha₀ i).le) fun hv => (hy₀off v hv).ge)
    (by
      conv_lhs => rw [← image_orderEmbOfFin_univ t rfl,
        sum_image fun i _ j _ hij => (t.orderEmbOfFin rfl).injective hij]
      simp only [hy₀at, ha₀s]) hgen₀
  rw [sum_signedHit_eq] at hsum₀
  obtain ⟨s₁, hs₁, hne⟩ := exists_ne_zero_of_sum_ne_zero
    (hsum₀.trans_ne (Units.ne_zero (W.orient t)))
  obtain ⟨hs₁f, hs₁t, hs₁c⟩ := mem_simplicesOver.1 hs₁
  rw [signedHit, dif_pos hs₁c] at hne
  have hd₁ : frameDet t rfl (fun i => q (s₁.orderEmbOfFin hs₁c i)) ≠ 0 := fun h0 =>
    hne (by rw [hitSign_of_det_eq_zero h0, mul_zero])
  have hq₁ := linearIndependent_of_frameDet_ne_zero hd₁
  have hr₁ := h.linearIndependent_right hs₁f hs₁c hq₁
  have hl₁ : K.label s₁ = some x := by rw [hc.label_eq s₁ hs₁f, hs₁t, hlabt]
  obtain ⟨ht', hs₁c'⟩ := hover hc' (hfaces ▸ hs₁f) (hlab ▸ hl₁) (by omega)
  set t' := s₁.biUnion car' with ht'def
  have hlabt' : W'.label t' = some x := by
    rw [ht'def, ← hc'.label_eq s₁ (hfaces ▸ hs₁f), hlab, hl₁]
  obtain ⟨a, ha, hasum, hgy, hgz⟩ := exists_isGeneralPoint hq₁ hr₁
    (K.finite_vertices.image q) (K.finite_vertices.image r)
  obtain ⟨y, hy, hy', hsy, hsy'⟩ := h.exists_inner_fin hs₁f hs₁c ha hasum
  rw [hs₁t] at hsy
  rw [← ht'def] at hsy'
  have hgy' : IsGeneralPoint y.1 (q '' K.vertices) t.card := by
    rwa [hy]
  have hgz' : IsGeneralPoint (e.toHomeomorph y).1 (r '' K.vertices) t'.card := by
    rwa [show t'.card = t.card by omega, hy']
  have h1 := ho.sum_hitSign t ht q (fun x hx => h.sum_q hx) y.1
    (fun v => by rw [ne_zero_iff_mem_support, hsy]) y.2.1 (Space.sum_support y hsy).1 hgy'
  have hKv : K'.vertices = K.vertices := by rw [vertices, vertices, hfaces]
  have h2 := ho'.sum_hitSign t' ht' r (fun x hx => h.sum_r (hKv ▸ hx)) (e.toHomeomorph y).1
    (fun v => by rw [ne_zero_iff_mem_support, hsy']) (e.toHomeomorph y).2.1
    (Space.sum_support _ hsy').1 (by rw [hKv]; exact hgz')
  rw [sum_signedHit_eq] at h1 h2
  -- the simplices that cover the two points are the same
  have hout : ∀ {σ : Finset ℕ → ℤˣ} {p : ℕ → ℕ → ℝ} {u : Finset ℕ} {z : ℕ → ℝ} {s : Finset ℕ},
      signedHit σ u z p s ≠ 0 → ∃ hs : s.card = u.card, ∃ a : Fin u.card → ℝ,
        (∀ i, 0 < a i) ∧ ∑ i, a i • p (s.orderEmbOfFin hs i) = z := fun {σ p u z s} hne => by
    unfold signedHit at hne
    split_ifs at hne with hs
    · exact ⟨hs, by_contra fun h' => hne (by rw [hitSign_of_not_exists h', mul_zero])⟩
    · exact absurd rfl hne
  have hsum' : ∀ {p : ℕ → ℕ → ℝ} {X : StratifiedComplex L 0} {u : Finset ℕ} {z : X.Space}
      {s : Finset ℕ} (hs : s.card = u.card) {a : Fin u.card → ℝ},
      (∀ x ∈ s, ∃ w : X.Space, w.1 = p x) →
      ∑ i, a i • p (s.orderEmbOfFin hs i) = z.1 → ∑ i, a i = 1 :=
    fun {p X u z s} hs {a} hp haz => by
      have h1 := z.2.2.2.2
      rw [← haz] at h1
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
      rw [sum_comm] at h1
      rw [← h1]
      refine sum_congr rfl fun i _ => ?_
      obtain ⟨w, hw⟩ := hp _ (orderEmbOfFin_mem s hs i)
      rw [← mul_sum, ← hw, w.2.2.2.2, mul_one]
  have hkk : t'.card = t.card := by omega
  have hleft : ∀ s ∈ K.simplicesOver car t, signedHit K.orient t y.1 q s ≠ 0 →
      s.biUnion car' = t' := fun s hs hne => by
    obtain ⟨hsf, -, -⟩ := mem_simplicesOver.1 hs
    obtain ⟨hsc, c, hpos, hc1⟩ := hout hne
    obtain ⟨w, hw, -, -, hw4⟩ := h.exists_inner_fin hsf hsc hpos (hsum' hsc (fun x hx => by
      obtain ⟨w, hw, -⟩ := h.exists_point x (mem_vertices_of_mem hsf hx); exact ⟨w, hw⟩) hc1)
    obtain rfl : w = y := Subtype.ext (hw.trans hc1)
    exact hw4.symm.trans hsy'
  have hright : ∀ s ∈ K'.simplicesOver car' t',
      signedHit K'.orient t' (e.toHomeomorph y).1 r s ≠ 0 →
      s ∈ K.simplicesOver car t ∧ ∃ hs : s.card = t.card, ∃ c : Fin t.card → ℝ,
        (∀ i, 0 < c i) ∧ ∑ i, c i • q (s.orderEmbOfFin hs i) = y.1 := fun s hs hne => by
    obtain ⟨hsf, -, -⟩ := mem_simplicesOver.1 hs
    rw [hfaces] at hsf
    obtain ⟨hsc, c, hpos, hc1⟩ := hout hne
    obtain ⟨w, hw, hw2, hw3, -⟩ := h.exists_inner_fin hsf hsc hpos (hsum' hsc (fun x hx => by
      obtain ⟨w, -, hw, -⟩ := h.exists_point x (mem_vertices_of_mem hsf hx)
      exact ⟨_, hw⟩) hc1)
    obtain rfl : w = y := e.toHomeomorph.injective (Subtype.ext (hw2.trans hc1))
    refine ⟨mem_simplicesOver.2 ⟨hsf, hw3.symm.trans hsy, hsc.trans hkk⟩, hsc.trans hkk,
      c ∘ Fin.cast hkk.symm, fun i => hpos _, ?_⟩
    rw [hw]
    exact Fintype.sum_equiv (finCongr hkk.symm) _ _ fun i => rfl
  -- both counts over the common simplices
  set I := (K.simplicesOver car t).filter fun s => s.biUnion car' = t' with hI
  have hs1 : ∑ s ∈ I, signedHit K.orient t y.1 q s = (W.orient t : ℤ) := by
    rw [← h1]
    refine sum_subset (filter_subset _ _) fun s hs hsI => by_contra fun hne => hsI ?_
    exact mem_filter.2 ⟨hs, hleft s hs hne⟩
  have hs2 : ∑ s ∈ I, signedHit K'.orient t' (e.toHomeomorph y).1 r s = (W'.orient t' : ℤ) := by
    rw [← h2]
    refine sum_subset (fun s hs => ?_) fun s hs hsI => by_contra fun hne => hsI ?_
    · obtain ⟨hs, hst'⟩ := mem_filter.1 hs
      obtain ⟨hsf, -, hsc⟩ := mem_simplicesOver.1 hs
      exact mem_simplicesOver.2 ⟨hfaces ▸ hsf, hst', hsc.trans hkk.symm⟩
    · exact mem_filter.2 ⟨(hright s hs hne).1, (mem_simplicesOver.1 hs).2.1⟩
  have hterm : ∀ s ∈ I, (W'.orient t' : ℤ) * signedHit K'.orient t' (e.toHomeomorph y).1 r s =
      (ε s₀ : ℤ) * ((W.orient t : ℤ) * signedHit K.orient t y.1 q s) := fun s hs => by
    obtain ⟨hs, hst'⟩ := mem_filter.1 hs
    obtain ⟨hsf, hst, hsc⟩ := mem_simplicesOver.1 hs
    rw [← hconst s hs]
    by_cases hit : ∃ c : Fin t.card → ℝ, (∀ i, 0 < c i) ∧
        ∑ i, c i • q (s.orderEmbOfFin hsc i) = y.1
    · rw [h.signedHit_mul_orient hsf hst hst' hsc (hsc.trans hkk.symm) ht ht' hgy' hgz' _ hit,
        signedHit, signedHit, dif_pos (hsc.trans hkk.symm), dif_pos (hsc.trans hkk.symm)]
      simp only [ε, Units.val_mul]
      have := Int.units_mul_self (K.orient s)
      rw [← Units.val_inj, Units.val_mul, Units.val_one] at this
      linear_combination (norm := ring_nf) -(W'.orient t' : ℤ) * (K'.orient s : ℤ) *
        hitSign t' rfl (e.toHomeomorph y).1 (fun i => r (s.orderEmbOfFin (hsc.trans hkk.symm) i)) *
        this
    · have hzero : signedHit K'.orient t' (e.toHomeomorph y).1 r s = 0 := by_contra fun hne =>
        hit (hright s (mem_simplicesOver.2 ⟨hfaces ▸ hsf, hst', hsc.trans hkk.symm⟩) hne).2.2
      rw [hzero, signedHit, dif_pos hsc, hitSign_of_not_exists hit]
      ring
  have hfin := congrArg (fun S : ℤ => (W'.orient t' : ℤ) * S) hs2
  simp only [mul_sum] at hfin
  rw [sum_congr rfl hterm, ← mul_sum, ← mul_sum, hs1, ← Units.val_mul, ← Units.val_mul,
    ← Units.val_mul, Int.units_mul_self, Int.units_mul_self, mul_one, Units.val_inj] at hfin
  exact mul_right_cancel (b := K.orient s₀) (hfin.trans (Int.units_mul_self _).symm)

end Iso.IsPlaced

end DefectTQFT.StratifiedComplex
