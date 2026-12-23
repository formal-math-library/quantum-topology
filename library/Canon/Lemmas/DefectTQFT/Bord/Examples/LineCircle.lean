/-
A circle that meets one line twice.
-/
import Canon.Lemmas.DefectTQFT.Bord.Examples.LowDimensions

/-!
# The circle around a point on a line

In dimension two the sphere around a point is a circle with points on it, each in a line and
between the two sides of that line.

* `DefectTQFT.Witness.lineCircle x p q`: a circle through the line `x` twice, with the regions `p`
  and `q` between.
* `DefectTQFT.Witness.isDefectSphere_lineCircle_iff`: it is a decorated sphere exactly when `p`
  and `q` are the two sides of `x`.
-/

noncomputable section

open Finset

namespace DefectTQFT.Witness

open StratifiedComplex

variable {L : Fin 3 → Type}

/-- The labels of a circle of three edges through the line `x` at `0` and `1`, in `q` between. -/
def lineCircleLabel (x : L 1) (p q : L 2) (u : Finset ℕ) : Option (Σ i, L i) :=
  if u ∈ circleFaces then
    some (if u = {0} ∨ u = {1} then ⟨1, x⟩ else ⟨2, if u = {0, 1} then q else p⟩)
  else none

/-- The circle `0 → 1 → 2 → 0` through the line `x` at `0`, positive, and at `1`, negative, in
the region `q` between them and in `p` outside. -/
def lineCircle (x : L 1) (p q : L 2) : StratifiedComplex L 1 where
  label := lineCircleLabel x p q
  label_empty := if_neg (by decide)
  finite_faces := circleFaces.finite_toSet.subset fun u hu => by
    by_contra h
    simp only [Set.mem_ofPred_eq, lineCircleLabel] at hu
    rw [if_neg (mt mem_coe.2 h)] at hu
    simp at hu
  isSome_of_subset s t hs hts ht := by
    have key : ∀ s ∈ circleFaces, ∀ t ∈ s.powerset, t.Nonempty → t ∈ circleFaces := by decide
    by_cases h : s ∈ circleFaces
    · simp [lineCircleLabel, key s h t (mem_powerset.2 hts) ht]
    · simp [lineCircleLabel, h] at hs
  card_le s y hy := by
    have key : ∀ s ∈ circleFaces, s.card + 1 ≤ if s = {0} ∨ s = {1} then 2 else 3 := by decide
    simp only [lineCircleLabel] at hy
    split_ifs at hy with h h' <;> obtain rfl := Option.some_inj.1 hy
    · exact (key s h).trans (by rw [if_pos h']; rfl)
    all_goals exact (key s h).trans (by rw [if_neg h']; rfl)
  orient := topOrient (lineCircleLabel x p q) 1 fun u => if u = {1} then -1 else circleSign u
  orient_eq_one := topOrient_eq_one _ _ _

variable (x : L 1) (p q : L 2)

theorem label_lineCircle :
    (lineCircle x p q).label {0} = some ⟨1, x⟩ ∧ (lineCircle x p q).label {1} = some ⟨1, x⟩ ∧
      (lineCircle x p q).label {2} = some ⟨2, p⟩ ∧
      (lineCircle x p q).label {0, 1} = some ⟨2, q⟩ ∧
      (lineCircle x p q).label {1, 2} = some ⟨2, p⟩ ∧
      (lineCircle x p q).label {0, 2} = some ⟨2, p⟩ := by
  simp only [lineCircle, lineCircleLabel]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem orient_lineCircle :
    (lineCircle x p q).orient {0} = 1 ∧ (lineCircle x p q).orient {1} = -1 := by
  obtain ⟨h0, h1, -⟩ := label_lineCircle x p q
  constructor <;> simp only [lineCircle, topOrient]
  · rw [if_pos ⟨_, h0, rfl⟩]; rfl
  · rw [if_pos ⟨_, h1, rfl⟩]; rfl

theorem mem_circleFaces_of_lineCircle {u : Finset ℕ} (h : u ∈ (lineCircle x p q).faces) :
    u ∈ circleFaces := by
  by_contra hn
  exact absurd (if_neg hn) (Option.isSome_iff_ne_none.1 h)

/-- The link of a vertex: the next one negative and the one before positive. -/
theorem link_lineCircle {v w : ℕ} (hw : w ∈ ((lineCircle x p q).link v).vertices) :
    v < 3 ∧ w < 3 ∧ v ≠ w ∧
      ((lineCircle x p q).link v).label {w} = some ⟨2, if v + w = 1 then q else p⟩ ∧
      ((lineCircle x p q).link v).orient {w} = if w = (v + 1) % 3 then -1 else 1 := by
  obtain ⟨h1, -, h⟩ := mem_faces_link.1 hw
  have hne : v ≠ w := fun e => h1 (mem_singleton.2 e)
  have hc := mem_circleFaces_of_lineCircle x p q h
  have key : ∀ u ∈ circleFaces, ∀ a ∈ u, a < 3 := by decide
  have hv3 := key _ hc v (mem_insert_self _ _)
  have hw3 := key _ hc w (mem_insert_of_mem (mem_singleton_self w))
  have hk : ∀ a < 3, ∀ b < 3, a ≠ b → insert a ({b} : Finset ℕ) ≠ {0} ∧
      insert a ({b} : Finset ℕ) ≠ {1} ∧
      decide (insert a ({b} : Finset ℕ) = {0, 1}) = decide (a + b = 1) := by
    decide
  have hsign : ∀ a < 3, ∀ b < 3, a ≠ b →
      circleSign (insert a {b}) * shuffleSign {b} {a} = if b = (a + 1) % 3 then -1 else 1 := by
    decide
  obtain ⟨h0', h1', hd⟩ := hk v hv3 w hw3 hne
  have h01 : (insert v ({w} : Finset ℕ) = {0, 1}) = (v + w = 1) :=
    propext (decide_eq_decide.1 hd)
  have hs := hsign v hv3 w hw3 hne
  have hlab : (lineCircle x p q).label (insert v {w}) = some ⟨2, if v + w = 1 then q else p⟩ := by
    simp only [lineCircle, lineCircleLabel, if_pos hc, h0', h1', or_self, if_false, h01]
  have htop : (lineCircle x p q).IsTop (insert v {w}) :=
    ⟨_, hlab, by rw [card_insert_of_notMem (by simpa using hne), card_singleton]; rfl⟩
  refine ⟨hv3, hw3, hne, (label_link_of_mem hw).trans hlab, ?_⟩
  rw [orient_link ((isTop_link hw).2 htop), ← hs,
    show (lineCircle x p q).orient (insert v {w}) = _ from if_pos htop, if_neg h1']

theorem mem_vertices_link_lineCircle {v w : ℕ} (hv : v < 3) (hw : w < 3) (h : v ≠ w) :
    w ∈ ((lineCircle x p q).link v).vertices := by
  have key : ∀ a < 3, ∀ b < 3, a ≠ b → insert a ({b} : Finset ℕ) ∈ circleFaces := by decide
  refine mem_faces_link.2 ⟨by simpa using h, singleton_nonempty w, ?_⟩
  show (lineCircleLabel x p q _).isSome
  rw [lineCircleLabel, if_pos (key v hv w hw h)]
  rfl

/-- The points of the join of no sphere with a complex of points. -/
theorem label_joinSphere_line {o : ℤˣ} {S : StratifiedComplex L ((1 : Fin 3) + 1)} {w : ℕ}
    {z : Σ i, L i} (h : (joinSphere 2 ⟨1, x⟩ o S).label {w} = some z) :
    w % 2 = 1 ∧ S.label {w / 2} = some z ∧
      (joinSphere 2 ⟨1, x⟩ o S).orient {w} = -(o * S.orient {w / 2}) := by
  have h' := h
  change joinLabel 2 ⟨1, x⟩ S {w} = some z at h'
  simp only [joinLabel] at h'
  rcases Nat.mod_two_eq_zero_or_one w with hw | hw
  · have : evenPart {w} = {w / 2} := by simp [evenPart, filter_singleton, hw]
    rw [this, if_pos] at h'
    · simp at h'
    · refine Or.inr (Or.inl fun hss => hss.not_subset fun k hk => mem_singleton.2 ?_)
      have h1 := mem_range.1 (hss.1 (mem_singleton_self _))
      have h2 := mem_range.1 hk
      simp only [Fin.val_one] at h1 h2
      omega
  · have he : evenPart {w} = ∅ := by simp [evenPart, filter_singleton, hw]
    have ho : oddPart {w} = {w / 2} := by simp [oddPart, filter_singleton, hw]
    split_ifs at h' with h1 h2
    · simp [ho] at h2
    · rw [ho] at h'
      refine ⟨hw, h', ?_⟩
      rw [show (joinSphere 2 ⟨1, x⟩ o S).orient {w} = _ from if_pos (index_eq_last h).2]
      simp [he, ho, shuffleSign]

theorem label_joinSphere_sides {a b : L 2} (o : ℤˣ) :
    (joinSphere 2 ⟨1, x⟩ o (sidePair (m := 1) a b)).label {1} = some ⟨2, a⟩ ∧
      (joinSphere 2 ⟨1, x⟩ o (sidePair (m := 1) a b)).label {3} = some ⟨2, b⟩ := by
  obtain ⟨l0, l1⟩ := label_sidePair (m := 1) a b
  exact ⟨Eq.trans rfl l0, Eq.trans rfl l1⟩

variable (adj : ∀ i : Fin 2, L i.castSucc → ℤˣ → Class L (i + 1)) {a b : L 2}

/-- The circle is modelled on the line at `0` only if its regions are the sides. -/
theorem sides_of_isModelledAt (hadj : adj 1 x 1 = Class.mk (sidePair (m := 1) a b))
    (h : IsModelledAt adj (lineCircle x p q) 0) : p = a ∧ q = b := by
  obtain ⟨z, o, hz, -, ⟨hlast, -, -⟩ | ⟨i, y, δ, S, rfl, hS, ho, hδ, -, he⟩⟩ := h
  · obtain rfl := Option.some_inj.1 ((label_lineCircle x p q).1.symm.trans hz)
    exact absurd (congrArg Fin.val hlast) (by simp)
  · obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1
      (Option.some_inj.1 ((label_lineCircle x p q).1.symm.trans hz))
    obtain rfl : i = 1 := Fin.castSucc_injective _ h1.symm
    obtain rfl := eq_of_heq h2
    obtain rfl := hδ (by decide)
    obtain rfl : o = 1 := by simpa [(orient_lineCircle x p q).1] using ho rfl
    have key : ∀ w, w < 3 → w ≠ 0 → ∀ r, (if 0 + w = 1 then q else p) = r →
        r = if ((lineCircle x p q).link 0).orient {w} = -1 then b else a := by
      intro w hw hw0 r hr
      obtain ⟨-, -, -, hl, hor⟩ :=
        link_lineCircle x p q (mem_vertices_link_lineCircle x p q (by decide) hw (Ne.symm hw0))
      obtain ⟨w', hw', ho'⟩ := exists_of_equivalent he hl
      obtain ⟨-, hS', hoS⟩ := label_joinSphere_line x hw'
      obtain ⟨k, hk, hko⟩ := exists_of_equivalent (class_mk_eq_mk_iff.1 (hS.trans hadj)) hS'
      rw [← hr]
      simp only [show ((lineCircle x p q).link 0).orient {w} = _ from ho'.symm.trans hoS,
        one_mul, neg_inj, ← hko]
      obtain rfl | rfl := mem_vertices_sidePair.1
        (show k ∈ (sidePair (m := 1) a b).vertices from show (_ : Option _).isSome by rw [hk]; rfl)
      · rw [(label_sidePair a b).1, Option.some_inj] at hk
        rw [(orient_sidePair a b).1, if_neg (show ¬ (-1 : ℤˣ) = 1 by decide)]
        exact (eq_of_heq (Sigma.mk.inj_iff.1 hk).2).symm
      · rw [(label_sidePair a b).2, Option.some_inj] at hk
        rw [(orient_sidePair a b).2, if_pos rfl]
        exact (eq_of_heq (Sigma.mk.inj_iff.1 hk).2).symm
    obtain ⟨-, -, -, -, o1⟩ :=
      link_lineCircle x p q (mem_vertices_link_lineCircle x p q (v := 0) (w := 1) (by decide)
        (by decide) (by decide))
    obtain ⟨-, -, -, -, o2⟩ :=
      link_lineCircle x p q (mem_vertices_link_lineCircle x p q (v := 0) (w := 2) (by decide)
        (by decide) (by decide))
    have k1 := key 1 (by decide) (by decide) q (if_pos rfl)
    have k2 := key 2 (by decide) (by decide) p (if_neg (by decide))
    exact ⟨by simpa [o2] using k2, by simpa [o1] using k1⟩

/-- With the sides of the line between its points the circle is modelled everywhere. -/
theorem isModelledAt_lineCircle (hadj : adj 1 x 1 = Class.mk (sidePair (m := 1) a b)) {v : ℕ}
    (hv : v ∈ (lineCircle x a b).vertices) : IsModelledAt adj (lineCircle x a b) v := by
  have hv' : v < 3 := by
    have key : ∀ u ∈ circleFaces, ∀ w ∈ u, w < 3 := by decide
    exact key _ (mem_circleFaces_of_lineCircle x a b hv) v (mem_singleton_self v)
  obtain ⟨l0, l1, l2, -⟩ := label_lineCircle x a b
  obtain ⟨o0, o1⟩ := orient_lineCircle x a b
  have hmem := fun w => mem_vertices_link_lineCircle x a b (v := v) (w := w) hv'
  have hlink := fun w hw => link_lineCircle x a b (v := v) (w := w) hw
  by_cases h2 : v = 2
  · subst h2
    obtain ⟨h0, h2', e0, e2⟩ := joinSphere_pair (L := L) a 1 (StratifiedComplex.empty L _)
    refine ⟨⟨2, a⟩, 1, l2, by simp, Or.inl ⟨rfl, fun h => absurd h (by simp), ?_⟩⟩
    refine equivalent_of_renaming (fun w => if w = 0 then 0 else 2) (fun c hc d hd h => ?_)
      (fun w hw => ?_) (fun w hw => ?_) fun w hw => ?_
    · obtain ⟨-, _, _, -, -⟩ := hlink c hc
      obtain ⟨-, _, _, -, -⟩ := hlink d hd
      simp only at h
      split_ifs at h <;> omega
    · obtain ⟨-, -, -, hl, -⟩ := hlink w hw
      rw [hl, if_neg (show ¬ 2 + w = 1 by omega)]
      split_ifs
      · exact h0
      · exact h2'
    · obtain ⟨-, hw3, hne, -, hor⟩ := hlink w hw
      rw [hor]
      split_ifs <;> first
        | exact e0
        | exact e2
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1
        (show ((joinSphere 2 ⟨Fin.last 2, a⟩ 1 (StratifiedComplex.empty L _)).label {w}).isSome
          from hw)
      rcases eq_zero_or_two_of_label_joinSphere hz with rfl | rfl
      · exact ⟨0, hmem 0 (by decide) (by decide), if_pos rfl⟩
      · exact ⟨1, hmem 1 (by decide) (by decide), if_neg (by decide)⟩
  · set o : ℤˣ := if v = 0 then 1 else -1
    obtain ⟨s1, s3⟩ := label_joinSphere_sides x o (a := a) (b := b)
    have t1 := (label_joinSphere_line x s1).2.2
    have t3 := (label_joinSphere_line x s3).2.2
    rw [show (1 : ℕ) / 2 = 0 from rfl, (orient_sidePair a b).1] at t1
    rw [show (3 : ℕ) / 2 = 1 from rfl, (orient_sidePair a b).2] at t3
    have hv01 : v = 0 ∨ v = 1 := by omega
    refine ⟨⟨(1 : Fin 2).castSucc, x⟩, o, by rcases hv01 with rfl | rfl; exacts [l0, l1],
      by simp, Or.inr ⟨1, x, 1, sidePair (m := 1) a b, rfl, hadj.symm, fun _ => ?_,
        fun _ => rfl, fun h => absurd h (by decide), ?_⟩⟩
    · rcases hv01 with rfl | rfl
      · exact (mul_one _).trans o0.symm
      · exact (mul_one _).trans o1.symm
    refine equivalent_of_renaming (fun w => if v + w = 1 then 3 else 1) (fun c hc d hd h => ?_)
      (fun w hw => ?_) (fun w hw => ?_) fun w hw => ?_
    · obtain ⟨-, _, _, -, -⟩ := hlink c hc
      obtain ⟨-, _, _, -, -⟩ := hlink d hd
      simp only at h
      split_ifs at h <;> omega
    · obtain ⟨-, -, -, hl, -⟩ := hlink w hw
      rw [hl]
      split_ifs
      · exact s3
      · exact s1
    · obtain ⟨-, hw3, hne, -, hor⟩ := hlink w hw
      rw [hor]
      rcases hv01 with rfl | rfl <;> (have : w = 0 ∨ w = 1 ∨ w = 2 := by omega) <;>
        rcases this with rfl | rfl | rfl <;>
        first | exact absurd rfl hne | (simp [o] at t1 t3 ⊢; first | exact t1 | exact t3)
    · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1
        (show ((joinSphere 2 ⟨1, x⟩ o (sidePair (m := 1) a b)).label {w}).isSome from hw)
      obtain ⟨hodd, hS, -⟩ := label_joinSphere_line x hz
      rcases mem_vertices_sidePair.1 (show w / 2 ∈ (sidePair (m := 1) a b).vertices from
        show (_ : Option _).isSome by rw [hS]; rfl) with h | h
      · exact ⟨2, hmem 2 (by decide) (Ne.symm (by omega)), (if_neg (by omega)).trans (by omega)⟩
      · exact ⟨1 - v, hmem (1 - v) (by omega) (by omega), (if_pos (by omega)).trans (by omega)⟩

/-- The underlying circle is plain. -/
theorem underlying_lineCircle : (lineCircle x p q).underlying = circleComplex.underlying := by
  have hl : ∀ u, (lineCircle x p q).underlying.label u = circleComplex.underlying.label u := by
    intro u
    by_cases h : u ∈ circleFaces <;>
      simp [underlying, lineCircle, lineCircleLabel, circleComplex, h]
  refine StratifiedComplex.ext (funext hl) (funext fun u => ?_)
  by_cases h : (lineCircle x p q).underlying.IsTop u
  · obtain ⟨z, hz, hc⟩ := h
    have hz' : circleComplex.underlying.label u = some z := (hl u).symm.trans hz
    have hu : u ∈ circleFaces := mem_circleFaces_of_lineCircle x p q
      (by simpa [mem_faces, underlying] using (show (_ : Option _).isSome by rw [hz]; rfl :
        ((lineCircle x p q).underlying.label u).isSome))
    have hz1 : z.1 = Fin.last 2 := by
      obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hz
      rfl
    rw [show (lineCircle x p q).underlying.orient u = _ from if_pos ⟨z, hz, hc⟩,
      show circleComplex.underlying.orient u = _ from if_pos ⟨z, hz', hc⟩]
    have hcard : u.card = 2 := by simpa [hz1] using hc
    have hne : u ≠ {0} ∧ u ≠ {1} ∧ u ≠ {2} :=
      ⟨fun e => by simp [e] at hcard, fun e => by simp [e] at hcard, fun e => by simp [e] at hcard⟩
    rw [show (lineCircle x p q).orient u = _ from if_pos ⟨⟨2, if u = {0, 1} then q else p⟩, by
        simp [lineCircleLabel, hu, hne.1, hne.2.1], by rw [hcard]; rfl⟩,
      show circleComplex.orient u = _ from if_pos ⟨⟨Fin.last 2, ⟨⟨⟩, rfl⟩⟩, by
        simp [hu], by rw [hcard]; rfl⟩, if_neg hne.2.1]
  · rw [StratifiedComplex.orient_eq_one _ _ fun z hz hc => h ⟨z, hz, hc⟩,
      StratifiedComplex.orient_eq_one _ _ fun z hz hc => h ⟨z, (hl u).trans hz, hc⟩]

/-- The circle through a line twice is a decorated sphere exactly when the regions between the
two points are the sides of the line in the order of their signs. -/
theorem isDefectSphere_lineCircle_iff (hadj : adj 1 x 1 = Class.mk (sidePair (m := 1) a b)) :
    IsDefectSphere adj (i := 0) (lineCircle x p q) ↔ p = a ∧ q = b := by
  refine ⟨fun h => sides_of_isModelledAt x p q adj hadj (h.1 0 ?_), ?_⟩
  · show ((lineCircle x p q).label {0}).isSome
    rw [(label_lineCircle x p q).1]; rfl
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun v hv => isModelledAt_lineCircle x adj hadj hv, 1,
      (underlying_lineCircle x p q).symm ▸ equivalent_underlying_circle⟩

end DefectTQFT.Witness

end
