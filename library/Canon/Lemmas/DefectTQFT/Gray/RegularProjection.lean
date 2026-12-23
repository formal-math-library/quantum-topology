import Canon.DefectTQFT.Gray.Picture
import Canon.Lemmas.DefectTQFT.Bord.IsoCofaces
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.DecoratedFacets

/-!
# Strata of pictures project regularly

In a picture of a decorated bordism the marks prescribe the orientations of lines and surfaces by
their projections. As the strata are oriented coherently, lines do not turn back and surfaces have
no folds.

## Main results

* `DefectTQFT.StratifiedComplex.PictureIso.exists_injOn_line`: lines project injectively to the
  last coordinate, near each of their points.
* `DefectTQFT.StratifiedComplex.PictureIso.finite_not_injOn_surface`: surfaces project injectively
  to the last two coordinates, near all but finitely many of their points.
-/

open Finset Topology

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {L : Fin 4 → Type u} {Q : StratifiedComplex L 0} {g : ℕ → Fin 3 → ℝ}
  {mark : (Fin 3 → ℝ) → Mark L}

theorem shuffleSign_singleton (v a : ℕ) :
    shuffleSign {v} {a} = if a < v then -1 else 1 := by
  simp only [shuffleSign, singleton_product_singleton, filter_singleton]
  split_ifs <;> simp

/-- An edge of a line rises in the last coordinate with the sign of the mark. -/
theorem IsDrawnAs.edge_sign (hQ : Q.IsDrawnAs g mark fun _ => []) {v a : ℕ} (ha : a ≠ v)
    {y : Q.Space} (hy : Q.support y.1 = insert a {v}) {X : L 1} {σ : ℤˣ}
    (hm : mark (evalAt Q g y) = .line X σ) :
    0 < (((σ * Q.cofaceSign {v} a : ℤˣ) : ℤ) : ℝ) * (g a 2 - g v 2) := by
  obtain ⟨hl, ho⟩ := hQ y _ rfl
  have hc : (insert a {v} : Finset ℕ).card = 2 := card_pair ha
  have ho := ho 1 (hy ▸ hc) ⟨_, hl, by
    change mark (∑ v ∈ Q.vertexFinset, y.1 v • g v) = _ at hm
    rw [hm, hy, hc]; rfl⟩
  change mark (∑ v ∈ Q.vertexFinset, y.1 v • g v) = _ at hm
  rw [hm] at ho
  simp only [hy] at ho
  rw [cofaceSign_eq, shuffleSign_singleton]
  rcases lt_or_gt_of_ne ha with h | h
  · have e := orderEmbOfFin_unique hc (f := ![a, v]) (fun i => by fin_cases i <;> simp)
      (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
    rw [← e] at ho
    simp [Mark.orientValue] at ho
    rw [if_pos h]
    push_cast
    linarith
  · have e := orderEmbOfFin_unique hc (f := ![v, a]) (fun i => by fin_cases i <;> simp)
      (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
    rw [← e] at ho
    simp [Mark.orientValue] at ho
    rw [if_neg h.not_gt]
    push_cast
    linarith

/-- The oriented area of the projection to the last two coordinates. -/
def planeArea (a b : Fin 3 → ℝ) : ℝ :=
  a 2 * b 1 - a 1 * b 2

theorem shuffleSign_pair {v w : ℕ} (h : v ≠ w) (a : ℕ) :
    shuffleSign {v, w} {a} = (if a < v then -1 else 1) * if a < w then -1 else 1 := by
  rw [shuffleSign_insert_left (by simpa using h), shuffleSign_singleton, shuffleSign_singleton,
    mul_comm]

/-- A triangle of a surface turns in the last two coordinates with the sign of the mark. -/
theorem IsDrawnAs.triangle_sign (hQ : Q.IsDrawnAs g mark fun _ => []) {v w a : ℕ} (h : v < w)
    (ha : a ∉ ({v, w} : Finset ℕ)) {y : Q.Space} (hy : Q.support y.1 = insert a {v, w})
    {x : L 2 × ℤˣ} (hm : mark (evalAt Q g y) = .surface x) :
    0 < (((x.2 * Q.cofaceSign {v, w} a : ℤˣ) : ℤ) : ℝ) * planeArea (g w - g v) (g a - g v) := by
  obtain ⟨hl, ho⟩ := hQ y _ rfl
  have hc : (insert a {v, w} : Finset ℕ).card = 3 := by
    rw [card_insert_of_notMem ha, card_pair h.ne]
  have ho := ho 2 (hy ▸ hc) ⟨_, hl, by
    change mark (∑ v ∈ Q.vertexFinset, y.1 v • g v) = _ at hm
    rw [hm, hy, hc]; rfl⟩
  change mark (∑ v ∈ Q.vertexFinset, y.1 v • g v) = _ at hm
  rw [hm] at ho
  simp only [hy] at ho
  simp only [mem_insert, mem_singleton, not_or] at ha
  rw [cofaceSign_eq, shuffleSign_pair h.ne]
  have key : ∀ f : Fin 3 → ℕ, StrictMono f → (∀ i, f i ∈ (insert a {v, w} : Finset ℕ)) →
      0 < ((Q.orient (insert a {v, w}) : ℤ) : ℝ) * (((x.2 : ℤ) : ℝ) *
        planeArea (g (f 1) - g (f 0)) (g (f 2) - g (f 0))) := fun f hf hfs => by
    have e := orderEmbOfFin_unique hc hfs hf
    rw [← e] at ho
    simpa [Mark.orientValue, planeArea] using ho
  rcases lt_or_gt_of_ne ha.1 with h1 | h1
  · have := key ![a, v, w] (Fin.strictMono_iff_lt_succ.2 (Fin.forall_fin_two.2 ⟨h1, h⟩))
      fun i => by fin_cases i <;> simp
    simp [planeArea] at this ⊢
    rw [if_pos h1, if_pos (h1.trans h)]
    push_cast
    linarith
  · rcases lt_or_gt_of_ne ha.2 with h2 | h2
    · have := key ![v, a, w] (Fin.strictMono_iff_lt_succ.2 (Fin.forall_fin_two.2 ⟨h1, h2⟩))
        fun i => by fin_cases i <;> simp
      simp [planeArea] at this ⊢
      rw [if_neg h1.not_gt, if_pos h2]
      push_cast
      linarith
    · have := key ![v, w, a] (Fin.strictMono_iff_lt_succ.2 (Fin.forall_fin_two.2 ⟨h, h2⟩))
        fun i => by fin_cases i <;> simp
      simp [planeArea] at this ⊢
      rw [if_neg h1.not_gt, if_neg h2.not_gt]
      push_cast
      linarith

/-- A point of an edge from its end `v`. -/
theorem evalAt_edge (g : ℕ → Fin 3 → ℝ) {v a : ℕ} (ha : a ≠ v) (hf : insert a {v} ∈ Q.faces)
    {y : Q.Space} (hy : Q.support y.1 ⊆ insert a {v}) :
    evalAt Q g y = g v + y.1 a • (g a - g v) := by
  have h := sum_eq_one Q y (subset_vertexFinset hf) hy
  rw [sum_pair ha] at h
  rw [evalAt_eq_sum Q g y (subset_vertexFinset hf) hy, sum_pair ha, ← sub_eq_of_eq_add' h.symm]
  module

/-- A point of a triangle from its vertex `v`. -/
theorem evalAt_triangle (g : ℕ → Fin 3 → ℝ) {v w a : ℕ} (h : v ≠ w)
    (ha : a ∉ ({v, w} : Finset ℕ)) (hf : insert a {v, w} ∈ Q.faces) {y : Q.Space}
    (hy : Q.support y.1 ⊆ insert a {v, w}) :
    evalAt Q g y = g v + y.1 w • (g w - g v) + y.1 a • (g a - g v) := by
  have e := sum_eq_one Q y (subset_vertexFinset hf) hy
  rw [sum_insert ha, sum_pair h] at e
  rw [evalAt_eq_sum Q g y (subset_vertexFinset hf) hy, sum_insert ha, sum_pair h,
    show y.1 v = 1 - y.1 w - y.1 a by linarith]
  module

variable {B : Set (Fin 3 → ℝ)}

/-- Near a point of the picture the points of strata of the same dimension have its mark, and they
lie in simplices that hold the one of that point. -/
theorem IsDrawnAs.eventually_mark_eq (hQ : Q.IsDrawnAs g mark fun _ => []) (hfr : Q.Frontier)
    (G : Q.Space ≃ₜ B) (hG : ∀ y, (G y).1 = evalAt Q g y) (q : B)
    (hs : ∀ᶠ r in 𝓝[B] q.1, (mark r).stratum = (mark q).stratum → mark r = mark q) :
    ∀ᶠ r : B in 𝓝 q, (mark r).stratum.1 = (mark q).stratum.1 →
      Q.support (G.symm q).1 ⊆ Q.support (G.symm r).1 ∧ mark r = mark q := by
  have hlab : ∀ r : B, Q.label (Q.support (G.symm r).1) = some (mark r).stratum := fun r =>
    (hQ (G.symm r) r.1 ((congrArg Subtype.val (G.apply_symm_apply r)).symm.trans (hG _))).1
  have hopen : ∀ᶠ r : B in 𝓝 q, ∀ v ∈ Q.support (G.symm q).1, (G.symm r).1 v ≠ 0 := by
    refine (Filter.eventually_all_finset _).2 fun v hv => ?_
    exact (((continuous_apply v).comp (continuous_subtype_val.comp G.symm.continuous)).continuousAt
      (x := q)).eventually_ne (mem_support.1 hv).2
  filter_upwards [hopen, (eventually_nhds_subtype_iff B q fun r =>
    (mark r).stratum = (mark q).stratum → mark r = mark q).2 hs] with r hr hm h
  have hsub : Q.support (G.symm q).1 ⊆ Q.support (G.symm r).1 := fun v hv =>
    mem_support.2 ⟨(mem_support.1 hv).1, hr v hv⟩
  exact ⟨hsub, hm ((hfr (hlab r) hsub (hlab q)).resolve_right fun h' => h'.ne h.symm).symm⟩

/-- Different cofaces of a simplex have opposite signs. -/
theorem cofaceSign_eq_neg {f : Finset ℕ} {a b : ℕ} (h : Q.HasOneCoface f ∨ Q.HasTwoCofaces f)
    (ha : Q.IsCoface f a) (hb : Q.IsCoface f b) (hab : a ≠ b) :
    Q.cofaceSign f b = -Q.cofaceSign f a := by
  obtain ⟨c, hc⟩ | ⟨c, d, -, hall, hneg⟩ := h
  · exact absurd (((hc a).1 ha).trans ((hc b).1 hb).symm) hab
  · obtain ⟨rfl | rfl, rfl | rfl⟩ := And.intro ((hall a).1 ha) ((hall b).1 hb)
    exacts [absurd rfl hab, hneg, by rw [hneg, neg_neg], absurd rfl hab]

/-- Near each of its points a line projects injectively to the last coordinate. -/
theorem IsDrawnAs.exists_injOn_line (hQ : Q.IsDrawnAs g mark fun _ => []) (hfr : Q.Frontier)
    (hfac : ∀ f x, Q.label f = some x → f.card = x.1 → Q.HasOneCoface f ∨ Q.HasTwoCofaces f)
    (G : Q.Space ≃ₜ B) (hG : ∀ y, (G y).1 = evalAt Q g y) (q : B)
    (hs : ∀ᶠ r in 𝓝[B] q.1, (mark r).stratum = (mark q).stratum → mark r = mark q)
    (h1 : (mark q).stratum.1 = 1) :
    ∃ U ∈ 𝓝 q.1, Set.InjOn (fun r => r 2) {r | r ∈ U ∧ r ∈ B ∧ (mark r).stratum.1 = 1} := by
  obtain ⟨X, σ, hX⟩ : ∃ X σ, mark q = .line X σ := by
    cases hm : mark q.1 <;> simp [hm, Mark.stratum] at h1
    exact ⟨_, _, rfl⟩
  obtain ⟨U, hU, hUB⟩ := (mem_nhds_subtype B q _).1 (hQ.eventually_mark_eq hfr G hG q hs)
  have hlab : ∀ r : B, Q.label (Q.support (G.symm r).1) = some (mark r).stratum := fun r =>
    (hQ (G.symm r) r.1 ((congrArg Subtype.val (G.apply_symm_apply r)).symm.trans (hG _))).1
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces (G.symm q).2.2.2.1
  have hrep : ∀ r : B, r.1 ∈ U → (mark r).stratum.1 = 1 →
      r.1 = g v ∨ ∃ (a : ℕ) (t : ℝ), a ≠ v ∧ 0 < t ∧ Q.support (G.symm q).1 ⊆ insert a {v} ∧
        Q.label (insert a {v}) = some ⟨1, X⟩ ∧ r.1 = g v + t • (g a - g v) ∧
          0 < (((σ * Q.cofaceSign {v} a : ℤˣ) : ℤ) : ℝ) * (g a 2 - g v 2) := by
    intro r hr h
    obtain ⟨hsub, hm⟩ := hUB hr (h.trans h1.symm)
    have hl := hlab r
    have he : evalAt Q g (G.symm r) = r.1 := by rw [← hG, G.apply_symm_apply]
    rw [hm, hX] at hl
    have hcard : (Q.support (G.symm r).1).card ≤ 2 := by simpa [Mark.stratum] using Q.card_le hl
    rcases eq_or_ne (Q.support (G.symm r).1) {v} with e | e
    · left
      rw [← he, evalAt_eq_sum Q g _ (subset_vertexFinset (G.symm r).2.2.2.1) subset_rfl, e,
        sum_singleton, ← sum_singleton (G.symm r).1 v, sum_eq_one Q _
          (subset_vertexFinset (e ▸ (G.symm r).2.2.2.1)) e.subset, one_smul]
    · obtain ⟨a, ha, hav⟩ : ∃ a ∈ Q.support (G.symm r).1, a ≠ v := by
        by_contra! hc
        exact e (eq_singleton_iff_unique_mem.2 ⟨hsub hv, hc⟩)
      have e' : Q.support (G.symm r).1 = insert a {v} := (eq_of_subset_of_card_le
        (insert_subset ha (singleton_subset_iff.2 (hsub hv))) (by rwa [card_pair hav])).symm
      refine .inr ⟨a, (G.symm r).1 a, hav, lt_of_le_of_ne ((G.symm r).2.1 a)
        (mem_support.1 ha).2.symm, e' ▸ hsub, e' ▸ hl, ?_, hQ.edge_sign hav e'
          (by rw [he, hm, hX])⟩
      rw [← he]
      exact evalAt_edge g hav (e' ▸ (G.symm r).2.2.2.1) e'.subset
  refine ⟨U, hU, ?_⟩
  rintro r ⟨hr, hrB, hr1⟩ r' ⟨hr', hrB', hr1'⟩ (e : r 2 = r' 2)
  obtain h | ⟨a, t, hav, ht, hsa, hla, h, hpos⟩ := hrep ⟨r, hrB⟩ hr hr1 <;>
    obtain h' | ⟨a', t', hav', ht', hsa', hla', h', hpos'⟩ := hrep ⟨r', hrB'⟩ hr' hr1' <;>
    dsimp only at h h' <;> rw [h, h'] at e ⊢ <;>
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e
  · rw [(mul_eq_zero.1 (left_eq_add.1 e)).resolve_left ht'.ne', mul_zero] at hpos'
    exact absurd hpos' (lt_irrefl _)
  · rw [(mul_eq_zero.1 (add_eq_left.1 e)).resolve_left ht.ne', mul_zero] at hpos
    exact absurd hpos (lt_irrefl _)
  · have e := add_left_cancel e
    rcases eq_or_ne a a' with rfl | hne
    · rw [mul_right_cancel₀ (fun h0 => by rw [h0, mul_zero] at hpos; exact hpos.false) e]
    · exfalso
      have hs1 : Q.support (G.symm q).1 = {v} := eq_singleton_iff_unique_mem.2 ⟨hv, fun b hb => by
        have h1 := hsa hb
        have h2 := hsa' hb
        simp only [mem_insert, mem_singleton] at h1 h2
        omega⟩
      have hlv : Q.label {v} = some ⟨1, X⟩ := by
        have := hlab q
        rwa [hs1, hX] at this
      have hneg := cofaceSign_eq_neg (hfac {v} _ hlv rfl)
        ⟨by simpa using hav, hla.trans hlv.symm⟩ ⟨by simpa using hav', hla'.trans hlv.symm⟩ hne
      rw [hneg] at hpos'
      push_cast at hpos hpos'
      exact (add_pos (mul_pos ht hpos) (mul_pos ht' hpos')).ne' (by
        linear_combination ((σ : ℤ) : ℝ) * ((Q.cofaceSign {v} a : ℤ) : ℝ) * e)

/-- Near each of its points that is no vertex a surface projects injectively to the last two
coordinates. -/
theorem IsDrawnAs.exists_injOn_surface (hQ : Q.IsDrawnAs g mark fun _ => []) (hfr : Q.Frontier)
    (hfac : ∀ f x, Q.label f = some x → f.card = x.1 → Q.HasOneCoface f ∨ Q.HasTwoCofaces f)
    (G : Q.Space ≃ₜ B) (hG : ∀ y, (G y).1 = evalAt Q g y) (q : B)
    (hs : ∀ᶠ r in 𝓝[B] q.1, (mark r).stratum = (mark q).stratum → mark r = mark q)
    (hcr : ∀ r ∈ B, ∀ x, mark r ≠ .crease x) (h2 : (mark q).stratum.1 = 2)
    (hc : 1 < (Q.support (G.symm q).1).card) :
    ∃ U ∈ 𝓝 q.1, Set.InjOn (fun r => (r 1, r 2)) {r | r ∈ U ∧ r ∈ B ∧ (mark r).stratum.1 = 2} := by
  have hsurf : ∀ r : B, (mark r).stratum.1 = 2 → ∃ x, mark r = .surface x := fun r h => by
    cases hm : mark r.1 <;> simp [hm, Mark.stratum] at h
    exacts [⟨_, rfl⟩, absurd hm (hcr _ r.2 _)]
  obtain ⟨x, hx⟩ := hsurf q h2
  obtain ⟨U, hU, hUB⟩ := (mem_nhds_subtype B q _).1 (hQ.eventually_mark_eq hfr G hG q hs)
  have hpt : ∀ r : B, evalAt Q g (G.symm r) = r.1 := fun r => by rw [← hG, G.apply_symm_apply]
  have hlab : ∀ r : B, Q.label (Q.support (G.symm r).1) = some (mark r).stratum := fun r =>
    (hQ (G.symm r) r.1 (hpt r).symm).1
  obtain ⟨v, hv, w, hw, hvw⟩ : ∃ v ∈ Q.support (G.symm q).1, ∃ w ∈ Q.support (G.symm q).1,
      v < w := by
    obtain ⟨v, hv, w, hw, hne⟩ := one_lt_card.1 hc
    rcases lt_or_gt_of_ne hne with h | h
    exacts [⟨v, hv, w, hw, h⟩, ⟨w, hw, v, hv, h⟩]
  have hrep : ∀ r : B, r.1 ∈ U → (mark r).stratum.1 = 2 → ∃ (b t : ℝ) (a : ℕ),
      r.1 = g v + b • (g w - g v) + t • (g a - g v) ∧ (t = 0 ∨ 0 < t ∧ a ∉ ({v, w} : Finset ℕ) ∧
        Q.support (G.symm q).1 ⊆ insert a {v, w} ∧ Q.label (insert a {v, w}) = some ⟨2, x.1⟩ ∧
        0 < (((x.2 * Q.cofaceSign {v, w} a : ℤˣ) : ℤ) : ℝ) *
          planeArea (g w - g v) (g a - g v)) := by
    intro r hr h
    obtain ⟨hsub, hm⟩ := hUB hr (h.trans h2.symm)
    have hl := hlab r
    rw [hm, hx] at hl
    have hcard : (Q.support (G.symm r).1).card ≤ 3 := by simpa [Mark.stratum] using Q.card_le hl
    have hvs : {v, w} ⊆ Q.support (G.symm r).1 :=
      insert_subset (hsub hv) (singleton_subset_iff.2 (hsub hw))
    by_cases e : Q.support (G.symm r).1 ⊆ {v, w}
    · refine ⟨(G.symm r).1 w, 0, v, ?_, .inl rfl⟩
      rw [← hpt r, show ({v, w} : Finset ℕ) = insert w {v} from pair_comm _ _] at *
      rw [evalAt_edge g hvw.ne' (by rw [← e.antisymm hvs]; exact (G.symm r).2.2.2.1) e]
      simp
    · obtain ⟨a, ha, hav⟩ := not_subset.1 e
      have e' : Q.support (G.symm r).1 = insert a {v, w} := (eq_of_subset_of_card_le
        (insert_subset ha hvs) (by rwa [card_insert_of_notMem hav, card_pair hvw.ne])).symm
      refine ⟨(G.symm r).1 w, (G.symm r).1 a, a, ?_, .inr ⟨lt_of_le_of_ne ((G.symm r).2.1 a)
        (mem_support.1 ha).2.symm, hav, e' ▸ hsub, e' ▸ hl,
          hQ.triangle_sign hvw hav e' (by rw [hpt, hm, hx])⟩⟩
      rw [← hpt r]
      exact evalAt_triangle g hvw.ne hav (e' ▸ (G.symm r).2.2.2.1) e'.subset
  have hlq : Q.label (Q.support (G.symm q).1) = some ⟨2, x.1⟩ := by rw [hlab, hx]; rfl
  have hvs : {v, w} ⊆ Q.support (G.symm q).1 := insert_subset hv (singleton_subset_iff.2 hw)
  have hedge : Q.support (G.symm q).1 ⊆ {v, w} → Q.label {v, w} = some ⟨2, x.1⟩ := fun h => by
    rwa [← hvs.antisymm h] at hlq
  obtain ⟨a₀, ha₀, y₀, hy₀⟩ : ∃ a ∉ ({v, w} : Finset ℕ), ∃ y : Q.Space,
      Q.support y.1 = insert a {v, w} ∧ Q.label (insert a {v, w}) = some ⟨2, x.1⟩ := by
    by_cases e : Q.support (G.symm q).1 ⊆ {v, w}
    · obtain ⟨a, ha⟩ : ∃ a, Q.IsCoface {v, w} a := by
        obtain ⟨a, ha⟩ | ⟨a, b, -, ha, -⟩ := hfac {v, w} _ (hedge e) (card_pair hvw.ne)
        exacts [⟨a, (ha a).2 rfl⟩, ⟨a, (ha a).2 (.inl rfl)⟩]
      have hl := ha.2.trans (hedge e)
      obtain ⟨y, hy⟩ := exists_support_eq (P := Q) (s := insert a {v, w})
        (by rw [mem_faces, hl]; rfl)
      exact ⟨a, ha.1, y, hy, hl⟩
    · obtain ⟨a, ha, hav⟩ := not_subset.1 e
      have e' : Q.support (G.symm q).1 = insert a {v, w} := (eq_of_subset_of_card_le
        (insert_subset ha hvs) (by
          rw [card_insert_of_notMem hav, card_pair hvw.ne]
          simpa using Q.card_le hlq)).symm
      exact ⟨a, hav, G.symm q, e', e' ▸ hlq⟩
  have hN : ∀ c : ℝ, c * (g w 1 - g v 1) = 0 → c * (g w 2 - g v 2) = 0 → c = 0 := by
    obtain ⟨x₀, hx₀⟩ := hsurf (G y₀) (by
      have := hlab (G y₀)
      rw [G.symm_apply_apply, hy₀.1, hy₀.2] at this
      rw [← Option.some_inj.1 this])
    have h := hQ.triangle_sign hvw ha₀ hy₀.1 (by rwa [← hG])
    intro c h1 h2
    by_contra hc
    simp [planeArea, (mul_eq_zero.1 h1).resolve_left hc, (mul_eq_zero.1 h2).resolve_left hc] at h
  refine ⟨U, hU, ?_⟩
  rintro r ⟨hr, hrB, hr2⟩ r' ⟨hr', hrB', hr2'⟩ e
  obtain ⟨b, t, a, h, ht⟩ := hrep ⟨r, hrB⟩ hr hr2
  obtain ⟨b', t', a', h', ht'⟩ := hrep ⟨r', hrB'⟩ hr' hr2'
  dsimp only at h h'
  rw [h, h', Prod.mk.injEq] at e
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e
  have hA : t * planeArea (g w - g v) (g a - g v) = t' * planeArea (g w - g v) (g a' - g v) := by
    simp only [planeArea, Pi.sub_apply]
    linear_combination (g w 2 - g v 2) * e.1 - (g w 1 - g v 1) * e.2
  have hend : t = t' → t • (g a - g v) = t' • (g a' - g v) → r = r' := fun _ ha => by
    have h1 := congrFun ha 1
    have h2 := congrFun ha 2
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h1 h2
    rw [h, h', ha, sub_eq_zero.1 (hN (b - b') (by linear_combination e.1 - h1)
      (by linear_combination e.2 - h2))]
  obtain rfl | ⟨ht, hav, hsa, hla, hpos⟩ := ht <;>
    obtain rfl | ⟨ht', hav', hsa', hla', hpos'⟩ := ht'
  · exact hend rfl (by simp)
  · rw [zero_mul] at hA
    rw [(mul_eq_zero.1 hA.symm).resolve_left ht'.ne', mul_zero] at hpos'
    exact absurd hpos' (lt_irrefl _)
  · rw [zero_mul] at hA
    rw [(mul_eq_zero.1 hA).resolve_left ht.ne', mul_zero] at hpos
    exact absurd hpos (lt_irrefl _)
  · rcases eq_or_ne a a' with rfl | hne
    · have e := mul_right_cancel₀ (fun h0 => by rw [h0, mul_zero] at hpos; exact hpos.false) hA
      exact hend e (by rw [e])
    · have hl := hedge fun b hb => by
        have h1 := hsa hb
        have h2 := hsa' hb
        simp only [mem_insert, mem_singleton] at h1 h2 ⊢
        omega
      rw [cofaceSign_eq_neg (hfac {v, w} _ hl (card_pair hvw.ne)) ⟨hav, hla.trans hl.symm⟩
        ⟨hav', hla'.trans hl.symm⟩ hne] at hpos'
      push_cast at hpos hpos'
      exact absurd (add_pos (mul_pos ht hpos) (mul_pos ht' hpos')).ne' (not_not.2 (by
        linear_combination ((x.2 : ℤ) : ℝ) * ((Q.cofaceSign {v, w} a : ℤ) : ℝ) * hA))

variable {D : DefectData.{u} 3} {M N : DefectObj D} (W : DefectBordism M N)

/-- A complex isomorphic to a decorated bordism is frontier-closed, and its simplices of codimension
one have the cofaces of a manifold with boundary. -/
theorem cofaces_of_iso {Q : StratifiedComplex D.Label 0} (e : W.complex.Iso Q) :
    Q.Frontier ∧ ∀ f x, Q.label f = some x → f.card = x.1 →
      Q.HasOneCoface f ∨ Q.HasTwoCofaces f := by
  have hW := (Prebordism.isDecorated_toPrebordism W).hasFacets
  refine ⟨hW.frontier.of_iso e.symm, fun f x hf hc => ?_⟩
  obtain ⟨a, ha, ⟨-, h⟩ | ⟨hcard, h⟩⟩ := e.symm.exists_cofaces hf hc
  · exact .inr h
  · have he := e.symm.labelAt_eq a
    rw [labelAt, labelAt, ha, hf] at he
    by_cases hE : W.complex.support (e.symm.toHomeomorph a).1 ∈
        (·.image W.inMap) '' M.complex.faces ∪ (·.image W.outMap) '' N.complex.faces
    · exact .inl (h.hasOneCoface (hW.exists_one _ hE x he (hcard.trans hc)))
    · exact .inr (h.hasTwoCofaces (hW.exists_two _ hE x he (hcard.trans hc)))

variable {W} {mark : (Fin 3 → ℝ) → Mark D.Label}
  (φ : W.complex.PictureIso B mark fun _ => [])

include φ

/-- In a picture of a decorated bordism lines project injectively to the last coordinate, near each
of their points. -/
theorem PictureIso.exists_injOn_line {q : Fin 3 → ℝ} (hq : q ∈ B)
    (hs : ∀ᶠ r in 𝓝[B] q, (mark r).stratum = (mark q).stratum → mark r = mark q)
    (h1 : (mark q).stratum.1 = 1) :
    ∃ U ∈ 𝓝 q, Set.InjOn (fun r => r 2) {r | r ∈ U ∧ r ∈ B ∧ (mark r).stratum.1 = 1} := by
  obtain ⟨Q, g, e, hQ, hφ⟩ := φ.exists_iso
  obtain ⟨hfr, hfac⟩ := cofaces_of_iso W e
  exact hQ.exists_injOn_line hfr hfac (e.toHomeomorph.symm.trans φ.toHomeomorph)
    (fun y => (hφ (e.toHomeomorph.symm y)).trans
      (congrArg (evalAt Q g) (e.toHomeomorph.apply_symm_apply y))) ⟨q, hq⟩ hs h1

/-- In a picture of a decorated bordism surfaces project injectively to the last two coordinates,
near all but finitely many of their points. -/
theorem PictureIso.finite_not_injOn_surface
    (hs : ∀ q ∈ B, ∀ᶠ r in 𝓝[B] q, (mark r).stratum = (mark q).stratum → mark r = mark q)
    (hcr : ∀ r ∈ B, ∀ x, mark r ≠ .crease x) :
    {q | q ∈ B ∧ (mark q).stratum.1 = 2 ∧ ¬ ∃ U ∈ 𝓝 q, Set.InjOn (fun r => (r 1, r 2))
      {r | r ∈ U ∧ r ∈ B ∧ (mark r).stratum.1 = 2}}.Finite := by
  obtain ⟨Q, g, e, hQ, hφ⟩ := φ.exists_iso
  obtain ⟨hfr, hfac⟩ := cofaces_of_iso W e
  let G := e.toHomeomorph.symm.trans φ.toHomeomorph
  have hG : ∀ y, (G y).1 = evalAt Q g y := fun y =>
    (hφ (e.toHomeomorph.symm y)).trans
      (congrArg (evalAt Q g) (e.toHomeomorph.apply_symm_apply y))
  refine (Q.vertexFinset.finite_toSet.image g).subset ?_
  rintro q ⟨hq, h2, hn⟩
  have hc : (Q.support (G.symm ⟨q, hq⟩).1).card = 1 := by
    refine le_antisymm (not_lt.1 fun h => hn (hQ.exists_injOn_surface hfr hfac G hG ⟨q, hq⟩
      (hs q hq) hcr h2 h)) (nonempty_of_mem_faces (G.symm ⟨q, hq⟩).2.2.2.1).card_pos
  obtain ⟨v, hv⟩ := card_eq_one.1 hc
  have hvQ := subset_vertexFinset (hv ▸ (G.symm ⟨q, hq⟩).2.2.2.1)
  refine ⟨v, hvQ (mem_singleton_self v), ?_⟩
  have h := hG (G.symm ⟨q, hq⟩)
  rw [G.apply_symm_apply, evalAt_eq_sum Q g _ hvQ hv.subset, sum_singleton,
    ← sum_singleton (G.symm ⟨q, hq⟩).1 v, sum_eq_one Q _ hvQ hv.subset, one_smul] at h
  exact h.symm

end DefectTQFT.StratifiedComplex
