import Canon.Lemmas.DiscEmbedding.Grope.PairTube.Basic
import Canon.Lemmas.DiscEmbedding.Grope.PairTube.PointMoves
import Canon.Lemmas.DiscEmbedding.Plumbing.Thin
import Mathlib.Data.Sym.Sym2

/-!
# Arranging opposite double points in couples

Plumbed discs with as many positive as negative pairs of each label, the labels naming at least
the two discs of a pair in order, are reparametrised by
diffeomorphisms of the plane, fixed near the circles and translations near the preimages of the
double points, so that they become paired discs: each couple of opposite pairs lies at the ends
of horizontal segments in rows of their own.  Given further points of the discs are moved off all
these rows, so that what meets the discs there alone misses the tubes.

## Main results

* `DiscEmbedding.PlumbedDiscs.exists_pairedDiscs`: the arrangement.
-/

open Set Metric Function Filter Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}

namespace PlumbedDiscs

variable (D : PlumbedDiscs J M ι) {pq pq' : (ι × ℂ) × (ι × ℂ)}

/-- At a pair either sheet may come first. -/
theorem plumbed_swap (h : pq ∈ D.pairs) {a b : ℂ} (ha : ‖a‖ < D.radius) (hb : ‖b‖ < D.radius) :
    D.toFun pq.2.1 (pq.2.2 + a, b) = D.toFun pq.1.1
      (pq.1.2 + sheetFlip (D.sign pq) b, sheetFlip (D.sign pq) a) := by
  have := D.plumbed pq h (sheetFlip (D.sign pq) b) (sheetFlip (D.sign pq) a)
    (by rwa [norm_sheetFlip]) (by rwa [norm_sheetFlip])
  rw [sheetFlip_sheetFlip, sheetFlip_sheetFlip] at this
  exact this.symm

/-- The first preimage of a double point determines the pair. -/
theorem eq_of_fst_eq (h : pq ∈ D.pairs) (h' : pq' ∈ D.pairs) (he : pq.1 = pq'.1) : pq = pq' := by
  by_contra hne
  have := (D.separated pq h pq' h').1 (congrArg Prod.fst he) hne
  rw [he, sub_self, norm_zero] at this
  linarith [D.radius_pos]

/-- The second preimage of a double point determines the pair. -/
theorem eq_of_snd_eq (h : pq ∈ D.pairs) (h' : pq' ∈ D.pairs) (he : pq.2 = pq'.2) : pq = pq' := by
  by_contra hne
  have := (D.separated pq h pq' h').2.1 (congrArg Prod.fst he) hne
  rw [he, sub_self, norm_zero] at this
  linarith [D.radius_pos]

/-- No preimage is both a first and a second one. -/
theorem fst_ne_snd (h : pq ∈ D.pairs) (h' : pq' ∈ D.pairs) : pq.1 ≠ pq'.2 := fun he => by
  have := (D.separated pq h pq' h').2.2 (congrArg Prod.fst he)
  rw [he, sub_self, norm_zero] at this
  linarith [D.radius_pos]

/-- As many positive as negative pairs of each class are matched. -/
theorem exists_partner {κ : Type*} [DecidableEq κ] (cls : (ι × ℂ) × (ι × ℂ) → κ)
    (hbal : ∀ e : κ,
      (D.pairs.filter fun pq => D.sign pq = true ∧ cls pq = e).card =
        (D.pairs.filter fun pq => D.sign pq = false ∧ cls pq = e).card) :
    ∃ m : {pq // pq ∈ D.pairs ∧ D.sign pq = true} → (ι × ℂ) × (ι × ℂ), Injective m ∧
      (∀ x, m x ∈ D.pairs ∧ D.sign (m x) = false ∧ cls (m x) = cls x.1) ∧
      ∀ pq ∈ D.pairs, D.sign pq = false → ∃ x, m x = pq := by
  set E := fun e : κ => Finset.equivOfCardEq (hbal e) with hE
  set m : {pq // pq ∈ D.pairs ∧ D.sign pq = true} → (ι × ℂ) × (ι × ℂ) := fun x =>
    (E (cls x.1) ⟨x.1, Finset.mem_filter.2 ⟨x.2.1, x.2.2, rfl⟩⟩ :
      (ι × ℂ) × (ι × ℂ))
  have hm : ∀ x, m x ∈ D.pairs ∧ D.sign (m x) = false ∧ cls (m x) = cls x.1 := fun x => by
    have := (E (cls x.1) ⟨x.1, Finset.mem_filter.2 ⟨x.2.1, x.2.2, rfl⟩⟩).2
    rwa [Finset.mem_filter] at this
  have key : ∀ e (x : {pq // pq ∈ D.pairs ∧ D.sign pq = true})
      (he : cls x.1 = e),
      m x = ((E e ⟨x.1, Finset.mem_filter.2 ⟨x.2.1, x.2.2, he⟩⟩ : _) : (ι × ℂ) × (ι × ℂ)) := by
    rintro e x rfl
    rfl
  refine ⟨m, fun x y hxy => ?_, hm, fun pq hpq hs => ?_⟩
  · have he : cls x.1 = cls y.1 := by
      rw [← (hm x).2.2, ← (hm y).2.2, hxy]
    rw [key _ x he, key _ y rfl] at hxy
    exact Subtype.ext (congrArg Subtype.val ((E _).injective (Subtype.ext hxy)) :)
  · set w := (E (cls pq)).symm ⟨pq, Finset.mem_filter.2 ⟨hpq, hs, rfl⟩⟩
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 w.2
    refine ⟨⟨w.1, h1, h2⟩, ?_⟩
    rw [key _ ⟨w.1, h1, h2⟩ h3]
    exact congrArg Subtype.val ((E _).apply_symm_apply _)

/-- The pairs in the order of the couples: for each positive pair the sheets of its partner are
named in the order in which it has the same label. -/
theorem exists_ordered_couples {α : Type*} [DecidableEq α] (lab : (ι × ℂ) × (ι × ℂ) → α)
    (hlab : ∀ pq pq', lab pq = lab pq' → pq.1.1 = pq'.1.1 ∧ pq.2.1 = pq'.2.1)
    (hbal : ∀ e : Sym2 α,
      (D.pairs.filter fun pq => D.sign pq = true ∧ s(lab pq, lab pq.swap) = e).card =
        (D.pairs.filter fun pq => D.sign pq = false ∧ s(lab pq, lab pq.swap) = e).card) :
    ∃ pr : {pq // pq ∈ D.pairs ∧ D.sign pq = true} → Bool → (ι × ℂ) × (ι × ℂ),
      (∀ x b, (pr x b).1.1 = x.1.1.1 ∧ (pr x b).2.1 = x.1.2.1 ∧ lab (pr x b) = lab x.1) ∧
      (∀ x b (a c : ℂ), ‖a‖ < D.radius → ‖c‖ < D.radius →
        D.toFun (pr x b).1.1 ((pr x b).1.2 + a, c) = D.toFun (pr x b).2.1
          ((pr x b).2.2 + sheetFlip b c, sheetFlip b a)) ∧
      (∀ pq ∈ D.pairs, ∃ x b, pr x b = pq ∨ pr x b = (pq.2, pq.1)) ∧
      Injective (fun u : {pq // pq ∈ D.pairs ∧ D.sign pq = true} × Bool × Bool =>
        if u.2.2 then (pr u.1 u.2.1).1 else (pr u.1 u.2.1).2) ∧
      ∀ x b, ∃ pq ∈ D.pairs, pr x b = pq ∨ pr x b = (pq.2, pq.1) := by
  classical
  set κ := {pq // pq ∈ D.pairs ∧ D.sign pq = true}
  obtain ⟨m, hminj, hm, hmsurj⟩ : ∃ m : κ → (ι × ℂ) × (ι × ℂ), Injective m ∧
      (∀ x, m x ∈ D.pairs ∧ D.sign (m x) = false ∧
        s(lab (m x), lab (m x).swap) = s(lab x.1, lab x.1.swap)) ∧
      ∀ pq ∈ D.pairs, D.sign pq = false → ∃ x, m x = pq :=
    D.exists_partner (fun pq => s(lab pq, lab pq.swap)) hbal
  -- the pairs in the order of the couples
  obtain ⟨flipped, hflip⟩ : ∃ f : κ → Prop, ∀ x, f x ↔ lab (m x) ≠ lab x.1 :=
    ⟨_, fun _ => Iff.rfl⟩
  set orig : κ → Bool → (ι × ℂ) × (ι × ℂ) := fun x b => if b then x.1 else m x
  set pr : κ → Bool → (ι × ℂ) × (ι × ℂ) := fun x b =>
    if b = false ∧ flipped x then ((m x).2, (m x).1) else orig x b with hpr
  have horig : ∀ x b, orig x b ∈ D.pairs ∧ D.sign (orig x b) = b := fun x b => by
    cases b
    exacts [⟨(hm x).1, (hm x).2.1⟩, x.2]
  have hkey : ∀ x b, lab (pr x b) = lab x.1 := fun x b => by
    cases b
    · rcases Sym2.eq_iff.1 (hm x).2.2 with ⟨h1, -⟩ | ⟨-, h2⟩
      · simp [pr, orig, hflip, h1]
      · by_cases h3 : lab (m x) = lab x.1
        · simp [pr, orig, hflip, h3]
        · simpa [pr, hflip, h3, Prod.swap] using h2
    · simp [pr, orig]
  have hdisc : ∀ x b, (pr x b).1.1 = x.1.1.1 ∧ (pr x b).2.1 = x.1.2.1 ∧ lab (pr x b) = lab x.1 :=
    fun x b => ⟨(hlab _ _ (hkey x b)).1, (hlab _ _ (hkey x b)).2, hkey x b⟩
  have hplumb : ∀ x b (a c : ℂ), ‖a‖ < D.radius → ‖c‖ < D.radius →
      D.toFun (pr x b).1.1 ((pr x b).1.2 + a, c) = D.toFun (pr x b).2.1
        ((pr x b).2.2 + sheetFlip b c, sheetFlip b a) := fun x b a c ha hc => by
    by_cases hf : b = false ∧ flipped x
    · have := D.plumbed_swap (hm x).1 ha hc
      rw [(hm x).2.1] at this
      simpa [pr, hf] using this
    · have := D.plumbed _ (horig x b).1 a c ha hc
      rw [(horig x b).2] at this
      simpa [pr, hf] using this
  have hcover : ∀ pq ∈ D.pairs, ∃ x b, pr x b = pq ∨ pr x b = (pq.2, pq.1) := fun pq hpq => by
    cases hs : D.sign pq
    · obtain ⟨x, rfl⟩ := hmsurj pq hpq hs
      by_cases hf : flipped x
      · exact ⟨x, false, Or.inr (by simp [pr, hf])⟩
      · exact ⟨x, false, Or.inl (by simp [pr, orig, hf])⟩
    · exact ⟨⟨pq, hpq, hs⟩, true, Or.inl (by simp [pr, orig])⟩
  -- the points to be moved
  set pre : κ × Bool × Bool → ι × ℂ := fun u =>
    if u.2.2 then (pr u.1 u.2.1).1 else (pr u.1 u.2.1).2 with hpre
  have hpre_orig : ∀ x b side, ∃ side' : Bool,
      pre (x, b, side) = (if side' then (orig x b).1 else (orig x b).2) ∧
      (side' = side ↔ ¬(b = false ∧ flipped x)) := fun x b side => by
    by_cases hf : b = false ∧ flipped x
    · refine ⟨!side, ?_, by simp [hf]⟩
      obtain ⟨rfl, hf⟩ := hf
      cases side <;> simp [pre, pr, orig, hf]
    · exact ⟨side, by simp [pre, pr, hf], by simp [hf]⟩
  have hpreinj : Injective pre := by
    rintro ⟨x, b, side⟩ ⟨x', b', side'⟩ he
    obtain ⟨t, ht, hti⟩ := hpre_orig x b side
    obtain ⟨t', ht', hti'⟩ := hpre_orig x' b' side'
    rw [ht, ht'] at he
    obtain ⟨ho, rfl⟩ : orig x b = orig x' b' ∧ t = t' := by
      cases t <;> cases t' <;> simp only [Bool.false_eq_true, ↓reduceIte] at he
      exacts [⟨D.eq_of_snd_eq (horig x b).1 (horig x' b').1 he, rfl⟩,
        absurd he.symm (D.fst_ne_snd (horig x' b').1 (horig x b).1),
        absurd he (D.fst_ne_snd (horig x b).1 (horig x' b').1),
        ⟨D.eq_of_fst_eq (horig x b).1 (horig x' b').1 he, rfl⟩]
    obtain rfl : b = b' := by rw [← (horig x b).2, ho, (horig x' b').2]
    obtain rfl : x = x' := by
      cases b
      exacts [hminj (by simpa [orig] using ho), Subtype.ext (by simpa [orig] using ho)]
    by_cases hf : b = false ∧ flipped x
    · simp only [hf] at hti hti'
      cases side <;> cases side' <;> cases t <;> simp at hti hti' ⊢
    · rw [hti.2 hf] at *
      rw [hti'.2 hf]
  refine ⟨pr, hdisc, hplumb, hcover, hpreinj, fun x b => ?_⟩
  by_cases hf : b = false ∧ flipped x
  · exact ⟨m x, (hm x).1, Or.inr (by simp [pr, hf])⟩
  · exact ⟨orig x b, (horig x b).1, Or.inl (by simp [pr, hf])⟩

/-- Heights for finitely many rows, a positive gap apart. -/
theorem exists_rows (Row : Type*) [Finite Row] :
    ∃ g : ℝ, ∃ t : Row → ℝ, 0 < g ∧ g ≤ 1 / 4 ∧ (∀ ρ, 0 < t ρ ∧ t ρ ≤ 1 / 4) ∧
      ∀ ρ ρ', ρ ≠ ρ' → g ≤ |t ρ - t ρ'| := by
  cases nonempty_fintype Row
  set N : ℕ := Fintype.card Row
  set g : ℝ := 1 / (4 * ((N : ℝ) + 1)) with hg
  have hg0 : 0 < g := by positivity
  set t : Row → ℝ := fun ρ => (((Fintype.equivFin Row ρ : ℕ) : ℝ) + 1) * g
  have ht0 : ∀ ρ, 0 < t ρ ∧ t ρ ≤ 1 / 4 := fun ρ => by
    refine ⟨by positivity, ?_⟩
    have h1 : (((Fintype.equivFin Row ρ : ℕ) : ℝ) + 1) ≤ (N : ℝ) + 1 := by
      have : (Fintype.equivFin Row ρ : ℕ) ≤ N := (Fintype.equivFin Row ρ).2.le
      exact_mod_cast Nat.succ_le_succ this
    calc t ρ ≤ ((N : ℝ) + 1) * g := mul_le_mul_of_nonneg_right h1 hg0.le
      _ = 1 / 4 := by rw [hg]; field_simp
  have htsep : ∀ ρ ρ', ρ ≠ ρ' → g ≤ |t ρ - t ρ'| := fun ρ ρ' hne => by
    have h1 : (Fintype.equivFin Row ρ : ℕ) ≠ (Fintype.equivFin Row ρ' : ℕ) := fun h' =>
      hne ((Fintype.equivFin Row).injective (Fin.ext h'))
    have h2 : (1 : ℝ) ≤ |((Fintype.equivFin Row ρ : ℕ) : ℝ) - (Fintype.equivFin Row ρ' : ℕ)| := by
      rcases lt_or_gt_of_ne h1 with h3 | h3
      · have : ((Fintype.equivFin Row ρ : ℕ) : ℝ) + 1 ≤ (Fintype.equivFin Row ρ' : ℕ) := by
          exact_mod_cast h3
        rw [le_abs]; right; linarith
      · have : ((Fintype.equivFin Row ρ' : ℕ) : ℝ) + 1 ≤ (Fintype.equivFin Row ρ : ℕ) := by
          exact_mod_cast h3
        rw [le_abs]; left; linarith
    calc g = 1 * g := (one_mul g).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 hg0.le
      _ = |t ρ - t ρ'| := by rw [← abs_of_pos hg0, ← abs_mul]; congr 1; simp [t]; ring
  refine ⟨g, t, hg0, ?_, ht0, htsep⟩
  rw [hg, div_le_iff₀ (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) N]

/-- **The arrangement.** Plumbed discs with as many positive as negative pairs of each label
become paired discs by reparametrising each disc, the two pairs of a couple having one label and
the given further points being moved off all rows. -/
theorem exists_pairedDiscs [Finite ι] {α : Type*} [DecidableEq α]
    (lab : (ι × ℂ) × (ι × ℂ) → α)
    (hlab : ∀ pq pq', lab pq = lab pq' → pq.1.1 = pq'.1.1 ∧ pq.2.1 = pq'.2.1)
    (hbal : ∀ e : Sym2 α,
      (D.pairs.filter fun pq => D.sign pq = true ∧ s(lab pq, lab pq.swap) = e).card =
        (D.pairs.filter fun pq => D.sign pq = false ∧ s(lab pq, lab pq.swap) = e).card)
    (S : Finset (ι × ℂ))
    (hS : ∀ p ∈ S, ‖p.2‖ < 1 ∧ ∀ pq ∈ D.pairs, pq.1 ≠ p ∧ pq.2 ≠ p) :
    ∃ P : PairedDiscs J M ι, P.radius ≤ D.radius ∧ ∃ φ ψ : ι → ℂ → ℂ,
      (∀ i, ContDiff ℝ ∞ (φ i) ∧ ContDiff ℝ ∞ (ψ i) ∧ (∀ x, ψ i (φ i x) = x) ∧
        ∀ x, φ i (ψ i x) = x) ∧
      (∃ r' < (1 : ℝ), ∀ i x, r' ≤ ‖x‖ → φ i x = x) ∧
      (∀ i x v, P.toFun i (x, v) = D.toFun i (φ i x, v)) ∧
      (∀ i, P.disc i = D.disc i ∧ P.rim i = D.rim i) ∧
      (∀ X, D.AttachedTo X → P.AttachedTo X) ∧
      (∀ k ∈ P.couples, ∃ a : α, ∀ b, lab (Prod.map (fun q => (q.1, φ q.1 q.2))
        (fun q => (q.1, φ q.1 q.2)) (endPair P.halfLength k b)) = a) ∧
      ∀ p ∈ S, ∀ k ∈ P.couples,
        (k.1.1 = p.1 → 2 * P.radius < |(ψ p.1 p.2 - k.1.2).im|) ∧
          (k.2.1 = p.1 → 2 * P.radius < |(ψ p.1 p.2 - k.2.2).im|) := by
  classical
  set κ := {pq // pq ∈ D.pairs ∧ D.sign pq = true}
  obtain ⟨pr, hdisc, hplumb, hcover, hpreinj, hpr_mem⟩ :
      ∃ pr : κ → Bool → (ι × ℂ) × (ι × ℂ),
      (∀ x b, (pr x b).1.1 = x.1.1.1 ∧ (pr x b).2.1 = x.1.2.1 ∧ lab (pr x b) = lab x.1) ∧
      (∀ x b (a c : ℂ), ‖a‖ < D.radius → ‖c‖ < D.radius →
        D.toFun (pr x b).1.1 ((pr x b).1.2 + a, c) = D.toFun (pr x b).2.1
          ((pr x b).2.2 + sheetFlip b c, sheetFlip b a)) ∧
      (∀ pq ∈ D.pairs, ∃ x b, pr x b = pq ∨ pr x b = (pq.2, pq.1)) ∧
      Injective (fun u : κ × Bool × Bool => if u.2.2 then (pr u.1 u.2.1).1 else (pr u.1 u.2.1).2) ∧
      ∀ x b, ∃ pq ∈ D.pairs, pr x b = pq ∨ pr x b = (pq.2, pq.1) :=
    D.exists_ordered_couples lab hlab hbal
  have : Finite κ := Finite.of_injective (fun x : κ => (⟨x.1, x.2.1⟩ : D.pairs)) fun x y h =>
    Subtype.ext (congrArg Subtype.val h :)
  cases nonempty_fintype κ
  -- the points to be moved
  set pre : κ × Bool × Bool → ι × ℂ := fun u =>
    if u.2.2 then (pr u.1 u.2.1).1 else (pr u.1 u.2.1).2 with hpre
  set pt : (κ × Bool × Bool) ⊕ S → ι × ℂ := Sum.elim pre (fun p => p.1) with hpt
  have hpre_pair : ∀ u, ∃ pq ∈ D.pairs, pre u = pq.1 ∨ pre u = pq.2 := fun ⟨x, b, side⟩ => by
    obtain ⟨pq, hpq, h | h⟩ := hpr_mem x b <;> refine ⟨pq, hpq, ?_⟩ <;>
      cases side <;> simp [pre, h]
  have hptinj : Injective pt := by
    rintro (u | p) (u' | p') he <;> simp only [pt, Sum.elim_inl, Sum.elim_inr] at he
    · rw [hpreinj he]
    · obtain ⟨pq, hpq, h1⟩ := hpre_pair u
      rcases h1 with h1 | h1
      exacts [absurd (h1.symm.trans he) ((hS _ p'.2).2 pq hpq).1,
        absurd (h1.symm.trans he) ((hS _ p'.2).2 pq hpq).2]
    · obtain ⟨pq, hpq, h1⟩ := hpre_pair u'
      rcases h1 with h1 | h1
      exacts [absurd (h1.symm.trans he.symm) ((hS _ p.2).2 pq hpq).1,
        absurd (h1.symm.trans he.symm) ((hS _ p.2).2 pq hpq).2]
    · exact congrArg Sum.inr (Subtype.ext he)
  have hptnorm : ∀ u, ‖(pt u).2‖ < 1 := by
    rintro (u | p)
    · obtain ⟨pq, hpq, h1⟩ := hpre_pair u
      have := D.norm_pairs pq hpq
      rcases h1 with h1 | h1 <;> simp only [pt, Sum.elim_inl, h1] <;> linarith [D.radius_pos]
    · exact (hS _ p.2).1
  -- the rows
  set Row := (κ × Bool) ⊕ S
  obtain ⟨g, t, hg0, hgle, ht0, htsep⟩ := exists_rows Row
  set cpl : κ → (ι × ℂ) × (ι × ℂ) := fun x =>
    ((x.1.1.1, (t (Sum.inl (x, true)) : ℂ) * I), (x.1.2.1, (t (Sum.inl (x, false)) : ℂ) * I))
    with hcpl
  set tgt : (κ × Bool × Bool) ⊕ S → ℂ := Sum.elim
    (fun u => (t (Sum.inl (u.1, u.2.2)) : ℂ) * I + endShift (1 / 4) u.2.1)
    (fun p => (t (Sum.inr p) : ℂ) * I) with htgt
  have hend : ∀ b, (endShift (1 / 4 : ℝ) b).re = if b then 1 / 4 else -(1 / 4) := fun b => by
    cases b <;> norm_num [endShift]
  have htgtinj : Injective tgt := by
    have hrow : ∀ ρ ρ', t ρ = t ρ' → ρ = ρ' := fun ρ ρ' h => by
      by_contra hne
      have := htsep ρ ρ' hne
      rw [h, sub_self, abs_zero] at this
      linarith
    rintro (u | p) (u' | p') he
    all_goals
      have him := congrArg Complex.im he
      have hre := congrArg Complex.re he
      simp [tgt, PairedDiscs.im_endShift] at him hre
    · obtain ⟨x, b, side⟩ := u
      obtain ⟨x', b', side'⟩ := u'
      obtain ⟨rfl, rfl⟩ : x = x' ∧ side = side' :=
        Prod.ext_iff.1 (Sum.inl_injective (hrow _ _ him))
      obtain rfl : b = b' := by
        cases b <;> cases b' <;> simp [endShift] at hre ⊢ <;> linarith
      rfl
    · exact absurd (hrow _ _ him) (by simp)
    · exact absurd (hrow _ _ him) (by simp)
    · rw [show p = p' from Sum.inr_injective (hrow _ _ him)]
  have htgtnorm : ∀ u, ‖tgt u‖ ≤ 1 / 2 := by
    have h1 : ∀ ρ, ‖(t ρ : ℂ) * I‖ ≤ 1 / 4 := fun ρ => by
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos (ht0 ρ).1]
      exact (ht0 ρ).2
    rintro (u | p)
    · refine (norm_add_le _ _).trans ?_
      rw [PairedDiscs.norm_endShift (by norm_num)]
      linarith [h1 (Sum.inl (u.1, u.2.2))]
    · simp only [tgt, Sum.elim_inr]
      linarith [h1 (Sum.inr p)]
  obtain ⟨e₀, he₀, he₀c, he₀n⟩ := Plumbing.exists_radius_le (fun u => 1 - ‖(pt u).2‖)
    (fun u => by linarith [hptnorm u]) (c := 1 / 4) (by norm_num)
  -- the diffeomorphisms
  have hmoves : ∀ i, ∃ φ ψ : ℂ → ℂ, ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧ (∀ x, ψ (φ x) = x) ∧
      (∀ x, φ (ψ x) = x) ∧ (∀ x, 1 - e₀ / 2 ≤ ‖x‖ → φ x = x) ∧
      ∀ u : {u // (pt u).1 = i}, ∀ᶠ z in 𝓝 (0 : ℂ), φ (tgt u.1 + z) = (pt u.1).2 + z := fun i =>
    exists_translating_moves (a := fun u : {u // (pt u).1 = i} => tgt u.1)
      (b := fun u => (pt u.1).2)
      (htgtinj.comp Subtype.val_injective)
      (fun u u' h => Subtype.ext (hptinj (Prod.ext (u.2.trans u'.2.symm) h)))
      (by linarith) (fun u => by linarith [htgtnorm u.1]) (fun u => by linarith [he₀n u.1])
  choose φ ψ hφ hψ hψφ hφψ hφid hφgerm using hmoves
  choose d hd hdp using fun u => Metric.eventually_nhds_iff.1 (hφgerm (pt u).1 ⟨u, rfl⟩)
  obtain ⟨r, hr, hrc, hrd⟩ := Plumbing.exists_radius_le d hd
    (c := min D.radius (g / 4)) (lt_min D.radius_pos (by positivity))
  obtain ⟨hrD, hrg⟩ := le_min_iff.1 hrc
  have hgerm : ∀ u (z : ℂ), ‖z‖ < r → φ (pt u).1 (tgt u + z) = (pt u).2 + z := fun u z hz =>
    hdp u (by rw [dist_zero_right]; exact hz.trans_le (hrd u))
  have hball : ∀ i x, ‖φ i x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := fun i x => by
    constructor <;> intro h <;> by_contra h' <;> push Not at h'
    · rw [hφid i x (by linarith)] at h
      linarith
    · have := congrArg (ψ i) (hφid i (φ i x) (by linarith))
      rw [hψφ, hψφ] at this
      rw [this] at h'
      linarith
  have hball1 : ∀ i x, ‖φ i x‖ = 1 ↔ ‖x‖ = 1 := fun i x => by
    constructor <;> intro h
    · have := congrArg (ψ i) (hφid i (φ i x) (by linarith))
      rw [hψφ, hψφ] at this
      rwa [← this]
    · rwa [hφid i x (by linarith)]
  have hback : ∀ u (i : ι) (x : ℂ), (pt u).1 = i → ‖φ i x - (pt u).2‖ < r → ‖x - tgt u‖ < r := by
    rintro u i x rfl h
    have h1 := hgerm u _ h
    rw [add_sub_cancel] at h1
    have h2 := congrArg (ψ (pt u).1) h1
    rw [hψφ, hψφ] at h2
    rw [← h2, add_sub_cancel_left]
    exact h
  have hsame : ∀ u u' : κ × Bool × Bool, u ≠ u' →
      2 * r < ‖tgt (Sum.inl u) - tgt (Sum.inl u')‖ := fun u u' hne => by
    obtain ⟨x, b, side⟩ := u
    obtain ⟨x', b', side'⟩ := u'
    by_cases hrow : (x, side) = (x', side')
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hrow
      refine lt_of_lt_of_le ?_ (abs_re_le_norm _)
      cases b <;> cases b' <;> simp [tgt, endShift] at hne ⊢ <;> norm_num <;> linarith
    · refine lt_of_lt_of_le ?_ (abs_im_le_norm _)
      have := htsep (Sum.inl (x, side)) (Sum.inl (x', side')) (fun h => hrow (Sum.inl_injective h))
      simp [tgt, PairedDiscs.im_endShift]
      linarith
  have hpt1 : ∀ x b, pt (Sum.inl (x, b, true)) = (pr x b).1 := fun x b => by simp [pt, pre]
  have hpt2 : ∀ x b, pt (Sum.inl (x, b, false)) = (pr x b).2 := fun x b => by simp [pt, pre]
  set sgn : (ι × ℂ) × (ι × ℂ) → Bool := fun pq => decide (0 < pq.1.2.re)
  have hsgn : ∀ x b, sgn (endPair (1 / 4) (cpl x) b) = b := fun x b => by
    cases b <;> norm_num [sgn, endPair, cpl, endShift]
  set T : ι → ℂ × ℂ → ℂ × ℂ := fun i => Prod.map (φ i) id
  have hTmem : ∀ i, ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) r,
      T i p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius := fun i p hp => by
    refine ⟨mem_ball_zero_iff.2 ?_, ball_subset_ball hrD hp.2⟩
    rcases le_or_gt ‖p.1‖ 1 with h | h
    · linarith [show ‖(T i p).1‖ ≤ 1 from (hball i p.1).2 h]
    · show ‖φ i p.1‖ < 2
      rw [hφid i p.1 (by linarith)]
      exact mem_ball_zero_iff.1 hp.1
  refine ⟨{
    toFun := fun i => D.toFun i ∘ T i
    radius := r
    pairs := (Finset.univ : Finset (κ × Bool)).image fun u => endPair (1 / 4) (cpl u.1) u.2
    sign := sgn
    radius_pos := hr
    contMDiffOn := fun i => (D.contMDiffOn i).comp
      ((hφ i).prodMap contDiff_id).contMDiff.contMDiffOn (hTmem i)
    bijective_mfderiv := fun i p hp => by
      rw [mfderiv_comp p (((D.contMDiffOn i).contMDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds
          (hTmem i p hp))).mdifferentiableAt (by simp))
        (((hφ i).prodMap contDiff_id).contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
      refine (D.bijective_mfderiv i _ (hTmem i p hp)).comp ?_
      have h1 := ((hφ i).differentiable (by simp) p.1).hasFDerivAt
      have h2 := ((hψ i).differentiable (by simp) (φ i p.1)).hasFDerivAt
      have h3 := ((h2.comp p.1 h1).congr_of_eventuallyEq
        (.of_forall fun x => (hψφ i x).symm)).unique (hasFDerivAt_id p.1)
      have hinj : Injective (fderiv ℝ (φ i) p.1) := fun u v huv => by
        have hu := congrArg (fun L : ℂ →L[ℝ] ℂ => L u) h3
        have hv := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h3
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hu hv
        rw [← hu, huv, hv]
      have h4 : HasFDerivAt (T i) ((fderiv ℝ (φ i) p.1).prodMap (ContinuousLinearMap.id ℝ ℂ)) p :=
        h1.prodMap p (hasFDerivAt_id p.2)
      rw [h4.fderiv]
      refine ⟨hinj.prodMap injective_id, Surjective.prodMap ?_ surjective_id⟩
      exact (LinearMap.injective_iff_surjective (K := ℝ) (V := ℂ)
        (f := (fderiv ℝ (φ i) p.1 : ℂ →ₗ[ℝ] ℂ))).1 hinj
    mem_interior := fun i p hp => D.mem_interior i _ (hTmem i p hp)
    norm_pairs := fun pq hpq => by
      obtain ⟨⟨x, b⟩, -, rfl⟩ := Finset.mem_image.1 hpq
      have h1 := htgtnorm (Sum.inl (x, b, true))
      have h2 := htgtnorm (Sum.inl (x, b, false))
      simp only [tgt, Sum.elim_inl] at h1 h2
      simp only [endPair, cpl]
      constructor <;> linarith
    separated := fun pq hpq pq' hpq' => by
      obtain ⟨⟨x, b⟩, -, rfl⟩ := Finset.mem_image.1 hpq
      obtain ⟨⟨x', b'⟩, -, rfl⟩ := Finset.mem_image.1 hpq'
      exact ⟨fun _ hne => hsame (x, b, true) (x', b', true) fun h => hne (by simp at h; simp [h]),
        fun _ hne => hsame (x, b, false) (x', b', false) fun h => hne (by simp at h; simp [h]),
        fun _ => hsame (x, b, true) (x', b', false) (by simp)⟩
    plumbed := fun pq hpq a c ha hc => by
      obtain ⟨⟨x, b⟩, -, rfl⟩ := Finset.mem_image.1 hpq
      have h1 := hgerm (Sum.inl (x, b, true)) a ha
      have h2 := hgerm (Sum.inl (x, b, false)) (sheetFlip b c) (by rwa [norm_sheetFlip])
      rw [hpt1, (hdisc x b).1] at h1
      rw [hpt2, (hdisc x b).2.1] at h2
      simp only [tgt, Sum.elim_inl] at h1 h2
      have h3 := hplumb x b a c (ha.trans_le hrD) (hc.trans_le hrD)
      rw [(hdisc x b).1, (hdisc x b).2.1] at h3
      rw [hsgn]
      simp only [endPair, cpl, comp_apply, T, Prod.map, id_eq, h1, h2, h3]
    eq_imp := fun i j x hx y hy v w hv hw he => by
      simp only [comp_apply, T, Prod.map, id_eq] at he
      rw [mem_closedBall_zero_iff] at hx hy
      obtain ⟨h1, h2, h3⟩ | ⟨pq, hpq, hcase⟩ := PlumbedDiscs.eq_cases
        (mem_closedBall_zero_iff.2 ((hball i x).2 hx))
        (mem_closedBall_zero_iff.2 ((hball j y).2 hy)) (hv.trans_le hrD) (hw.trans_le hrD) he
      · subst h1
        have := congrArg (ψ i) h2
        rw [hψφ, hψφ] at this
        exact Or.inl ⟨rfl, this, h3⟩
      · refine Or.inr ?_
        have hnear : ∀ u (i : ι) (x z : ℂ) (b : Bool), pt u = (i, φ i x - sheetFlip b z) →
            ‖z‖ < r → ‖x - tgt u‖ < r := fun u i x z b hu hz =>
          hback u i x (congrArg Prod.fst hu) (by
            rw [hu, sub_sub_cancel, norm_sheetFlip]; exact hz)
        obtain ⟨x₀, b, hb⟩ := hcover pq hpq
        refine ⟨endPair (1 / 4) (cpl x₀) b,
          Finset.mem_image.2 ⟨(x₀, b), Finset.mem_univ _, rfl⟩, ?_⟩
        obtain ⟨d1, d2, -⟩ := hdisc x₀ b
        rcases hcase with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
        · have f1 : pq.1 = (i, φ i x - sheetFlip (D.sign pq) w) :=
            Prod.ext e1 (eq_sub_of_add_eq e3.symm)
          have f2 : pq.2 = (j, φ j y - sheetFlip (D.sign pq) v) :=
            Prod.ext e2 (eq_sub_of_add_eq e4.symm)
          rcases hb with hb | hb <;> rw [hb] at d1 d2
          · exact Or.inl ⟨d1.symm.trans e1, d2.symm.trans e2,
              hnear (Sum.inl (x₀, b, true)) i x w _ (by rw [hpt1, hb, f1]) hw,
              hnear (Sum.inl (x₀, b, false)) j y v _ (by rw [hpt2, hb, f2]) hv⟩
          · exact Or.inr ⟨d2.symm.trans e1, d1.symm.trans e2,
              hnear (Sum.inl (x₀, b, false)) i x w _ (by rw [hpt2, hb, f1]) hw,
              hnear (Sum.inl (x₀, b, true)) j y v _ (by rw [hpt1, hb, f2]) hv⟩
        · have f2 : pq.2 = (i, φ i x - sheetFlip (D.sign pq) w) :=
            Prod.ext e1 (eq_sub_of_add_eq e4.symm)
          have f1 : pq.1 = (j, φ j y - sheetFlip (D.sign pq) v) :=
            Prod.ext e2 (eq_sub_of_add_eq e3.symm)
          rcases hb with hb | hb <;> rw [hb] at d1 d2
          · exact Or.inr ⟨d2.symm.trans e1, d1.symm.trans e2,
              hnear (Sum.inl (x₀, b, false)) i x w _ (by rw [hpt2, hb, f2]) hw,
              hnear (Sum.inl (x₀, b, true)) j y v _ (by rw [hpt1, hb, f1]) hv⟩
          · exact Or.inl ⟨d1.symm.trans e1, d2.symm.trans e2,
              hnear (Sum.inl (x₀, b, true)) i x w _ (by rw [hpt1, hb, f2]) hw,
              hnear (Sum.inl (x₀, b, false)) j y v _ (by rw [hpt2, hb, f1]) hv⟩
    couples := (Finset.univ : Finset κ).image cpl
    halfLength := 1 / 4
    halfLength_pos := by norm_num
    mem_pairs := fun k hk b => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hk
      exact ⟨Finset.mem_image.2 ⟨(x, b), Finset.mem_univ _, rfl⟩, hsgn x b⟩
    exists_couple := fun pq hpq => by
      obtain ⟨⟨x, b⟩, -, rfl⟩ := Finset.mem_image.1 hpq
      exact ⟨cpl x, Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩, b, rfl⟩
    norm_couples := fun k hk => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hk
      have h1 := ht0 (Sum.inl (x, true))
      have h2 := ht0 (Sum.inl (x, false))
      simp [cpl, abs_of_pos h1.1, abs_of_pos h2.1]
      constructor <;> linarith
    rows := fun k hk k' hk' => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hk
      obtain ⟨x', -, rfl⟩ := Finset.mem_image.1 hk'
      have key : ∀ ρ ρ' : Row, ρ ≠ ρ' →
          2 * r < |((t ρ : ℂ) * I - (t ρ' : ℂ) * I).im| := fun ρ ρ' hne => by
        have := htsep ρ ρ' hne
        simp
        linarith
      exact ⟨fun _ hne => key (Sum.inl (x, true)) (Sum.inl (x', true)) fun h =>
          hne (congrArg cpl (Prod.ext_iff.1 (Sum.inl_injective h)).1),
        fun _ hne => key (Sum.inl (x, false)) (Sum.inl (x', false)) fun h =>
          hne (congrArg cpl (Prod.ext_iff.1 (Sum.inl_injective h)).1),
        fun _ => key (Sum.inl (x, true)) (Sum.inl (x', false)) fun h =>
          Bool.noConfusion (Prod.ext_iff.1 (Sum.inl_injective h)).2⟩ }, hrD, φ, ψ,
    fun i => ⟨hφ i, hψ i, hψφ i, hφψ i⟩, ⟨1 - e₀ / 2, by linarith, hφid⟩,
    fun i x v => rfl, fun i => ⟨?_, ?_⟩, fun X hX i x hx => ?_, fun k hk => ?_,
    fun p hp k hk => ?_⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨φ i x, mem_closedBall_zero_iff.2 ((hball i x).2 (mem_closedBall_zero_iff.1 hx)), rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨ψ i x, mem_closedBall_zero_iff.2 ((hball i _).1 ?_), ?_⟩
      · rwa [hφψ, ← mem_closedBall_zero_iff]
      · show D.toFun i (φ i (ψ i x), 0) = _
        rw [hφψ]
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨φ i x, mem_sphere_zero_iff_norm.2 ((hball1 i x).2 (mem_sphere_zero_iff_norm.1 hx)),
        rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨ψ i x, mem_sphere_zero_iff_norm.2 ((hball1 i _).1 ?_), ?_⟩
      · rwa [hφψ, ← mem_sphere_zero_iff_norm]
      · show D.toFun i (φ i (ψ i x), 0) = _
        rw [hφψ]
  · rw [← hball1 i x]
    exact hX i (φ i x)
      (mem_closedBall_zero_iff.2 ((hball i x).2 (mem_closedBall_zero_iff.1 hx)))
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hk
    refine ⟨lab x.1, fun b => ?_⟩
    have h1 := hgerm (Sum.inl (x, b, true)) 0 (by simpa using hr)
    have h2 := hgerm (Sum.inl (x, b, false)) 0 (by simpa using hr)
    rw [hpt1, (hdisc x b).1] at h1
    rw [hpt2, (hdisc x b).2.1] at h2
    simp only [tgt, Sum.elim_inl, add_zero] at h1 h2
    refine Eq.trans (congrArg lab ?_) (hdisc x b).2.2
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · exact (hdisc x b).1.symm
    · exact h1
    · exact (hdisc x b).2.1.symm
    · exact h2
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hk
    have h0 := hgerm (Sum.inr ⟨p, hp⟩) 0 (by simpa using hr)
    simp only [pt, tgt, Sum.elim_inr, add_zero] at h0
    have h1 : ψ p.1 p.2 = (t (Sum.inr ⟨p, hp⟩) : ℂ) * I := by rw [← h0, hψφ]
    have key : ∀ side, 2 * r < |t (Sum.inr ⟨p, hp⟩) - t (Sum.inl (x, side))| := fun side => by
      linarith [htsep (Sum.inr ⟨p, hp⟩) (Sum.inl (x, side)) (by simp)]
    exact ⟨fun _ => by simpa [cpl, h1] using key true, fun _ => by simpa [cpl, h1] using key false⟩

end PlumbedDiscs

end DiscEmbedding
