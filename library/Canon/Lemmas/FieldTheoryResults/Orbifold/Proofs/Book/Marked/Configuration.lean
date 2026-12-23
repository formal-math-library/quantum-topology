/-
A link through the holes of a rectangle of the first page as a closed braid.
-/
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Knot.SumPrinciple.LevelShift
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Braiding
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Crossings
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Framed
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Normalise
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Reading

/-!
# A closed braid through a marked rectangle

A rectangle with holes of the first page is carried by an isotopy of space into consecutive slots
of a closed braid, while a link that goes through its holes, given as a smoothing of a polygon,
becomes this closed braid.

## Main definitions

* `FieldTheoryResults.Orbifold.holedPage g hi`: the rectangle with holes about `g` places, as radii and
  heights.

## Main results

* `FieldTheoryResults.Orbifold.exists_markedConfiguration`: the closed braid.
-/

open Set Function
open Braid Braid.ClosedBraid IsotopyExtension Knot PolyLink
open scoped ContDiff Manifold

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n g : ℕ}

/-- The rectangle of radii `[hi - g, hi]` and heights `[-1/2, 1/2]` without the open discs of
radius `1/4` about the middles of its `g` unit squares. -/
def holedPage (g : ℕ) (hi : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ Icc (hi - g) hi ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2) ∧
    ∀ i : Fin g, 1 / 16 ≤ (p.1 - (hi - 1 / 2 - i.val)) ^ 2 + p.2 ^ 2}

/-- The rectangle with holes is compact. -/
theorem isCompact_holedPage (g : ℕ) (hi : ℝ) : IsCompact (holedPage g hi) := by
  refine ((isCompact_Icc.prod isCompact_Icc).inter_right
    (t := ⋂ i : Fin g, {p : ℝ × ℝ | 1 / 16 ≤ (p.1 - (hi - 1 / 2 - i.val)) ^ 2 + p.2 ^ 2})
    (isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop))).of_isClosed_subset
    ?_ fun p hp => ⟨hp.1, mem_iInter.2 hp.2⟩
  rw [show holedPage g hi = (Icc (hi - g) hi ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) ∩
    ⋂ i : Fin g, {p : ℝ × ℝ | 1 / 16 ≤ (p.1 - (hi - 1 / 2 - i.val)) ^ 2 + p.2 ^ 2} by
      ext p; simp [holedPage]]
  exact (isClosed_Icc.prod isClosed_Icc).inter
    (isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop))

/-- Points nearer than `1/4` to the middle of a hole are out of the rectangle with holes. -/
theorem notMem_holedPage {hi : ℝ} (j : Fin g) {x y : ℝ} (hx : |x - (hi - 1 / 2 - j.val)| ≤ 1 / 8)
    (hy : |y| ≤ 1 / 8) : (x, y) ∉ holedPage g hi := fun h => by
  have := h.2 j
  have hx' := abs_le.1 hx
  have hy' := abs_le.1 hy
  dsimp only at this
  nlinarith

/-- The last map of an ambient isotopy is a diffeomorphism. -/
theorem exists_diffeomorph_of_isotopy {B : Set (EuclideanSpace ℝ (Fin 3))}
    {H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (h : IsAmbientIsotopyRel B H) :
    ∃ D : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3), ∀ x, D x = H 1 x := by
  obtain ⟨⟨G, hG, hl, hr⟩, -⟩ := h.2.2 1
  exact ⟨⟨⟨H 1, G, hl, hr⟩, (h.1.comp (contDiff_prodMk_right 1)).contMDiff, hG.contMDiff⟩,
    fun _ => rfl⟩

/-- **The closed braid.**  A link whose pushed copies are smoothings of a polygonal link that meets
the rectangle in one point near the middle of each hole becomes, by an isotopy of space, a closed
braid, the rectangle with holes going to consecutive slots `a, …, a + g - 1`, and the component
through the `j`-th hole passes the slot `a + j`. -/
theorem exists_markedConfiguration (hg : 0 < g) {hi : ℝ} (hlo : 1 / 4 < hi - g)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {P : PolyLink n} (hE : P.Embedded) (hG : P.Generic)
    {Bk : Fin n → Set ℝ} {γ : ℝ} {q : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : Realises P Bk γ q)
    (hneg : ∀ e ∈ P.edges, cross2 e.1 e.2 < 0 → ∀ x ∈ segment ℝ e.1 e.2,
      ∀ y ∈ pageSet (Icc (hi - g) hi ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)), ¬ SameProj x y)
    (hq : ∀ i t, q i t ∉ pageSet (holedPage g hi))
    (X : Fin g → EuclideanSpace ℝ (Fin 3))
    (hX : ∀ j, X j ∈ pageSet (Icc (hi - g) hi ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) ∧
      ‖X j - cyl (hi - 1 / 2 - j.val, 0) 0‖ < 1 / 16)
    (hXq : ∀ j, ∃ i t, q i t = X j)
    (hcar : ∀ i t, q i t ∈ pageSet (Icc (hi - g) hi ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) →
      ∃ j, q i t = X j)
    (hiso : ∃ η, 0 < η ∧ ∀ φ : ContDiffBump (0 : ℝ), φ.rOut < η →
      ∃ ψ, IsAmbientIsotopyRel (pageSet (holedPage g hi)) ψ ∧
        ∀ i t, ψ 1 (L i t) = mollify φ (q i) t) :
    ∃ (N : ℕ) (w : List (Fin (N - 1) × Bool)) (f : Fin n → Fin N)
      (hf : ∀ x, ∃! c, (strandPerm w).SameCycle (f c) x) (a : ℕ), a + g ≤ N ∧
      (∀ i : Fin N, ((N : ℝ) - i.val, (0 : ℝ)) ∉ (fun p : ℝ × ℝ =>
        (p.1 + ((N : ℝ) - a + 1 / 2 - hi), p.2)) '' holedPage g hi) ∧
      ∃ (H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (φ : Fin n → ℝ → ℝ),
        (∀ c, ContDiff ℝ ∞ (φ c) ∧ (∀ t, 0 < deriv (φ c) t) ∧
          ∀ t, φ c (t + 2 * Real.pi) = φ c t + 2 * Real.pi) ∧
        IsAmbientIsotopyRel ∅ H ∧
        (∀ c t, H 1 (L c t) = closedBraid w f hf c (φ c t)) ∧
        (∀ (j : Fin g) i t, q i t = X j → ∃ k : ℤ, ((strandPerm w ^ k) (f i) : ℕ) = a + j) ∧
        ∀ p ∈ holedPage g hi,
          H 1 (cyl p 0) = cyl (p.1 + ((N : ℝ) - a + 1 / 2 - hi), p.2) 0 := by
  classical
  set R := Icc (hi - g) hi ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2) with hR
  set S := holedPage g hi with hS
  have hSc : IsCompact S := isCompact_holedPage g hi
  have hSR : S ⊆ R := fun p hp => hp.1
  have hSpos : ∀ p ∈ S, 1 / 4 < p.1 := fun p hp => by linarith [(hSR hp).1.1]
  have hQc : IsCompact (pageSet R) :=
    (isCompact_Icc.prod isCompact_Icc).image (contDiff_cyl contDiff_id contDiff_const).continuous
  -- braiding
  obtain ⟨P', Bk', γ', q', hR', hE', hpos', hsame, -, η₁, hη₁, hrest⟩ :=
    exists_restEquiv_braided (B := pageSet S) (Q := pageSet R) (isClosed_pageSet hSc)
      (image_mono hSR)
      hQc hE hG hneg h hq
  obtain ⟨η₂, hη₂, hiso⟩ := hiso
  have hXq' : ∀ j, ∃ i t, q' i t = X j := fun j => by
    obtain ⟨i, t, e⟩ := hXq j
    exact ⟨i, t, (hsame i t (Or.inl (e ▸ (hX j).1))).trans e⟩
  have hcar' : ∀ i t, q' i t ∈ pageSet R → ∃ j, q' i t = X j := fun i t hit => by
    have e := hsame i t (Or.inr hit)
    rw [e] at hit ⊢
    exact hcar i t hit
  obtain ⟨η₃, hη₃, hcross⟩ := exists_pageCrossings hR' hE' hpos' hlo (fun j => hi - 1 / 2 - j.val)
    X hX hXq' hcar'
  set m₀ := min η₁ (min η₂ η₃)
  have hm₀ : 0 < m₀ := lt_min hη₁ (lt_min hη₂ hη₃)
  let φ₀ : ContDiffBump (0 : ℝ) := ⟨m₀ / 4, m₀ / 2, by positivity, by linarith⟩
  have hφm : φ₀.rOut < m₀ := half_lt_self hm₀
  obtain ⟨ψa, hψa, hψa1⟩ := hiso φ₀ (hφm.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨ψb, hψb, hψb1⟩ := hrest φ₀ (hφm.trans_le (min_le_left _ _))
  obtain ⟨D, hD⟩ := exists_diffeomorph_of_isotopy (hψa.comp hψb)
  set K := L.mapDiffeo D with hKdef
  have hK : ∀ i t, K i t = mollify φ₀ (q' i) t := fun i t => by
    rw [hKdef, Knot.Link.mapDiffeo_apply, hD, hψa1, hψb1]
  obtain ⟨hbr, p, hp, honly⟩ :=
    hcross φ₀ (hφm.trans_le ((min_le_right _ _).trans (min_le_right _ _))) K hK
  -- the loop of configurations
  obtain ⟨d, ρ, ζ, ψr, hψr, hψrp, hψrs, hd, hρ, hζ, hρp, hζp, hρpos, hform⟩ :=
    K.exists_reparam_angular_form hbr
  obtain ⟨r₀, z₀, f₀, hc₀, hf₀, hK₀⟩ := exists_confLoop_of_angular_form d ρ ζ
    (K.reparam ψr hψr hψrp hψrs) hd hρ hζ hρp hζp hρpos hform
  choose ψi hψi hψip hψis hψri hψir using fun c =>
    Knot.exists_inverse_reparam (hψr c) (hψrp c) (hψrs c)
  let ι : (Σ i : Fin n, Fin (d i)) ≃ Fin (∑ i, d i) := finSigmaFinEquiv
  set M := ∑ i, d i with hMdef
  set π : Equiv.Perm (Fin M) :=
    (ι.symm.trans (AngularStrands.blockRotate d)).trans ι with hπ
  set r₁ : Fin M → ℝ → ℝ := fun b => r₀ (ι.symm b) with hr₁
  set z₁ : Fin M → ℝ → ℝ := fun b => z₀ (ι.symm b) with hz₁
  have hc₁ : IsConfLoop π r₁ z₁ := hc₀.relabel ι
  set f₁ : Fin n → Fin M := fun c => ι (f₀ c) with hf₁def
  have hf₁ : ∀ x, ∃! c, π.SameCycle (f₁ c) x := fun x => by
    simp only [hπ, hf₁def, sameCycle_conj_iff]
    exact hf₀ _
  have hcurve : ∀ c t, K c (ψr c t) = cyl (r₁ (f₁ c) (minimalPeriod π (f₁ c) * t),
      z₁ (f₁ c) (minimalPeriod π (f₁ c) * t)) (minimalPeriod π (f₁ c) * t) := fun c t => by
    rw [← Knot.Link.reparam_apply K ψr hψr hψrp hψrs, hK₀]
    simp only [hπ, hf₁def, hr₁, hz₁, minimalPeriod_conj, Equiv.symm_apply_apply]
  -- the strands in the holes
  have hσ : ∀ j, ∃ b, (r₁ b 0, z₁ b 0) = p j ∧
      ∀ i t, q i t = X j → ∃ k : ℤ, (π ^ k) (f₁ i) = b := fun j => by
    obtain ⟨i, t, ⟨t', e'⟩, e⟩ := (hp j).2.2
    rw [← hψri i t, hcurve] at e
    obtain ⟨e₁, k, hk⟩ := cyl_eq_cyl (p := (r₁ (f₁ i) _, z₁ (f₁ i) _)) (hc₁.pos _ _)
      (show 0 < (p j).1 by
        have := abs_le.1 (hp j).1
        have hj : (j.val : ℝ) + 1 ≤ g := by exact_mod_cast j.isLt
        linarith) e
    refine ⟨(π ^ k) (f₁ i), ?_, fun i₁ t₁ e₂ => ?_⟩
    · rw [sub_zero] at hk
      rw [← hc₁.shift_r_int, ← hc₁.shift_z_int, zero_add, ← hk, e₁]
    · obtain ⟨rfl, -⟩ := h.injective hE i₁ i t₁ t' (e₂.trans ((hsame i t' (Or.inr (e' ▸
        (hX j).1))).symm.trans e').symm)
      exact ⟨k, rfl⟩
  choose σ hσp hσc using hσ
  have hothers : ∀ b, b ∉ range σ → (r₁ b 0, z₁ b 0) ∉ R := fun b hb hmem => by
    obtain ⟨c, ⟨k, hk⟩, -⟩ := hf₁ b
    have hmp : (0 : ℝ) < minimalPeriod π (f₁ c) := Nat.cast_pos.2 (minimalPeriod_pos π _)
    have hpt : K c (ψr c (k * (2 * Real.pi) / minimalPeriod π (f₁ c))) =
        cyl (r₁ b 0, z₁ b 0) 0 := by
      rw [hcurve, mul_div_cancel₀ _ hmp.ne', ← zero_add ((k : ℝ) * (2 * Real.pi)),
        cyl_add_int_mul_two_pi, hc₁.shift_r_int, hc₁.shift_z_int, hk]
    obtain ⟨j, hj⟩ := honly _ _ (show K c _ ∈ pageSet R by rw [hpt]; exact mem_image_of_mem _ hmem)
    obtain ⟨e, -⟩ := cyl_eq_cyl (hc₁.pos b 0) (show 0 < (p j).1 by
      rw [← hσp]; exact hc₁.pos _ 0) (hpt.symm.trans hj)
    simp only [← hσp, Prod.mk.injEq] at e
    exact hb ⟨j, (hc₁.inj 0 b (σ j) e.1 e.2).symm⟩
  have hσr : ∀ j, |r₁ (σ j) 0 - (hi - 1 / 2 - j.val)| ≤ 1 / 8 ∧ |z₁ (σ j) 0| ≤ 1 / 8 := fun j => by
    have := hp j
    rw [← hσp j] at this
    exact ⟨this.1, this.2.1⟩
  -- to the middles of the holes
  have hσinj : Injective σ := fun i j e => by
    have h1 := abs_le.1 (hσr i).1
    have h2 := abs_le.1 (hσr j).1
    rw [e] at h1
    refine Fin.ext ?_
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
      linarith
    · have : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hlt
      linarith
  let xt : Fin M → ℝ := fun b =>
    if hb : b ∈ range σ then hi - 1 / 2 - (hb.choose : Fin g).val else r₁ b 0
  let yt : Fin M → ℝ := fun b => if b ∈ range σ then 0 else z₁ b 0
  have hxσ : ∀ j, xt (σ j) = hi - 1 / 2 - j.val ∧ yt (σ j) = 0 := fun j => by
    have hb : σ j ∈ range σ := ⟨j, rfl⟩
    refine ⟨?_, if_pos hb⟩
    simp only [xt, dif_pos hb]
    rw [hσinj hb.choose_spec]
  have hxo : ∀ b, b ∉ range σ → xt b = r₁ b 0 ∧ yt b = z₁ b 0 := fun b hb =>
    ⟨dif_neg hb, if_neg hb⟩
  have hin : ∀ j : Fin g, ∀ x : ℝ, |x - (hi - 1 / 2 - j.val)| ≤ 1 / 8 →
      hi - g < x ∧ x < hi := fun j x hx => by
    have hj : (j.val : ℝ) + 1 ≤ g := by exact_mod_cast j.isLt
    have := abs_le.1 hx
    constructor <;> linarith [(Nat.cast_nonneg j.val : (0 : ℝ) ≤ j.val)]
  have hc0 : ∀ j : Fin g, |(hi - 1 / 2 - j.val) - (hi - 1 / 2 - j.val)| ≤ 1 / 8 := fun j => by
    rw [sub_self, abs_zero]; norm_num
  have hmix : ∀ b, b ∉ range σ → ∀ j, 0 < (r₁ b 0 - r₁ (σ j) 0) * (r₁ b 0 - (hi - 1 / 2 - j.val)) ∨
      0 < (z₁ b 0 - z₁ (σ j) 0) * (z₁ b 0 - 0) := fun b hb j => by
    have h1 := hin j _ (hσr j).1
    have h2 := hin j _ (hc0 j)
    have h3 := abs_le.1 (hσr j).2
    have := hothers b hb
    simp only [hR, mem_prod, mem_Icc, not_and_or, not_le] at this
    rcases this with (hx | hx) | hz | hz
    · exact Or.inl (mul_pos_of_neg_of_neg (by linarith) (by linarith))
    · exact Or.inl (mul_pos (by linarith) (by linarith))
    · exact Or.inr (mul_pos_of_neg_of_neg (by linarith) (by linarith))
    · exact Or.inr (mul_pos (by linarith) (by linarith))
  obtain ⟨r₂, z₂, hom₁, hstart⟩ := exists_restHomotopic_start (S := S) hc₁ xt yt
    (fun b => by
      by_cases hb : b ∈ range σ
      · obtain ⟨j, rfl⟩ := hb
        rw [(hxσ j).1]
        linarith [(hin j _ (hc0 j)).1]
      · rw [(hxo b hb).1]; exact hc₁.pos b 0)
    (fun b b' hbb => by
      by_cases hb : b ∈ range σ <;> by_cases hb' : b' ∈ range σ
      · obtain ⟨i, rfl⟩ := hb
        obtain ⟨j, rfl⟩ := hb'
        rw [(hxσ i).1, (hxσ j).1]
        have h1 := abs_le.1 (hσr i).1
        have h2 := abs_le.1 (hσr j).1
        rcases Nat.lt_or_gt_of_ne (show i.val ≠ j.val from fun e => hbb (by rw [Fin.ext e]))
          with hlt | hlt
        · have : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hlt
          exact Or.inl (mul_pos (by linarith) (by linarith))
        · have : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hlt
          exact Or.inl (mul_pos_of_neg_of_neg (by linarith) (by linarith))
      · obtain ⟨i, rfl⟩ := hb
        rw [(hxσ i).1, (hxσ i).2, (hxo b' hb').1, (hxo b' hb').2]
        rcases hmix b' hb' i with h' | h'
        · exact Or.inl (h'.trans_eq (by ring))
        · exact Or.inr (h'.trans_eq (by ring))
      · obtain ⟨j, rfl⟩ := hb'
        rw [(hxσ j).1, (hxσ j).2, (hxo b hb).1, (hxo b hb).2]
        exact hmix b hb j
      · rw [(hxo b hb).1, (hxo b hb).2, (hxo b' hb').1, (hxo b' hb').2]
        rcases hc₁.ne_or_ne 0 hbb with h' | h'
        · exact Or.inl (mul_self_pos.2 (sub_ne_zero.2 h'))
        · exact Or.inr (mul_self_pos.2 (sub_ne_zero.2 h')))
    (fun b u hu => by
      by_cases hb : b ∈ range σ
      · obtain ⟨j, rfl⟩ := hb
        rw [(hxσ j).1, (hxσ j).2]
        refine notMem_holedPage j ?_ ?_
        · rw [show (1 - u) * r₁ (σ j) 0 + u * (hi - 1 / 2 - j.val) - (hi - 1 / 2 - j.val) =
            (1 - u) * (r₁ (σ j) 0 - (hi - 1 / 2 - j.val)) by ring, abs_mul,
            abs_of_nonneg (by linarith [hu.2] : 0 ≤ 1 - u)]
          nlinarith [abs_nonneg (r₁ (σ j) 0 - (hi - 1 / 2 - j.val)), (hσr j).1, hu.1]
        · rw [mul_zero, add_zero, abs_mul, abs_of_nonneg (by linarith [hu.2] : 0 ≤ 1 - u)]
          nlinarith [abs_nonneg (z₁ (σ j) 0), (hσr j).2, hu.1]
      · rw [(hxo b hb).1, (hxo b hb).2]
        refine fun hmem => hothers b hb ?_
        convert hSR hmem using 2 <;> ring)
  obtain ⟨ψ₁, hψ₁, hψ₁1⟩ := hom₁.exists_isotopyRel hSc (fun p hp => by linarith [hSpos p hp]) hf₁
  -- away from the axis, into slots
  obtain ⟨hs₀, gs₀, -, -, hh₀, hall₀⟩ := exists_radial_shift (T := (M : ℝ) + g) (by positivity)
  obtain ⟨hh₀s, hh₀m, hh₀p, G₀, hG₀, hG₀1⟩ := hall₀ hs₀ (List.mem_cons_self ..)
  have hom₂ := ((RestHomotopic.refl hom₁.right.1 hom₁.right.2).comp_radius hh₀s hh₀m hh₀p)
  set S₁ := (fun p : ℝ × ℝ => (hs₀ p.1, p.2)) '' S with hS₁
  have hS₁c : IsCompact S₁ :=
    hSc.image ((hh₀s.continuous.comp continuous_fst).prodMk continuous_snd)
  have hS₁R : S₁ ⊆ Icc (hi + (M + g) - g) (hi + (M + g)) ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2) := by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := hSR hq
    refine ⟨?_, h3⟩
    simp only
    rw [mem_Icc, hh₀ _ (hSpos q hq).le]
    constructor <;> linarith
  have hr3σ : ∀ j : Fin g, hs₀ (r₂ (σ j) 0) = hi + (M + g) - 1 / 2 - j.val ∧ z₂ (σ j) 0 = 0 :=
    fun j => by
      rw [(hstart (σ j)).1, (hstart (σ j)).2, (hxσ j).1, (hxσ j).2,
        hh₀ _ (by linarith [(hin j _ (hc0 j)).1])]
      exact ⟨by ring, rfl⟩
  obtain ⟨e, a, T, r₄, z₄, hT, hag, hhi, heσ, hom₃, h4⟩ :=
    exists_restHomotopic_slots (S := S₁) (Equiv.refl (Fin M)) hom₂.right.1 σ hg
      (hi := hi + (M + g)) (by linarith) hr3σ
      (fun b hb hmem => by
        obtain ⟨⟨h1, h2⟩, h3⟩ := hmem
        refine hothers b hb ⟨?_, by rwa [← (hxo b hb).2, ← (hstart b).2]⟩
        have hpb := hom₁.right.1.pos b 0
        rw [mem_Icc, ← (hxo b hb).1, ← (hstart b).1]
        rcases le_or_gt (1 / 4) (r₂ b 0) with h' | h'
        · rw [hh₀ _ h'] at h1 h2
          constructor <;> linarith
        · have := hh₀m h'
          rw [hh₀ _ le_rfl] at this
          linarith)
      hS₁R
      (fun j hmem => hom₂.right.2 (σ j) (by rw [(hr3σ j).1, (hr3σ j).2]; exact hmem))
  obtain ⟨ψ₂, hψ₂, hψ₂1⟩ := hom₃.exists_isotopyRel hS₁c
    (fun q hq => by linarith [(hS₁R hq).1.1, (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]) hf₁
  -- back to the slots of the book
  obtain ⟨ht, gt, hght, -, hht, hallT⟩ := exists_radial_shift hT
  obtain ⟨hgts, hgtm, hgtp, G₁, hG₁, hG₁1⟩ := hallT gt (by simp)
  have hgt : ∀ x, T + 1 / 4 ≤ x → gt x = x - T := fun x hx => by
    conv_lhs => rw [show x = ht (x - T) by rw [hht _ (by linarith)]; ring]
    rw [hght]
  set π₅ : Equiv.Perm (Fin M) := (e.symm.trans π).trans e with hπ₅
  have hc₄ := hom₃.right.1.relabel e
  have h05 : ∀ b, (r₄ (e.symm b) 0, z₄ (e.symm b) 0) ∉ S₁ := fun b => hom₃.right.2 _
  have hom₄ := (RestHomotopic.refl hc₄ h05).comp_radius hgts hgtm hgtp
  set S₂ := (fun p : ℝ × ℝ => (gt p.1, p.2)) '' S₁ with hS₂
  have hS₂c : IsCompact S₂ :=
    hS₁c.image ((hgts.continuous.comp continuous_fst).prodMk continuous_snd)
  have hpage : ∀ b, (gt (r₄ (e.symm b) 0), z₄ (e.symm b) 0) = pagePos M (b.val : ℂ) := fun b => by
    obtain ⟨e1, e2⟩ := h4 (e.symm b)
    rw [Equiv.apply_symm_apply] at e1
    have hb : (b.val : ℝ) + 1 ≤ M := by exact_mod_cast b.isLt
    rw [e1, e2, hgt _ (by linarith)]
    simp [pagePos]
    ring
  obtain ⟨w, hw, hom₅⟩ := exists_restHomotopic_strandPos hS₂c.isClosed hom₄.right.1 hpage
    fun b => hpage b ▸ hom₄.right.2 b
  set f₅ : Fin n → Fin M := fun c => e (f₁ c) with hf₅def
  have hf₅ : ∀ x, ∃! c, π₅.SameCycle (f₅ c) x := fun x => by
    simp only [hπ₅, hf₅def, sameCycle_conj_iff]
    exact hf₁ _
  obtain ⟨ψ₃, hψ₃, hψ₃1⟩ := hom₅.exists_isotopyRel hS₂c (fun q hq => by
    obtain ⟨q', hq', rfl⟩ := hq
    exact hgtp _ (by linarith [(hS₁R hq').1.1, (Nat.cast_nonneg M : (0 : ℝ) ≤ M)])) hf₅
  -- the value on the rectangle with holes
  have hag' : (a : ℝ) + g ≤ M := by exact_mod_cast hag
  have hval : ∀ q ∈ S, gt (hs₀ q.1) = q.1 + ((M : ℝ) - a + 1 / 2 - hi) := fun q hq => by
    rw [hh₀ _ (hSpos q hq).le, hgt _ (by linarith [(hSR hq).1.1])]
    linarith
  have hS₂eq : S₂ = (fun p : ℝ × ℝ => (p.1 + ((M : ℝ) - a + 1 / 2 - hi), p.2)) '' S := by
    rw [hS₂, hS₁, image_image]
    exact image_congr fun q hq => by simp only [hval q hq]
  refine ⟨M, w, f₅, by rwa [hw], a, hag, fun i => ?_,
    fun u x => ψ₃ u (G₁ u (ψ₂ u (G₀ u (ψ₁ u (ψb u (ψa u x)))))), ψi,
    fun c => ⟨hψi c, hψip c, hψis c⟩,
    ((((((isAmbientIsotopyRel_empty hψa).comp (isAmbientIsotopyRel_empty hψb)).comp
      (isAmbientIsotopyRel_empty hψ₁)).comp hG₀).comp (isAmbientIsotopyRel_empty hψ₂)).comp
        hG₁).comp (isAmbientIsotopyRel_empty hψ₃), fun c t => ?_, fun j i t hit => ?_,
    fun q hq => ?_⟩
  · rw [← hS₂eq]
    have := hom₅.right.2 i
    simpa [strandPos, strand_zero, pagePos] using this
  · simp only
    rw [hψa1, hψb1, ← hK]
    conv_lhs => rw [← hψri c t]
    set s := ψi c t with hsdef
    rw [hcurve, hψ₁1 c s]
    rw [hG₀1 _ _ (hom₁.right.1.pos _ _), hψ₂1 c s, hG₁1 _ _ (hom₃.right.1.pos _ _)]
    have hmp : minimalPeriod π₅ (f₅ c) = minimalPeriod π (f₁ c) := minimalPeriod_conj e π _
    have h := hψ₃1 c s
    simp only [hf₅def, Equiv.symm_apply_apply] at h
    rw [← hmp]
    rw [h, closedBraid_apply, hw]
  · obtain ⟨k, hk⟩ := hσc j i t hit
    refine ⟨k, ?_⟩
    rw [hw, show (e.symm.trans π).trans e = e.permCongrHom π from rfl, ← map_zpow]
    simp [hf₅def, hk, heσ]
  · simp only
    have hqB : cyl q 0 ∈ pageSet S := mem_image_of_mem _ hq
    rw [eqOn_pageSet hSc hψa 1 hqB, id_eq, eqOn_pageSet hSc hψb 1 hqB, id_eq,
      eqOn_pageSet hSc hψ₁ 1 hqB, id_eq, hG₀1 _ _ (by linarith [hSpos q hq])]
    have hq₁ : (hs₀ q.1, q.2) ∈ S₁ := ⟨q, hq, rfl⟩
    rw [eqOn_pageSet hS₁c hψ₂ 1 (mem_image_of_mem _ hq₁), id_eq,
      hG₁1 _ _ (show 0 < hs₀ q.1 from hh₀p _ (by linarith [hSpos q hq])),
      eqOn_pageSet hS₂c hψ₃ 1 (mem_image_of_mem _ (mem_image_of_mem _ hq₁)), id_eq, hval q hq]

end FieldTheoryResults.Orbifold

end
