/-
Piecewise linear maps of decorated spheres are isomorphisms.
-/
import Canon.Lemmas.ComplementaryLemmas.RTDefect.IsoDecorated
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.IsoIsotopic

/-!
# Piecewise linear maps of decorated spheres

A piecewise linear homeomorphism of a decorated sphere to itself that keeps the labels, the
directions of the walls and the signs of the points is an isomorphism as soon as it keeps the
orientation of the sphere, that is, if it is isotopic to the identity.

## Main results

* `ComplementaryLemmas.RTDefect.exists_iso_of_mem_decoratedGroup`: this statement.
-/

open Set Filter Topology DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect
open FurtherNotions.RTDefect

universe u

namespace ComplementaryLemmas.RTDefect

section Edge

variable {L : Fin 4 → Type u} {S : StratifiedComplex L 1} {a b a' b' : ℕ}

/-- Two different points of an edge do not lie on one end. -/
theorem support_union_eq (hab : a ≠ b) {x y : S.Space} (hx : S.support x.1 ⊆ {a, b})
    (hy : S.support y.1 ⊆ {a, b}) (hxy : x ≠ y) : S.support x.1 ∪ S.support y.1 = {a, b} := by
  refine (Finset.union_subset hx hy).antisymm ?_
  have key {a b : ℕ} (hx : S.support x.1 ⊆ {a, b}) (hy : S.support y.1 ⊆ {a, b}) :
      b ∈ S.support x.1 ∪ S.support y.1 := by
    by_contra h
    rw [Finset.mem_union, not_or] at h
    have aux {x : S.Space} (hx : S.support x.1 ⊆ {a, b}) (hb : b ∉ S.support x.1) :
        S.support x.1 = {a} := by
      refine (nonempty_of_mem_faces x.2.2.2.1).subset_singleton_iff.1 fun v hv => ?_
      rcases Finset.mem_insert.1 (hx hv) with rfl | h
      · simp
      · exact (hb (Finset.mem_singleton.1 h ▸ hv)).elim
    exact hxy (eq_of_support_eq_singleton (aux hx h.1) (aux hy h.2))
  intro v hv
  rcases Finset.mem_insert.1 hv with rfl | h
  · exact key (Finset.pair_comm v b ▸ hx) (Finset.pair_comm v b ▸ hy)
  · exact Finset.mem_singleton.1 h ▸ key hx hy

/-- A map of a decorated sphere that is affine on a part of an edge keeps the direction there. -/
theorem pos_of_mem_decoratedGroup {g : S.Space ≃ₜ S.Space} (hg : g ∈ decoratedGroup S)
    (hab : IsWallEdge S a b) (hi : IsInward S b a) (hab' : IsWallEdge S a' b')
    (hi' : IsInward S b' a') {x y : S.Space} (hx : S.support x.1 ⊆ {a, b})
    (hy : S.support y.1 ⊆ {a, b}) (hx' : S.support (g x).1 ⊆ {a', b'})
    (hy' : S.support (g y).1 ⊆ {a', b'}) (hf : IsAffineOnHull g ![x, y]) (hxy : x.1 b ≠ y.1 b) :
    0 < (y.1 b - x.1 b) * ((g y).1 b' - (g x).1 b') := by
  have h : {a, b} ∈ S.faces := mem_faces.2 (by rw [hab.2.choose_spec]; rfl)
  obtain ⟨hr, hxe⟩ := eq_edgePoint h hab.1 hx
  obtain ⟨hs, hye⟩ := eq_edgePoint h hab.1 hy
  have hc : ∀ᶠ t in 𝓝 (0 : ℝ), (IsAhead S (g x) (g (edgePoint h (x.1 b + t * (y.1 b - x.1 b)))) ↔
      IsAhead S x (edgePoint h (x.1 b + t * (y.1 b - x.1 b)))) ∧
        (IsAhead S (g (edgePoint h (x.1 b + t * (y.1 b - x.1 b)))) (g x) ↔
          IsAhead S (edgePoint h (x.1 b + t * (y.1 b - x.1 b))) x) := by
    have hc : Continuous fun t : ℝ => edgePoint h (x.1 b + t * (y.1 b - x.1 b)) :=
      (continuous_edgePoint h).comp (by fun_prop)
    exact (hc.tendsto' 0 x (by rw [zero_mul, add_zero, hxe])).eventually (hg.2.1 x)
  obtain ⟨t, ht, ht0, ht1⟩ := ((hc.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  obtain ⟨z, hz, hgz⟩ := hf ![1 - t, t] ⟨fun i => by fin_cases i <;> simp <;> linarith, by simp⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hz hgz
  have hzs : S.support z.1 ⊆ {a, b} := fun v hv => by
    by_contra h
    refine (ne_zero_iff_mem_support z v).2 hv ?_
    rw [hz]
    simp [eq_zero_of_support_subset x hx h, eq_zero_of_support_subset y hy h]
  have hgzs : S.support (g z).1 ⊆ {a', b'} := fun v hv => by
    by_contra h
    refine (ne_zero_iff_mem_support (g z) v).2 hv ?_
    rw [hgz]
    simp [eq_zero_of_support_subset (g x) hx' h, eq_zero_of_support_subset (g y) hy' h]
  have hzb : z.1 b = x.1 b + t * (y.1 b - x.1 b) := by
    rw [hz]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hzb' : (g z).1 b' = (g x).1 b' + t * ((g y).1 b' - (g x).1 b') := by
    rw [hgz]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [← hzb, (eq_edgePoint h hab.1 hzs).2] at ht
  have hne : x ≠ z := fun e => by
    rw [← e] at hzb
    exact mul_ne_zero ht0.ne' (sub_ne_zero.2 hxy.symm) (by linarith)
  have hne' : g x ≠ g z := fun e => hne (g.injective e)
  rw [isAhead_iff hab' hi' (support_union_eq hab'.1 hx' hgzs hne'),
    isAhead_iff hab hi (support_union_eq hab.1 hx hzs hne),
    isAhead_iff hab' hi' (support_union_eq hab'.1 hgzs hx' hne'.symm),
    isAhead_iff hab hi (support_union_eq hab.1 hzs hx hne.symm), hzb, hzb'] at ht
  rcases hxy.lt_or_gt with h | h
  · have h₁ := ht.1.2 (by nlinarith)
    have : 0 < t * ((g y).1 b' - (g x).1 b') := by linarith
    exact mul_pos (by linarith) (pos_of_mul_pos_right this ht0.le)
  · have h₁ := ht.2.2 (by nlinarith)
    have : 0 < t * ((g x).1 b' - (g y).1 b') := by linarith
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith [pos_of_mul_pos_right this ht0.le])

end Edge

variable {D : DefectTQFT.DefectData.{u} 3} {S : StratifiedComplex D.Label 1}

/-- The edges of walls with their directions. -/
theorem exists_isInward {s : Finset ℕ} (hs : s.card = 2) (hsT : S.IsTop s) :
    ∃ a b, IsWallEdge S a b ∧ IsInward S b a ∧ s = {a, b} := by
  obtain ⟨⟨σ, l⟩, hσ, hσk⟩ := hsT
  obtain rfl : σ = 2 := Fin.ext (by simpa [hs] using hσk.symm)
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hs
  by_cases hi : IsInward S b a
  · exact ⟨a, b, ⟨hab, l, hσ⟩, hi, rfl⟩
  · exact ⟨b, a, ⟨hab.symm, l, Finset.pair_comm a b ▸ hσ⟩, (isInward_iff_not hab).2 hi,
      Finset.pair_comm a b⟩

/-- **Piecewise linear maps of a decorated sphere that are isotopic to the identity are
isomorphisms.** -/
theorem exists_iso_of_mem_decoratedGroup (hS : IsDefectSphere D.adjacency (i := 0) S)
    {g : S.Space ≃ₜ S.Space} (hg : g ∈ decoratedGroup S) (hg' : Homeomorph.IsotopicThrough ⊤ 1 g)
    (hPL : ∀ x, PL.IsAffineSelectionAt Subtype.val (Subtype.val ∘ g) x)
    (hPL' : ∀ x, PL.IsAffineSelectionAt Subtype.val (Subtype.val ∘ g.symm) x) :
    ∃ f : S.Iso S, f.toHomeomorph = g := by
  refine ⟨⟨g, hPL, hPL', hg.1, fun s t k hs ht p hsT htT hps hpt hf h₀ h₀' => ?_⟩, rfl⟩
  obtain ⟨⟨σ, l⟩, hσ, hσk⟩ := id hsT
  obtain ⟨⟨τ, l'⟩, hτ, hτk⟩ := id htT
  have h₁ : 0 < s.card := Finset.card_pos.2 (nonempty_of_mem_faces hsT.mem_faces)
  have h₂ : s.card < 4 := by
    have := σ.isLt
    simp only at hσk
    omega
  obtain rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hs
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 ht
    have key {x : S.Space} {v : ℕ} (h : S.support x.1 ⊆ {v}) : S.support x.1 = {v} :=
      (nonempty_of_mem_faces x.2.2.2.1).subset_singleton_iff.1 h
    obtain rfl : σ = 1 := Fin.ext (by simpa using hσk.symm)
    have h := hg.2.2 (p 0) l (by rw [labelAt, key (hps 0), hσ])
    rw [key (hps 0), key (hpt 0)] at h
    rw [h]
    have h₃ (v : ℕ) (hv : ({v} : Finset ℕ).card = 1) (p : Fin 1 → S.Space)
        (hp : S.support (p 0).1 ⊆ {v}) : frameDet {v} hv (fun i => (p i).1) = 1 := by
      simp [frameDet, eq_single_of_support_subset_singleton _ hp]
    rw [h₃ v hs p (hps 0), h₃ w ht (fun i => g (p i)) (hpt 0), mul_one]
    exact mul_self_pos.2 (by simp)
  · obtain ⟨a, b, hab, hi, rfl⟩ := exists_isInward hs hsT
    obtain ⟨a', b', hab', hi', rfl⟩ := exists_isInward ht htT
    have h₃ {a b : ℕ} (hab : IsWallEdge S a b) (hi : IsInward S b a)
        (h : ({a, b} : Finset ℕ).card = 2) (p : Fin 2 → S.Space)
        (hp : ∀ i, S.support (p i).1 ⊆ {a, b}) :
        ((S.orient {a, b} : ℤ) : ℝ) * frameDet {a, b} h (fun i => (p i).1) =
          (p 1).1 b - (p 0).1 b := by
      have hf : {a, b} ∈ S.faces := mem_faces.2 (by rw [hab.2.choose_spec]; rfl)
      have hsum (i) := sum_eq_one S (p i) (subset_vertexFinset hf) (hp i)
      simp only [Finset.sum_pair hab.1] at hsum
      rw [frameDet_pair hab.1, orient_mul_of_isInward hab.1 hi]
      linear_combination (p 1).1 b * hsum 0 - (p 0).1 b * hsum 1
    rw [h₃ hab hi hs p hps, h₃ hab' hi' ht (fun i => g (p i)) hpt]
    refine pos_of_mem_decoratedGroup hg hab hi hab' hi' (hps 0) (hps 1) (hpt 0) (hpt 1) ?_ ?_
    · convert hf using 1
      ext i
      fin_cases i <;> rfl
    · intro e
      have := h₃ hab hi hs p hps
      rw [e, sub_self] at this
      exact mul_ne_zero (by simp) h₀ this
  · exact (isotopicThrough_top_iff hS g hs ht hsT.mem_faces htT.mem_faces hps hpt hf h₀ h₀').1 hg'

end ComplementaryLemmas.RTDefect
