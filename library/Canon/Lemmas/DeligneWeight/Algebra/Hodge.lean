/-
Opposed Hodge filtrations make the weight spectral sequence degenerate.
-/
import Canon.Lemmas.DeligneWeight.Algebra.SpectralEquiv

/-!
# Degeneration of the weight spectral sequence

Let `L` be a complex with a weight filtration and a second, decreasing filtration `F`, and let `S`
be an isomorphism of its weight spectral sequence with itself, like the complex conjugation of the
cohomology of a variety.  Suppose that on the cohomology of degree `n` of the graded piece of weight
`m` the filtrations `F` and `S F` are opposed of weight `n + m`, and that the differentials of the
graded pieces are strict for `F`.  Then the weight spectral sequence degenerates at the second page.

The differential of the page `r ≥ 2` lowers the weight `n + m` by `r - 1`.  It respects both
filtrations, because a class in `F a` that lives up to this page is represented by an element of
`F a`; so it is zero.

## Main definitions

* `FurtherNotions.DeligneWeight.FilteredComplex.HodgeFiltration S`: such filtrations `F`.

## Main results

* `FurtherNotions.DeligneWeight.FilteredComplex.HodgeFiltration.isDegenerate`
-/

namespace FurtherNotions.DeligneWeight.FilteredComplex

universe u v

variable {K : FilteredComplex.{u}} {L : FilteredComplex.{v}} {n m l : ℤ}

/-- The differential of a coboundary of one part is a coboundary of the part below it. -/
theorem d_mem_coboundaries_of_mem {k : ℤ} {x : K} (hx : x ∈ K.coboundaries n m l) :
    K.d x ∈ K.coboundaries (n + 1) l k := by
  obtain ⟨y, -, h⟩ := mem_coboundaries.1 hx
  simpa [K.d_d] using d_mem_coboundaries (l := k) h

variable (K) in
/-- The weight spectral sequence **degenerates up to the page** `r`: the differentials of the pages
`2, …, r` are zero. -/
def DegeneratesUpTo (r : ℤ) : Prop :=
  ∀ n l, ∀ x ∈ K.cocycles n (l + r) l, K.d x ∈ K.secondCoboundaries n l

/-- If the spectral sequence degenerates up to the page `r`, each class that lives up to the second
page lives up to this one. -/
theorem DegeneratesUpTo.exists_mem_cocycles {r : ℤ} (hr : K.DegeneratesUpTo r) (hlm : l ≤ m - 2)
    (hmr : m ≤ l + r + 1) {x : K} (hx : x ∈ K.cocycles n m (m - 2)) :
    ∃ y ∈ K.cocycles n m l, x - y ∈ K.weight n (m - 1) := by
  obtain ⟨k, hk⟩ : ∃ k, k = l := ⟨l, rfl⟩
  have hlk : l ≤ k := hk.ge
  rw [← hk] at hlm ⊢
  clear hk
  induction k, hlm using Int.leInductionDown with
  | base => exact ⟨x, hx, by simp⟩
  | pred j hj ih =>
    obtain ⟨y, hy, hxy⟩ := ih (by omega)
    obtain ⟨v, hv, h⟩ := mem_secondCoboundaries.1 (hr n j y (cocycles_mono (by omega) le_rfl hy))
    have hv' : v ∈ K.weight n (m - 1) := weight_le (by omega) hv.1
    refine ⟨y - v, mem_cocycles.2 ⟨sub_mem hy.1 (weight_le (by omega) hv'), by rwa [map_sub]⟩, ?_⟩
    rw [← sub_add]
    exact add_mem hxy hv'

namespace SpectralEquiv

variable (S : SpectralEquiv K L) {x : K} {y y' : L}

/-- Two elements that correspond to the same element differ by a coboundary. -/
theorem sub_mem_coboundaries (h : (x, y) ∈ S.rel n m) (h' : (x, y') ∈ S.rel n m) :
    y - y' ∈ L.coboundaries n m (m - 1) := by
  have : (x - x, y - y') ∈ S.rel n m := sub_mem h h'
  rw [sub_self] at this
  exact (S.mem_coboundaries_iff this).1 (zero_mem _)

/-- The relation does not change if its members change by coboundaries. -/
theorem mem_rel_of_sub_mem {x' : K} (h : (x, y) ∈ S.rel n m)
    (hx : x' - x ∈ K.coboundaries n m (m - 1)) (hy : y' - y ∈ L.coboundaries n m (m - 1)) :
    (x', y') ∈ S.rel n m := by
  have : (x + (x' - x), y + (y' - y)) ∈ S.rel n m := add_mem h (S.mem_rel hx hy)
  rwa [add_sub_cancel, add_sub_cancel] at this

/-- The differentials of the first pages correspond to each other. -/
theorem d_mem_rel (h : (x, y) ∈ S.rel n m) (hx : x ∈ K.cocycles n m (m - 1)) :
    (K.d x, L.d y) ∈ S.rel (n + 1) (m - 1) := by
  obtain ⟨z, -, hz, hz'⟩ := S.exists_right (by omega) hx
  refine S.mem_rel_of_sub_mem hz' (by simp) ?_
  rw [← map_sub]
  exact d_mem_coboundaries_of_mem (S.sub_mem_coboundaries h hz)

end SpectralEquiv

/-- A **Hodge filtration** of the complex `L` with a weight filtration, for the conjugation `S` of
its weight spectral sequence. -/
structure HodgeFiltration (S : SpectralEquiv L L) where
  /-- The filtration. -/
  F : ℤ → AddSubgroup L
  antitone_F : Antitone F
  d_mem_F : ∀ {a x}, x ∈ F a → L.d x ∈ F a
  exists_weight_le : ∀ n m, ∃ a, L.weight n m ≤ F a
  /-- The differentials of the graded pieces are strict. -/
  exists_d_eq : ∀ {a n m x}, x ∈ F a → x ∈ L.coboundaries (n + 1) m (m - 1) →
    ∃ y ∈ F a ⊓ L.weight n m, x - L.d y ∈ L.weight (n + 1) (m - 1)
  /-- Each class of weight `m` is the sum of one in `F a` and of one whose conjugate is in `F b`. -/
  exists_rel : ∀ {a b n m x}, a + b = n + m + 1 → x ∈ L.cocycles n m (m - 1) →
    ∃ y ∈ F a ⊓ L.cocycles n m (m - 1), ∃ z ∈ F b ⊓ L.cocycles n m (m - 1), (x - y, z) ∈ S.rel n m
  /-- Only zero is in `F a` and has its conjugate in `F b`. -/
  mem_coboundaries_of_rel : ∀ {a b n m x y}, a + b = n + m + 1 → x ∈ F a ⊓ L.cocycles n m (m - 1) →
    y ∈ F b ⊓ L.cocycles n m (m - 1) → (x, y) ∈ S.rel n m → x ∈ L.coboundaries n m (m - 1)

namespace HodgeFiltration

variable {S : SpectralEquiv L L} (H : HodgeFiltration S) {a b : ℤ} {x y v : L}

include H

/-- The differential of the first page is strict. -/
theorem exists_sub_d_mem (hv : v ∈ L.cocycles n (l + 1) l) (hx : x ∈ H.F a)
    (hx' : x ∈ L.cocycles (n + 1) l (l - 1)) (hvx : x - L.d v ∈ L.coboundaries (n + 1) l (l - 1)) :
    ∃ y ∈ H.F a ⊓ L.cocycles n (l + 1) l, x - L.d y ∈ L.weight (n + 1) (l - 1) := by
  have hv' : v ∈ L.cocycles n (l + 1) (l + 1 - 1) := by rwa [add_sub_cancel_right]
  obtain ⟨y, hy, z, hz, hyz⟩ := H.exists_rel (a := a) (b := n + l + 2 - a) (by omega) hv'
  have h := S.d_mem_rel hyz (sub_mem hv' hy.2)
  rw [add_sub_cancel_right] at h hy hz
  have h' : x - L.d y ∈ L.coboundaries (n + 1) l (l - 1) := H.mem_coboundaries_of_rel (a := a)
    (b := n + l + 2 - a) (by omega)
    (AddSubgroup.mem_inf.2 ⟨sub_mem hx (H.d_mem_F hy.1), sub_mem hx' (d_mem_cocycles hy.2.2)⟩)
    ⟨H.d_mem_F hz.1, d_mem_cocycles hz.2.2⟩ <| S.mem_rel_of_sub_mem h (by
      rwa [map_sub, sub_sub_sub_cancel_right]) (by simp)
  obtain ⟨w, hw, hw'⟩ := H.exists_d_eq (sub_mem hx (H.d_mem_F hy.1)) h'
  exact ⟨y + w, ⟨add_mem hy.1 hw.1, add_mem hy.2 ⟨weight_le (by omega) hw.2, L.d_mem hw.2⟩⟩, by
    rwa [map_add, ← sub_sub]⟩

/-- If a class of `F a` is represented by an element whose differential drops to weight `l`, then
some element of `F a` with this property represents it.  Here the spectral sequence is supposed to
degenerate up to the page before. -/
theorem exists_mem_F {r : ℤ} (hr : L.DegeneratesUpTo r) (hlm : l < m) (hmr : m ≤ l + r + 1)
    (hx : x ∈ H.F a) (hy : y ∈ L.cocycles n m l) (hxy : x - y ∈ L.coboundaries n m (m - 1)) :
    ∃ z ∈ H.F a ⊓ L.cocycles n m l, z - x ∈ L.coboundaries n m (m - 1) := by
  obtain ⟨k, hk⟩ : ∃ k, k = l := ⟨l, rfl⟩
  have hkm : k ≤ m - 1 := by omega
  have hlk : l ≤ k := hk.ge
  rw [← hk]
  clear hk
  induction k, hkm using Int.leInductionDown with
  | base =>
    refine ⟨x, ⟨hx, ?_⟩, by simp⟩
    have := add_mem (cocycles_mono le_rfl hlk hy) (coboundaries_le_cocycles (by omega) hxy)
    rwa [add_sub_cancel] at this
  | pred j hj ih =>
    obtain ⟨z, hz, hzx⟩ := ih (by omega)
    obtain ⟨w, -, hu⟩ := mem_coboundaries.1 (add_mem hzx hxy)
    rw [sub_add_sub_cancel] at hu
    have hdu : L.d (z - y - L.d w) = L.d z - L.d y := by simp [L.d_d]
    rcases hj.eq_or_lt with rfl | hj
    · obtain ⟨w', hw', h⟩ := H.exists_d_eq (H.d_mem_F hz.1) (n := n) (m := m - 1) <| by
        have := add_mem (d_mem_coboundaries (l := m - 1 - 1) hu)
          (mem_coboundaries_of_weight (weight_le hlk hy.2))
        rwa [hdu, sub_add_cancel] at this
      refine ⟨z - w', AddSubgroup.mem_inf.2 ⟨sub_mem hz.1 hw'.1, mem_cocycles.2
        ⟨sub_mem hz.2.1 (weight_le (by omega) hw'.2), by rwa [map_sub]⟩⟩, ?_⟩
      rw [sub_right_comm]
      exact sub_mem hzx (mem_coboundaries_of_weight hw'.2)
    · obtain ⟨v, hv, h⟩ := mem_secondCoboundaries.1 <| hr n j (z - y - L.d w) <|
        mem_cocycles.2 ⟨weight_le (by omega) hu, by
          rw [hdu]
          exact sub_mem hz.2.2 (weight_le (by omega) hy.2)⟩
      obtain ⟨w', hw', h'⟩ := H.exists_sub_d_mem hv (H.d_mem_F hz.1) (d_mem_cocycles hz.2.2) <| by
        have := add_mem h (weight_le (by omega) hy.2 : L.d y ∈ L.weight (n + 1) (j - 1))
        rw [hdu, sub_right_comm, sub_add_cancel] at this
        exact mem_coboundaries_of_weight this
      refine ⟨z - w', AddSubgroup.mem_inf.2 ⟨sub_mem hz.1 hw'.1, mem_cocycles.2
        ⟨sub_mem hz.2.1 (weight_le (by omega) hw'.2.1), by rwa [map_sub]⟩⟩, ?_⟩
      rw [sub_right_comm]
      exact sub_mem hzx (mem_coboundaries_of_weight (weight_le (by omega) hw'.2.1))

/-- On the second page the two filtrations have nothing in common in weights that are too low. -/
theorem mem_secondCoboundaries_of_rel (hab : n + l + 2 ≤ a + b)
    (hx : x ∈ H.F a ⊓ L.cocycles (n + 1) l (l - 1)) (hy : y ∈ H.F b ⊓ L.cocycles (n + 1) l (l - 1))
    (hv : v ∈ L.cocycles n (l + 1) l) (h : (x + L.d v, y) ∈ S.rel (n + 1) l) :
    x ∈ L.secondCoboundaries n l := by
  have hv' : v ∈ L.cocycles n (l + 1) (l + 1 - 1) := by rwa [add_sub_cancel_right]
  obtain ⟨y₁, hy₁, z₁, hz₁, hyz⟩ := H.exists_rel (a := a) (b := n + l + 2 - a) (by omega) hv'
  have h₁ := S.d_mem_rel hyz (sub_mem hv' hy₁.2)
  rw [add_sub_cancel_right] at h₁ hy₁ hz₁
  have h₂ : (x + L.d v - L.d (v - y₁), y - L.d z₁) ∈ S.rel (n + 1) l := sub_mem h h₁
  rw [map_sub, ← sub_add, add_sub_cancel_right] at h₂
  have := coboundaries_le_secondCoboundaries <| H.mem_coboundaries_of_rel (by omega)
    (add_mem hx ⟨H.d_mem_F hy₁.1, d_mem_cocycles hy₁.2.2⟩)
    (sub_mem ⟨H.antitone_F (by omega) hy.1, hy.2⟩ ⟨H.d_mem_F hz₁.1, d_mem_cocycles hz₁.2.2⟩) h₂
  simpa using sub_mem this (d_mem_secondCoboundaries hy₁.2)

/-- If the spectral sequence degenerates up to the page `r`, it does so up to the next one. -/
theorem degeneratesUpTo_succ {r : ℤ} (h1 : 1 ≤ r) (hr : L.DegeneratesUpTo r) :
    L.DegeneratesUpTo (r + 1) := by
  intro n l x hx
  obtain ⟨m, hm⟩ : ∃ m, m = l + (r + 1) := ⟨_, rfl⟩
  rw [← hm] at hx
  have hlm : l ≤ m - 1 := by omega
  -- a class that is zero on the first page
  have zero {u} (hu : u ∈ L.coboundaries n m (m - 1)) (hu' : L.d u ∈ L.weight (n + 1) l) :
      L.d u ∈ L.secondCoboundaries n l := by
    obtain ⟨w, -, h⟩ := mem_coboundaries.1 hu
    have := hr n l (u - L.d w) (mem_cocycles.2 ⟨weight_le (by omega) h, by simpa [L.d_d] using hu'⟩)
    simpa [L.d_d] using this
  -- a class in `F a` is, up to one whose differential is zero, in `F (a + 1)`
  have step {a} {x} (hx : x ∈ H.F a ⊓ L.cocycles n m l) :
      ∃ y ∈ H.F (a + 1) ⊓ L.cocycles n m l, L.d (x - y) ∈ L.secondCoboundaries n l := by
    obtain ⟨y, hy, z, hz, hyz⟩ := H.exists_rel (a := a + 1) (b := n + m - a) (by omega)
      (cocycles_mono le_rfl hlm hx.2)
    have h := S.d_mem_rel hyz (sub_mem (cocycles_mono le_rfl hlm hx.2) hy.2)
    obtain ⟨v, hv, hyv⟩ := mem_coboundaries.1 <| H.mem_coboundaries_of_rel (a := a + 1)
      (b := n + m - a) (x := -L.d y) (y := L.d z) (n := n + 1) (m := m - 1) (by omega)
      (neg_mem ⟨H.d_mem_F hy.1, d_mem_cocycles hy.2.2⟩) ⟨H.d_mem_F hz.1, d_mem_cocycles hz.2.2⟩ <|
        S.mem_rel_of_sub_mem h (by
          rw [map_sub, sub_sub_eq_add_sub, neg_add_cancel, zero_sub]
          exact neg_mem (mem_coboundaries_of_weight (weight_le (by omega) hx.2.2))) (by simp)
    rw [add_sub_cancel_right] at hv
    obtain ⟨y₁, hy₁, hyy₁⟩ := hr.exists_mem_cocycles (l := l) (x := y + v) (by omega) (by omega) <|
      mem_cocycles.2 ⟨add_mem hy.2.1 (weight_le (by omega) hv), by
        rw [map_add, ← neg_mem_iff, neg_add, ← sub_eq_add_neg]
        exact weight_le (by omega) hyv⟩
    obtain ⟨y₂, hy₂, hyy₂⟩ := H.exists_mem_F hr (by omega) (by omega) hy.1 hy₁ <|
      mem_coboundaries_of_weight <| by simpa [add_sub_right_comm] using sub_mem hyy₁ hv
    refine ⟨y₂, hy₂, ?_⟩
    have ht : (x - y₂, z) ∈ S.rel n m := S.mem_rel_of_sub_mem hyz (by
      simpa using neg_mem hyy₂) (by simp)
    obtain ⟨t, ht₁, htx, htd⟩ := S.exists_right (by omega) (sub_mem hx.2 hy₂.2)
    have hzt := S.sub_mem_coboundaries ht htx
    obtain ⟨z₂, hz₂, hzz₂⟩ := H.exists_mem_F hr (by omega) (by omega) hz.1 ht₁ hzt
    have hzt' : z₂ - t ∈ L.cocycles n m l := sub_mem hz₂.2 ht₁
    obtain ⟨v', hv', h'⟩ := mem_secondCoboundaries.1 <| zero (u := z₂ - t) (by
      simpa using add_mem hzz₂ hzt) hzt'.2
    obtain ⟨v'', hv'', -, hvv⟩ := S.exists_left (by omega) hv'
    have hxy : x - y₂ ∈ L.cocycles n m l := sub_mem hx.2 hy₂.2
    have hxy' : x - y₂ ∈ H.F a := sub_mem hx.1 (H.antitone_F (by omega) hy₂.1)
    have hrel : (L.d (x - y₂) + L.d v'', L.d t + L.d v') ∈ S.rel (n + 1) l := add_mem htd hvv
    refine H.mem_secondCoboundaries_of_rel (a := a) (b := n + m - a) (by omega)
      ⟨H.d_mem_F hxy', d_mem_cocycles hxy.2⟩ ⟨H.d_mem_F hz₂.1, d_mem_cocycles hz₂.2.2⟩ hv''
      (S.mem_rel_of_sub_mem hrel (by simp) ?_)
    rw [map_sub, sub_sub] at h'
    exact mem_coboundaries_of_weight h'
  obtain ⟨a, ha⟩ := H.exists_weight_le n m
  have key (k : ℕ) :
      ∃ y ∈ H.F (a + k) ⊓ L.cocycles n m l, L.d (x - y) ∈ L.secondCoboundaries n l := by
    induction k with
    | zero => exact ⟨x, ⟨by simpa using ha hx.1, hx⟩, by simp⟩
    | succ k ih =>
      obtain ⟨y, hy, h⟩ := ih
      obtain ⟨z, hz, h'⟩ := step hy
      exact ⟨z, by simpa [add_assoc] using hz, by simpa using add_mem h h'⟩
  obtain ⟨y, hy, h⟩ := key (n + m + 1 - 2 * a).toNat
  obtain ⟨z, hz, hyz, -⟩ := S.exists_right (by omega) hy.2
  have := zero (H.mem_coboundaries_of_rel (a := n + m + 1 - a) (b := a) (by omega)
    ⟨H.antitone_F (by omega) hy.1, cocycles_mono le_rfl hlm hy.2⟩
    ⟨ha hz.1, cocycles_mono le_rfl hlm hz⟩ hyz) hy.2.2
  simpa using add_mem h this

/-- **Degeneration of the weight spectral sequence**: if the Hodge filtration and its conjugate are
opposed on the cohomology of the graded pieces, the spectral sequence degenerates at the second
page. -/
theorem isDegenerate : L.IsDegenerate := by
  intro n m l x hx
  have h1 : L.DegeneratesUpTo 1 := fun _ _ _ => d_mem_secondCoboundaries
  have h (k : ℕ) : L.DegeneratesUpTo (k + 1) := by
    induction k with
    | zero => simpa using h1
    | succ k ih => exact_mod_cast H.degeneratesUpTo_succ (by omega) ih
  exact h (m - l).toNat n l x (cocycles_mono (by omega) le_rfl hx)

end HodgeFiltration

end FurtherNotions.DeligneWeight.FilteredComplex
