/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Layering.Glued

/-!
# The classes of edges of a layering

In the glued system of a layering every class of edges off the binding is created by exactly one
flip: its middle is the middle of the upper diagonal of that flip.  So a product over the classes
is the product over the flips of the values at their upper diagonals, times the product over the
classes on the binding.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.diagCentre`: the middle of an upper diagonal.
* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.diagDegree`: its degree.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.exists_diagCentre_eq`: the classes off the binding.
* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.classProduct_system`: the product over the classes.
-/

open Set Function

universe w w'

noncomputable section

namespace DefectTQFT

namespace TetraSystem

/-- The middle of an edge does not depend on its direction. -/
theorem edgeMiddle_comm {n : ℕ} (a b : Fin n) : edgeMiddle a b = edgeMiddle b a := by
  rcases eq_or_ne a b with rfl | h
  · rfl
  exact stdSimplex.ext (funext fun i => by
    rw [edgeMiddle_apply h, edgeMiddle_apply h.symm]; simp only [or_comm])

end TetraSystem

namespace SurgeryHQFT.OpenBook.Layering

open TetraSystem

variable {Y M : Type} [TopologicalSpace Y] [TopologicalSpace M] {U : Set Y} {μ : Y → Y}
  (L : Layering Y U μ) {f : C(Y × Icc (0 : ℝ) 1, M)} (hf : IsBookMap U μ f)

/-- The middle of the upper diagonal of a flip. -/
def diagCentre (k : Fin L.flips) : M :=
  L.cellMap hf k (edgeMiddle (L.order k 0) (L.order k 2))

/-- The middle of the upper diagonal is inside the quadrilateral, on the upper faces. -/
theorem proj_diag (k : Fin L.flips) :
    proj (L.order k) (L.ratios k) (edgeMiddle (L.order k 0) (L.order k 2)) ∈ innerSquare ∧
      level (L.order k) (edgeMiddle (L.order k 0) (L.order k 2)) = 1 := by
  have hval : ∀ i, edgeMiddle (L.order k 0) (L.order k 2) (L.order k i) =
      if i = 0 ∨ i = 2 then 1 / 2 else 0 := fun i => by
    rw [edgeMiddle_apply ((L.order k).injective.ne (by decide))]
    simp only [(L.order k).injective.eq_iff]
  have hlow : 0 < lowWeight (L.order k) (L.ratios k) (edgeMiddle (L.order k 0) (L.order k 2)) := by
    refine lt_min ?_ ?_ <;> simp [scaled, hval, (L.ratios k).pos]
  have hhigh : highWeight (L.order k) (L.ratios k) (edgeMiddle (L.order k 0) (L.order k 2)) = 0 :=
    le_antisymm ((min_le_left _ _).trans_eq ((scaled_eq_zero_iff _ _ _).2 (by simp [hval])))
      (highWeight_nonneg _ _ _)
  have hin := (proj_mem_innerSquare (L.order k) (L.ratios k) _).2
    (add_pos_of_pos_of_nonneg hlow hhigh.ge)
  exact ⟨hin, (level_eq_one_iff _ _ _ hin).2 hhigh⟩

/-- The point and the height of the middle of an upper diagonal. -/
theorem exists_diagCentre_point (k : Fin L.flips) :
    ∃ (p : Y) (t : Icc (0 : ℝ) 1), p ∈ U ∧ p ∈ L.quad k '' innerSquare ∧
      (t : ℝ) = L.height (k + 1) p ∧ L.diagCentre hf k = f (p, t) := by
  obtain ⟨hin, hl⟩ := L.proj_diag k
  refine ⟨_, L.cellHeight k _, L.quad_mem k _ hin, ⟨_, hin, rfl⟩, ?_, rfl⟩
  show L.height k _ + level _ _ * _ = _
  rw [hl, one_mul, add_sub_cancel]

include hf in
/-- Distinct flips create distinct classes. -/
theorem diagCentre_injective : Injective (L.diagCentre hf) := by
  intro k j e
  obtain ⟨p, t, hp, hq, ht, ek⟩ := L.exists_diagCentre_point hf k
  obtain ⟨p', t', hp', hq', ht', ej⟩ := L.exists_diagCentre_point hf j
  have hk := (L.height_lt_succ_iff k _ hp).2 hq
  have hj := (L.height_lt_succ_iff j _ hp').2 hq'
  have h0 := (L.height_mem k.isLt.le p).1
  have h0' := (L.height_mem j.isLt.le p').1
  rw [ek, ej] at e
  rcases (hf.eq_iff p hp p' t t').1 e with ⟨rfl, rfl⟩ | ⟨-, h, -⟩ | ⟨h, -⟩
  · rcases lt_trichotomy k j with hkj | hkj | hkj
    · linarith [L.height_mono (show k.val + 1 ≤ j from hkj) j.isLt.le p]
    · exact hkj
    · linarith [L.height_mono (show j.val + 1 ≤ k from hkj) k.isLt.le p]
  · linarith
  · linarith

include hf in
/-- The middles of the upper diagonals are off the binding. -/
theorem diagCentre_notMem (k : Fin L.flips) :
    L.diagCentre hf k ∉ f '' (Uᶜ ×ˢ univ) := by
  obtain ⟨p, t, hp, -, -, ek⟩ := L.exists_diagCentre_point hf k
  rintro ⟨⟨p', t'⟩, ⟨hp', -⟩, e⟩
  rw [ek, hf.collapse p' hp' t' 0] at e
  rcases (hf.eq_iff p hp p' t 0).1 e.symm with ⟨rfl, -⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩
  · exact hp' hp
  · exact hp' (h ▸ hf.mapsTo hp)
  · exact zero_ne_one h

include L hf in
/-- A point off the binding is at a positive time. -/
theorem exists_pos_time [T2Space M] {p : Y} (hp : p ∈ U) (t : Icc (0 : ℝ) 1) :
    ∃ (p' : Y) (t' : Icc (0 : ℝ) 1), p' ∈ U ∧ 0 < (t' : ℝ) ∧ f (p', t') = f (p, t) := by
  rcases t.2.1.lt_or_eq' with ht | ht
  · exact ⟨p, t, hp, ht, rfl⟩
  classical
  -- the first flip around the point
  obtain ⟨k₀, hk₀⟩ := L.exists_mem_quad hp
  have hex : ∃ k, ∃ h : k < L.flips, p ∈ L.quad ⟨k, h⟩ '' innerSquare := ⟨k₀, k₀.isLt, hk₀⟩
  obtain ⟨hk, x, hx, ex⟩ := Nat.find_spec hex
  obtain ⟨y, ey, el⟩ := exists_level_eq (L.order ⟨_, hk⟩) (L.ratios ⟨_, hk⟩) hx
    (s := 0) ⟨le_rfl, zero_le_one⟩
  obtain ⟨b, q, rfl⟩ := exists_lowerFace _ _ y
    ((level_eq_zero_iff _ _ _ (ey.symm ▸ hx)).1 el)
  obtain ⟨i, r, er, -⟩ := L.exists_descend hf (Nat.zero_le (Nat.find hex)) hk.le
    (fun l _ hl hq => Nat.find_min hex hl ⟨l.isLt, hq⟩) _ q
    ((L.tri_lower ⟨_, hk⟩ b q).trans (by rw [ey, ex]))
  -- the point of the last stage under it
  obtain ⟨j, rfl⟩ := L.closing.surjective i
  rw [← L.tri_closing] at er
  set p' := L.tri L.flips j r
  have hp' : p' ∈ U := by
    by_contra hn
    have e : f (p', 1) = f (p', 0) := hf.collapse p' hn 1 0
    have hμ : f (p, t) = f (p', 1) :=
      (hf.eq_iff p hp p' t 1).2 (Or.inr (Or.inr ⟨ht, rfl, er⟩))
    rcases (hf.eq_iff p hp p' t 0).1 (hμ.trans e) with ⟨rfl, -⟩ | ⟨h, -, -⟩ | ⟨-, h, -⟩
    · exact hn hp
    · linarith
    · exact zero_ne_one h
  exact ⟨p', 1, hp', one_pos,
    ((hf.eq_iff p hp p' t 1).2 (Or.inr (Or.inr ⟨ht, rfl, er⟩))).symm⟩

variable [T2Space M]

include hf in
/-- **The classes off the binding** have their middles on upper diagonals. -/
theorem exists_diagCentre_eq (hgl : (L.system hf).IsGlued) {t : Fin L.flips} {a b : Fin 4}
    (hab : a < b) (hm : (L.system hf).edgeCentre t a b ∉ f '' (Uᶜ ×ˢ univ)) :
    ∃ k, L.diagCentre hf k = (L.system hf).edgeCentre t a b := by
  obtain ⟨⟨p, s⟩, e⟩ := hf.surjective ((L.system hf).edgeCentre t a b)
  have hp : p ∈ U := not_not.1 fun hn => hm ⟨(p, s), ⟨hn, mem_univ _⟩, e⟩
  obtain ⟨p, s, hp, hs, e⟩ : ∃ (p' : Y) (t' : Icc (0 : ℝ) 1), p' ∈ U ∧ 0 < (t' : ℝ) ∧
      f (p', t') = (L.system hf).edgeCentre t a b := by
    obtain ⟨p', t', h₁, h₂, h₃⟩ := L.exists_pos_time hf hp s
    exact ⟨p', t', h₁, h₂, h₃.trans e⟩
  -- the flip in which the time of the point is reached
  classical
  have hex : ∃ k, (s : ℝ) ≤ L.height k p := ⟨L.flips, (L.height_flips p hp).symm ▸ s.2.2⟩
  have hle : Nat.find hex ≤ L.flips := Nat.find_le ((L.height_flips p hp).symm ▸ s.2.2)
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
    have := Nat.find_spec hex
    rw [h0, L.height_zero] at this
    linarith
  have h₂ : (s : ℝ) ≤ L.height (k + 1) p := hk ▸ Nat.find_spec hex
  have h₁ : L.height k p < s := not_le.1 (Nat.find_min hex (by omega))
  let kk : Fin L.flips := ⟨k, by omega⟩
  obtain ⟨x, hx, ex⟩ := (L.height_lt_succ_iff kk p hp).1 (h₁.trans_le h₂)
  obtain ⟨z, ez, el⟩ := exists_level_eq (L.order kk) (L.ratios kk) hx
    (s := ((s : ℝ) - L.height k p) / (L.height (k + 1) p - L.height k p))
    ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
  have hz : L.cellMap hf kk z = f (p, s) := by
    refine congrArg f (Prod.ext ?_ (Subtype.ext ?_))
    · show L.quad _ (proj _ _ z) = p
      rw [ez, ex]
    · show L.height k (L.quad _ (proj _ _ z)) + level _ z * _ = (s : ℝ)
      rw [ez, ex, el, div_mul_cancel₀ _ (by linarith), add_sub_cancel]
  have hlev : 0 < level (L.order kk) z := by
    rw [el]
    exact div_pos (by linarith) (by linarith)
  have hlink := hgl (t, edgeMiddle a b) (kk, z) (e.symm.trans hz.symm)
  -- a point glued to the middle of an edge is one
  obtain ⟨φ, hφ, -⟩ := (L.system hf).exists_map_of_eqvGen_glue hlink
  obtain ⟨ψ, hψ, -⟩ := (L.system hf).exists_map_of_eqvGen_glue (hlink.symm _ _)
  change z = stdSimplex.map φ (edgeMiddle a b) at hφ
  change edgeMiddle a b = stdSimplex.map ψ z at hψ
  rw [map_edgeMiddle] at hφ
  have hne : φ a ≠ φ b := fun h => by
    rw [hφ, map_edgeMiddle, h] at hψ
    have ha := edgeMiddle_apply hab.ne a
    rw [if_pos (Or.inl rfl), hψ] at ha
    have hd : ∀ c : Fin 4, edgeMiddle c c = stdSimplex.vertex (S := ℝ) c := fun c =>
      stdSimplex.ext (funext fun i => by
        show (stdSimplex.map ![c, c] stdSimplex.barycenter : Fin 4 → ℝ) i = _
        rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter,
          Fin.sum_univ_two]
        have hh : ∀ l, (stdSimplex.barycenter : stdSimplex ℝ (Fin 2)) l = 1 / 2 := fun l => by
          show (stdSimplex.barycenter : stdSimplex ℝ (Fin 2)).1 l = _
          simp [stdSimplex.barycenter_apply]
        by_cases hi : c = i
        · simp [hi, hh, stdSimplex.vertex]
          norm_num
        · simp [hi, Ne.symm hi, stdSimplex.vertex])
    rw [hd] at ha
    by_cases hi : ψ (φ b) = a <;> simp [stdSimplex.vertex, hi, eq_comm] at ha
  refine ⟨kk, Eq.trans (congrArg (L.cellMap hf _) ?_) (hz.trans e)⟩
  set ρ := L.order kk
  obtain ⟨c, hc⟩ := ρ.surjective (φ a)
  obtain ⟨d, hd⟩ := ρ.surjective (φ b)
  have hval : ∀ i, z (ρ i) = if i = c ∨ i = d then 1 / 2 else 0 := fun i => by
    rw [hφ, edgeMiddle_apply hne]
    simp only [← hc, ← hd, ρ.injective.eq_iff]
  have hlow : 0 < lowWeight ρ (L.ratios kk) z := by
    refine (lowWeight_nonneg _ _ _).lt_of_ne fun h0 => hlev.ne' ?_
    exact (level_eq_zero_iff _ _ _ (ez.symm ▸ hx)).2 h0.symm
  have key : ∀ i, 0 < scaled ρ (L.ratios kk) z i → i = c ∨ i = d := fun i hi => by
    by_contra hn
    simp [scaled, hval, hn] at hi
  have h0 := key 0 (hlow.trans_le (min_le_left _ _))
  have h2 := key 2 (hlow.trans_le (min_le_right _ _))
  rw [hφ, ← hc, ← hd]
  rcases h0 with rfl | rfl <;> rcases h2 with h2 | h2
  · exact absurd h2 (by decide)
  · rw [← h2]
  · rw [← h2, edgeMiddle_comm]
  · exact absurd h2 (by decide)

variable {G : Type w'} [Group G] (ρ : PathDegree M G)

/-- The degree of the upper diagonal of a flip, its ends in increasing order. -/
def diagDegree (k : Fin L.flips) : G :=
  ρ.deg ((L.system hf).edge k (min (L.order k 0) (L.order k 2)) (max (L.order k 0) (L.order k 2)))

open scoped Classical in
include hf in
/-- **The product over the classes of edges of a layering**: over the flips, and on the
binding. -/
theorem classProduct_system (hgl : (L.system hf).IsGlued) {κ : Type w} [CommMonoid κ]
    (g : G → κ) :
    ρ.classProduct (L.system hf) g = (∏ k, g (L.diagDegree hf ρ k)) *
      ∏ p ∈ (L.system hf).edgeCentres.filter (· ∈ f '' (Uᶜ ×ˢ univ)),
        ρ.centreValue (L.system hf) g p := by
  have hlt : ∀ k, min (L.order k 0) (L.order k 2) < max (L.order k 0) (L.order k 2) := fun k =>
    min_lt_max.2 ((L.order k).injective.ne (by decide))
  have hcentre : ∀ k : Fin L.flips, (L.system hf).edgeCentre k (min (L.order k 0) (L.order k 2))
      (max (L.order k 0) (L.order k 2)) = L.diagCentre hf k := fun k => by
    rcases le_total (L.order k 0) (L.order k 2) with h | h
    · rw [min_eq_left h, max_eq_right h]; rfl
    · rw [min_eq_right h, max_eq_left h]
      exact congrArg (L.cellMap hf k) (edgeMiddle_comm _ _)
  have hoff : (L.system hf).edgeCentres.filter (· ∉ f '' (Uᶜ ×ˢ univ)) =
      Finset.univ.image (L.diagCentre hf) := by
    refine Finset.ext fun p => ?_
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hp, hn⟩
      obtain ⟨t, a, b, hab, rfl⟩ := (L.system hf).mem_edgeCentres.1 hp
      obtain ⟨k, hk⟩ := L.exists_diagCentre_eq hf hgl hab hn
      exact ⟨k, Finset.mem_univ _, hk⟩
    · rintro ⟨k, -, rfl⟩
      exact ⟨(L.system hf).mem_edgeCentres.2 ⟨_, _, _, hlt k, hcentre k⟩,
        L.diagCentre_notMem hf k⟩
  rw [PathDegree.classProduct, ← Finset.prod_filter_mul_prod_filter_not _
    (· ∈ f '' (Uᶜ ×ˢ univ)), mul_comm, hoff,
    Finset.prod_image fun k _ j _ h => L.diagCentre_injective hf h]
  refine congrArg (· * _) (Finset.prod_congr rfl fun k _ => ?_)
  rw [← hcentre k]
  exact ρ.centreValue_eq g hgl (hlt k)

end SurgeryHQFT.OpenBook.Layering

end DefectTQFT

end
