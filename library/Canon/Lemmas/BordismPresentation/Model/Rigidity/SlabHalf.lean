/-
Half of the space of a Frobeniusator as the product of the segment and a surface.
-/
import Canon.Lemmas.BordismPresentation.Model.Rigidity.CollarTwist
import Canon.Lemmas.BordismPresentation.Model.Rigidity.Square

/-!
# Three slabs filling a product

Let a space `F` be made of two pieces `S` and `T` meeting along `A`, with a collar of a second
end `M` in `S` and of an end `N` in `T`.  Three maps fill `[0, 1] × F`: a slab `rho` over `S`, a
block `kappa` over `S` below it which is pinched over `M`, and a slab `tee` over `T` which is
glued to the last quarter of the segments of the block over `A`.  Two homeomorphisms of the
square, spread over the collars, bend the slabs so that the level `0` consists of the bottom of
the block and of the slab over `T`, squeezed along the lines of the two outer collars, and of
the segments over `M` and over `N`, folded down.  Both halves of the space of a Frobeniusator
are of this form.

## Main definitions

* `BordismPresentation.Rigidity.SlabHalf`: the two pieces, the collars and a weight on `S`.
* `SlabHalf.rho`, `SlabHalf.kappa`, `SlabHalf.tee`: the three maps.
* `SlabHalf.squeeze`, `SlabHalf.wallM`, `SlabHalf.wallN`: the points of the level `0`.

## Main results

* `SlabHalf.kappa_eq_rho_iff`, `SlabHalf.kappa_eq_tee_iff`, `SlabHalf.rho_ne_tee`: the seams.
* `SlabHalf.cover`: the three maps cover `[0, 1] × F`.
* `SlabHalf.placeS_mem_iff`, `placeT_mem_iff`: every point stays on its line of a collar.
* `SlabHalf.rho_fst_eq_zero`, `SlabHalf.kappa_fst_eq_zero`, `SlabHalf.tee_fst_eq_zero`: the
  level `0`.
-/

open Set Function Topology
open scoped unitInterval

noncomputable section

namespace BordismPresentation.Rigidity

/-- A chosen folding homeomorphism of the square. -/
def foldingSquare : I × I ≃ₜ I × I := Classical.choose exists_foldingSquare

/-- A chosen opening homeomorphism of the square. -/
def openingSquare : I × I ≃ₜ I × I := Classical.choose exists_openingSquare

theorem foldingSquare_spec : (∀ s, foldingSquare (s, 1) = (s, 1)) ∧
    (∀ s, ((foldingSquare (s, 0)).1 : ℝ) = 0 ∧
      ((foldingSquare (s, 0)).2 : ℝ) = (1 - (s : ℝ)) / 2) ∧
    (∀ τ, ((foldingSquare (0, τ)).1 : ℝ) = 0 ∧
      ((foldingSquare (0, τ)).2 : ℝ) = (1 + (τ : ℝ)) / 2) ∧
    ∀ τ, (foldingSquare (1, τ)).2 = 0 ∨ (foldingSquare (1, τ)).1 = 1 :=
  Classical.choose_spec exists_foldingSquare

theorem openingSquare_spec : (∀ s, openingSquare (s, 1) = (s, 1)) ∧
    (∀ τ, openingSquare (0, τ) = (0, τ)) ∧
    (∀ s : I, (s : ℝ) ≤ 1 / 8 →
      ((openingSquare (s, 0)).1 : ℝ) = 8 * (s : ℝ) ∧ (openingSquare (s, 0)).2 = 0) ∧
    (∀ s : I, 1 / 8 ≤ (s : ℝ) → (openingSquare (s, 0)).1 = 1) ∧
    (∀ s : I, 1 / 8 < (s : ℝ) → 0 < ((openingSquare (s, 0)).2 : ℝ)) ∧
    ∀ τ, (openingSquare (1, τ)).1 = 1 :=
  Classical.choose_spec exists_openingSquare

/-- The position `(1 - r) / 2` of the folded point of height `r`. -/
def foldPos (r : I) : I :=
  ⟨(1 - r) / 2, by linarith [r.2.2], by linarith [r.2.1]⟩

/-- The position `(1 + τ) / 2` of the squeezed point at `τ`. -/
def squeezePos (τ : I) : I :=
  ⟨(1 + τ) / 2, by linarith [τ.2.1], by linarith [τ.2.2]⟩

theorem foldingSquare_bottom (τ : I) : foldingSquare (0, τ) = (0, squeezePos τ) :=
  Prod.ext (Subtype.ext (foldingSquare_spec.2.2.1 τ).1)
    (Subtype.ext (foldingSquare_spec.2.2.1 τ).2)

theorem foldingSquare_end (r : I) : foldingSquare (r, 0) = (0, foldPos r) :=
  Prod.ext (Subtype.ext (foldingSquare_spec.2.1 r).1) (Subtype.ext (foldingSquare_spec.2.1 r).2)

/-- A point which the folding square carries to the level zero is on one of the two edges. -/
theorem foldingSquare_fst_eq_zero {p : I × I} (h : (foldingSquare p).1 = 0) :
    p.1 = 0 ∨ p.2 = 0 := by
  obtain ⟨q, hq⟩ : ∃ q, q = foldingSquare p := ⟨_, rfl⟩
  have hq' := q.2.2
  rcases le_total (q.2 : ℝ) (1 / 2) with hle | hle
  · have e : foldingSquare (⟨1 - 2 * q.2, by linarith, by linarith [q.2.2.1]⟩, 0) = q := by
      rw [foldingSquare_end]
      exact Prod.ext ((hq ▸ h :) ▸ rfl) (Subtype.ext (by simp only [foldPos]; ring))
    exact .inr (congrArg Prod.snd (foldingSquare.injective (hq.symm.trans e.symm)))
  · have e : foldingSquare (0, ⟨2 * q.2 - 1, by linarith, by linarith [hq'.2]⟩) = q := by
      rw [foldingSquare_bottom]
      exact Prod.ext ((hq ▸ h :) ▸ rfl) (Subtype.ext (by simp only [squeezePos]; ring))
    exact .inl (congrArg Prod.fst (foldingSquare.injective (hq.symm.trans e.symm)))

theorem openingSquare_fst_eq_zero {p : I × I} (h : (openingSquare p).1 = 0) : p.1 = 0 := by
  have e : openingSquare (0, (openingSquare p).2) = openingSquare p := by
    rw [openingSquare_spec.2.1]
    exact Prod.ext h.symm rfl
  exact (congrArg Prod.fst (openingSquare.injective e)).symm

/-- Two pieces `S` and `T` of a space `F` meeting along `A`, with collars of `A` and of the ends
`M` and `N`, and a weight on `S` which vanishes exactly on `M` and is `1` on `A`. -/
structure SlabHalf (M A N S T F : Type) [TopologicalSpace M] [TopologicalSpace A]
    [TopologicalSpace N] [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace F] where
  /-- The collar of `M` in `S`. -/
  eM : I × M → S
  /-- The collar of `A` in `S`. -/
  eA : I × A → S
  /-- The end `A` of `T`. -/
  endA : A → T
  /-- The collar of `N` in `T`. -/
  eN : I × N → T
  /-- The weight. -/
  w : S → I
  /-- The inclusion of `S`. -/
  iS : S → F
  /-- The inclusion of `T`. -/
  iT : T → F
  continuous_eM : Continuous eM
  continuous_eA : Continuous eA
  continuous_eN : Continuous eN
  continuous_w : Continuous w
  continuous_iS : Continuous iS
  continuous_iT : Continuous iT
  injective_eM : Injective eM
  injective_eA : Injective eA
  injective_eN : Injective eN
  injective_iS : Injective iS
  injective_iT : Injective iT
  isOpen_eM : IsOpen (lowPart eM)
  isOpen_eA : IsOpen (lowPart eA)
  isOpen_eN : IsOpen (lowPart eN)
  eM_ne_eA : ∀ p q, eM p ≠ eA q
  eN_ne_endA : ∀ p a, eN p ≠ endA a
  w_eq_zero_iff : ∀ p, w p = 0 ↔ ∃ x, p = eM (0, x)
  w_endA : ∀ a, w (eA (0, a)) = 1
  cover_F : range iS ∪ range iT = univ
  iS_eq_iT_iff : ∀ p q, iS p = iT q ↔ ∃ a, p = eA (0, a) ∧ q = endA a

namespace SlabHalf

set_option linter.unusedSectionVars false

variable {M A N S T F : Type} [TopologicalSpace M] [TopologicalSpace A]
  [TopologicalSpace N] [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace F]
  [CompactSpace M] [CompactSpace A] [CompactSpace N] [CompactSpace S] [T2Space S]
  [CompactSpace T] [T2Space T] (H : SlabHalf M A N S T F)

/-- The bending of `[0, 1] × S`. -/
def bendS : I × S ≃ₜ I × S :=
  Classical.choose (exists_homeomorph_collarTwist₂ H.continuous_eM H.continuous_eA H.injective_eM
    H.injective_eA H.isOpen_eM H.isOpen_eA H.eM_ne_eA foldingSquare openingSquare
    foldingSquare_spec.1 openingSquare_spec.1)

/-- The bending of `[0, 1] × T`. -/
def bendT : I × T ≃ₜ I × T :=
  Classical.choose (exists_homeomorph_collarTwist H.continuous_eN H.injective_eN H.isOpen_eN
    foldingSquare foldingSquare_spec.1)

theorem bendS_spec :
    (∀ t τ x, H.bendS (t, H.eM (τ, x)) =
      ((foldingSquare (t, τ)).1, H.eM ((foldingSquare (t, τ)).2, x))) ∧
    (∀ t τ a, H.bendS (t, H.eA (τ, a)) =
      ((openingSquare (t, τ)).1, H.eA ((openingSquare (t, τ)).2, a))) ∧
    ∀ t p, p ∉ lowPart H.eM → p ∉ lowPart H.eA → H.bendS (t, p) = (t, p) :=
  Classical.choose_spec (exists_homeomorph_collarTwist₂ H.continuous_eM H.continuous_eA
    H.injective_eM H.injective_eA H.isOpen_eM H.isOpen_eA H.eM_ne_eA foldingSquare openingSquare
    foldingSquare_spec.1 openingSquare_spec.1)

theorem bendT_spec :
    (∀ t τ y, H.bendT (t, H.eN (τ, y)) =
      ((foldingSquare (t, τ)).1, H.eN ((foldingSquare (t, τ)).2, y))) ∧
    ∀ t q, q ∉ lowPart H.eN → H.bendT (t, q) = (t, q) :=
  Classical.choose_spec (exists_homeomorph_collarTwist H.continuous_eN H.injective_eN H.isOpen_eN
    foldingSquare foldingSquare_spec.1)

theorem bendT_endA (t : I) (a : A) : H.bendT (t, H.endA a) = (t, H.endA a) :=
  H.bendT_spec.2 t _ fun ⟨p, _, hp⟩ => H.eN_ne_endA p a hp

/-- The bent point of `[0, 1] × S` in `[0, 1] × F`. -/
def placeS (p : I × S) : I × F := Prod.map id H.iS (H.bendS p)

/-- The bent point of `[0, 1] × T` in `[0, 1] × F`. -/
def placeT (q : I × T) : I × F := Prod.map id H.iT (H.bendT q)

theorem continuous_placeS : Continuous H.placeS :=
  (continuous_id.prodMap H.continuous_iS).comp H.bendS.continuous

theorem continuous_placeT : Continuous H.placeT :=
  (continuous_id.prodMap H.continuous_iT).comp H.bendT.continuous

theorem injective_placeS : Injective H.placeS :=
  (injective_id.prodMap H.injective_iS).comp H.bendS.injective

theorem injective_placeT : Injective H.placeT :=
  (injective_id.prodMap H.injective_iT).comp H.bendT.injective

/-- The two bent products meet where the opened parts of the segments over `A` meet. -/
theorem placeS_eq_placeT_iff (t t' : I) (p : S) (q : T) :
    H.placeS (t, p) = H.placeT (t', q) ↔
      ∃ a, p = H.eA (0, a) ∧ q = H.endA a ∧ 8 * (t : ℝ) = t' := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨a, hp, hq⟩ := (H.iS_eq_iT_iff _ _).1 h2
    have hq' : H.bendT (t', q) = H.bendT ((H.bendT (t', q)).1, H.endA a) := by
      rw [bendT_endA]; exact Prod.ext rfl hq
    obtain ⟨ht, hqa⟩ := Prod.ext_iff.1 (H.bendT.injective hq')
    change q = H.endA a at hqa
    subst hqa
    have hS : (H.bendS (t, p)).2 = H.eA (0, a) := hp
    have e : ∃ s, H.bendS (t, p) = H.bendS (s, H.eA (0, a)) ∧ (s : ℝ) ≤ 1 / 8 ∧
        (8 : ℝ) * s = ((H.bendS (t, p)).1 : ℝ) := by
      have hu := (H.bendS (t, p)).1.2
      let s : I := ⟨((H.bendS (t, p)).1 : ℝ) / 8, by linarith [hu.1], by linarith [hu.2]⟩
      have hs : (s : ℝ) ≤ 1 / 8 := by simp only [s]; linarith [hu.2]
      obtain ⟨g1, g2⟩ := openingSquare_spec.2.2.1 s hs
      refine ⟨s, ?_, hs, by simp only [s]; ring⟩
      rw [H.bendS_spec.2.1, g2]
      exact Prod.ext (Subtype.ext ((by simp only [s]; ring : ((H.bendS (t, p)).1 : ℝ) = 8 * s).trans
        g1.symm)) hS
    obtain ⟨s, es, -, he⟩ := e
    obtain ⟨hts, hpa⟩ := Prod.ext_iff.1 (H.bendS.injective es)
    change t = s at hts
    change p = H.eA (0, a) at hpa
    subst hts hpa
    refine ⟨a, rfl, rfl, he.trans ?_⟩
    have h1' : (H.bendS (t, H.eA (0, a))).1 = (H.bendT (t', H.endA a)).1 := h1
    rw [bendT_endA] at h1'
    rw [h1']
  · rintro ⟨a, rfl, rfl, h⟩
    have ht : (t : ℝ) ≤ 1 / 8 := by linarith [t'.2.2]
    obtain ⟨g1, g2⟩ := openingSquare_spec.2.2.1 t ht
    simp only [placeS, placeT, H.bendS_spec.2.1, bendT_endA, Prod.map, id]
    rw [g2, Subtype.ext (g1.trans h), (H.iS_eq_iT_iff _ _).2 ⟨a, rfl, rfl⟩]

theorem cover_place : range H.placeS ∪ range H.placeT = univ := eq_univ_of_forall fun z => by
  rcases (H.cover_F.symm ▸ mem_univ z.2 : z.2 ∈ range H.iS ∪ range H.iT) with ⟨p, hp⟩ | ⟨q, hq⟩
  · exact .inl ⟨H.bendS.symm (z.1, p), by simp [placeS, hp]⟩
  · exact .inr ⟨H.bendT.symm (z.1, q), by simp [placeT, hq]⟩

/-! ### The three maps -/

/-- The height in the slab over `S` of the point at time `t`. -/
def rhoHeight (t : I) (p : S) : I :=
  ⟨(1 - t) + (t : ℝ) * (H.w p : ℝ) / 2, by
    constructor <;> nlinarith [t.2.1, t.2.2, (H.w p).2.1, (H.w p).2.2]⟩

/-- The height in the block of the point at the parameter `v`. -/
def kappaHeight (v : I) (p : S) : I :=
  ⟨(1 - v) * (H.w p : ℝ) / 2, by
    constructor <;> nlinarith [v.2.1, v.2.2, (H.w p).2.1, (H.w p).2.2]⟩

/-- The slab over `S`. -/
def rho (c : I × S) : I × F := H.placeS (H.rhoHeight c.1 c.2, c.2)

/-- The block over `S`, pinched over `M`. -/
def kappa (c : I × S) : I × F := H.placeS (H.kappaHeight c.1 c.2, c.2)

/-- The slab over `T`. -/
def tee (c : I × T) : I × F := H.placeT c

theorem continuous_rho : Continuous H.rho := by
  have := H.continuous_w
  refine H.continuous_placeS.comp ((Continuous.subtype_mk ?_ _).prodMk continuous_snd)
  fun_prop

theorem continuous_kappa : Continuous H.kappa := by
  have := H.continuous_w
  refine H.continuous_placeS.comp ((Continuous.subtype_mk ?_ _).prodMk continuous_snd)
  fun_prop

theorem continuous_tee : Continuous H.tee := H.continuous_placeT

theorem injective_tee : Injective H.tee := H.injective_placeT

theorem injective_rho : Injective H.rho := by
  rintro ⟨t, p⟩ ⟨t', p'⟩ h
  obtain ⟨h, rfl⟩ := Prod.ext_iff.1 (H.injective_placeS h)
  have h' : (1 - (t : ℝ)) + (t : ℝ) * (H.w p : ℝ) / 2 = (1 - t') + (t' : ℝ) * (H.w p : ℝ) / 2 :=
    congrArg Subtype.val h
  have : ((t : ℝ) - t') * ((H.w p : ℝ) / 2 - 1) = 0 := by linear_combination h'
  rcases mul_eq_zero.1 this with h0 | h0
  · rw [Subtype.ext (sub_eq_zero.1 h0)]
  · linarith [(H.w p).2.2]

/-- The block is pinched exactly over `M`. -/
theorem kappa_eq_iff (c c' : I × S) :
    H.kappa c = H.kappa c' ↔ c = c' ∨ ∃ x, c.2 = H.eM (0, x) ∧ c'.2 = H.eM (0, x) := by
  obtain ⟨v, p⟩ := c
  obtain ⟨v', p'⟩ := c'
  constructor
  · intro h
    obtain ⟨h, rfl⟩ := Prod.ext_iff.1 (H.injective_placeS h)
    have h' : (1 - (v : ℝ)) * (H.w p : ℝ) / 2 = (1 - v') * (H.w p : ℝ) / 2 :=
      congrArg Subtype.val h
    have : ((v : ℝ) - v') * (H.w p : ℝ) = 0 := by linear_combination (-2) * h'
    rcases mul_eq_zero.1 this with h0 | h0
    · exact .inl (by rw [Subtype.ext (sub_eq_zero.1 h0)])
    · obtain ⟨x, hx⟩ := (H.w_eq_zero_iff p).1 (Subtype.ext h0)
      exact .inr ⟨x, hx, hx⟩
  · rintro (h | ⟨x, hp, hp'⟩)
    · rw [h]
    · have hw : H.w (H.eM (0, x)) = 0 := (H.w_eq_zero_iff _).2 ⟨x, rfl⟩
      obtain rfl : p = H.eM (0, x) := hp
      obtain rfl : p' = H.eM (0, x) := hp'
      show H.placeS _ = H.placeS _
      congr 2
      exact Subtype.ext (by simp [kappaHeight, hw])

/-- The block meets the slab over `S` in the upper end of the block. -/
theorem kappa_eq_rho_iff (c c' : I × S) :
    H.kappa c = H.rho c' ↔
      c.2 = c'.2 ∧ c'.1 = 1 ∧ (c.1 = 0 ∨ ∃ x, c.2 = H.eM (0, x)) := by
  obtain ⟨v, p⟩ := c
  obtain ⟨t, p'⟩ := c'
  constructor
  · intro h
    obtain ⟨h, rfl⟩ := Prod.ext_iff.1 (H.injective_placeS h)
    have h' : (1 - (v : ℝ)) * (H.w p : ℝ) / 2 = (1 - t) + (t : ℝ) * (H.w p : ℝ) / 2 :=
      congrArg Subtype.val h
    have h0 : (1 - (t : ℝ)) * (1 - (H.w p : ℝ) / 2) + (v : ℝ) * (H.w p : ℝ) / 2 = 0 := by
      linear_combination (-1) * h'
    have h1 : 0 ≤ (1 - (t : ℝ)) * (1 - (H.w p : ℝ) / 2) :=
      mul_nonneg (by linarith [t.2.2]) (by linarith [(H.w p).2.2])
    have h2 : 0 ≤ (v : ℝ) * (H.w p : ℝ) := mul_nonneg v.2.1 (H.w p).2.1
    refine ⟨rfl, Subtype.ext ?_, ?_⟩
    · have : (1 - (t : ℝ)) * (1 - (H.w p : ℝ) / 2) = 0 := by linarith
      rcases mul_eq_zero.1 this with h3 | h3
      · show (t : ℝ) = 1
        linarith
      · linarith [(H.w p).2.2]
    · have : (v : ℝ) * (H.w p : ℝ) = 0 := by linarith
      rcases mul_eq_zero.1 this with h3 | h3
      · exact .inl (Subtype.ext h3)
      · exact .inr ((H.w_eq_zero_iff p).1 (Subtype.ext h3))
  · rintro ⟨hp, ht, h⟩
    obtain rfl : p = p' := hp
    obtain rfl : t = 1 := ht
    show H.placeS _ = H.placeS _
    congr 2
    rcases h with h | h
    · obtain rfl : v = 0 := h
      exact Subtype.ext (by simp [kappaHeight, rhoHeight])
    · exact Subtype.ext (by simp [kappaHeight, rhoHeight, (H.w_eq_zero_iff p).2 h])

/-- The slab over `T` is glued to the last quarters of the segments of the block over `A`. -/
theorem kappa_eq_tee_iff (c : I × S) (d : I × T) :
    H.kappa c = H.tee d ↔
      ∃ a, c.2 = H.eA (0, a) ∧ d.2 = H.endA a ∧ 4 * (1 - (c.1 : ℝ)) = d.1 := by
  refine (H.placeS_eq_placeT_iff _ _ _ _).trans (exists_congr fun a => ?_)
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, ?_⟩ <;>
    simp only [kappaHeight, h1, H.w_endA, Icc.coe_one] at h3 ⊢ <;> linarith

/-- The two slabs do not meet. -/
theorem rho_ne_tee (c : I × S) (d : I × T) : H.rho c ≠ H.tee d := fun h => by
  obtain ⟨a, h1, -, h3⟩ := (H.placeS_eq_placeT_iff _ _ _ _).1 h
  simp only [rhoHeight, h1, H.w_endA, Icc.coe_one] at h3
  linarith [c.1.2.2, d.1.2.2]

/-- The three maps cover. -/
theorem cover : range H.rho ∪ range H.kappa ∪ range H.tee = univ := eq_univ_of_forall fun z => by
  rcases (H.cover_place.symm ▸ mem_univ z : z ∈ range H.placeS ∪ range H.placeT) with
    ⟨⟨h, p⟩, rfl⟩ | ⟨q, rfl⟩
  · have hh := h.2
    have hw := (H.w p).2
    rcases le_total (h : ℝ) ((H.w p : ℝ) / 2) with hle | hle
    · rcases hw.1.eq_or_lt with h0 | h0
      · refine .inl (.inr ⟨(0, p), congrArg H.placeS (Prod.ext (Subtype.ext ?_) rfl)⟩)
        show (1 - ((0 : I) : ℝ)) * (H.w p : ℝ) / 2 = h
        rw [← h0]
        linarith [hh.1]
      · have hs : 1 - 2 * (h : ℝ) / (H.w p : ℝ) ∈ I := by
          have h2 : 2 * (h : ℝ) / (H.w p : ℝ) ≤ 1 := (div_le_one h0).2 (by linarith)
          have h3 : 0 ≤ 2 * (h : ℝ) / (H.w p : ℝ) := div_nonneg (by linarith [hh.1]) hw.1
          constructor <;> linarith
        refine .inl (.inr ⟨(⟨_, hs⟩, p), congrArg H.placeS (Prod.ext (Subtype.ext ?_) rfl)⟩)
        show (1 - (1 - 2 * (h : ℝ) / (H.w p : ℝ))) * (H.w p : ℝ) / 2 = h
        rw [sub_sub_cancel, div_mul_cancel₀ _ h0.ne']
        ring
    · have hd : 0 < 1 - (H.w p : ℝ) / 2 := by linarith [hw.2]
      have ht : (1 - (h : ℝ)) / (1 - (H.w p : ℝ) / 2) ∈ I :=
        ⟨div_nonneg (by linarith [hh.2]) hd.le, (div_le_one hd).2 (by linarith)⟩
      refine .inl (.inl ⟨(⟨_, ht⟩, p), congrArg H.placeS (Prod.ext (Subtype.ext ?_) rfl)⟩)
      show 1 - (1 - (h : ℝ)) / (1 - (H.w p : ℝ) / 2) +
        (1 - (h : ℝ)) / (1 - (H.w p : ℝ) / 2) * (H.w p : ℝ) / 2 = h
      have hd' : (2 : ℝ) - (H.w p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
  · exact .inr ⟨q, rfl⟩

/-! ### The level zero -/

/-- The folded point of height `r` over a point of `M`. -/
def wallM (r : I) (x : M) : F := H.iS (H.eM (foldPos r, x))

/-- The folded point of height `r` over a point of `N`. -/
def wallN (r : I) (y : N) : F := H.iT (H.eN (foldPos r, y))

open Classical in
/-- The squeezed point of the bottom. -/
def squeeze (z : F) : F :=
  if h : z ∈ range H.iS then H.iS (H.bendS (0, h.choose)).2
  else if h' : z ∈ range H.iT then H.iT (H.bendT (0, h'.choose)).2 else z

theorem bendS_zero (p : S) : (H.bendS (0, p)).1 = 0 := by
  by_cases hM : p ∈ lowPart H.eM
  · obtain ⟨⟨τ, x⟩, -, rfl⟩ := hM
    rw [H.bendS_spec.1, foldingSquare_bottom]
  by_cases hA : p ∈ lowPart H.eA
  · obtain ⟨⟨τ, a⟩, -, rfl⟩ := hA
    rw [H.bendS_spec.2.1, openingSquare_spec.2.1]
  · rw [H.bendS_spec.2.2 0 p hM hA]

theorem bendT_zero (q : T) : (H.bendT (0, q)).1 = 0 := by
  by_cases hN : q ∈ lowPart H.eN
  · obtain ⟨⟨τ, y⟩, -, rfl⟩ := hN
    rw [H.bendT_spec.1, foldingSquare_bottom]
  · rw [H.bendT_spec.2 0 q hN]

theorem squeeze_iS (p : S) : H.squeeze (H.iS p) = H.iS (H.bendS (0, p)).2 := by
  rw [squeeze, dif_pos (mem_range_self p)]
  congr
  exact H.injective_iS (mem_range_self p : H.iS p ∈ range H.iS).choose_spec

theorem squeeze_iT (q : T) : H.squeeze (H.iT q) = H.iT (H.bendT (0, q)).2 := by
  by_cases h : H.iT q ∈ range H.iS
  · obtain ⟨p, hp⟩ := h
    obtain ⟨a, rfl, rfl⟩ := (H.iS_eq_iT_iff p q).1 hp
    rw [← hp, squeeze_iS, H.bendS_spec.2.1, openingSquare_spec.2.1, bendT_endA]
    exact hp
  · rw [squeeze, dif_neg h, dif_pos (mem_range_self q)]
    congr
    exact H.injective_iT (mem_range_self q : H.iT q ∈ range H.iT).choose_spec

theorem placeS_zero (p : S) : H.placeS (0, p) = (0, H.squeeze (H.iS p)) :=
  Prod.ext (H.bendS_zero p) (H.squeeze_iS p).symm

theorem placeT_zero (q : T) : H.placeT (0, q) = (0, H.squeeze (H.iT q)) :=
  Prod.ext (H.bendT_zero q) (H.squeeze_iT q).symm

theorem placeS_wall (r : I) (x : M) : H.placeS (r, H.eM (0, x)) = (0, H.wallM r x) := by
  simp only [placeS, H.bendS_spec.1, foldingSquare_end, Prod.map, id, wallM]

theorem placeT_wall (r : I) (y : N) : H.placeT (r, H.eN (0, y)) = (0, H.wallN r y) := by
  simp only [placeT, H.bendT_spec.1, foldingSquare_end, Prod.map, id, wallN]

theorem placeS_fst_eq_zero {t : I} {p : S} (h : (H.placeS (t, p)).1 = 0) :
    t = 0 ∨ ∃ x, p = H.eM (0, x) := by
  replace h : (H.bendS (t, p)).1 = 0 := h
  by_cases hM : p ∈ lowPart H.eM
  · obtain ⟨⟨τ, x⟩, -, rfl⟩ := hM
    rw [H.bendS_spec.1] at h
    rcases foldingSquare_fst_eq_zero h with ht | hτ
    · exact .inl ht
    · exact .inr ⟨x, by rw [show τ = 0 from hτ]⟩
  by_cases hA : p ∈ lowPart H.eA
  · obtain ⟨⟨τ, a⟩, -, rfl⟩ := hA
    rw [H.bendS_spec.2.1] at h
    exact .inl (openingSquare_fst_eq_zero h :)
  · rw [H.bendS_spec.2.2 t p hM hA] at h
    exact .inl h

theorem placeT_fst_eq_zero {t : I} {q : T} (h : (H.placeT (t, q)).1 = 0) :
    t = 0 ∨ ∃ y, q = H.eN (0, y) := by
  replace h : (H.bendT (t, q)).1 = 0 := h
  by_cases hN : q ∈ lowPart H.eN
  · obtain ⟨⟨τ, y⟩, -, rfl⟩ := hN
    rw [H.bendT_spec.1] at h
    rcases foldingSquare_fst_eq_zero h with ht | hτ
    · exact .inl ht
    · exact .inr ⟨y, by rw [show τ = 0 from hτ]⟩
  · rw [H.bendT_spec.2 t q hN] at h
    exact .inl h

/-- The level zero of the slab over `S`: the segments over `M`. -/
theorem rho_fst_eq_zero {t : I} {p : S} (h : (H.rho (t, p)).1 = 0) :
    ∃ x, p = H.eM (0, x) := by
  rcases H.placeS_fst_eq_zero h with h0 | h0
  · refine (H.w_eq_zero_iff p).1 (Subtype.ext ?_)
    have h0' : (1 - (t : ℝ)) + (t : ℝ) * (H.w p : ℝ) / 2 = 0 := congrArg Subtype.val h0
    show (H.w p : ℝ) = 0
    have := mul_nonneg t.2.1 (H.w p).2.1
    have ht : (t : ℝ) = 1 := by linarith [t.2.2]
    rw [ht] at h0'
    linarith
  · exact h0

theorem rho_eM (t : I) (x : M) : H.rho (t, H.eM (0, x)) = (0, H.wallM (unitInterval.symm t) x) := by
  show H.placeS (H.rhoHeight t (H.eM (0, x)), H.eM (0, x)) = _
  rw [show H.rhoHeight t (H.eM (0, x)) = unitInterval.symm t from
    Subtype.ext (by simp [rhoHeight, (H.w_eq_zero_iff _).2 ⟨x, rfl⟩])]
  exact H.placeS_wall _ _

/-- The level zero of the block: its bottom. -/
theorem kappa_fst_eq_zero {v : I} {p : S} (h : (H.kappa (v, p)).1 = 0) :
    v = 1 ∨ ∃ x, p = H.eM (0, x) := by
  rcases H.placeS_fst_eq_zero h with h0 | h0
  · have h0' : (1 - (v : ℝ)) * (H.w p : ℝ) / 2 = 0 := congrArg Subtype.val h0
    have h1 : (1 - (v : ℝ)) * (H.w p : ℝ) = 0 := by linarith
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact .inl (Subtype.ext (by show (v : ℝ) = 1; linarith))
    · exact .inr ((H.w_eq_zero_iff p).1 (Subtype.ext h2))
  · exact .inr h0

theorem kappa_bottom {v : I} {p : S} (h : v = 1 ∨ ∃ x, p = H.eM (0, x)) :
    H.kappa (v, p) = (0, H.squeeze (H.iS p)) := by
  show H.placeS (H.kappaHeight v p, p) = _
  rw [show H.kappaHeight v p = 0 from ?_, H.placeS_zero]
  rcases h with rfl | h
  · exact Subtype.ext (by simp [kappaHeight])
  · exact Subtype.ext (by simp [kappaHeight, (H.w_eq_zero_iff p).2 h])

/-- The level zero of the slab over `T`: its bottom and the segments over `N`. -/
theorem tee_fst_eq_zero {t : I} {q : T} (h : (H.tee (t, q)).1 = 0) :
    t = 0 ∨ ∃ y, q = H.eN (0, y) :=
  H.placeT_fst_eq_zero h

theorem tee_bottom (q : T) : H.tee (0, q) = (0, H.squeeze (H.iT q)) := H.placeT_zero q

theorem tee_eN (t : I) (y : N) : H.tee (t, H.eN (0, y)) = (0, H.wallN t y) := H.placeT_wall t y

/-- Squeezing fixes the points outside the two outer collars. -/
theorem squeeze_eq_self {z : F} (hM : z ∉ H.iS '' lowPart H.eM) (hN : z ∉ H.iT '' lowPart H.eN) :
    H.squeeze z = z := by
  rcases (H.cover_F.symm ▸ mem_univ z : z ∈ range H.iS ∪ range H.iT) with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · have hM' : p ∉ lowPart H.eM := fun h => hM (mem_image_of_mem _ h)
    rw [squeeze_iS]
    by_cases hA : p ∈ lowPart H.eA
    · obtain ⟨⟨τ, a⟩, -, rfl⟩ := hA
      rw [H.bendS_spec.2.1, openingSquare_spec.2.1]
    · rw [H.bendS_spec.2.2 0 p hM' hA]
  · rw [squeeze_iT, H.bendT_spec.2 0 q fun h => hN (mem_image_of_mem _ h)]

/-- The squeezed bottom meets the folded segments over `M` only at their feet. -/
theorem squeeze_eq_wallM {z : F} {r : I} {x : M} (h : H.squeeze z = H.wallM r x) :
    r = 0 ∧ z = H.iS (H.eM (0, x)) := by
  have e : H.squeeze (H.iS (H.eM (0, x))) = H.wallM 0 x :=
    congrArg Prod.snd ((H.placeS_zero _).symm.trans (H.placeS_wall 0 x))
  rcases (H.cover_F.symm ▸ mem_univ z : z ∈ range H.iS ∪ range H.iT) with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · obtain ⟨h0, rfl⟩ := Prod.ext_iff.1 (H.injective_placeS
      ((H.placeS_zero p).trans ((congrArg _ h).trans (H.placeS_wall r x).symm)))
    exact ⟨h0.symm, rfl⟩
  · obtain ⟨a, hp, -, -⟩ := (H.placeS_eq_placeT_iff r 0 (H.eM (0, x)) q).1
      ((H.placeS_wall r x).trans ((congrArg _ h.symm).trans (H.placeT_zero q).symm))
    exact (H.eM_ne_eA _ _ hp).elim

theorem squeeze_eq_wallN {z : F} {r : I} {y : N} (h : H.squeeze z = H.wallN r y) :
    r = 0 ∧ z = H.iT (H.eN (0, y)) := by
  rcases (H.cover_F.symm ▸ mem_univ z : z ∈ range H.iS ∪ range H.iT) with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · obtain ⟨a, -, hq, -⟩ := (H.placeS_eq_placeT_iff 0 r p (H.eN (0, y))).1
      ((H.placeS_zero p).trans ((congrArg _ h).trans (H.placeT_wall r y).symm))
    exact (H.eN_ne_endA _ _ hq).elim
  · obtain ⟨h0, rfl⟩ := Prod.ext_iff.1 (H.injective_placeT
      ((H.placeT_zero q).trans ((congrArg _ h).trans (H.placeT_wall r y).symm)))
    exact ⟨h0.symm, rfl⟩

theorem wallM_ne_wallN (r r' : I) (x : M) (y : N) : H.wallM r x ≠ H.wallN r' y := fun h => by
  obtain ⟨a, hp, -, -⟩ := (H.placeS_eq_placeT_iff r r' (H.eM (0, x)) (H.eN (0, y))).1
    ((H.placeS_wall r x).trans ((congrArg _ h).trans (H.placeT_wall r' y).symm))
  exact H.eM_ne_eA _ _ hp

theorem wallM_inj {r r' : I} {x x' : M} (h : H.wallM r x = H.wallM r' x') : r = r' ∧ x = x' := by
  obtain ⟨h0, hx⟩ := Prod.ext_iff.1 (H.injective_placeS
    ((H.placeS_wall r x).trans ((congrArg _ h).trans (H.placeS_wall r' x').symm)))
  exact ⟨h0, congrArg Prod.snd (H.injective_eM hx)⟩

theorem wallN_inj {r r' : I} {y y' : N} (h : H.wallN r y = H.wallN r' y') : r = r' ∧ y = y' := by
  obtain ⟨h0, hx⟩ := Prod.ext_iff.1 (H.injective_placeT
    ((H.placeT_wall r y).trans ((congrArg _ h).trans (H.placeT_wall r' y').symm)))
  exact ⟨h0, congrArg Prod.snd (H.injective_eN hx)⟩

/-! ### The outer edge and the lines of the collars -/

/-- A point of the outer edge: at the height one or over an outer end. -/
def IsEdge (z : I × F) : Prop :=
  z.1 = 1 ∨ (∃ x, z.2 = H.iS (H.eM (0, x))) ∨ ∃ y, z.2 = H.iT (H.eN (0, y))

theorem isEdge_placeS_one (p : S) : H.IsEdge (H.placeS (1, p)) := by
  by_cases hM : p ∈ lowPart H.eM
  · obtain ⟨⟨τ, x⟩, -, rfl⟩ := hM
    rcases foldingSquare_spec.2.2.2 τ with h | h
    · exact .inr (.inl ⟨x, by simp only [placeS, H.bendS_spec.1, Prod.map, h]⟩)
    · exact .inl (by simp only [placeS, H.bendS_spec.1, Prod.map, h, id])
  by_cases hA : p ∈ lowPart H.eA
  · obtain ⟨⟨τ, a⟩, -, rfl⟩ := hA
    exact .inl (by simp only [placeS, H.bendS_spec.2.1, Prod.map, openingSquare_spec.2.2.2.2.2, id])
  · exact .inl (by simp only [placeS, H.bendS_spec.2.2 1 p hM hA, Prod.map, id])

/-- The upper end of the slab over `S` is on the edge. -/
theorem isEdge_rho_zero (p : S) : H.IsEdge (H.rho (0, p)) := by
  show H.IsEdge (H.placeS (H.rhoHeight 0 p, p))
  rw [show H.rhoHeight 0 p = 1 from Subtype.ext (by simp [rhoHeight])]
  exact H.isEdge_placeS_one p

/-- The slab over `S` is on the edge over `A`. -/
theorem isEdge_rho_eA (t : I) (a : A) : H.IsEdge (H.rho (t, H.eA (0, a))) := by
  refine .inl ?_
  simp only [rho, placeS, H.bendS_spec.2.1, Prod.map, id]
  refine openingSquare_spec.2.2.2.1 _ ?_
  simp only [rhoHeight, H.w_endA, Icc.coe_one]
  linarith [t.2.2]

/-- The first three quarters of the segments of the block over `A` are on the edge. -/
theorem isEdge_kappa_eA (v : I) (a : A) (hv : (v : ℝ) ≤ 3 / 4) :
    H.IsEdge (H.kappa (v, H.eA (0, a))) := by
  refine .inl ?_
  simp only [kappa, placeS, H.bendS_spec.2.1, Prod.map, id]
  refine openingSquare_spec.2.2.2.1 _ ?_
  simp only [kappaHeight, H.w_endA, Icc.coe_one]
  linarith

/-- The upper end of the slab over `T` is on the edge. -/
theorem isEdge_tee_one (q : T) : H.IsEdge (H.tee (1, q)) := by
  by_cases hN : q ∈ lowPart H.eN
  · obtain ⟨⟨τ, y⟩, -, rfl⟩ := hN
    rcases foldingSquare_spec.2.2.2 τ with h | h
    · exact .inr (.inr ⟨y, by simp only [tee, placeT, H.bendT_spec.1, Prod.map, h]⟩)
    · exact .inl (by simp only [tee, placeT, H.bendT_spec.1, Prod.map, h, id])
  · exact .inl (by simp only [tee, placeT, H.bendT_spec.2 1 q hN, Prod.map, id])

/-- A set of points of `F` which is a union of lines of the three collars inside them. -/
def IsLineSet (Z : Set F) : Prop :=
  (∀ τ x, H.iS (H.eM (τ, x)) ∈ Z ↔ H.iS (H.eM (0, x)) ∈ Z) ∧
    (∀ τ a, H.iS (H.eA (τ, a)) ∈ Z ↔ H.iS (H.eA (0, a)) ∈ Z) ∧
    ∀ τ y, H.iT (H.eN (τ, y)) ∈ Z ↔ H.iT (H.eN (0, y)) ∈ Z

/-- Bending keeps every point on its line. -/
theorem placeS_mem_iff {Z : Set F} (hZ : H.IsLineSet Z) (t : I) (p : S) :
    (H.placeS (t, p)).2 ∈ Z ↔ H.iS p ∈ Z := by
  by_cases hM : p ∈ lowPart H.eM
  · obtain ⟨⟨τ, x⟩, -, rfl⟩ := hM
    simp only [placeS, H.bendS_spec.1, Prod.map]
    rw [hZ.1, hZ.1 τ]
  by_cases hA : p ∈ lowPart H.eA
  · obtain ⟨⟨τ, a⟩, -, rfl⟩ := hA
    simp only [placeS, H.bendS_spec.2.1, Prod.map]
    rw [hZ.2.1, hZ.2.1 τ]
  · simp only [placeS, H.bendS_spec.2.2 t p hM hA, Prod.map]

/-- Bending keeps every point on its line. -/
theorem placeT_mem_iff {Z : Set F} (hZ : H.IsLineSet Z) (t : I) (q : T) :
    (H.placeT (t, q)).2 ∈ Z ↔ H.iT q ∈ Z := by
  by_cases hN : q ∈ lowPart H.eN
  · obtain ⟨⟨τ, y⟩, -, rfl⟩ := hN
    simp only [placeT, H.bendT_spec.1, Prod.map]
    rw [hZ.2.2, hZ.2.2 τ]
  · simp only [placeT, H.bendT_spec.2 t q hN, Prod.map]

end SlabHalf

end BordismPresentation.Rigidity
