/-
How the tiles of the model of a mate meet.
-/
import Canon.Lemmas.BordismPresentation.Model.Rigidity.MateData

/-!
# The seams of the model of a mate

In the product model of a mate the two halves meet only at the middle level, where the squeezed
bottoms are matched by the middle homeomorphism and the folded segments over the outer ends by
their heights.  So each tile meets the others only where the composite of the mate glues them.

## Main definitions

* `BordismPresentation.Rigidity.middleIncl`: `f` followed by `g` inside the middle level of the
  composite.

## Main results

* `MateData.c_squeeze`, `c_wallM`, `c_wallN`: the middle level.
* `MateData.injective_slabBelow`, `injective_slabAbove`: the slabs are embedded.
* `MateData.slabBelow_eq_foldTile_iff`, `cofoldTile_eq_slabAbove_iff`: the seams of the two
  horizontal composites.
* `MateData.exists_cut_eq`: the two composites meet only along the middle level.
-/

open scoped Manifold ContDiff unitInterval
open Set Function BordismB
open Manifold (halfLineMk halfLineCoord)
open BordismPresentation.Fold (downArm highArm)

noncomputable section

namespace BordismPresentation.Rigidity

variable {m : ℕ} {M A N : ClosedOrientedManifold m}

/-- The middle part `f` followed by `g` of `R` followed by `f`, then `g` and `g'`. -/
def middleIncl (R : BordismB A M) (f : BordismB M A) (g : BordismB A N) (g' : BordismB N A) :
    (glue f g).carrier → (glue (glue R f) (glue g g')).carrier :=
  (isGluing_glueL_glueR f g).desc (fun p => glueL (glue R f) (glue g g') (glueR R f p))
    fun q => glueR (glue R f) (glue g g') (glueL g g' q)

theorem middleIncl_glueL (R : BordismB A M) (f : BordismB M A) (g : BordismB A N)
    (g' : BordismB N A) (p : f.carrier) :
    middleIncl R f g g' (glueL f g p) = glueL (glue R f) (glue g g') (glueR R f p) :=
  (isGluing_glueL_glueR f g).desc_left _ _ p

theorem middleIncl_glueR (R : BordismB A M) (f : BordismB M A) (g : BordismB A N)
    (g' : BordismB N A) (q : g.carrier) :
    middleIncl R f g g' (glueR f g q) = glueR (glue R f) (glue g g') (glueL g g' q) :=
  (isGluing_glueL_glueR f g).desc_right
    (f₁ := fun p => glueL (glue R f) (glue g g') (glueR R f p))
    (f₂ := fun q => glueR (glue R f) (glue g g') (glueL g g' q))
    (fun a => (isGluing_glueL_glueR (glue R f) (glue g g')).seam a) q

variable {R : BordismB A M} {f f' : BordismB M A} {g : BordismB A N} {g' : BordismB N A}

namespace MateData

variable (D : MateData R f f' g g')

theorem injective_up : Injective (up : I × (glue f g).carrier → _) := fun z z' h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have h1' : (1 + (z.1 : ℝ)) / 2 = (1 + z'.1) / 2 := congrArg Subtype.val h1
  exact Prod.ext (Subtype.ext (by linarith)) h2

theorem injective_down : Injective D.down := fun z z' h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have h1' : (1 - (z.1 : ℝ)) / 2 = (1 - z'.1) / 2 := congrArg Subtype.val h1
  exact Prod.ext (Subtype.ext (by linarith)) (D.c.injective h2)

/-- The two halves meet at the middle level. -/
theorem up_eq_down {z : I × (glue f g).carrier} {z' : I × (glue f' g).carrier}
    (h : up z = D.down z') : z.1 = 0 ∧ z'.1 = 0 ∧ z.2 = D.c z'.2 := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have h1' : (1 + (z.1 : ℝ)) / 2 = (1 - z'.1) / 2 := congrArg Subtype.val h1
  exact ⟨Subtype.ext (by show (z.1 : ℝ) = 0; linarith [z.1.2.1, z'.1.2.1]),
    Subtype.ext (by show (z'.1 : ℝ) = 0; linarith [z.1.2.1, z'.1.2.1]), h2⟩

theorem up_zero (w : (glue f g).carrier) (z : (glue f' g).carrier) (h : w = D.c z) :
    up (0, w) = D.down (0, z) :=
  Prod.ext (Subtype.ext (by simp [up, down])) h

theorem coord_le (τ : I) : halfLineCoord (halfLineMk (D.δ * τ)) ≤ D.δ :=
  (coord_colScaled D.δ_pos τ).trans_le (mul_le_of_le_one_right D.δ_pos.le τ.2.2)

theorem c_eM (τ : I) (x : M.carrier) :
    D.c (D.lowerHalfData.iT (D.lowerHalfData.eN (τ, x))) =
      D.upperHalfData.iS (D.upperHalfData.eM (τ, x)) :=
  D.c_inCollar _ x (D.coord_le τ)

theorem c_eN (τ : I) (y : N.carrier) :
    D.c (D.lowerHalfData.iS (D.lowerHalfData.eM (τ, y))) =
      D.upperHalfData.iT (D.upperHalfData.eN (τ, y)) :=
  D.c_outCollar _ y (D.coord_le τ)

theorem c_wallN (r : I) (x : M.carrier) :
    D.c (D.lowerHalfData.wallN r x) = D.upperHalfData.wallM r x := D.c_eM _ x

theorem c_wallM (r : I) (y : N.carrier) :
    D.c (D.lowerHalfData.wallM r y) = D.upperHalfData.wallN r y := D.c_eN _ y

/-- The middle homeomorphism carries the squeezed bottom to the squeezed bottom. -/
theorem c_squeeze (z : (glue f' g).carrier) :
    D.c (D.lowerHalfData.squeeze z) = D.upperHalfData.squeeze (D.c z) := by
  set U := D.upperHalfData
  set L := D.lowerHalfData
  by_cases hM : z ∈ L.iT '' lowPart L.eN
  · obtain ⟨_, ⟨⟨τ, x⟩, -, rfl⟩, rfl⟩ := hM
    rw [L.squeeze_iT, L.bendT_spec.1, foldingSquare_bottom, D.c_eM, D.c_eM, U.squeeze_iS,
      U.bendS_spec.1, foldingSquare_bottom]
  by_cases hN : z ∈ L.iS '' lowPart L.eM
  · obtain ⟨_, ⟨⟨τ, y⟩, -, rfl⟩, rfl⟩ := hN
    rw [L.squeeze_iS, L.bendS_spec.1, foldingSquare_bottom, D.c_eN, D.c_eN, U.squeeze_iT,
      U.bendT_spec.1, foldingSquare_bottom]
  have hM' : D.c z ∉ U.iS '' lowPart U.eM := by
    rintro ⟨_, ⟨⟨τ, x⟩, hτ, rfl⟩, he⟩
    rw [← D.c_eM] at he
    exact hM ⟨_, ⟨(τ, x), hτ, rfl⟩, D.c.injective he⟩
  have hN' : D.c z ∉ U.iT '' lowPart U.eN := by
    rintro ⟨_, ⟨⟨τ, y⟩, hτ, rfl⟩, he⟩
    rw [← D.c_eN] at he
    exact hN ⟨_, ⟨(τ, y), hτ, rfl⟩, D.c.injective he⟩
  rw [L.squeeze_eq_self hN hM, U.squeeze_eq_self hM' hN']

/-- The fold tile is a point of the bottom of the lower half where it meets the middle level. -/
theorem foldTile_zero {v : I} {p : g.carrier}
    (h : (D.lowerHalfData.kappa (unitInterval.symm v, p)).1 = 0) :
    D.foldTile (v, p) = D.down (0, D.lowerHalfData.squeeze (glueR f' g p)) :=
  congrArg D.down (D.lowerHalfData.kappa_bottom (D.lowerHalfData.kappa_fst_eq_zero h))

/-- The cofold tile is a point of the bottom of the upper half where it meets the middle level. -/
theorem cofoldTile_zero {v : I} {p : f.carrier} (h : (D.upperHalfData.kappa (v, p)).1 = 0) :
    D.cofoldTile (v, p) = up (0, D.upperHalfData.squeeze (glueL f g p)) :=
  congrArg up (D.upperHalfData.kappa_bottom (D.upperHalfData.kappa_fst_eq_zero h))

/-- A point of the slab over `R` at the middle level is folded. -/
theorem slabR_zero {t : I} {p : f.carrier} (h : (D.upperHalfData.rho (t, p)).1 = 0) :
    ∃ x, p = f.inCollar (halfLineMk 0, x) ∧
      D.upperHalfData.rho (t, p) = (0, D.upperHalfData.wallM (unitInterval.symm t) x) := by
  obtain ⟨x, rfl⟩ := D.upperHalfData.rho_fst_eq_zero h
  exact ⟨x, colScaled_zero _ _ _, D.upperHalfData.rho_eM t x⟩

/-- A point of the slab over `g'` at the middle level is folded. -/
theorem slabG'_zero {t : I} {p : g.carrier}
    (h : (D.lowerHalfData.rho (unitInterval.symm t, p)).1 = 0) :
    ∃ y, p = g.outCollar (halfLineMk 0, y) ∧ D.down (D.lowerHalfData.rho (unitInterval.symm t, p)) =
      D.down (0, D.lowerHalfData.wallM t y) := by
  obtain ⟨y, rfl⟩ := D.lowerHalfData.rho_fst_eq_zero h
  exact ⟨y, colScaled_zero _ _ _, by rw [D.lowerHalfData.rho_eM, unitInterval.symm_symm]⟩

/-- The slab over `R` and `f'` is embedded. -/
theorem injective_slabBelow : Injective D.slabBelow := by
  rintro ⟨t, x⟩ ⟨t', x'⟩ h
  have mixed : ∀ (t t' : I) (x : R.carrier) (q : f'.carrier),
      up (D.upperHalfData.rho (t, D.r.symm x)) =
        D.down (D.lowerHalfData.tee (unitInterval.symm t', q)) →
      (t, glueL R f' x) = (t', glueR R f' q) := by
    intro t t' x q h
    obtain ⟨h0, h0', hc⟩ := D.up_eq_down h
    obtain ⟨y, hp, hy⟩ := D.slabR_zero h0
    rw [congrArg Prod.snd hy] at hc
    have key : t = t' ∧ q = f'.inCollar (halfLineMk 0, y) := by
      rcases D.lowerHalfData.tee_fst_eq_zero h0' with ht | ⟨x', rfl⟩
      · rw [ht, D.lowerHalfData.tee_bottom, D.c_squeeze] at hc
        obtain ⟨hr, hz⟩ := D.upperHalfData.squeeze_eq_wallM hc.symm
        refine ⟨unitInterval.symm_bijective.injective (hr.trans ht.symm), ?_⟩
        refine (isGluing_glueL_glueR f' g).injective_left (D.c.injective (hz.trans ?_))
        refine ((D.c_inCollar _ y ?_).trans ?_).symm
        · simpa using D.δ_pos.le
        · exact congrArg (glueL f g) (colScaled_zero _ _ _).symm
      · rw [D.lowerHalfData.tee_eN, D.c_wallN] at hc
        obtain ⟨hr, rfl⟩ := D.upperHalfData.wallM_inj hc
        exact ⟨unitInterval.symm_bijective.injective hr, colScaled_zero _ _ _⟩
    obtain ⟨rfl, rfl⟩ := key
    refine Prod.ext rfl ?_
    show glueL R f' x = _
    rw [← D.r.apply_symm_apply x, hp, D.r_inCollar]
    exact (isGluing_glueL_glueR R f').seam y
  rcases glue_cases R f' x with ⟨x, rfl⟩ | ⟨q, rfl⟩ <;>
    rcases glue_cases R f' x' with ⟨x', rfl⟩ | ⟨q', rfl⟩ <;>
    simp only [slabBelow_glueL, slabBelow_glueR] at h
  · obtain ⟨ht, hx⟩ := Prod.ext_iff.1 (D.upperHalfData.injective_rho (injective_up h))
    exact Prod.ext ht (congrArg (glueL R f') (D.r.symm.injective hx))
  · exact mixed t t' x q' h
  · exact (mixed t' t x' q h.symm).symm
  · obtain ⟨ht, hx⟩ := Prod.ext_iff.1 (D.lowerHalfData.injective_tee (D.injective_down h))
    exact Prod.ext (unitInterval.symm_bijective.injective ht) (congrArg (glueR R f') hx)

/-- The slab over `g` and `g'` is embedded. -/
theorem injective_slabAbove : Injective D.slabAbove := by
  rintro ⟨t, x⟩ ⟨t', x'⟩ h
  have mixed : ∀ (t t' : I) (q : g.carrier) (x : g'.carrier),
      up (D.upperHalfData.tee (t, q)) =
        D.down (D.lowerHalfData.rho (unitInterval.symm t', D.rg.symm x)) →
      (t, glueL g g' q) = (t', glueR g g' x) := by
    intro t t' q x h
    obtain ⟨h0, h0', -⟩ := D.up_eq_down h
    obtain ⟨y, hp, hy⟩ := D.slabG'_zero h0'
    rw [hy] at h
    obtain ⟨-, -, hc⟩ := D.up_eq_down h
    rw [D.c_wallM] at hc
    have key : t = t' ∧ q = g.outCollar (halfLineMk 0, y) := by
      rcases D.upperHalfData.tee_fst_eq_zero h0 with rfl | ⟨y', rfl⟩
      · rw [D.upperHalfData.tee_bottom] at hc
        obtain ⟨hr, hz⟩ := D.upperHalfData.squeeze_eq_wallN hc
        exact ⟨hr.symm, ((isGluing_glueL_glueR f g).injective_right hz).trans
          (colScaled_zero _ _ _)⟩
      · rw [D.upperHalfData.tee_eN] at hc
        obtain ⟨hr, rfl⟩ := D.upperHalfData.wallN_inj hc
        exact ⟨hr, colScaled_zero _ _ _⟩
    obtain ⟨rfl, rfl⟩ := key
    refine Prod.ext rfl ?_
    show _ = glueR g g' x
    rw [← D.rg.apply_symm_apply x, hp, D.rg_outCollar]
    exact (isGluing_glueL_glueR g g').seam y
  rcases glue_cases g g' x with ⟨q, rfl⟩ | ⟨x, rfl⟩ <;>
    rcases glue_cases g g' x' with ⟨q', rfl⟩ | ⟨x', rfl⟩ <;>
    simp only [slabAbove_glueL, slabAbove_glueR] at h
  · obtain ⟨ht, hx⟩ := Prod.ext_iff.1 (D.upperHalfData.injective_tee (injective_up h))
    exact Prod.ext ht (congrArg (glueL g g') hx)
  · exact mixed t t' q x' h
  · exact (mixed t' t q' x h.symm).symm
  · obtain ⟨ht, hx⟩ := Prod.ext_iff.1 (D.lowerHalfData.injective_rho (D.injective_down h))
    exact Prod.ext (unitInterval.symm_bijective.injective ht)
      (congrArg (glueR g g') (D.rg.symm.injective hx))

/-- Tiles of the fold agree only at pinched points. -/
theorem foldTile_eq_iff (z z' : I × g.carrier) :
    D.foldTile z = D.foldTile z' ↔ z = z' ∨
      ∃ y, z.2 = g.outCollar (halfLineMk 0, y) ∧ z'.2 = g.outCollar (halfLineMk 0, y) := by
  refine D.injective_down.eq_iff.trans ((D.lowerHalfData.kappa_eq_iff _ _).trans ?_)
  refine or_congr ?_ (exists_congr fun y => by rw [← colScaled_zero D.δ g.outCollar]; rfl)
  simp [Prod.ext_iff, unitInterval.symm_bijective.injective.eq_iff]

/-- Tiles of the cofold agree only at pinched points. -/
theorem cofoldTile_eq_iff (z z' : I × f.carrier) :
    D.cofoldTile z = D.cofoldTile z' ↔ z = z' ∨
      ∃ x, z.2 = f.inCollar (halfLineMk 0, x) ∧ z'.2 = f.inCollar (halfLineMk 0, x) := by
  refine injective_up.eq_iff.trans ((D.upperHalfData.kappa_eq_iff _ _).trans ?_)
  exact or_congr Iff.rfl (exists_congr fun x => by rw [← colScaled_zero D.δ f.inCollar]; rfl)

/-- The slab over `R` and `f'` meets the fold along the incoming side of the fold. -/
theorem slabBelow_eq_foldTile_iff (t : I) (x : (glue R f').carrier) (v : I) (p : g.carrier) :
    D.slabBelow (t, x) = D.foldTile (v, p) ↔ ∃ a,
      x = (glue R f').outCollar (halfLineMk 0, a) ∧ p = g.inCollar (halfLineMk 0, a) ∧
        v = downArm t := by
  constructor
  · intro h
    rcases glue_cases R f' x with ⟨x, rfl⟩ | ⟨q, rfl⟩
    · rw [slabBelow_glueL] at h
      obtain ⟨h0, h0', -⟩ := D.up_eq_down h
      obtain ⟨y, -, hy⟩ := D.slabR_zero h0
      rw [D.foldTile_zero h0', hy] at h
      obtain ⟨-, -, hc⟩ := D.up_eq_down h
      rw [D.c_squeeze] at hc
      obtain ⟨-, hz⟩ := D.upperHalfData.squeeze_eq_wallM hc.symm
      have e := D.c.injective (hz.trans (D.c_eM 0 y).symm)
      obtain ⟨a, ha, -⟩ := (isGluing_glueL_glueR f' g).eq_iff _ _ |>.1 e.symm
      exact (disjoint_left.1 f'.disjoint_range ⟨_, rfl⟩ ⟨_, ha.symm⟩).elim
    · rw [slabBelow_glueR] at h
      obtain ⟨a, hp, hq, hv⟩ :=
        (D.lowerHalfData.kappa_eq_tee_iff _ _).1 (D.injective_down h).symm
      refine ⟨a, congrArg (glueR R f') hq, hp.trans (colScaled_zero _ _ _), Subtype.ext ?_⟩
      simp [downArm] at hv ⊢
      linarith
  · rintro ⟨a, rfl, rfl, rfl⟩
    show D.slabBelow (t, glueR R f' (f'.outCollar (halfLineMk 0, a))) = _
    rw [slabBelow_glueR]
    refine congrArg D.down ((D.lowerHalfData.kappa_eq_tee_iff _ _).2
      ⟨a, (colScaled_zero _ _ _).symm, rfl, ?_⟩).symm
    simp [downArm]
    ring

/-- The cofold meets the slab over `g` and `g'` along the outgoing side of the cofold. -/
theorem cofoldTile_eq_slabAbove_iff (v : I) (p : f.carrier) (t : I)
    (x : (glue g g').carrier) :
    D.cofoldTile (v, p) = D.slabAbove (t, x) ↔ ∃ a,
      p = f.outCollar (halfLineMk 0, a) ∧ x = (glue g g').inCollar (halfLineMk 0, a) ∧
        v = highArm t := by
  constructor
  · intro h
    rcases glue_cases g g' x with ⟨q, rfl⟩ | ⟨x, rfl⟩
    · rw [slabAbove_glueL] at h
      obtain ⟨a, hp, hq, hv⟩ := (D.upperHalfData.kappa_eq_tee_iff _ _).1 (injective_up h)
      refine ⟨a, hp.trans (colScaled_zero _ _ _), congrArg (glueL g g') hq, Subtype.ext ?_⟩
      simp [highArm] at hv ⊢
      linarith
    · rw [slabAbove_glueR] at h
      obtain ⟨h0, h0', -⟩ := D.up_eq_down h
      obtain ⟨y, -, hy⟩ := D.slabG'_zero h0'
      rw [D.cofoldTile_zero h0, hy] at h
      obtain ⟨-, -, hc⟩ := D.up_eq_down h
      rw [D.c_wallM] at hc
      obtain ⟨-, hz⟩ := D.upperHalfData.squeeze_eq_wallN hc
      obtain ⟨a, -, ha⟩ := (isGluing_glueL_glueR f g).eq_iff _ _ |>.1 hz
      exact (disjoint_left.1 g.disjoint_range ⟨_, ha.symm⟩ ⟨_, rfl⟩).elim
  · rintro ⟨a, rfl, rfl, rfl⟩
    show _ = D.slabAbove (t, glueL g g' (g.inCollar (halfLineMk 0, a)))
    rw [slabAbove_glueL]
    refine congrArg up ((D.upperHalfData.kappa_eq_tee_iff _ _).2
      ⟨a, (colScaled_zero _ _ _).symm, rfl, ?_⟩)
    simp [highArm]
    ring

/-- The map of the middle level `R`, `f'`, `g`, `g'` into the product, on the side of the fold. -/
def cut : (glue (glue R f') (glue g g')).carrier → I × (glue f g).carrier :=
  (isGluing_glueL_glueR (glue R f') (glue g g')).desc (fun x => D.slabBelow (1, x))
    ((isGluing_glueL_glueR g g').desc (fun p => D.foldTile (0, p))
      fun q => D.foldTile (1, D.rg.symm q))

theorem cut_glueL (x : (glue R f').carrier) :
    D.cut (glueL (glue R f') (glue g g') x) = D.slabBelow (1, x) :=
  (isGluing_glueL_glueR _ _).desc_left _ _ x

theorem cut_glueR_glueL (p : g.carrier) :
    D.cut (glueR (glue R f') (glue g g') (glueL g g' p)) = D.foldTile (0, p) := by
  refine ((isGluing_glueL_glueR (glue R f') (glue g g')).desc_right
    (f₁ := fun x => D.slabBelow (1, x)) (fun a => ?_) _).trans
    ((isGluing_glueL_glueR g g').desc_left _ _ p)
  show _ = (isGluing_glueL_glueR g g').desc _ _ (glueL g g' (g.inCollar (halfLineMk 0, a)))
  rw [(isGluing_glueL_glueR g g').desc_left]
  exact (D.slabBelow_eq_foldTile_iff 1 _ 0 _).2 ⟨a, rfl, rfl, Subtype.ext (by simp [downArm])⟩

theorem cut_glueR_glueR (q : g'.carrier) :
    D.cut (glueR (glue R f') (glue g g') (glueR g g' q)) = D.foldTile (1, D.rg.symm q) := by
  refine ((isGluing_glueL_glueR (glue R f') (glue g g')).desc_right
    (f₁ := fun x => D.slabBelow (1, x)) (fun a => ?_) _).trans
    ((isGluing_glueL_glueR g g').desc_right (f₁ := fun p => D.foldTile (0, p)) (fun y => ?_) q)
  · show _ = (isGluing_glueL_glueR g g').desc _ _ (glueL g g' (g.inCollar (halfLineMk 0, a)))
    rw [(isGluing_glueL_glueR g g').desc_left]
    exact (D.slabBelow_eq_foldTile_iff 1 _ 0 _).2 ⟨a, rfl, rfl, Subtype.ext (by simp [downArm])⟩
  · refine (D.foldTile_eq_iff _ _).2 (.inr ⟨y, rfl, ?_⟩)
    show D.rg.symm _ = _
    rw [← D.rg_outCollar, D.rg.symm_apply_apply]

/-- The middle level of the lower half is the squeezed bottom. -/
theorem cut_middleIncl (z : (glue f' g).carrier) :
    D.cut (middleIncl R f' g g' z) = up (0, D.upperHalfData.squeeze (D.c z)) := by
  rw [D.up_zero _ (D.lowerHalfData.squeeze z) (D.c_squeeze z).symm]
  rcases glue_cases f' g z with ⟨q, rfl⟩ | ⟨p, rfl⟩
  · rw [middleIncl_glueL, cut_glueL, slabBelow_glueR, unitInterval.symm_one]
    exact congrArg D.down (D.lowerHalfData.tee_bottom q)
  · rw [middleIncl_glueR, cut_glueR_glueL]
    exact D.foldTile_zero (by
      rw [D.lowerHalfData.kappa_bottom (.inl unitInterval.symm_zero)])

/-- The lower composite and the upper one meet only in the middle level. -/
theorem exists_cut_eq {z : I × (glue f g).carrier}
    (h₁ : z ∈ range D.slabBelow ∪ range D.foldTile)
    (h₂ : z ∈ range D.cofoldTile ∪ range D.slabAbove) : z ∈ range D.cut := by
  rcases h₁ with ⟨⟨t, x⟩, rfl⟩ | ⟨⟨v, p⟩, rfl⟩
  · rcases glue_cases R f' x with ⟨x, rfl⟩ | ⟨q, rfl⟩
    · rw [slabBelow_glueL] at h₂ ⊢
      rcases h₂ with ⟨⟨v, p⟩, hp⟩ | ⟨⟨t', y⟩, hy⟩
      · obtain ⟨-, rfl, -⟩ := (D.upperHalfData.kappa_eq_rho_iff _ _).1 (injective_up hp)
        exact ⟨_, (D.cut_glueL _).trans (D.slabBelow_glueL 1 x)⟩
      · rcases glue_cases g g' y with ⟨q, rfl⟩ | ⟨q, rfl⟩
        · rw [slabAbove_glueL] at hy
          exact (D.upperHalfData.rho_ne_tee _ _ (injective_up hy.symm)).elim
        · rw [slabAbove_glueR] at hy
          obtain ⟨h0, h0', -⟩ := D.up_eq_down hy.symm
          obtain ⟨x', -, hx⟩ := D.slabR_zero h0
          obtain ⟨y', -, hy'⟩ := D.slabG'_zero h0'
          rw [hx, hy'] at hy
          have hc := (D.up_eq_down hy.symm).2.2
          rw [D.c_wallM] at hc
          exact (D.upperHalfData.wallM_ne_wallN _ _ _ _ hc).elim
    · rw [slabBelow_glueR] at h₂ ⊢
      by_cases ht : t = 1
      · subst ht
        exact ⟨_, (D.cut_glueL _).trans (D.slabBelow_glueR 1 q)⟩
      exfalso
      have hr : unitInterval.symm t ≠ 0 := fun h => ht
        (unitInterval.symm_bijective.injective (h.trans unitInterval.symm_one.symm))
      have wall : ∀ {w : I × (glue f g).carrier},
          up w = D.down (D.lowerHalfData.tee (unitInterval.symm t, q)) →
          ∃ x, w = (0, D.upperHalfData.wallM (unitInterval.symm t) x) := fun {w} h => by
        obtain ⟨h0, h0', hc⟩ := D.up_eq_down h
        obtain ⟨x, rfl⟩ := (D.lowerHalfData.tee_fst_eq_zero h0').resolve_left hr
        rw [D.lowerHalfData.tee_eN, D.c_wallN] at hc
        exact ⟨x, Prod.ext h0 hc⟩
      rcases h₂ with ⟨⟨v, p⟩, hp⟩ | ⟨⟨t', y⟩, hy⟩
      · obtain ⟨x, hx⟩ := wall hp
        rw [D.upperHalfData.kappa_bottom (D.upperHalfData.kappa_fst_eq_zero
          (congrArg Prod.fst hx))] at hx
        exact hr (D.upperHalfData.squeeze_eq_wallM (congrArg Prod.snd hx)).1
      · rcases glue_cases g g' y with ⟨q', rfl⟩ | ⟨q', rfl⟩
        · rw [slabAbove_glueL] at hy
          obtain ⟨x, hx⟩ := wall hy
          rcases D.upperHalfData.tee_fst_eq_zero (congrArg Prod.fst hx) with rfl | ⟨y, rfl⟩
          · rw [D.upperHalfData.tee_bottom] at hx
            exact hr (D.upperHalfData.squeeze_eq_wallM (congrArg Prod.snd hx)).1
          · rw [D.upperHalfData.tee_eN] at hx
            exact D.upperHalfData.wallM_ne_wallN _ _ _ _ (congrArg Prod.snd hx).symm
        · rw [slabAbove_glueR] at hy
          exact D.lowerHalfData.rho_ne_tee _ _ (D.injective_down hy)
  · have zero : (D.lowerHalfData.kappa (unitInterval.symm v, p)).1 = 0 →
        D.foldTile (v, p) ∈ range D.cut := fun h0 => by
      refine ⟨middleIncl R f' g g' (glueR f' g p), ?_⟩
      rw [cut_middleIncl, D.foldTile_zero h0]
      exact D.up_zero _ _ (D.c_squeeze _).symm
    rcases h₂ with ⟨⟨v', p'⟩, hp⟩ | ⟨⟨t', y⟩, hy⟩
    · exact zero (D.up_eq_down hp).2.1
    · rcases glue_cases g g' y with ⟨q', rfl⟩ | ⟨q', rfl⟩
      · rw [slabAbove_glueL] at hy
        exact zero (D.up_eq_down hy).2.1
      · rw [slabAbove_glueR] at hy
        obtain ⟨hp, -, hv⟩ :=
          (D.lowerHalfData.kappa_eq_rho_iff _ _).1 (D.injective_down hy).symm
        change p = D.rg.symm q' at hp
        subst hp
        refine ⟨glueR (glue R f') (glue g g') (glueR g g' q'), (D.cut_glueR_glueR q').trans ?_⟩
        refine (D.foldTile_eq_iff _ _).2 ?_
        rcases hv with hv | ⟨y, hy⟩
        · exact .inl (Prod.ext (unitInterval.symm_bijective.injective
            (unitInterval.symm_one.trans hv.symm)) rfl)
        · exact .inr ⟨y, hy.trans (colScaled_zero _ _ _), hy.trans (colScaled_zero _ _ _)⟩

end MateData

end BordismPresentation.Rigidity
