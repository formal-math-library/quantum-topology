/-
The product model of the space of a Frobeniusator.
-/
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.GluingHomotopy
import Canon.Lemmas.Bordism.Oriented.TwoClassAssoc
import Canon.Lemmas.BordismPresentation.Model.Fold.Basic
import Canon.Lemmas.BordismPresentation.Model.Rigidity.ScaledCollar
import Canon.Lemmas.BordismPresentation.Model.Shape

/-!
# The model of a mate

Let `f`, `f'` be bordisms from `M` to `A`, `g` one from `A` to `N`, `R` and `g'` copies of `f`
and `g` read backwards, and `c` a homeomorphism from `f'` followed by `g` onto `f` followed by
`g` which respects the collars of the two ends below a height `δ`.  The mate of `c` under a fold
of `g` and a cofold of `f` is a 2-cell from `R`, `f'` and a cylinder to a cylinder, `g` and `g'`.
Its space is the product of the segment and `F`, the gluing of `f` and `g`: the upper half is
filled by the slab over `R`, the cofold and the slab over `g`, the lower half, read through `c`,
by the slab over `f'`, the fold and the slab over `g'`.

## Main definitions

* `BordismPresentation.Rigidity.MateData`: the data.
* `MateData.src`, `MateData.tgt`, `MateData.inSide`, `MateData.outSide`, `MateData.shape`: the
  faces in the product.
* `MateData.IsFrontier`, `MateData.IsLineSet`: the frontier of the product and the sets made of
  lines of the collars.

## Main results

* `MateData.exists_level`: heights `δ` exist.
* `MateData.isFrontier_src`, `isFrontier_inSide`, `isFrontier_outSide`: the faces lie in the
  frontier.
* `MateData.src_left_mem_iff`, `src_right_mem_iff`, `src_band_mem_iff`, `inSide_mem_iff`,
  `outSide_mem_iff`: the faces lie over their lines.
-/

open scoped Manifold ContDiff unitInterval
open Set Function BordismB BordismB.TwoBordism
open Manifold (halfLineMk halfLineCoord)
open BordismPresentation.Model (CellShape)
open BordismPresentation.Fold (downArm bottomArm upArm lowArm highArm)

noncomputable section

namespace BordismPresentation.Rigidity

variable {m : ℕ} {M A N : ClosedOrientedManifold m}

/-- An isomorphism of bordisms carries the collars to the collars below some height. -/
theorem exists_collar_level {S T : BordismB M N} (p : CollarDiffeo S T) : ∃ ε : ℝ, 0 < ε ∧
    (∀ t x, halfLineCoord t < ε → p (S.inCollar (t, x)) = T.inCollar (t, x)) ∧
    ∀ t y, halfLineCoord t < ε → p (S.outCollar (t, y)) = T.outCollar (t, y) := by
  obtain ⟨ε, hε, h⟩ := p.inCollar
  obtain ⟨ε', hε', h'⟩ := p.outCollar
  exact ⟨min ε ε', lt_min hε hε', fun t x ht => h (t, x) (lt_of_lt_of_le ht (min_le_left _ _)),
    fun t y ht => h' (t, y) (lt_of_lt_of_le ht (min_le_right _ _))⟩

/-- The data of a mate: two backward copies, the middle homeomorphism and a height of collars. -/
structure MateData (R : BordismB A M) (f f' : BordismB M A) (g : BordismB A N)
    (g' : BordismB N A) where
  /-- The backward copy of `f`. -/
  r : f.carrier ≃ₜ R.carrier
  r_inCollar : ∀ x, r (f.inCollar (halfLineMk 0, x)) = R.outCollar (halfLineMk 0, x)
  r_outCollar : ∀ a, r (f.outCollar (halfLineMk 0, a)) = R.inCollar (halfLineMk 0, a)
  /-- The backward copy of `g`. -/
  rg : g.carrier ≃ₜ g'.carrier
  rg_inCollar : ∀ a, rg (g.inCollar (halfLineMk 0, a)) = g'.outCollar (halfLineMk 0, a)
  rg_outCollar : ∀ y, rg (g.outCollar (halfLineMk 0, y)) = g'.inCollar (halfLineMk 0, y)
  /-- The middle homeomorphism. -/
  c : (glue f' g).carrier ≃ₜ (glue f g).carrier
  /-- The height of the collars. -/
  δ : ℝ
  δ_pos : 0 < δ
  c_inCollar : ∀ t x, halfLineCoord t ≤ δ →
    c (glueL f' g (f'.inCollar (t, x))) = glueL f g (f.inCollar (t, x))
  c_outCollar : ∀ t y, halfLineCoord t ≤ δ →
    c (glueR f' g (g.outCollar (t, y))) = glueR f g (g.outCollar (t, y))

namespace MateData

variable {R : BordismB A M} {f f' : BordismB M A} {g : BordismB A N} {g' : BordismB N A}

/-- Every isomorphism of the two composites has such heights. -/
theorem exists_level (p : CollarDiffeo (glue f' g) (glue f g)) : ∃ ε : ℝ, 0 < ε ∧
    ∀ δ < ε, (∀ t x, halfLineCoord t ≤ δ →
        p (glueL f' g (f'.inCollar (t, x))) = glueL f g (f.inCollar (t, x))) ∧
      ∀ t y, halfLineCoord t ≤ δ →
        p (glueR f' g (g.outCollar (t, y))) = glueR f g (g.outCollar (t, y)) := by
  obtain ⟨ε, hε, h, h'⟩ := exists_collar_level p
  exact ⟨ε, hε, fun δ hδ => ⟨fun t x ht => h t x (ht.trans_lt hδ),
    fun t y ht => h' t y (ht.trans_lt hδ)⟩⟩

variable (D : MateData R f f' g g')

/-- The weight on `f`. -/
def weightF : f.carrier → I :=
  (exists_collarWeight (continuous_colScaled D.δ (continuous_inCollar f))
    (injective_colScaled D.δ_pos f.injective_inCollar) (isOpen_lowPart_in f D.δ_pos)).choose

/-- The weight on `g`. -/
def weightG : g.carrier → I :=
  (exists_collarWeight (continuous_colScaled D.δ (continuous_outCollar g))
    (injective_colScaled D.δ_pos g.injective_outCollar) (isOpen_lowPart_out g D.δ_pos)).choose

theorem weightF_spec : Continuous D.weightF ∧
    (∀ τ x, D.weightF (colScaled D.δ f.inCollar (τ, x)) = τ) ∧
    ∀ p, p ∉ lowPart (colScaled D.δ f.inCollar) → D.weightF p = 1 :=
  (exists_collarWeight (continuous_colScaled D.δ (continuous_inCollar f))
    (injective_colScaled D.δ_pos f.injective_inCollar) (isOpen_lowPart_in f D.δ_pos)).choose_spec

theorem weightG_spec : Continuous D.weightG ∧
    (∀ τ y, D.weightG (colScaled D.δ g.outCollar (τ, y)) = τ) ∧
    ∀ p, p ∉ lowPart (colScaled D.δ g.outCollar) → D.weightG p = 1 :=
  (exists_collarWeight (continuous_colScaled D.δ (continuous_outCollar g))
    (injective_colScaled D.δ_pos g.injective_outCollar) (isOpen_lowPart_out g D.δ_pos)).choose_spec

/-- The upper half. -/
def upperHalfData : SlabHalf M.carrier A.carrier N.carrier f.carrier g.carrier
    (glue f g).carrier where
  eM := colScaled D.δ f.inCollar
  eA := colScaled D.δ f.outCollar
  endA a := g.inCollar (halfLineMk 0, a)
  eN := colScaled D.δ g.outCollar
  w := D.weightF
  iS := glueL f g
  iT := glueR f g
  continuous_eM := continuous_colScaled _ (continuous_inCollar f)
  continuous_eA := continuous_colScaled _ (continuous_outCollar f)
  continuous_eN := continuous_colScaled _ (continuous_outCollar g)
  continuous_w := D.weightF_spec.1
  continuous_iS := (isGluing_glueL_glueR f g).continuous_left
  continuous_iT := (isGluing_glueL_glueR f g).continuous_right
  injective_eM := injective_colScaled D.δ_pos f.injective_inCollar
  injective_eA := injective_colScaled D.δ_pos f.injective_outCollar
  injective_eN := injective_colScaled D.δ_pos g.injective_outCollar
  injective_iS := (isGluing_glueL_glueR f g).injective_left
  injective_iT := (isGluing_glueL_glueR f g).injective_right
  isOpen_eM := isOpen_lowPart_in f D.δ_pos
  isOpen_eA := isOpen_lowPart_out f D.δ_pos
  isOpen_eN := isOpen_lowPart_out g D.δ_pos
  eM_ne_eA := colScaled_in_ne_out f
  eN_ne_endA p a h := disjoint_left.1 g.disjoint_range ⟨_, h.symm⟩ ⟨_, rfl⟩
  w_eq_zero_iff p := by
    constructor
    · intro h
      by_cases hp : p ∈ lowPart (colScaled D.δ f.inCollar)
      · obtain ⟨⟨τ, x⟩, -, rfl⟩ := hp
        rw [D.weightF_spec.2.1] at h
        exact ⟨x, by rw [h]⟩
      · rw [D.weightF_spec.2.2 p hp] at h
        exact absurd h.symm zero_ne_one
    · rintro ⟨x, rfl⟩
      exact D.weightF_spec.2.1 0 x
  w_endA a := D.weightF_spec.2.2 _ fun ⟨q, _, hq⟩ => colScaled_in_ne_out f q (0, a) hq
  cover_F := (isGluing_glueL_glueR f g).range_union
  iS_eq_iT_iff p q := by
    rw [(isGluing_glueL_glueR f g).eq_iff]
    simp [colScaled_zero]

/-- The lower half, before it is read through the middle homeomorphism. -/
def lowerHalfData : SlabHalf N.carrier A.carrier M.carrier g.carrier f'.carrier
    (glue f' g).carrier where
  eM := colScaled D.δ g.outCollar
  eA := colScaled D.δ g.inCollar
  endA a := f'.outCollar (halfLineMk 0, a)
  eN := colScaled D.δ f'.inCollar
  w := D.weightG
  iS := glueR f' g
  iT := glueL f' g
  continuous_eM := continuous_colScaled _ (continuous_outCollar g)
  continuous_eA := continuous_colScaled _ (continuous_inCollar g)
  continuous_eN := continuous_colScaled _ (continuous_inCollar f')
  continuous_w := D.weightG_spec.1
  continuous_iS := (isGluing_glueL_glueR f' g).continuous_right
  continuous_iT := (isGluing_glueL_glueR f' g).continuous_left
  injective_eM := injective_colScaled D.δ_pos g.injective_outCollar
  injective_eA := injective_colScaled D.δ_pos g.injective_inCollar
  injective_eN := injective_colScaled D.δ_pos f'.injective_inCollar
  injective_iS := (isGluing_glueL_glueR f' g).injective_right
  injective_iT := (isGluing_glueL_glueR f' g).injective_left
  isOpen_eM := isOpen_lowPart_out g D.δ_pos
  isOpen_eA := isOpen_lowPart_in g D.δ_pos
  isOpen_eN := isOpen_lowPart_in f' D.δ_pos
  eM_ne_eA p q h := colScaled_in_ne_out g q p h.symm
  eN_ne_endA p a h := disjoint_left.1 f'.disjoint_range ⟨_, rfl⟩ ⟨_, h.symm⟩
  w_eq_zero_iff p := by
    constructor
    · intro h
      by_cases hp : p ∈ lowPart (colScaled D.δ g.outCollar)
      · obtain ⟨⟨τ, x⟩, -, rfl⟩ := hp
        rw [D.weightG_spec.2.1] at h
        exact ⟨x, by rw [h]⟩
      · rw [D.weightG_spec.2.2 p hp] at h
        exact absurd h.symm zero_ne_one
    · rintro ⟨x, rfl⟩
      exact D.weightG_spec.2.1 0 x
  w_endA a := D.weightG_spec.2.2 _ fun ⟨q, _, hq⟩ => colScaled_in_ne_out g (0, a) q hq.symm
  cover_F := union_comm _ _ ▸ (isGluing_glueL_glueR f' g).range_union
  iS_eq_iT_iff p q := by
    rw [eq_comm, (isGluing_glueL_glueR f' g).eq_iff]
    simp [colScaled_zero, and_comm]

/-- The upper half in the product. -/
def up (z : I × (glue f g).carrier) : I × (glue f g).carrier :=
  (⟨(1 + z.1) / 2, by linarith [z.1.2.1], by linarith [z.1.2.2]⟩, z.2)

/-- The lower half in the product, read through the middle homeomorphism. -/
def down (z : I × (glue f' g).carrier) : I × (glue f g).carrier :=
  (⟨(1 - z.1) / 2, by linarith [z.1.2.2], by linarith [z.1.2.1]⟩, D.c z.2)

/-- The slab over `R` and `f'`. -/
def slabBelow (z : I × (glue R f').carrier) : I × (glue f g).carrier :=
  (isGluing_glueL_glueR R f').desc (fun x => up (D.upperHalfData.rho (z.1, D.r.symm x)))
    (fun q => D.down (D.lowerHalfData.tee (unitInterval.symm z.1, q))) z.2

/-- The slab over `g` and `g'`. -/
def slabAbove (z : I × (glue g g').carrier) : I × (glue f g).carrier :=
  (isGluing_glueL_glueR g g').desc (fun q => up (D.upperHalfData.tee (z.1, q)))
    (fun q => D.down (D.lowerHalfData.rho (unitInterval.symm z.1, D.rg.symm q))) z.2

/-- The cofold of `f`. -/
def cofoldTile (z : I × f.carrier) : I × (glue f g).carrier := up (D.upperHalfData.kappa z)

/-- The fold of `g`. -/
def foldTile (z : I × g.carrier) : I × (glue f g).carrier :=
  D.down (D.lowerHalfData.kappa (unitInterval.symm z.1, z.2))

/-- The middle part of the segment over the end `A` of the fold. -/
def sourceBand (z : (cylinder A).carrier) : I × (glue f g).carrier :=
  D.foldTile (bottomArm (cylinderDiffeomorph A z).1,
    g.inCollar (halfLineMk 0, (cylinderDiffeomorph A z).2))

/-- The middle part of the segment over the end `A` of the cofold. -/
def targetBand (z : (cylinder A).carrier) : I × (glue f g).carrier :=
  D.cofoldTile (bottomArm (cylinderDiffeomorph A z).1,
    f.outCollar (halfLineMk 0, (cylinderDiffeomorph A z).2))

/-- The source face. -/
def src : (glue (glue R f') (cylinder A)).carrier → I × (glue f g).carrier :=
  (isGluing_glueL_glueR (glue R f') (cylinder A)).desc (fun x => D.slabBelow (0, x)) D.sourceBand

/-- The target face. -/
def tgt : (glue (cylinder A) (glue g g')).carrier → I × (glue f g).carrier :=
  (isGluing_glueL_glueR (cylinder A) (glue g g')).desc D.targetBand fun z => D.slabAbove (1, z)

/-- The double of a time in the lower half of the segment. -/
def firstHalf (u : I) (h : (u : ℝ) ≤ 1 / 2) : I :=
  ⟨2 * u, by linarith [u.2.1], by linarith⟩

/-- The double of a time in the upper half of the segment, less one. -/
def secondHalf (u : I) (h : ¬(u : ℝ) ≤ 1 / 2) : I :=
  ⟨2 * u - 1, by linarith, by linarith [u.2.2]⟩

/-- The incoming side. -/
def inSide (z : I × A.carrier) : I × (glue f g).carrier :=
  if h : (z.1 : ℝ) ≤ 1 / 2 then
    D.slabBelow (firstHalf z.1 h, (glue R f').inCollar (halfLineMk 0, z.2))
  else D.cofoldTile (lowArm (secondHalf z.1 h), f.outCollar (halfLineMk 0, z.2))

/-- The outgoing side. -/
def outSide (z : I × A.carrier) : I × (glue f g).carrier :=
  if h : (z.1 : ℝ) ≤ 1 / 2 then
    D.foldTile (upArm (firstHalf z.1 h), g.inCollar (halfLineMk 0, z.2))
  else D.slabAbove (secondHalf z.1 h, (glue g g').outCollar (halfLineMk 0, z.2))

/-- **The model**: the product of the segment and `F`, with the four faces. -/
def shape : CellShape (glue (glue R f') (cylinder A)) (glue (cylinder A) (glue g g')) where
  carrier := I × (glue f g).carrier
  src := D.src
  tgt := D.tgt
  inSide := D.inSide
  outSide := D.outSide

theorem slabBelow_glueL (t : I) (x : R.carrier) :
    D.slabBelow (t, glueL R f' x) = up (D.upperHalfData.rho (t, D.r.symm x)) :=
  (isGluing_glueL_glueR R f').desc_left _ _ x

theorem slabBelow_seam (t : I) (x : M.carrier) :
    up (D.upperHalfData.rho (t, D.r.symm (R.outCollar (halfLineMk 0, x)))) =
      D.down (D.lowerHalfData.tee (unitInterval.symm t, f'.inCollar (halfLineMk 0, x))) := by
  have e₁ : D.r.symm (R.outCollar (halfLineMk 0, x)) = D.upperHalfData.eM (0, x) := by
    rw [← D.r_inCollar, D.r.symm_apply_apply]
    exact (colScaled_zero _ _ _).symm
  have e₂ : f'.inCollar (halfLineMk 0, x) = D.lowerHalfData.eN (0, x) :=
    (colScaled_zero _ _ _).symm
  rw [e₁, e₂, D.upperHalfData.rho_eM, D.lowerHalfData.tee_eN]
  refine Prod.ext (Subtype.ext (by simp [up, down])) ?_
  exact (D.c_inCollar _ x ((coord_colScaled D.δ_pos _).trans_le
    (mul_le_of_le_one_right D.δ_pos.le (foldPos _).2.2))).symm

theorem slabBelow_glueR (t : I) (q : f'.carrier) :
    D.slabBelow (t, glueR R f' q) =
      D.down (D.lowerHalfData.tee (unitInterval.symm t, q)) :=
  (isGluing_glueL_glueR R f').desc_right
    (f₁ := fun x => up (D.upperHalfData.rho (t, D.r.symm x))) (D.slabBelow_seam t) q

theorem slabAbove_glueL (t : I) (q : g.carrier) :
    D.slabAbove (t, glueL g g' q) = up (D.upperHalfData.tee (t, q)) :=
  (isGluing_glueL_glueR g g').desc_left _ _ q

theorem slabAbove_seam (t : I) (y : N.carrier) :
    up (D.upperHalfData.tee (t, g.outCollar (halfLineMk 0, y))) =
      D.down (D.lowerHalfData.rho
        (unitInterval.symm t, D.rg.symm (g'.inCollar (halfLineMk 0, y)))) := by
  have e₁ : D.rg.symm (g'.inCollar (halfLineMk 0, y)) = D.lowerHalfData.eM (0, y) := by
    rw [← D.rg_outCollar, D.rg.symm_apply_apply]
    exact (colScaled_zero _ _ _).symm
  have e₂ : g.outCollar (halfLineMk 0, y) = D.upperHalfData.eN (0, y) :=
    (colScaled_zero _ _ _).symm
  rw [e₁, e₂, D.upperHalfData.tee_eN, D.lowerHalfData.rho_eM, unitInterval.symm_symm]
  refine Prod.ext (Subtype.ext (by simp [up, down])) ?_
  exact (D.c_outCollar _ y ((coord_colScaled D.δ_pos _).trans_le
    (mul_le_of_le_one_right D.δ_pos.le (foldPos _).2.2))).symm

theorem slabAbove_glueR (t : I) (q : g'.carrier) :
    D.slabAbove (t, glueR g g' q) =
      D.down (D.lowerHalfData.rho (unitInterval.symm t, D.rg.symm q)) :=
  (isGluing_glueL_glueR g g').desc_right
    (f₁ := fun q => up (D.upperHalfData.tee (t, q))) (D.slabAbove_seam t) q

theorem src_glueL (x : (glue R f').carrier) :
    D.src (glueL (glue R f') (cylinder A) x) = D.slabBelow (0, x) :=
  (isGluing_glueL_glueR _ _).desc_left _ _ x

theorem src_seam (a : A.carrier) : D.slabBelow (0, (glue R f').outCollar (halfLineMk 0, a)) =
    D.sourceBand ((cylinder A).inCollar (halfLineMk 0, a)) := by
  rw [show (glue R f').outCollar (halfLineMk 0, a) =
    glueR R f' (f'.outCollar (halfLineMk 0, a)) from rfl, slabBelow_glueR]
  have hz : cylinderDiffeomorph A ((cylinder A).inCollar (halfLineMk 0, a)) = (0, a) := by
    exact cylinderDiffeomorph_inCollar_zero a
  rw [sourceBand, hz]
  refine congrArg D.down ?_
  refine ((D.lowerHalfData.kappa_eq_tee_iff _ _).2
    ⟨a, (colScaled_zero _ _ _).symm, rfl, ?_⟩).symm
  simp [bottomArm]

theorem src_glueR (z : (cylinder A).carrier) :
    D.src (glueR (glue R f') (cylinder A) z) = D.sourceBand z :=
  (isGluing_glueL_glueR _ _).desc_right (f₁ := fun x => D.slabBelow (0, x)) D.src_seam z

/-! ### The frontier and the lines -/

/-- A point of the frontier of the product. -/
def IsFrontier (_D : MateData R f f' g g') (z : I × (glue f g).carrier) : Prop :=
  z.1 = 0 ∨ z.1 = 1 ∨ (∃ x, z.2 = glueL f g (f.inCollar (halfLineMk 0, x))) ∨
    ∃ y, z.2 = glueR f g (g.outCollar (halfLineMk 0, y))

theorem isFrontier_up {z : I × (glue f g).carrier} (h : D.upperHalfData.IsEdge z) :
    D.IsFrontier (up z) := by
  rcases h with h | ⟨x, h⟩ | ⟨y, h⟩
  · exact .inr (.inl (Subtype.ext (by simp [up, h])))
  · exact .inr (.inr (.inl ⟨x, h.trans (congrArg _ (colScaled_zero _ _ _))⟩))
  · exact .inr (.inr (.inr ⟨y, h.trans (congrArg _ (colScaled_zero _ _ _))⟩))

theorem isFrontier_down {z : I × (glue f' g).carrier} (h : D.lowerHalfData.IsEdge z) :
    D.IsFrontier (D.down z) := by
  rcases h with h | ⟨y, h⟩ | ⟨x, h⟩
  · exact .inl (Subtype.ext (by simp [down, h]))
  · refine .inr (.inr (.inr ⟨y, ?_⟩))
    show D.c z.2 = _
    rw [h]
    exact (congrArg (fun q => D.c (glueR f' g q)) (colScaled_zero _ _ _)).trans
      (D.c_outCollar _ y (by simpa using D.δ_pos.le))
  · refine .inr (.inr (.inl ⟨x, ?_⟩))
    show D.c z.2 = _
    rw [h]
    exact (congrArg (fun q => D.c (glueL f' g q)) (colScaled_zero _ _ _)).trans
      (D.c_inCollar _ x (by simpa using D.δ_pos.le))

/-- The source face lies in the frontier. -/
theorem isFrontier_src (p : (glue (glue R f') (cylinder A)).carrier) : D.IsFrontier (D.src p) := by
  rcases glue_cases _ _ p with ⟨x, rfl⟩ | ⟨z, rfl⟩
  · rw [src_glueL]
    rcases glue_cases R f' x with ⟨x, rfl⟩ | ⟨q, rfl⟩
    · rw [slabBelow_glueL]
      exact D.isFrontier_up (D.upperHalfData.isEdge_rho_zero _)
    · rw [slabBelow_glueR, unitInterval.symm_zero]
      exact D.isFrontier_down (D.lowerHalfData.isEdge_tee_one _)
  · rw [src_glueR, sourceBand, foldTile]
    refine D.isFrontier_down ?_
    rw [← colScaled_zero D.δ g.inCollar]
    exact D.lowerHalfData.isEdge_kappa_eA _ _
      (by simp [bottomArm]; linarith [(cylinderDiffeomorph A z).1.2.1])

theorem inSide_lower {u : I} (h : (u : ℝ) ≤ 1 / 2) (a : A.carrier) :
    D.inSide (u, a) =
      up (D.upperHalfData.rho (firstHalf u h, D.upperHalfData.eA (0, a))) := by
  rw [inSide, dif_pos h, show (glue R f').inCollar (halfLineMk 0, a) =
    glueL R f' (R.inCollar (halfLineMk 0, a)) from rfl, slabBelow_glueL, ← D.r_outCollar,
    D.r.symm_apply_apply, ← colScaled_zero D.δ f.outCollar]
  rfl

theorem inSide_upper {u : I} (h : ¬(u : ℝ) ≤ 1 / 2) (a : A.carrier) :
    D.inSide (u, a) =
      up (D.upperHalfData.kappa (lowArm (secondHalf u h), D.upperHalfData.eA (0, a))) := by
  rw [inSide, dif_neg h, ← colScaled_zero D.δ f.outCollar]
  rfl

theorem outSide_lower {u : I} (h : (u : ℝ) ≤ 1 / 2) (a : A.carrier) :
    D.outSide (u, a) = D.down (D.lowerHalfData.kappa
      (unitInterval.symm (upArm (firstHalf u h)), D.lowerHalfData.eA (0, a))) := by
  rw [outSide, dif_pos h, ← colScaled_zero D.δ g.inCollar]
  rfl

theorem outSide_upper {u : I} (h : ¬(u : ℝ) ≤ 1 / 2) (a : A.carrier) :
    D.outSide (u, a) = D.down (D.lowerHalfData.rho
      (unitInterval.symm (secondHalf u h), D.lowerHalfData.eA (0, a))) := by
  rw [outSide, dif_neg h, show (glue g g').outCollar (halfLineMk 0, a) =
    glueR g g' (g'.outCollar (halfLineMk 0, a)) from rfl, slabAbove_glueR, ← D.rg_inCollar,
    D.rg.symm_apply_apply, ← colScaled_zero D.δ g.inCollar]
  rfl

/-- The incoming side lies in the frontier. -/
theorem isFrontier_inSide (z : I × A.carrier) : D.IsFrontier (D.inSide z) := by
  obtain ⟨u, a⟩ := z
  by_cases h : (u : ℝ) ≤ 1 / 2
  · rw [D.inSide_lower h]
    exact D.isFrontier_up (D.upperHalfData.isEdge_rho_eA _ _)
  · rw [D.inSide_upper h]
    exact D.isFrontier_up (D.upperHalfData.isEdge_kappa_eA _ _
      (by simp [lowArm]; linarith [(secondHalf u h).2.2]))

/-- The outgoing side lies in the frontier. -/
theorem isFrontier_outSide (z : I × A.carrier) : D.IsFrontier (D.outSide z) := by
  obtain ⟨u, a⟩ := z
  by_cases h : (u : ℝ) ≤ 1 / 2
  · rw [D.outSide_lower h]
    exact D.isFrontier_down (D.lowerHalfData.isEdge_kappa_eA _ _
      (by simp [upArm]; linarith [(firstHalf u h).2.1]))
  · rw [D.outSide_upper h]
    exact D.isFrontier_down (D.lowerHalfData.isEdge_rho_eA _ _)

/-- A set of points of `F` made of whole lines of the collars of height `δ` of the outer ends and
of the two copies of `A`. -/
def IsLineSet (Z : Set (glue f g).carrier) : Prop :=
  D.upperHalfData.IsLineSet Z ∧
    ∀ τ a, D.c (glueR f' g (colScaled D.δ g.inCollar (τ, a))) ∈ Z ↔
      D.c (glueR f' g (colScaled D.δ g.inCollar (0, a))) ∈ Z

variable {D}

theorem IsLineSet.lower {Z : Set (glue f g).carrier} (hZ : D.IsLineSet Z) :
    D.lowerHalfData.IsLineSet (D.c ⁻¹' Z) := by
  obtain ⟨⟨hM, -, hN⟩, hA⟩ := hZ
  have hle : ∀ τ : I, halfLineCoord (halfLineMk (D.δ * τ)) ≤ D.δ := fun τ =>
    (coord_colScaled D.δ_pos τ).trans_le (mul_le_of_le_one_right D.δ_pos.le τ.2.2)
  have eM : ∀ τ x, D.c (glueL f' g (colScaled D.δ f'.inCollar (τ, x))) =
      glueL f g (colScaled D.δ f.inCollar (τ, x)) := fun τ x => D.c_inCollar _ x (hle τ)
  have eN : ∀ τ y, D.c (glueR f' g (colScaled D.δ g.outCollar (τ, y))) =
      glueR f g (colScaled D.δ g.outCollar (τ, y)) := fun τ y => D.c_outCollar _ y (hle τ)
  refine ⟨fun τ y => ?_, hA, fun τ x => ?_⟩
  · show D.c (glueR f' g _) ∈ Z ↔ D.c (glueR f' g _) ∈ Z
    simp only [lowerHalfData]
    rw [eN, eN]
    exact hN τ y
  · show D.c (glueL f' g _) ∈ Z ↔ D.c (glueL f' g _) ∈ Z
    simp only [lowerHalfData]
    rw [eM, eM]
    exact hM τ x

variable {Z : Set (glue f g).carrier}

/-- The source over `R` lies over the lines of the matching points of `f`. -/
theorem src_left_mem_iff (hZ : D.IsLineSet Z) (x : R.carrier) :
    (D.src (glueL (glue R f') (cylinder A) (glueL R f' x))).2 ∈ Z ↔
      glueL f g (D.r.symm x) ∈ Z := by
  rw [src_glueL, slabBelow_glueL]
  exact D.upperHalfData.placeS_mem_iff hZ.1 _ _

/-- The source over `f'` lies over the lines of the images of its points. -/
theorem src_right_mem_iff (hZ : D.IsLineSet Z) (q : f'.carrier) :
    (D.src (glueL (glue R f') (cylinder A) (glueR R f' q))).2 ∈ Z ↔
      D.c (glueL f' g q) ∈ Z := by
  rw [src_glueL, slabBelow_glueR]
  exact D.lowerHalfData.placeT_mem_iff hZ.lower _ _

/-- The band of the source lies over the points of the end `A` of `f'`. -/
theorem src_band_mem_iff (hZ : D.IsLineSet Z) (z : (cylinder A).carrier) :
    (D.src (glueR (glue R f') (cylinder A) z)).2 ∈ Z ↔
      D.c (glueR f' g (g.inCollar (halfLineMk 0, (cylinderDiffeomorph A z).2))) ∈ Z := by
  rw [src_glueR]
  exact D.lowerHalfData.placeS_mem_iff hZ.lower _ _

/-- The incoming side lies over the points of the end `A` of `f`. -/
theorem inSide_mem_iff (hZ : D.IsLineSet Z) (z : I × A.carrier) :
    (D.inSide z).2 ∈ Z ↔ glueL f g (f.outCollar (halfLineMk 0, z.2)) ∈ Z := by
  obtain ⟨u, a⟩ := z
  rw [← colScaled_zero D.δ f.outCollar a]
  by_cases h : (u : ℝ) ≤ 1 / 2
  · rw [D.inSide_lower h]
    exact D.upperHalfData.placeS_mem_iff hZ.1 _ _
  · rw [D.inSide_upper h]
    exact D.upperHalfData.placeS_mem_iff hZ.1 _ _

/-- The outgoing side lies over the points of the end `A` of `f'`. -/
theorem outSide_mem_iff (hZ : D.IsLineSet Z) (z : I × A.carrier) :
    (D.outSide z).2 ∈ Z ↔ D.c (glueR f' g (g.inCollar (halfLineMk 0, z.2))) ∈ Z := by
  obtain ⟨u, a⟩ := z
  rw [← colScaled_zero D.δ g.inCollar a]
  by_cases h : (u : ℝ) ≤ 1 / 2
  · rw [D.outSide_lower h]
    exact D.lowerHalfData.placeS_mem_iff hZ.lower _ _
  · rw [D.outSide_upper h]
    exact D.lowerHalfData.placeS_mem_iff hZ.lower _ _

end MateData

end BordismPresentation.Rigidity
