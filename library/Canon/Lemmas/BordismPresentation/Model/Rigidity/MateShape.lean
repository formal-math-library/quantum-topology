/-
The shape of the mate of an isomorphism under a fold and a cofold.
-/
import Canon.Lemmas.BordismPresentation.Model.Rigidity.MateSeams
import Canon.Lemmas.BordismPresentation.Model.ShapeGlue
import Canon.Lemmas.BordismPresentation.Model.ShapeReverseSum

/-!
# The shape of a mate

Let `ε` have the shape of a cofold of `f` with its copy `R`, let `η` have the shape of a fold of
`g` with its copy `g'`, and let `μ` be an isomorphism of the middle levels which is the middle
homeomorphism on `f'` followed by `g` and keeps `R` and `g'`.  Then `η` whiskered by `R` and `f'`,
followed by `μ` and by `ε` whiskered by `g` and `g'`, has the product model as a shape.

## Main definitions

* `BordismPresentation.Rigidity.IsFoldShape`, `IsCofoldShape`: folds and cofolds of shapes.

## Main results

* `BordismPresentation.Rigidity.MateData.hasShape`: the shape of the mate.
-/

open scoped Manifold ContDiff unitInterval
open Set Function BordismB BordismB.TwoBordism
open Manifold (halfLineMk)
open BordismPresentation.Model
open BordismPresentation.Fold (left right downArm bottomArm upArm lowArm highArm IsFoldMap
  IsCofoldMap)

noncomputable section

namespace BordismPresentation.Rigidity

variable {m : ℕ} {M A N : ClosedOrientedManifold m}

/-- The map `q` presents the shape `Q` as a fold of `g` and `g'`, matched by `r`. -/
structure IsFoldShape {g : BordismB A N} {g' : BordismB N A} (r : g.carrier → g'.carrier)
    (Q : CellShape (cylinder A) (glue g g')) (q : I × g.carrier → Q.carrier) : Prop where
  continuous : Continuous q
  surjective : Surjective q
  eq_iff : ∀ a b, q a = q b ↔
    a = b ∨ ∃ y, a.2 = g.outCollar (halfLineMk 0, y) ∧ b.2 = g.outCollar (halfLineMk 0, y)
  target_left : ∀ p, q (left, p) = Q.tgt (glueL g g' p)
  target_right : ∀ p, q (right, p) = Q.tgt (glueR g g' (r p))
  inSide : ∀ u a, q (downArm u, g.inCollar (halfLineMk 0, a)) = Q.inSide (u, a)
  source : ∀ u a, q (bottomArm u, g.inCollar (halfLineMk 0, a)) =
    Q.src ((cylinderDiffeomorph A).symm (u, a))
  outSide : ∀ u a, q (upArm u, g.inCollar (halfLineMk 0, a)) = Q.outSide (u, a)

/-- The map `q` presents the shape `Q` as a cofold of `R` and `f`, matched by `r`. -/
structure IsCofoldShape {R : BordismB A M} {f : BordismB M A} (r : f.carrier → R.carrier)
    (Q : CellShape (glue R f) (cylinder A)) (q : I × f.carrier → Q.carrier) : Prop where
  continuous : Continuous q
  surjective : Surjective q
  eq_iff : ∀ a b, q a = q b ↔
    a = b ∨ ∃ x, a.2 = f.inCollar (halfLineMk 0, x) ∧ b.2 = f.inCollar (halfLineMk 0, x)
  source_left : ∀ p, q (left, p) = Q.src (glueL R f (r p))
  source_right : ∀ p, q (right, p) = Q.src (glueR R f p)
  inSide : ∀ u a, q (lowArm u, f.outCollar (halfLineMk 0, a)) = Q.inSide (u, a)
  target : ∀ u a, q (bottomArm u, f.outCollar (halfLineMk 0, a)) =
    Q.tgt ((cylinderDiffeomorph A).symm (u, a))
  outSide : ∀ u a, q (highArm u, f.outCollar (halfLineMk 0, a)) = Q.outSide (u, a)

/-- A fold is a fold of its own shape. -/
theorem isFoldShape_of_isFoldMap {g : BordismB A N} {g' : BordismB N A}
    {r : g.carrier → g'.carrier} {W : TwoBordism (cylinder A) (glue g g')}
    {q : I × g.carrier → W.carrier} (h : IsFoldMap r W q) : IsFoldShape r (shapeOf W) q :=
  ⟨h.continuous, h.surjective, h.eq_iff, h.target_left, h.target_right, h.inSide, h.source,
    h.outSide⟩

/-- A cofold is a cofold of its own shape. -/
theorem isCofoldShape_of_isCofoldMap {R : BordismB A M} {f : BordismB M A}
    {r : f.carrier → R.carrier} {W : TwoBordism (glue R f) (cylinder A)}
    {q : I × f.carrier → W.carrier} (h : IsCofoldMap r W q) : IsCofoldShape r (shapeOf W) q :=
  ⟨h.continuous, h.surjective, h.eq_iff, h.source_left, h.source_right, h.inSide, h.target,
    h.outSide⟩

/-- A map with the fibres of a quotient map factors through it by an injection. -/
theorem exists_lift {X Q P : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Q]
    [T2Space Q] [TopologicalSpace P] {q : X → Q} (hq : Continuous q) (hqs : Surjective q)
    {φ : X → P} (hφ : Continuous φ) (h : ∀ a b, q a = q b ↔ φ a = φ b) :
    ∃ j : Q → P, Continuous j ∧ Injective j ∧ ∀ a, j (q a) = φ a := by
  have hj : ∀ a, φ (surjInv hqs (q a)) = φ a := fun a => (h _ _).1 (surjInv_eq hqs (q a))
  refine ⟨fun z => φ (surjInv hqs z), ?_, fun z z' hz => ?_, hj⟩
  · exact (Topology.IsQuotientMap.of_compact_t2 hq hqs).continuous_iff.2
      (hφ.congr fun a => (hj a).symm)
  · exact (surjInv_eq hqs z).symm.trans (((h _ _).2 hz).trans (surjInv_eq hqs z'))

theorem t2Space_of_hasShape {S T : BordismB M N} {a : Class S T} {Q : CellShape S T}
    (h : HasShape a Q) : T2Space Q.carrier := by
  obtain ⟨W, -, e, -⟩ := h
  exact e.t2Space

theorem half_lowerHalf (u : I) : ((lowerHalf u : I) : ℝ) ≤ 1 / 2 := by
  show (u : ℝ) / 2 ≤ 1 / 2
  linarith [u.2.2]

theorem firstHalf_lowerHalf (u : I) (h : ((lowerHalf u : I) : ℝ) ≤ 1 / 2) :
    MateData.firstHalf (lowerHalf u) h = u :=
  Subtype.ext (by show 2 * ((u : ℝ) / 2) = u; ring)

theorem coe_upperHalf (u : I) : ((upperHalf u : I) : ℝ) = (1 + (u : ℝ)) / 2 := by
  show ((u : ℝ) + 1) / 2 = _
  ring

namespace MateData

variable {R : BordismB A M} {f f' : BordismB M A} {g : BordismB A N} {g' : BordismB N A}
  (D : MateData R f f' g g')

theorem continuous_up : Continuous (up : I × (glue f g).carrier → _) :=
  ((by fun_prop : Continuous fun z : I × (glue f g).carrier => (1 + (z.1 : ℝ)) / 2).subtype_mk
    _).prodMk continuous_snd

theorem continuous_down : Continuous D.down :=
  ((by fun_prop : Continuous fun z : I × (glue f' g).carrier => (1 - (z.1 : ℝ)) / 2).subtype_mk
    _).prodMk (D.c.continuous.comp continuous_snd)

theorem continuous_foldTile : Continuous D.foldTile :=
  D.continuous_down.comp (D.lowerHalfData.continuous_kappa.comp
    ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))

theorem continuous_cofoldTile : Continuous D.cofoldTile :=
  continuous_up.comp D.upperHalfData.continuous_kappa

theorem continuous_slabBelow : Continuous D.slabBelow :=
  IsGluing.continuous_desc_family (isGluing_glueL_glueR R f')
    (f₁ := fun t x => up (D.upperHalfData.rho (t, D.r.symm x)))
    (f₂ := fun t q => D.down (D.lowerHalfData.tee (unitInterval.symm t, q))) D.slabBelow_seam
    (continuous_up.comp (D.upperHalfData.continuous_rho.comp
      (continuous_fst.prodMk (D.r.symm.continuous.comp continuous_snd))))
    (D.continuous_down.comp (D.lowerHalfData.continuous_tee.comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)))

theorem continuous_slabAbove : Continuous D.slabAbove :=
  IsGluing.continuous_desc_family (isGluing_glueL_glueR g g')
    (f₁ := fun t q => up (D.upperHalfData.tee (t, q)))
    (f₂ := fun t q => D.down (D.lowerHalfData.rho (unitInterval.symm t, D.rg.symm q)))
    D.slabAbove_seam (continuous_up.comp D.upperHalfData.continuous_tee)
    (D.continuous_down.comp (D.lowerHalfData.continuous_rho.comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk
        (D.rg.symm.continuous.comp continuous_snd))))

/-- The tiles cover the product. -/
theorem cover : (range D.slabBelow ∪ range D.foldTile) ∪
    (range D.cofoldTile ∪ range D.slabAbove) = univ := eq_univ_of_forall fun z => by
  rcases le_total (z.1 : ℝ) (1 / 2) with h | h
  · obtain ⟨w, hw⟩ : ∃ w, D.down w = z :=
      ⟨(⟨1 - 2 * z.1, by linarith, by linarith [z.1.2.1]⟩, D.c.symm z.2),
        Prod.ext (Subtype.ext (by simp [down])) (D.c.apply_symm_apply _)⟩
    subst hw
    rcases (D.lowerHalfData.cover.symm ▸ mem_univ w :
      w ∈ range D.lowerHalfData.rho ∪ range D.lowerHalfData.kappa ∪ range D.lowerHalfData.tee)
      with (⟨⟨t, p⟩, rfl⟩ | ⟨⟨v, p⟩, rfl⟩) | ⟨⟨t, q⟩, rfl⟩
    · exact .inr (.inr ⟨(unitInterval.symm t, glueR g g' (D.rg p)), by
        rw [slabAbove_glueR, unitInterval.symm_symm, D.rg.symm_apply_apply]⟩)
    · exact .inl (.inr ⟨(unitInterval.symm v, p), by rw [foldTile, unitInterval.symm_symm]⟩)
    · exact .inl (.inl ⟨(unitInterval.symm t, glueR R f' q), by
        rw [slabBelow_glueR, unitInterval.symm_symm]⟩)
  · obtain ⟨w, hw⟩ : ∃ w, up w = z :=
      ⟨(⟨2 * z.1 - 1, by linarith, by linarith [z.1.2.2]⟩, z.2),
        Prod.ext (Subtype.ext (by simp [up])) rfl⟩
    subst hw
    rcases (D.upperHalfData.cover.symm ▸ mem_univ w :
      w ∈ range D.upperHalfData.rho ∪ range D.upperHalfData.kappa ∪ range D.upperHalfData.tee)
      with (⟨⟨t, p⟩, rfl⟩ | ⟨⟨v, p⟩, rfl⟩) | ⟨⟨t, q⟩, rfl⟩
    · exact .inl (.inl ⟨(t, glueL R f' (D.r p)), by
        rw [slabBelow_glueL, D.r.symm_apply_apply]⟩)
    · exact .inr (.inl ⟨(v, p), rfl⟩)
    · exact .inr (.inr ⟨(t, glueL g g' q), D.slabAbove_glueL t q⟩)

/-- The band of the target meets the slab over `g` where they are glued. -/
theorem tgt_seam (a : A.carrier) : D.targetBand ((cylinder A).outCollar (halfLineMk 0, a)) =
    D.slabAbove (1, (glue g g').inCollar (halfLineMk 0, a)) := by
  rw [targetBand, cylinderDiffeomorph_outCollar_zero]
  exact (D.cofoldTile_eq_slabAbove_iff _ _ _ _).2
    ⟨a, rfl, rfl, Subtype.ext (by simp [bottomArm, highArm]; norm_num)⟩

theorem tgt_glueL (z : (cylinder A).carrier) :
    D.tgt (glueL (cylinder A) (glue g g') z) = D.targetBand z :=
  (isGluing_glueL_glueR _ _).desc_left _ _ z

theorem tgt_glueR (z : (glue g g').carrier) :
    D.tgt (glueR (cylinder A) (glue g g') z) = D.slabAbove (1, z) :=
  (isGluing_glueL_glueR _ _).desc_right (f₁ := D.targetBand) D.tgt_seam z

/-- **The shape of a mate** is the product model. -/
theorem hasShape {ε : Class (glue R f) (cylinder A)}
    {Qε : CellShape (glue R f) (cylinder A)} {qε : I × f.carrier → Qε.carrier}
    (hε : HasShape ε Qε) (hqε : IsCofoldShape D.r Qε qε)
    {η : Class (cylinder A) (glue g g')} {Qη : CellShape (cylinder A) (glue g g')}
    {qη : I × g.carrier → Qη.carrier} (hη : HasShape η Qη) (hqη : IsFoldShape D.rg Qη qη)
    (μ : CollarDiffeo (glue (glue R f') (glue g g')) (glue (glue R f) (glue g g')))
    (hμR : ∀ x, μ (glueL (glue R f') (glue g g') (glueL R f' x)) =
      glueL (glue R f) (glue g g') (glueL R f x))
    (hμg : ∀ q, μ (glueR (glue R f') (glue g g') (glueR g g' q)) =
      glueR (glue R f) (glue g g') (glueR g g' q))
    (hμF : ∀ z, μ (middleIncl R f' g g' z) = middleIncl R f g g' (D.c z)) :
    HasShape (Class.vcomp (Class.hglue (Class.id (glue R f')) η)
      (Class.vcomp (Class.ofDiffeo μ) (Class.hglue ε (Class.id (glue g g'))))) D.shape := by
  have := t2Space_of_hasShape hε
  have := t2Space_of_hasShape hη
  -- the two handles in the product
  obtain ⟨jε, hjεc, hjεi, hjε⟩ := exists_lift hqε.continuous hqε.surjective
    D.continuous_cofoldTile fun a b => (hqε.eq_iff a b).trans (D.cofoldTile_eq_iff a b).symm
  obtain ⟨jη, hjηc, hjηi, hjη⟩ := exists_lift hqη.continuous hqη.surjective
    D.continuous_foldTile fun a b => (hqη.eq_iff a b).trans (D.foldTile_eq_iff a b).symm
  have eη : range jη = range D.foldTile := by
    ext z
    exact ⟨fun ⟨w, hw⟩ => let ⟨a, ha⟩ := hqη.surjective w; ⟨a, by rw [← hjη, ha, hw]⟩,
      fun ⟨a, ha⟩ => ⟨qη a, (hjη a).trans ha⟩⟩
  have eε : range jε = range D.cofoldTile := by
    ext z
    exact ⟨fun ⟨w, hw⟩ => let ⟨a, ha⟩ := hqε.surjective w; ⟨a, by rw [← hjε, ha, hw]⟩,
      fun ⟨a, ha⟩ => ⟨qε a, (hjε a).trans ha⟩⟩
  have bandSrc : ∀ z, jη (Qη.src z) = D.sourceBand z := fun z => by
    obtain ⟨⟨u, a⟩, rfl⟩ : ∃ p, (cylinderDiffeomorph A).symm p = z :=
      (cylinderDiffeomorph A).symm.surjective z
    rw [← hqη.source, hjη]
    show _ = D.foldTile _
    rw [Diffeomorph.apply_symm_apply]
  have bandTgt : ∀ z, jε (Qε.tgt z) = D.targetBand z := fun z => by
    obtain ⟨⟨u, a⟩, rfl⟩ : ∃ p, (cylinderDiffeomorph A).symm p = z :=
      (cylinderDiffeomorph A).symm.surjective z
    rw [← hqε.target, hjε]
    show _ = D.cofoldTile _
    rw [Diffeomorph.apply_symm_apply]
  -- the lower horizontal composite
  let Z₁ := range D.slabBelow ∪ range D.foldTile
  let k₁ : I × (glue R f').carrier → Z₁ := fun z => ⟨_, .inl (mem_range_self z)⟩
  let k₂ : Qη.carrier → Z₁ := fun w => ⟨jη w, .inr (eη ▸ mem_range_self w)⟩
  let Q₁ : CellShape (glue (glue R f') (cylinder A)) (glue (glue R f') (glue g g')) :=
    { carrier := Z₁
      src := (isGluing_glueL_glueR _ _).desc (fun x => k₁ (0, x)) fun z => k₂ (Qη.src z)
      tgt := (isGluing_glueL_glueR _ _).desc (fun x => k₁ (1, x)) fun z => k₂ (Qη.tgt z)
      inSide := fun c => k₁ (c.1, (glue R f').inCollar (halfLineMk 0, c.2))
      outSide := fun c => k₂ (Qη.outSide c) }
  have tgtη : ∀ z, jη (Qη.tgt z) = D.cut (glueR (glue R f') (glue g g') z) := fun z => by
    rcases glue_cases g g' z with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [← hqη.target_left, hjη, cut_glueR_glueL]
      rfl
    · rw [cut_glueR_glueR, ← D.rg.apply_symm_apply p, ← hqη.target_right, hjη,
        D.rg.symm_apply_apply]
      rfl
  have seamS : ∀ a, k₁ (0, (glue R f').outCollar (halfLineMk 0, a)) =
      k₂ (Qη.src ((cylinder A).inCollar (halfLineMk 0, a))) := fun a =>
    Subtype.ext ((D.src_seam a).trans (bandSrc _).symm)
  have seamT : ∀ a, k₁ (1, (glue R f').outCollar (halfLineMk 0, a)) =
      k₂ (Qη.tgt ((glue g g').inCollar (halfLineMk 0, a))) := fun a => by
    refine Subtype.ext (Eq.trans ?_ (tgtη _).symm)
    show D.slabBelow (1, _) = D.cut (glueR (glue R f') (glue g g')
      (glueL g g' (g.inCollar (halfLineMk 0, a))))
    rw [cut_glueR_glueL]
    exact (D.slabBelow_eq_foldTile_iff 1 _ 0 _).2 ⟨a, rfl, rfl, Subtype.ext (by simp [downArm])⟩
  have h₁ : HasShape (Class.hglue (Class.id (glue R f')) η) Q₁ := by
    refine (hasShape_id (glue R f')).hglue hη Q₁ k₁ k₂
      (D.continuous_slabBelow.subtype_mk _) (hjηc.subtype_mk _)
      (fun z z' h => D.injective_slabBelow (congrArg Subtype.val h))
      (fun z z' h => hjηi (congrArg Subtype.val h)) ?_ ?_
      (fun p => (isGluing_glueL_glueR _ _).desc_left (fun x => k₁ (0, x))
        (fun z => k₂ (Qη.src z)) p)
      (fun p => (isGluing_glueL_glueR _ _).desc_right (f₁ := fun x => k₁ (0, x))
        (f₂ := fun z => k₂ (Qη.src z)) seamS p)
      (fun p => (isGluing_glueL_glueR _ _).desc_left (fun x => k₁ (1, x))
        (fun z => k₂ (Qη.tgt z)) p)
      (fun p => (isGluing_glueL_glueR _ _).desc_right (f₁ := fun x => k₁ (1, x))
        (f₂ := fun z => k₂ (Qη.tgt z)) seamT p)
      (fun c => rfl) (fun c => rfl)
    · refine eq_univ_of_forall ?_
      rintro ⟨z, ⟨w, rfl⟩ | hz⟩
      · exact .inl ⟨w, rfl⟩
      · obtain ⟨w, rfl⟩ := eη.symm ▸ hz
        exact .inr ⟨w, rfl⟩
    · rintro ⟨t, x⟩ w
      obtain ⟨⟨v, p⟩, rfl⟩ := hqη.surjective w
      constructor
      · intro h
        obtain ⟨a, hx, hp, hv⟩ := (D.slabBelow_eq_foldTile_iff t x v p).1
          ((congrArg Subtype.val h).trans (hjη _))
        exact ⟨(t, a), Prod.ext rfl hx, by rw [hp, hv, hqη.inSide]⟩
      · rintro ⟨⟨u, a⟩, hx, hw⟩
        obtain ⟨ht, hx'⟩ := Prod.ext_iff.1 hx
        change t = u at ht
        change x = (glue R f').outCollar (halfLineMk 0, a) at hx'
        clear hx
        subst ht hx'
        refine Subtype.ext ?_
        show D.slabBelow _ = jη _
        rw [hw, ← hqη.inSide, hjη]
        exact (D.slabBelow_eq_foldTile_iff _ _ _ _).2 ⟨a, rfl, rfl, rfl⟩
  -- the upper horizontal composite
  let Z₂ := range D.cofoldTile ∪ range D.slabAbove
  let l₁ : Qε.carrier → Z₂ := fun w => ⟨jε w, .inl (eε ▸ mem_range_self w)⟩
  let l₂ : I × (glue g g').carrier → Z₂ := fun z => ⟨_, .inr (mem_range_self z)⟩
  let Q₂ : CellShape (glue (glue R f) (glue g g')) (glue (cylinder A) (glue g g')) :=
    { carrier := Z₂
      src := (isGluing_glueL_glueR _ _).desc (fun x => l₁ (Qε.src x)) fun z => l₂ (0, z)
      tgt := (isGluing_glueL_glueR _ _).desc (fun x => l₁ (Qε.tgt x)) fun z => l₂ (1, z)
      inSide := fun c => l₁ (Qε.inSide c)
      outSide := fun c => l₂ (c.1, (glue g g').outCollar (halfLineMk 0, c.2)) }
  have seamS' : ∀ a, l₁ (Qε.src ((glue R f).outCollar (halfLineMk 0, a))) =
      l₂ (0, (glue g g').inCollar (halfLineMk 0, a)) := fun a => by
    refine Subtype.ext ?_
    show jε (Qε.src (glueR R f (f.outCollar (halfLineMk 0, a)))) = D.slabAbove _
    rw [← hqε.source_right, hjε]
    exact (D.cofoldTile_eq_slabAbove_iff _ _ _ _).2
      ⟨a, rfl, rfl, Subtype.ext (by simp [highArm])⟩
  have seamT' : ∀ a, l₁ (Qε.tgt ((cylinder A).outCollar (halfLineMk 0, a))) =
      l₂ (1, (glue g g').inCollar (halfLineMk 0, a)) := fun a =>
    Subtype.ext ((bandTgt _).trans (D.tgt_seam a))
  have h₂ : HasShape (Class.hglue ε (Class.id (glue g g'))) Q₂ := by
    refine hε.hglue (hasShape_id (glue g g')) Q₂ l₁ l₂ (hjεc.subtype_mk _)
      (D.continuous_slabAbove.subtype_mk _) (fun z z' h => hjεi (congrArg Subtype.val h))
      (fun z z' h => D.injective_slabAbove (congrArg Subtype.val h)) ?_ ?_
      (fun p => (isGluing_glueL_glueR _ _).desc_left (fun x => l₁ (Qε.src x))
        (fun z => l₂ (0, z)) p)
      (fun p => (isGluing_glueL_glueR _ _).desc_right (f₁ := fun x => l₁ (Qε.src x))
        (f₂ := fun z => l₂ (0, z)) seamS' p)
      (fun p => (isGluing_glueL_glueR _ _).desc_left (fun x => l₁ (Qε.tgt x))
        (fun z => l₂ (1, z)) p)
      (fun p => (isGluing_glueL_glueR _ _).desc_right (f₁ := fun x => l₁ (Qε.tgt x))
        (f₂ := fun z => l₂ (1, z)) seamT' p)
      (fun c => rfl) (fun c => rfl)
    · refine eq_univ_of_forall ?_
      rintro ⟨z, hz | ⟨w, rfl⟩⟩
      · obtain ⟨w, rfl⟩ := eε.symm ▸ hz
        exact .inl ⟨w, rfl⟩
      · exact .inr ⟨w, rfl⟩
    · rintro w ⟨t, x⟩
      obtain ⟨⟨v, p⟩, rfl⟩ := hqε.surjective w
      constructor
      · intro h
        obtain ⟨a, hp, hx, hv⟩ := (D.cofoldTile_eq_slabAbove_iff v p t x).1
          ((hjε _).symm.trans (congrArg Subtype.val h))
        exact ⟨(t, a), by rw [hp, hv, hqε.outSide], Prod.ext rfl hx⟩
      · rintro ⟨⟨u, a⟩, hw, hx⟩
        obtain ⟨ht, hx'⟩ := Prod.ext_iff.1 hx
        change t = u at ht
        change x = (glue g g').inCollar (halfLineMk 0, a) at hx'
        clear hx
        subst ht hx'
        refine Subtype.ext ?_
        show jε _ = D.slabAbove _
        rw [hw, ← hqε.outSide, hjε]
        exact (D.cofoldTile_eq_slabAbove_iff _ _ _ _).2 ⟨a, rfl, rfl, rfl⟩
  -- the middle level
  have cut₁ : ∀ s, (Q₁.tgt s : Z₁).1 = D.cut s := fun s => by
    rcases glue_cases _ _ s with ⟨x, rfl⟩ | ⟨z, rfl⟩
    · rw [cut_glueL]
      exact congrArg Subtype.val ((isGluing_glueL_glueR _ _).desc_left
        (fun x => k₁ (1, x)) (fun z => k₂ (Qη.tgt z)) x)
    · exact (congrArg Subtype.val ((isGluing_glueL_glueR _ _).desc_right
        (f₁ := fun x => k₁ (1, x)) seamT z)).trans (tgtη z)
  have src₂L : ∀ x, (Q₂.src (glueL (glue R f) (glue g g') x) : Z₂).1 = jε (Qε.src x) := fun x =>
    congrArg Subtype.val ((isGluing_glueL_glueR _ _).desc_left
      (fun x => l₁ (Qε.src x)) (fun z => l₂ (0, z)) x)
  have src₂R : ∀ z, (Q₂.src (glueR (glue R f) (glue g g') z) : Z₂).1 = D.slabAbove (0, z) :=
    fun z => congrArg Subtype.val ((isGluing_glueL_glueR _ _).desc_right
      (f₁ := fun x => l₁ (Qε.src x)) seamS' z)
  have middle : ∀ w, (Q₂.src (middleIncl R f g g' w) : Z₂).1 =
      up (0, D.upperHalfData.squeeze w) := fun w => by
    rcases glue_cases f g w with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · rw [middleIncl_glueL, src₂L, ← hqε.source_right, hjε]
      exact congrArg up (D.upperHalfData.kappa_bottom (.inl rfl))
    · rw [middleIncl_glueR, src₂R, slabAbove_glueL]
      exact congrArg up (D.upperHalfData.tee_bottom q)
  have cut₂ : ∀ s, (Q₂.src (μ s) : Z₂).1 = D.cut s := fun s => by
    have viaMiddle : ∀ z, (Q₂.src (μ (middleIncl R f' g g' z)) : Z₂).1 =
        D.cut (middleIncl R f' g g' z) := fun z => by
      rw [hμF, middle, cut_middleIncl]
    rcases glue_cases _ _ s with ⟨x, rfl⟩ | ⟨z, rfl⟩
    · rcases glue_cases R f' x with ⟨x, rfl⟩ | ⟨q, rfl⟩
      · rw [hμR, cut_glueL, slabBelow_glueL, src₂L, ← D.r.apply_symm_apply x, ← hqε.source_left,
          hjε, D.r.symm_apply_apply]
        exact congrArg up ((D.upperHalfData.kappa_eq_rho_iff _ _).2 ⟨rfl, rfl, .inl rfl⟩)
      · rw [← middleIncl_glueL R f' g g' q]
        exact viaMiddle _
    · rcases glue_cases g g' z with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · rw [← middleIncl_glueR R f' g g' q]
        exact viaMiddle _
      · rw [hμg, src₂R, slabAbove_glueR, cut_glueR_glueR, unitInterval.symm_zero]
        exact congrArg D.down ((D.lowerHalfData.kappa_eq_rho_iff
          (unitInterval.symm 1, D.rg.symm q) (1, D.rg.symm q)).2
          ⟨rfl, rfl, .inl unitInterval.symm_one⟩).symm
  -- the vertical composite
  have : T2Space D.shape.carrier := inferInstanceAs (T2Space (I × (glue f g).carrier))
  refine h₁.vcomp (h₂.ofDiffeo_vcomp μ) D.shape Subtype.val Subtype.val continuous_subtype_val
    continuous_subtype_val Subtype.val_injective Subtype.val_injective ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show range (Subtype.val : Z₁ → _) ∪ range (Subtype.val : Z₂ → _) = univ
    rw [Subtype.range_coe, Subtype.range_coe]
    exact D.cover
  · intro x y
    constructor
    · intro h
      obtain ⟨s, hs⟩ := D.exists_cut_eq x.2 (h ▸ y.2)
      exact ⟨s, Subtype.ext (hs.symm.trans (cut₁ s).symm),
        Subtype.ext ((h.symm.trans hs.symm).trans (cut₂ s).symm)⟩
    · rintro ⟨s, rfl, rfl⟩
      exact (cut₁ s).trans (cut₂ s).symm
  · intro p
    rcases glue_cases _ _ p with ⟨x, rfl⟩ | ⟨z, rfl⟩
    · exact (D.src_glueL x).trans (congrArg Subtype.val
        ((isGluing_glueL_glueR _ _).desc_left (fun x => k₁ (0, x)) (fun z => k₂ (Qη.src z)) x)).symm
    · exact ((D.src_glueR z).trans (bandSrc z).symm).trans (congrArg Subtype.val
        ((isGluing_glueL_glueR _ _).desc_right (f₁ := fun x => k₁ (0, x))
          (f₂ := fun z => k₂ (Qη.src z)) seamS z)).symm
  · intro p
    rcases glue_cases _ _ p with ⟨z, rfl⟩ | ⟨x, rfl⟩
    · exact ((D.tgt_glueL z).trans (bandTgt z).symm).trans (congrArg Subtype.val
        ((isGluing_glueL_glueR _ _).desc_left (fun x => l₁ (Qε.tgt x)) (fun z => l₂ (1, z)) z)).symm
    · exact (D.tgt_glueR x).trans (congrArg Subtype.val
        ((isGluing_glueL_glueR _ _).desc_right (f₁ := fun x => l₁ (Qε.tgt x))
          (f₂ := fun z => l₂ (1, z)) seamT' x)).symm
  · intro u a
    refine (D.inSide_lower (half_lowerHalf u) a).trans ?_
    show up _ = D.slabBelow (u, glueL R f' (R.inCollar (halfLineMk 0, a)))
    rw [firstHalf_lowerHalf, slabBelow_glueL, ← D.r_outCollar, D.r.symm_apply_apply,
      ← colScaled_zero D.δ f.outCollar]
    rfl
  · intro u a
    show D.inSide (upperHalf u, a) = jε (Qε.inSide (u, a))
    rw [← hqε.inSide, hjε]
    by_cases h : ((upperHalf u : I) : ℝ) ≤ 1 / 2
    · have hu : u = 0 := Subtype.ext (by
        show (u : ℝ) = 0
        rw [coe_upperHalf] at h
        linarith [u.2.1])
      subst hu
      rw [D.inSide_lower h, show firstHalf (upperHalf 0) h = 1 from
        Subtype.ext (by simp [firstHalf, coe_upperHalf]), ← colScaled_zero D.δ f.outCollar]
      exact congrArg up ((D.upperHalfData.kappa_eq_rho_iff (lowArm 0, D.upperHalfData.eA (0, a))
        (1, D.upperHalfData.eA (0, a))).2 ⟨rfl, rfl, .inl (Subtype.ext (by simp [lowArm]))⟩).symm
    · rw [inSide, dif_neg h, show secondHalf (upperHalf u) h = u from
        Subtype.ext (by simp [secondHalf, coe_upperHalf]; ring)]
  · intro u a
    show D.outSide (lowerHalf u, a) = jη (Qη.outSide (u, a))
    rw [← hqη.outSide, hjη, outSide, dif_pos (half_lowerHalf u), firstHalf_lowerHalf]
  · intro u a
    show D.outSide (upperHalf u, a) = D.slabAbove (u, (glue g g').outCollar (halfLineMk 0, a))
    by_cases h : ((upperHalf u : I) : ℝ) ≤ 1 / 2
    · have hu : u = 0 := Subtype.ext (by
        show (u : ℝ) = 0
        rw [coe_upperHalf] at h
        linarith [u.2.1])
      subst hu
      rw [D.outSide_lower h, show firstHalf (upperHalf 0) h = 1 from
        Subtype.ext (by simp [firstHalf, coe_upperHalf])]
      show _ = D.slabAbove (0, glueR g g' (g'.outCollar (halfLineMk 0, a)))
      rw [slabAbove_glueR, ← D.rg_inCollar, D.rg.symm_apply_apply, ← colScaled_zero D.δ g.inCollar,
        unitInterval.symm_zero]
      exact congrArg D.down ((D.lowerHalfData.kappa_eq_rho_iff _ _).2
        ⟨rfl, rfl, .inl (Subtype.ext (by simp [upArm]; norm_num))⟩)
    · rw [outSide, dif_neg h, show secondHalf (upperHalf u) h = u from
        Subtype.ext (by simp [secondHalf, coe_upperHalf]; ring)]

end MateData

end BordismPresentation.Rigidity
