/-
Gluing the cap to a cobordism which is straight near its end, on the same bordism.
-/
import Canon.DGGPR.StateSpace.Proofs.Linking.Capped
import Canon.DGGPR.StateSpace.Proofs.Presentation.SitePair

/-!
# Gluing a cap on the same bordism

A decorated cobordism to the surface under a finger whose figure is straight below height `4`
glues with the cap to a decorated cobordism on the same bordism with the same weight whose figure
is the capped one.  A pushed down finger is the capping of its cut.

## Main results

* `FieldTheoryResults.DGGPR.exists_cap_gluing`: the gluing.
* `FieldTheoryResults.DGGPR.homMk_comp_capHom`: the same in the category of cobordisms.
* `FieldTheoryResults.DGGPR.exists_straight_of_isPushedDown`: pushed down fingers are capped cuts.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Manifold DGGPR DGGPR.Finger
open CGP (cylinderPoint)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R S : DecoratedSurface C} (σ : Site S)

/-- The figure near the seam of a gluing is moved along it into itself. -/
theorem eq_straight_at_seam {W : BordismB R.surface S.surface}
    {T : CobordismGraph (S := R) (S' := S) W} {P : Set (MarkedPoint C S.surface)} (hP : P.Finite)
    (hsupp : ∀ m ∈ P, W.outCollar (halfLineMk 1, m.pt) ∈ T.support)
    (hseam : ∀ z ∈ T.figure.1, ∀ y, z.1 = W.outCollar (halfLineMk 1, y) →
      y ∈ MarkedPoint.pt '' P)
    (hoff : ∀ z, (∀ y, z.1 ≠ W.outCollar (halfLineMk 1, y)) →
      z.1 ∈ W.outCollar '' {q | halfLineCoord q.1 ∈ Ioo (24 / 25 : ℝ) 2} →
      (z ∈ T.figure.1 ↔ z ∈ ribbonsOver (collarLine W.outCollar true) P
        {v | -outward true * v ∈ Ioo (24 / 25 : ℝ) 2}))
    (z : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)
    {y : S.surface.carrier} (hz : z.1 = W.outCollar (halfLineMk 1, y)) :
    z ∈ T.figure.1 ↔ z ∈ ribbonsOver (collarLine W.outCollar true) P
      {v | -outward true * v ∈ Ioo (24 / 25 : ℝ) 2} := by
  set c := W.outCollar
  set O := c '' {q | halfLineCoord q.1 ∈ Ioo (24 / 25 : ℝ) 2}
  set Pf := ribbonsOver (collarLine c true) P {v | -outward true * v ∈ Ioo (24 / 25 : ℝ) 2}
  obtain ⟨f, hf, hfd, hffix, hfc⟩ := exists_lineSqueeze (a := 24 / 25) (d := 99 / 100)
    (c := 3 / 2) (b := 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨φ, rfl⟩ := exists_lineDiffeomorph hf hfd hffix
  have hm : StrictMono φ := strictMono_of_deriv_pos hfd
  have hd : ∀ t, ∃ d > (0 : ℝ), HasDerivAt φ d t := fun t =>
    ⟨_, hfd t, (hf.differentiable (by simp) t).hasDerivAt⟩
  have hI : ∀ {t}, φ t ∈ Ioo (24 / 25 : ℝ) 2 ↔ t ∈ Ioo (24 / 25 : ℝ) 2 := fun {t} => by
    conv_lhs => rw [← hffix (24 / 25) (Or.inl le_rfl), ← hffix 2 (Or.inr le_rfl)]
    exact and_congr hm.lt_iff_lt hm.lt_iff_lt
  have h1ne : φ 1 ≠ 1 := ((hfc 1 (by norm_num)).trans_lt (by norm_num)).ne
  let γ := collarTwistOfDiffeomorph W.isLocalDiffeomorph_outCollar W.injective_outCollar φ hm
    (hffix 0 (Or.inl (by norm_num))) fun t ht => hffix t (Or.inr ht)
  have hγc : ∀ u, 0 ≤ u → ∀ x, γ (c (halfLineMk u, x)) = c (halfLineMk (φ u), x) :=
    fun u hu x => by
      show collarTwist c φ _ = _
      rw [collarTwist_apply W.injective_outCollar, halfLineMap_mk _ hu]
  have hγe : CGP.IsBordismEquiv W W γ :=
    ⟨W.orientation.preserves_collarTwistOfDiffeomorph W.isLocalDiffeomorph_outCollar
        W.injective_outCollar φ hm (hffix 0 (Or.inl (by norm_num))) fun t ht => hffix t (Or.inr ht),
      ⟨1, one_pos, fun p _ => collarTwist_of_notMem_range
        (fun h => disjoint_left.1 W.disjoint_range ⟨p, rfl⟩ h) _⟩,
      ⟨1 / 2, by norm_num, fun p hp => collarTwist_apply_of_eq W.injective_outCollar
        (hffix _ (Or.inl (by linarith [show halfLineCoord p.1 < 1 / 2 from hp])))⟩⟩
  have hγO : ∀ w, γ w ∈ O ↔ w ∈ O := by
    intro w
    constructor
    · rintro ⟨⟨a, x⟩, ha, e⟩
      have ha' : halfLineCoord a ∈ Ioo (24 / 25 : ℝ) 2 := ha
      obtain ⟨t, (ht : φ t = halfLineCoord a)⟩ := φ.surjective (halfLineCoord a)
      have ht' : t ∈ Ioo (24 / 25 : ℝ) 2 := hI.1
        (show φ t ∈ Ioo (24 / 25 : ℝ) 2 by rw [ht]; exact ha')
      have ht0 : (0 : ℝ) ≤ t := le_trans (by norm_num) ht'.1.le
      refine ⟨(halfLineMk t, x), ?_, γ.injective ?_⟩
      · show halfLineCoord (halfLineMk t) ∈ Ioo (24 / 25 : ℝ) 2
        rwa [halfLineCoord_mk_of_nonneg ht0]
      · show γ (c _) = γ w
        rw [hγc t ht0, ht, halfLineMk_coord, e]
    · rintro ⟨⟨a, x⟩, ha, rfl⟩
      refine ⟨(halfLineMk (φ (halfLineCoord a)), x), ?_, ?_⟩
      · have h := hI.2 (show halfLineCoord a ∈ Ioo (24 / 25 : ℝ) 2 from ha)
        show halfLineCoord (halfLineMk (φ (halfLineCoord a))) ∈ Ioo (24 / 25 : ℝ) 2
        rwa [halfLineCoord_mk_of_nonneg (le_trans (by norm_num) h.1.le)]
      · rw [← hγc _ (halfLineCoord_nonneg a), halfLineMk_coord]
  -- the straight ribbons are moved into themselves
  have hPγ : ∀ z, z ∈ (BordismFigure.map γ ((Pf, ∅) : BordismFigure C W.carrier)).1 ↔ z ∈ Pf :=
      fun z => by
    show z ∈ (fun z => _) '' ribbonsOver (collarLine c true) P
      {v | -outward true * v ∈ Ioo (24 / 25 : ℝ) 2} ↔ _
    rw [image_ribbonsOver (Ψ := collarLine c true)
      (I := {v | -outward true * v ∈ Ioo (24 / 25 : ℝ) 2})
      (f := fun v => -outward true * φ (-outward true * v)) (Ψ' := collarLine c true)
      (fun p _ v _ => γ.mdifferentiable (by simp) _)
      (fun v hv x => mdifferentiableAt_collarLine W.isLocalDiffeomorph_outCollar
        (lt_trans (by norm_num) hv.1) x)
      (fun v hv x => mdifferentiableAt_collarLine W.isLocalDiffeomorph_outCollar
        (by rw [DGGPR.outward_mul_self]; exact lt_trans (by norm_num) (hI.2 hv).1) x)
      (fun v _ => ?_) (isOpen_Ioo.preimage (by fun_prop)) fun v hv x => ?_]
    · suffices h : (fun v : ℝ => -outward true * φ (-outward true * v)) ''
          {v | -outward true * v ∈ Ioo (24 / 25 : ℝ) 2} =
          {v | -outward true * v ∈ Ioo (24 / 25 : ℝ) 2} by rw [h]
      ext v
      constructor
      · rintro ⟨w, hw, rfl⟩
        show -outward true * (-outward true * φ (-outward true * w)) ∈ Ioo (24 / 25 : ℝ) 2
        rw [DGGPR.outward_mul_self]
        exact hI.2 hw
      · intro hv
        obtain ⟨t, (ht : φ t = -outward true * v)⟩ := φ.surjective (-outward true * v)
        refine ⟨-outward true * t, ?_, ?_⟩
        · show -outward true * (-outward true * t) ∈ Ioo (24 / 25 : ℝ) 2
          rw [DGGPR.outward_mul_self]
          exact hI.1 (show φ t ∈ Ioo (24 / 25 : ℝ) 2 by rw [ht]; exact hv)
        · simp only [DGGPR.outward_mul_self, ht]
    · obtain ⟨d, hd0, hdt⟩ := hd (-outward true * v)
      refine ⟨d, hd0, ((hdt.comp v ((hasDerivAt_id v).const_mul (-outward true))).const_mul
        (-outward true)).congr_deriv ?_⟩
      simp [outward]
    · show γ (c _) = c _
      rw [hγc _ (le_trans (by norm_num) hv.1.le), DGGPR.outward_mul_self]
  set F : Set W.carrier := (fun m : MarkedPoint C S.surface => c (halfLineMk 1, m.pt)) '' P ∪
    (fun m : MarkedPoint C S.surface => c (halfLineMk (φ 1), m.pt)) '' P
  have hF : F.Finite := (hP.image _).union (hP.image _)
  have hφ1 : φ 1 ∈ Ioo (24 / 25 : ℝ) 2 := hI.2 ⟨by norm_num, by norm_num⟩
  have hTG : (T.map γ hγe).figure = T.figure.map γ := T.figure_map γ hγe
  have hmem : ∀ z, z.1 ∈ O → z.1 ∉ F →
      (z ∈ (T.map γ hγe).figure.1 ↔ z ∈ Pf) ∧ (z ∈ T.figure.1 ↔ z ∈ Pf) := by
    intro z hzO hzF
    constructor
    · rw [hTG, ← hPγ z]
      constructor <;> rintro ⟨z₀, hz₀, rfl⟩ <;> refine ⟨z₀, ?_, rfl⟩ <;>
        [refine (hoff z₀ (fun y e => hzF ?_) ((hγO _).1 hzO)).1 hz₀;
         refine (hoff z₀ (fun y e => hzF ?_) ((hγO _).1 hzO)).2 hz₀]
      · obtain ⟨m, hm', rfl⟩ := hseam z₀ hz₀ y e
        exact Or.inr ⟨m, hm', by show c _ = γ z₀.1; rw [e, hγc 1 zero_le_one]⟩
      · obtain ⟨m, hm', v, -, hzv⟩ := mem_ribbonsOver_iff.1 hz₀
        have e' := e
        rw [fst_of_mem_coreFigure hzv, collarLine] at e'
        obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (W.injective_outCollar e')
        exact Or.inr ⟨m, hm', by show c _ = γ z₀.1; rw [e, hγc 1 zero_le_one]⟩
    · refine ⟨fun hz' => (hoff z (fun y e => hzF ?_) hzO).1 hz',
        fun hz' => (hoff z (fun y e => hzF ?_) hzO).2 hz'⟩
      · obtain ⟨m, hm', rfl⟩ := hseam z hz' y e
        exact Or.inl ⟨m, hm', e.symm⟩
      · obtain ⟨m, hm', v, -, hzv⟩ := mem_ribbonsOver_iff.1 hz'
        have e' := e
        rw [fst_of_mem_coreFigure hzv, collarLine] at e'
        obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (W.injective_outCollar e')
        exact Or.inl ⟨m, hm', e.symm⟩
  -- the points over marked points at a height other than `1`
  have hpt : ∀ m ∈ P, ∀ t ∈ Ioo (24 / 25 : ℝ) 2, t ≠ 1 →
      c (halfLineMk t, m.pt) ∈ T.support := fun m hm' t ht hne => by
    have ht0 : (0 : ℝ) ≤ t := le_trans (by norm_num) ht.1.le
    obtain ⟨w, hw⟩ := coreFigure_nonempty (collarLine c true) m (-t)
    have e : w.1 = c (halfLineMk t, m.pt) := by
      rw [fst_of_mem_coreFigure hw, collarLine]
      simp [outward]
    refine e ▸ (T.fst_mem_of_mem_figure ((hoff w (fun y h => hne ?_) ?_).2
      (mem_ribbonsOver_iff.2 ⟨m, hm', _, by simpa [outward] using ht, hw⟩))).1
    · have h' := congrArg halfLineCoord (Prod.ext_iff.1 (W.injective_outCollar (e.symm.trans h))).1
      rwa [halfLineCoord_mk_of_nonneg ht0, halfLineCoord_mk_of_nonneg zero_le_one] at h'
    · refine ⟨_, ?_, e.symm⟩
      show halfLineCoord (halfLineMk t) ∈ Ioo (24 / 25 : ℝ) 2
      rwa [halfLineCoord_mk_of_nonneg ht0]
  have hall : ∀ m ∈ P, ∀ t ∈ Ioo (24 / 25 : ℝ) 2, c (halfLineMk t, m.pt) ∈ T.support :=
    fun m hm' t ht => by
      rcases eq_or_ne t 1 with rfl | h
      exacts [hsupp m hm', hpt m hm' t ht h]
  have hboth : ∀ w ∈ F, w ∈ T.support ∧ w ∈ (T.map γ hγe).support := by
    intro w hw
    rw [T.support_map γ hγe]
    obtain ⟨m, hm', t, ht, rfl⟩ :
        ∃ m ∈ P, ∃ t ∈ Ioo (24 / 25 : ℝ) 2, c (halfLineMk t, m.pt) = w := by
      rcases hw with ⟨m, hm', rfl⟩ | ⟨m, hm', rfl⟩
      exacts [⟨m, hm', 1, ⟨by norm_num, by norm_num⟩, rfl⟩, ⟨m, hm', φ 1, hφ1, rfl⟩]
    refine ⟨hall m hm' t ht, ?_⟩
    obtain ⟨u, (hu : φ u = t)⟩ := φ.surjective t
    have hu' : u ∈ Ioo (24 / 25 : ℝ) 2 := hI.1 (show φ u ∈ Ioo (24 / 25 : ℝ) 2 by rw [hu]; exact ht)
    exact ⟨_, hall m hm' u hu', by rw [hγc u (le_trans (by norm_num) hu'.1.le), hu]⟩
  have hO : IsOpen O := W.isLocalDiffeomorph_outCollar.isOpenMap _
    ((isOpen_Ioo.preimage (contMDiff_halfLineCoord (n := ∞)).continuous).preimage continuous_fst)
  have h₁ := CobordismGraph.figure_fst_subset_on T (T.map γ hγe) hF hO
    (fun w hw => (hboth w hw.2).2)
    fun w ⟨hw, hwF, hwO⟩ => (hmem w hwO hwF).1.2 ((hmem w hwO hwF).2.1 hw)
  have h₂ := CobordismGraph.figure_fst_subset_on (T.map γ hγe) T hF hO
    (fun w hw => (hboth w hw.2).1)
    fun w ⟨hw, hwF, hwO⟩ => (hmem w hwO hwF).2.2 ((hmem w hwO hwF).1.1 hw)
  have hzO : z.1 ∈ O := ⟨_, (show halfLineCoord (halfLineMk 1) ∈ Ioo (24 / 25 : ℝ) 2 by
    rw [halfLineCoord_mk_of_nonneg zero_le_one]; norm_num), hz.symm⟩
  have hzF : ∀ z₀ : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C,
      γ z₀.1 = z.1 → ∀ y', z₀.1 ≠ c (halfLineMk 1, y') := fun z₀ e y' e' => by
    have h := (congrArg γ e').symm.trans (e.trans hz)
    rw [hγc 1 zero_le_one] at h
    have h' := congrArg halfLineCoord (Prod.ext_iff.1 (W.injective_outCollar h)).1
    rw [halfLineCoord_mk_of_nonneg (le_trans (by norm_num) hφ1.1.le),
      halfLineCoord_mk_of_nonneg zero_le_one] at h'
    exact h1ne h'
  constructor
  · intro hz'
    obtain ⟨z₀, hz₀, rfl⟩ := hTG ▸ h₁ ⟨hz', hzO⟩
    exact (hPγ _).1 ⟨z₀, (hoff z₀ (hzF z₀ rfl) ((hγO _).1 hzO)).1 hz₀, rfl⟩
  · intro hz'
    obtain ⟨z₀, hz₀, rfl⟩ := (hPγ z).2 hz'
    exact h₂ ⟨hTG ▸ ⟨z₀, (hoff z₀ (hzF z₀ rfl) ((hγO _).1 hzO)).2 hz₀, rfl⟩, hzO⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The incoming end of the cylinder carries the Lagrangian subspace to itself. -/
theorem pullLagrangian_cylinder (S : DecoratedSurface C) :
    (BordismB.cylinder S.surface).pullLagrangian S.lagrangian = S.lagrangian := by
  have hcm : CGP.IsCylinderMap (BordismB.cylinder S.surface)
      (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) (BordismB.cylinderDiffeomorph S.surface) :=
    CGP.isCylinderMap_cylinder S.surface
  rw [hcm.pullLagrangian_eq S.lagrangian]
  rw [show (⟨Diffeomorph.refl (𝓡 2) S.surface.carrier ∞,
      (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞).continuous⟩ :
        C(S.surface.carrier, S.surface.carrier)) = ContinuousMap.id S.surface.carrier from rfl,
    AlgebraicTopology.singularCohomologyB.map_id, Submodule.map_id]

/-- A map carrying the cylinder to the collar below height `1` carries vertical ribbons to straight
ribbons and the cap to the arch and straight ribbons. -/
theorem image_cylinder {W : BordismB R.surface S.surface}
    {jC : (BordismB.cylinder S.surface).carrier → W.carrier}
    (hjC : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      jC (cylinderPoint S.surface t x) = collarLine W.outCollar true (reparam t - 1, x))
    (hjCd : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) jC (cylinderPoint S.surface t x))
    (hjCw : ∀ p ∈ slab, jC (σ.capWindow p) = σ.outWindow W p) :
    (∀ P : Set (MarkedPoint C S.surface), (BordismFigure.map jC
      ((ribbonsOver (fun q => cylinderPoint S.surface q.1 q.2) P (Ioo (0 : ℝ) 1), ∅) :
        BordismFigure C (BordismB.cylinder S.surface).carrier)).1 = straightRibbons W P 1) ∧
      (σ.capGraph.figure.map jC).1 = cleanRibbons σ W 1 := by
  have hβ := isCylinderReparam_reparam
  have hβd : ∀ t, ∃ d > (0 : ℝ), HasDerivAt (fun t => reparam t - 1) d t := fun t =>
    ⟨_, hβ.deriv_pos t, ((hβ.contDiff.differentiable (by simp) t).hasDerivAt).sub_const 1⟩
  have hγi : (fun t => reparam t - 1) '' Ioo 0 1 =
      {v | -outward true * v ∈ Ioo (0 : ℝ) 1} := by
    rw [image_Ioo_of_hasDerivAt (fun a b h => sub_lt_sub_right (hβ.strictMono h) 1) hβd
      zero_le_one, hβ.apply_zero, hβ.apply_one]
    ext v
    simp only [outward, if_true, mem_ofPred_eq, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hlow : ∀ P : Set (MarkedPoint C S.surface), (BordismFigure.map jC
      ((ribbonsOver (fun q => cylinderPoint S.surface q.1 q.2) P (Ioo (0 : ℝ) 1), ∅) :
        BordismFigure C (BordismB.cylinder S.surface).carrier)).1 = straightRibbons W P 1 := by
    intro P
    show (fun z => _) '' _ = _
    rw [straightRibbons, ← hγi]
    exact image_ribbonsOver (fun p _ t ht => hjCd t ht p.pt)
      (fun t ht x => ((CGP.contMDiffOn_cylinderPoint S.surface).contMDiffAt
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)).mdifferentiableAt (by simp))
      (fun t ht x => mdifferentiableAt_collarLine W.isLocalDiffeomorph_outCollar
        (hγi.subset (mem_image_of_mem _ ht)).1 x)
      (fun t _ => hβd t) isOpen_Ioo fun t ht x => hjC t (Ioo_subset_Icc_self ht) x
  refine ⟨hlow, ?_⟩
  show _ '' σ.capGraph.figure.1 = _
  rw [σ.figure_capGraph, image_union, cleanRibbons, ← hlow S.marks,
    show {b : ℝ | arch b 2 < 1} = {b | b ^ 2 < 1 / 2} from
      Set.ext fun b => arch_height_lt_one_iff b]
  refine congrArg (_ ∪ ·) (image_archBand _ (fun b hb => σ.mdifferentiableAt_capWindow
    (capHeight_mem_Ioo (arch_height_mem_Ioo hb)))
    (fun b hb => hjCd _ (capHeight_mem_Ioo (arch_height_mem_Ioo hb)) _) fun b hb => ?_)
  filter_upwards [isOpen_slab.mem_nhds (show arch b ∈ slab from arch_height_mem_Ioo hb)]
    with p hp
  exact hjCw p hp

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Between the heights `24 / 25` and `2` capped straight legs are straight. -/
theorem capped_mem_straight {W : BordismB R.surface S.surface} {Φ : BordismFigure C W.carrier}
    (hA : MatchesBelow W (capped (S := S) W σ Φ) 4 (cleanRibbons σ W 4))
    (z : Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)
    (hzO : z.1 ∈ W.outCollar '' {q | halfLineCoord q.1 ∈ Ioo (24 / 25 : ℝ) 2}) :
    z ∈ (capped (S := S) W σ Φ).1 ↔ z ∈ ribbonsOver (collarLine W.outCollar true) σ.surface.marks
      {v | -outward true * v ∈ Ioo (24 / 25 : ℝ) 2} := by
  obtain ⟨q, hq, hqe⟩ := hzO
  have hqh : halfLineCoord q.1 ∈ Ioo (24 / 25 : ℝ) 2 := hq
  have hz4 : z.1 ∈ collarBelow W 4 := ⟨q, lt_trans hqh.2 (by norm_num), hqe⟩
  have hht : ∀ {m : MarkedPoint C S.surface} {v : ℝ}, 0 ≤ -outward true * v →
      z ∈ coreFigure (collarLine W.outCollar true) m v →
        -outward true * v ∈ Ioo (24 / 25 : ℝ) 2 := by
    intro m v hv hzv
    have h := hqe.trans (fst_of_mem_coreFigure hzv)
    rw [W.injective_outCollar h, halfLineCoord_mk_of_nonneg hv] at hqh
    exact hqh
  have hfeet := archBand_feet σ (W := W) (J := Ioo (24 / 25 : ℝ) 2)
    fun t ht => ⟨ht.1.le, ht.2.trans_le (le_trans (by norm_num)
      (five_le_shortTop.trans (shortTop_lt_moveTop.trans moveTop_lt_longTop).le))⟩
  rw [σ.marks_surface, ribbonsOver_marks_union]
  constructor
  · intro hz'
    rcases hA.1.subset ⟨hz', hz4⟩ with h | h
    · obtain ⟨m, hm', v, hv, hzv⟩ := mem_ribbonsOver_iff.1 h
      exact Or.inl (mem_ribbonsOver_iff.2 ⟨m, hm', v, hht hv.1.le hzv, hzv⟩)
    · obtain ⟨b, -, r⟩ := h
      refine Or.inr (hfeet.subset ⟨b, ?_, r⟩)
      obtain ⟨α, -, β, -, γ, rfl⟩ := r
      obtain rfl := W.injective_outCollar hqe
      rw [halfLineCoord_mk_of_nonneg (le_trans (by norm_num) (two_thirds_le_arch_height b))]
        at hqh
      exact hqh
  · rintro (h | h)
    · obtain ⟨m, hm', v, hv, hzv⟩ := mem_ribbonsOver_iff.1 h
      exact (hA.1.ge (Or.inl (mem_ribbonsOver_iff.2
        ⟨m, hm', v, ⟨lt_trans (by norm_num) hv.1, hv.2.trans (by norm_num)⟩, hzv⟩))).1
    · obtain ⟨b, hb, r⟩ := hfeet.ge h
      exact (hA.1.ge (Or.inr ⟨b, (show arch b 2 ∈ Ioo (24 / 25 : ℝ) 2 from hb).2.trans
        (by norm_num), r⟩)).1

/-- **Gluing the cap on the same bordism.**  The gluing of a cobordism straight below height `4`
with the cap has the capped figure and the same weight. -/
theorem exists_cap_gluing (W : BordismB R.surface S.surface)
    (G : CobordismGraph (S := R) (S' := σ.surface) W) (n : ℤ)
    (hM : MatchesBelow W G.figure 4 (straightRibbons W σ.surface.marks 4)) :
    ∃ X : CobordismGraph (S := R) (S' := S) W,
      X.figure = capped (S := S) W σ G.figure ∧
        (DecoratedCobordism.mk (S := R) (S' := σ.surface) W G n).IsGluing σ.cap ⟨W, X, n⟩ := by
  obtain ⟨X', hX'⟩ := DecoratedCobordism.exists_isGluing
    (DecoratedCobordism.mk (S := R) (S' := σ.surface) W G n) σ.cap
  obtain ⟨k₁, k₂, hk, hks, hk1, hk2, bil, hbil, hw⟩ := hX'
  obtain ⟨s, hs⟩ := exists_isCollarShift
  have hβ := isCylinderReparam_reparam
  set c := W.outCollar
  have hj := BordismB.isGluing_collarTwist_cylinderToOutCollar W (BordismB.cylinder S.surface)
    (BordismB.cylinderDiffeomorph S.surface) hs hβ (fun _ => rfl) (fun _ => rfl)
  set jC := BordismB.cylinderToOutCollar W (BordismB.cylinder S.surface)
    (BordismB.cylinderDiffeomorph S.surface) reparam
  set jW := collarTwist c s
  obtain ⟨ψ, hψ, hψ₁, hψ₂⟩ := hk.exists_isBordismEquiv hj
  obtain ⟨hTs, hT1, hT2⟩ :=
    DecoratedCobordism.joined_graph_map hk X'.graph hks hk1 hk2 ψ hψ hψ₁ hψ₂
  set X := X'.graph.map ψ hψ
  have hweight : X'.weight = n := by
    obtain ⟨bil', hbil', hL⟩ := S.isLagrangian
    have e : bil = bil' := hbil.eq (k := 1) hbil'
    subst e
    refine hw.trans ?_
    show n + 0 -
      bil.maslovIndexB _ _ ((BordismB.cylinder S.surface).pullLagrangian S.lagrangian) = n
    rw [pullLagrangian_cylinder]
    exact sub_eq_of_eq_add (congrArg (n + ·)
      (LinearMap.BilinForm.maslovIndexB_eq_zero_of_isotropic_right bil _ hL.1).symm)
  refine ⟨X, ?_, jW, jC, hj, hTs, hT1, hT2, bil, hbil, hweight ▸ hw⟩
  -- the two pieces
  have hjC : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      jC (cylinderPoint S.surface t x) = collarLine c true (reparam t - 1, x) := fun t ht x => by
    simp [jC, BordismB.cylinderToOutCollar, collarLine, c, CGP.cylinderDiffeomorph_cylinderPoint,
      projIcc_of_mem _ ht, outward]
  have hjCd : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) jC (cylinderPoint S.surface t x) :=
    fun t ht x => (hj.isLocalDiffeomorphAt_right _ fun h0 => by
      obtain ⟨y, hy⟩ := (mem_image_collar_zero_iff _ _).1 h0
      exact DecoratedCobordism.cylinderPoint_ne ht (Or.inl rfl) x y
        ((CGP.cylinder_inEnd_eq S.surface y).symm.trans hy.symm)).mdifferentiableAt (by simp)
  have hjWd : ∀ u, 0 < u → ∀ x,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) jW (c (halfLineMk u, x)) := fun u hu x =>
    (hj.isLocalDiffeomorphAt_left _ fun ⟨q, hq, e⟩ => by
      rw [W.injective_outCollar e] at hq
      exact hu.ne ((halfLineCoord_mk_of_nonneg hu.le).symm.trans hq).symm).mdifferentiableAt
        (by simp)
  have hβd : ∀ t, ∃ d > (0 : ℝ), HasDerivAt (fun t => reparam t - 1) d t := fun t =>
    ⟨_, hβ.deriv_pos t, ((hβ.contDiff.differentiable (by simp) t).hasDerivAt).sub_const 1⟩
  have hγi : (fun t => reparam t - 1) '' Ioo 0 1 =
      {v | -outward true * v ∈ Ioo (0 : ℝ) 1} := by
    rw [image_Ioo_of_hasDerivAt (fun a b h => sub_lt_sub_right (hβ.strictMono h) 1) hβd
      zero_le_one, hβ.apply_zero, hβ.apply_one]
    ext v
    simp only [outward, if_true, mem_ofPred_eq, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  obtain ⟨hlow, hC1⟩ := image_cylinder σ hjC hjCd
    fun p hp => (σ.outWindow_eq_comp W hp).symm
  obtain ⟨-, hfigA, hsqA⟩ := (isStraightBelow_of_matchesBelow (S := σ.surface) (L := 4) hM).absorb
    (show (3 : ℝ) < 4 by norm_num)
    W.isLocalDiffeomorph_outCollar W.injective_outCollar (s := s) (γ := fun t => reparam t - 1)
    hs.strictMono
    (fun t => ⟨_, hs.deriv_pos t, (hs.contDiff.differentiable (by simp) t).hasDerivAt⟩)
    hs.apply_zero hs.eq_self (fun t _ => hβd t)
    (fun t ht => by
      simp only [outward, if_true, mem_Icc]
      exact ⟨by linarith [hβ.le_one ht.2], by linarith [hβ.nonneg ht.1]⟩)
    hγi (jC := jC) hjC hjCd hjWd ((union_comm _ _).trans hj.range_union)
    {z | CGP.cylinderProj S.surface z ∈ MarkedPoint.pt '' σ.surface.marks} fun _ => Iff.rfl
  replace hfigA : {z ∈ G.figure.1 | z.1 ∉ range fun x => c (halfLineMk 1, x)} =
      straightRibbons W σ.surface.marks 1 ∪ (G.figure.map jW).1 :=
    hfigA.trans (congrArg (· ∪ (G.figure.map jW).1) (hlow σ.surface.marks))
  have hC2 : (σ.capGraph.figure.map jC).2 = ∅ := by
    show _ '' σ.capGraph.figure.2 = _
    rw [σ.figure_capGraph_snd]
    exact image_empty _
  have hT2' : X.figure.2 = G.figure.2 := by
    refine hT2.trans ?_
    show (G.figure.map jW).2 ∪ (σ.capGraph.figure.map jC).2 = _
    rw [hC2, union_empty]
    exact hsqA.symm
  refine Prod.ext ?_ hT2'
  set seam := range fun x => c (halfLineMk 1, x)
  have hseam : range (jW ∘ W.outEnd) = seam := congrArg range (funext fun x => by
    show collarTwist c s (c (halfLineMk 0, x)) = _
    rw [collarTwist_apply W.injective_outCollar, halfLineMap_mk _ le_rfl, hs.apply_zero])
  replace hT1 : {z ∈ X.figure.1 | z.1 ∉ seam} = (G.figure.map jW).1 ∪ cleanRibbons σ W 1 := by
    rw [← hseam, ← hC1]
    exact hT1
  have hs1 : ∀ u, 0 ≤ u → 1 ≤ s u := fun u hu => hs.apply_zero ▸ hs.strictMono.monotone hu
  have hjWnot : ∀ w, jW w ∉ collarBelow W 1 := by
    rintro w ⟨q, (hq : halfLineCoord q.1 < 1), e⟩
    by_cases hw : w ∈ range c
    · obtain ⟨⟨a, x⟩, rfl⟩ := hw
      rw [show jW (c (a, x)) = c (halfLineMap s a, x) from
        collarTwist_apply W.injective_outCollar _ (a, x), ← halfLineMk_coord a,
        halfLineMap_mk s (halfLineCoord_nonneg a)] at e
      obtain rfl := W.injective_outCollar e
      rw [halfLineCoord_mk_of_nonneg (zero_le_one.trans (hs1 _ (halfLineCoord_nonneg a)))] at hq
      exact (hs1 _ (halfLineCoord_nonneg a)).not_gt hq
    · rw [show jW w = w from collarTwist_of_notMem_range hw _] at e
      exact hw ⟨q, e⟩
  have hA : MatchesBelow W (capped (S := S) W σ G.figure) 4 (cleanRibbons σ W 4) :=
    matchesBelow_capped σ (by norm_num) (le_trans (by norm_num)
      (five_le_shortTop.trans (shortTop_lt_moveTop.trans moveTop_lt_longTop).le)) hM
  have hoff : ∀ z, z.1 ∉ seam → (z ∈ X.figure.1 ↔ z ∈ (capped (S := S) W σ G.figure).1) := by
    intro z hzs
    have e : z ∈ X.figure.1 ↔ z ∈ (G.figure.map jW).1 ∨ z ∈ cleanRibbons σ W 1 :=
      ⟨fun h => hT1.subset ⟨h, hzs⟩, fun h => (hT1.ge h).1⟩
    rw [e]
    by_cases hz1 : z.1 ∈ collarBelow W 1
    · have hclean := (hA.clean_mono (L' := 1) (by norm_num)).1
      refine ⟨?_, fun hz => Or.inr (hclean.subset ⟨hz, hz1⟩)⟩
      rintro (⟨w, -, rfl⟩ | h)
      exacts [absurd hz1 (hjWnot w.1), (hclean.ge h).1]
    · constructor
      · rintro (h | h)
        · exact Or.inl ⟨(hfigA.ge (Or.inr h)).1, fun hl => hz1 (legsBelow_subset σ le_rfl hl)⟩
        · exact absurd ((hA.clean_mono (L' := 1) (by norm_num)).1.ge h).2 hz1
      · rintro (⟨hzG, -⟩ | h)
        · rcases hfigA.subset ⟨hzG, hzs⟩ with h | h
          · obtain ⟨m, -, t, ht, hzt⟩ := fst_of_mem_straightRibbons h
            refine absurd ⟨_, ?_, hzt.symm⟩ hz1
            show halfLineCoord (halfLineMk t) < 1
            rw [halfLineCoord_mk_of_nonneg ht.1.le]
            exact ht.2
          · exact Or.inl h
        · obtain ⟨b, hb, hzb, -⟩ := fst_of_mem_archBand h
          exact absurd (hzb ▸ (outWindow_arch_mem_iff σ).2 hb) hz1
  ext z
  by_cases hzs : z.1 ∈ seam
  · obtain ⟨y, hy⟩ := hzs
    have hy' : z.1 = c (halfLineMk 1, y) := hy.symm
    rw [capped_mem_straight σ hA z ⟨_, by
      show halfLineCoord (halfLineMk 1) ∈ Ioo (24 / 25 : ℝ) 2
      rw [halfLineCoord_mk_of_nonneg zero_le_one]
      norm_num, hy⟩]
    refine eq_straight_at_seam (W := W) (T := X) σ.surface.finite_marks (fun m hm' => ?_)
      (fun w hw y' e => ?_)
      (fun w hw hwO => ?_) z hy'
    · show c (halfLineMk 1, m.pt) ∈ X.support
      rw [show c (halfLineMk 1, m.pt) = jW (W.outEnd m.pt) by
        show _ = collarTwist c s (c (halfLineMk 0, m.pt))
        rw [collarTwist_apply W.injective_outCollar, halfLineMap_mk _ le_rfl, hs.apply_zero]]
      exact hTs.ge (Or.inl ⟨_, (G.outEnd_mem_support_iff m.pt).2 ⟨m, hm', rfl⟩, rfl⟩)
    · obtain ⟨x, hx, hxe⟩ := DecoratedCobordism.fst_mem_of_mem_range_seam hj X hTs hw
        (hseam.ge ⟨y', e.symm⟩)
      have hxe' : collarTwist c s (c (halfLineMk 0, x)) = w.1 := hxe
      rw [collarTwist_apply W.injective_outCollar, halfLineMap_mk _ le_rfl, hs.apply_zero, e]
        at hxe'
      have hxy : x = y' := (Prod.ext_iff.1 (W.injective_outCollar hxe')).2
      exact hxy ▸ hx
    · exact (hoff w fun ⟨y', hy''⟩ => hw y' hy''.symm).trans (capped_mem_straight σ hA w hwO)
  · exact hoff z hzs

variable {L : CobordismLaws C}

/-- **Composing with the cap.**  A morphism to the surface under a finger, straight below height
`4`, followed by the cap is a filling on the same bordism with the capped figure. -/
theorem homMk_comp_capHom (W : BordismB R.surface S.surface)
    (G : CobordismGraph (S := R) (S' := σ.surface) W) (n : ℤ)
    (hMa : (DecoratedCobordism.mk (S := R) (S' := σ.surface) W G n).IsAdmissible)
    (hM : MatchesBelow W G.figure 4 (straightRibbons W σ.surface.marks 4)) :
    ∃ (X : CobordismGraph (S := R) (S' := S) W)
      (hX : (⟨W, X, n⟩ : DecoratedCobordism R S).IsAdmissible),
      X.figure = capped (S := S) W σ G.figure ∧
        Cob.homMk (S := (⟨R⟩ : Cob L)) (T := ⟨σ.surface⟩)
          (DecoratedCobordism.mk (S := R) (S' := σ.surface) W G n) hMa ≫ capHom σ =
          Cob.homMk (S := (⟨R⟩ : Cob L)) (T := ⟨S⟩) ⟨W, X, n⟩ hX := by
  obtain ⟨X, hfig, hg⟩ := exists_cap_gluing σ W G n hM
  exact ⟨X, hg.isAdmissible hMa σ.isAdmissible_cap, hfig,
    Cob.homMk_comp _ _ (hg.isAdmissible hMa σ.isAdmissible_cap) hg⟩

/-- **A pushed down finger is the capping of a straight graph.** -/
theorem exists_straight_of_isPushedDown {σ : Site S} {W : BordismB R.surface S.surface}
    {T : CobordismGraph (S := R) (S' := S) W} (hpd : σ.IsPushedDown T) :
    ∃ Z : CobordismGraph (S := R) (S' := σ.surface) W,
      MatchesBelow W Z.figure 4 (straightRibbons W σ.surface.marks 4) ∧
        capped (S := S) W σ Z.figure = T.figure := by
  obtain ⟨Z, hS, -, hout, hsq⟩ := hpd.exists_cut
  have hZ : MatchesBelow W Z.figure 4 (straightRibbons W σ.surface.marks 4) :=
    matchesBelow_of_isStraightBelow hS
  have hA := matchesBelow_capped σ (by norm_num) (le_trans (by norm_num)
    (five_le_shortTop.trans (shortTop_lt_moveTop.trans moveTop_lt_longTop).le)) hZ
  refine ⟨Z, hZ, Prod.ext (Set.ext fun z => ?_) hsq⟩
  by_cases hzU : z.1 ∈ collarBelow W 4
  · exact ⟨fun hz => ((hpd.figure_below (ε := 4) (by norm_num)).ge (hA.1.subset ⟨hz, hzU⟩)).1,
      fun hz => (hA.1.ge ((hpd.figure_below (ε := 4) (by norm_num)).subset ⟨hz, hzU⟩)).1⟩
  · constructor
    · rintro (⟨hz, -⟩ | hz)
      · exact (hout.subset ⟨hz, hzU⟩).1
      · obtain ⟨b, hb, hzb, -⟩ := fst_of_mem_archBand hz
        exact absurd (hzb ▸ (outWindow_arch_mem_iff σ).2
          (lt_trans (show arch b 2 < 1 from hb) (by norm_num))) hzU
    · exact fun hz => Or.inl ⟨(hout.ge ⟨hz, hzU⟩).1,
        fun hl => hzU (legsBelow_subset σ (by norm_num) hl)⟩

end FieldTheoryResults.DGGPR

end
