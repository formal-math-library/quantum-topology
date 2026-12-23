/-
The figure of a graph in a filling read along bands of two levels.
-/
import Canon.Lemmas.DGGPR.LawsHold.CollarAbsorption
import Canon.Lemmas.DGGPR.LawsHold.GluingCongr
import Canon.Lemmas.DGGPR.LawsHold.Support
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.LeafBand
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.LevelRescale

/-!
# The level of the band does not matter

The model handlebody glued to the cylinder is read as the rounded handlebody along the band of
every level.  Two readings differ by a map of the filling.  After a rescaling of the collar at the
end, which leaves the straight ribbons there alone, this map is an isomorphism of cobordisms.  So
a graph that one reading shows as a figure is, up to diffeomorphism, shown as the same figure by
the other.

## Main results

* `FieldTheoryResults.Orbifold.IsBandLevel.isBandReading`: the properties of a reading.
* `FieldTheoryResults.Orbifold.exists_relevelled`: the change of the level.
-/

open Set Filter Function Topology RibbonGraphB Manifold CategoryTheory MonoidalCategory DGGPR
open scoped Manifold ContDiff Topology
open SkeinStructure.GraphBasis (Model.bordism Model.surface Model.toSpace)

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- At a parameter of the collar at the end the band is the point at that level. -/
theorem bandMap_outCollar {g : ℕ} {m : ℝ} {c : ℝ → ℝ} (hc : IsBandLevel g m c) {u : ℝ}
    (hu : 0 ≤ u) (y : (atomSurface g).surface.carrier) :
    (bandMap hc ((BordismB.cylinder (atomSurface g).surface).outCollar (halfLineMk u, y))).1 =
      bandPoint g (y, c (1 - BordismB.collarProfile u)) := by
  show bandPoint g (y, c (BordismB.cylinderOutCollar _ (halfLineMk u, y)).1) = _
  rw [BordismB.cylinderOutCollar_fst, halfLineCoord_mk_of_nonneg hu]

variable {Cat : Type u} [Category.{v} Cat] [MonoidalCategory Cat] [RightRigidCategory Cat]
  {g : ℕ} {mS : Set (MarkedPoint Cat (atomSurface g).surface)} {fS : mS.Finite}
  {iS : mS.InjOn MarkedPoint.pt}
  {X : BordismB (DecoratedSurface.empty : DecoratedSurface Cat).surface (atomSurface g).surface}
  {j₁ : (Model.bordism g).carrier → X.carrier}
  {j₂ : (BordismB.cylinder (atomSurface g).surface).carrier → X.carrier}
  (hg : BordismB.IsGluing (Model.bordism g) (BordismB.cylinder (atomSurface g).surface) X j₁ j₂)
  {m m' : ℝ} {c c' : ℝ → ℝ} (hc : IsBandLevel g m c) (hc' : IsBandLevel g m' c')
  {j j' : X.carrier → ℝ × ℝ × ℝ} (hj₁ : ∀ x, j (j₁ x) = Model.toSpace g x)
  (hj₂ : ∀ z, j (j₂ z) = (bandMap hc z).1) (hj₁' : ∀ x, j' (j₁ x) = Model.toSpace g x)
  (hj₂' : ∀ z, j' (j₂ z) = (bandMap hc' z).1)

include hg hj₁ hj₂ in
omit [Category.{v} Cat] [MonoidalCategory Cat] [RightRigidCategory Cat] in
/-- **A reading along a band**: inside it is an oriented local diffeomorphism onto the open rounded
handlebody. -/
theorem IsBandLevel.isBandReading :
    (∀ x ∈ (𝓡∂ (2 + 1)).interior X.carrier,
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ j x ∧
        X.orientation.PreservesAt
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) j x) ∧
      InjOn j ((𝓡∂ (2 + 1)).interior X.carrier) ∧
      j '' (𝓡∂ (2 + 1)).interior X.carrier = openRounded g := by
  obtain ⟨i, hi, hii, hir, hi₁, hi₂⟩ := exists_bandReading hg
    (b := fun z => (bandMap hc z).1) (fun x y e => injective_bandMap hc (Subtype.ext e))
    (fun x hx => regular_bandMap hc fun h =>
      disjoint_left.1 (𝓡∂ (2 + 1)).disjoint_interior_boundary hx h)
    (image_bandMap_compl_top hc)
    (by
      filter_upwards [eventually_bandMap_inCollar hc] with u hu y
      exact congrArg Subtype.val (hu y))
  obtain rfl : i = j := funext fun x => by
    rcases hg.range_union.symm.subset (mem_univ x) with ⟨w, rfl⟩ | ⟨z, rfl⟩
    · rw [hi₁, hj₁]
    · rw [hi₂, hj₂]
  exact ⟨hi, hii, hir⟩

omit [Category.{v} Cat] [MonoidalCategory Cat] [RightRigidCategory Cat] in
/-- A point of the filling off its end is inside. -/
theorem outCollar_mem_interior {u : ℝ} (hu : 0 < u) (y : (atomSurface g).surface.carrier) :
    X.outCollar (halfLineMk u, y) ∈ (𝓡∂ (2 + 1)).interior X.carrier := by
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff, X.boundary_eq]
  rintro (⟨p, -, -⟩ | ⟨p, hp, e⟩)
  · exact isEmptyElim (α := (DecoratedSurface.empty : DecoratedSurface Cat).surface.carrier) p.2
  · obtain rfl := X.injective_outCollar e
    exact hu.ne' ((halfLineCoord_mk_of_nonneg hu.le).symm.trans hp)

omit [Category.{v} Cat] [MonoidalCategory Cat] [RightRigidCategory Cat] in
/-- A point of the boundary of the filling is at its end. -/
theorem exists_eq_outCollar_zero {x : X.carrier} (hx : x ∉ (𝓡∂ (2 + 1)).interior X.carrier) :
    ∃ y, X.outCollar (halfLineMk 0, y) = x := by
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff, not_not, X.boundary_eq] at hx
  rcases hx with ⟨p, -, -⟩ | ⟨⟨a, y⟩, hp, e⟩
  · exact isEmptyElim (α := (DecoratedSurface.empty : DecoratedSurface Cat).surface.carrier) p.2
  · refine ⟨y, ?_⟩
    rw [← e, Manifold.halfLine_ext (p := a) (q := halfLineMk 0)
      (hp.trans (halfLineCoord_mk_of_nonneg le_rfl).symm)]

/-- The map of the filling between two readings, resting at the end. -/
private def shift (j j' : X.carrier → ℝ × ℝ × ℝ) (x : X.carrier) : X.carrier :=
  open scoped Classical in
  if x ∈ (𝓡∂ (2 + 1)).interior X.carrier then
    haveI : Nonempty X.carrier := ⟨x⟩
    invFunOn j' ((𝓡∂ (2 + 1)).interior X.carrier) (j x)
  else x

include hg hj₁ hj₂ hj₁' hj₂' in
omit [Category.{v} Cat] [MonoidalCategory Cat] [RightRigidCategory Cat] in
/-- The map between two readings inside: it commutes with them and is an oriented local
diffeomorphism. -/
private theorem shift_spec {x : X.carrier} (hx : x ∈ (𝓡∂ (2 + 1)).interior X.carrier) :
    shift j j' x ∈ (𝓡∂ (2 + 1)).interior X.carrier ∧ j' (shift j j' x) = j x ∧
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (shift j j') x ∧
      X.orientation.PreservesAt X.orientation (shift j j') x := by
  obtain ⟨hj, -, hjr⟩ := IsBandLevel.isBandReading hg hc hj₁ hj₂
  obtain ⟨hj', hji', hjr'⟩ := IsBandLevel.isBandReading hg hc' hj₁' hj₂'
  set Ω := (𝓡∂ (2 + 1)).interior X.carrier
  have hΩ : IsOpen Ω := (𝓡∂ (2 + 1)).isOpen_interior (n := (∞ : ℕ∞ω)) (by simp)
  have : Nonempty X.carrier := ⟨x⟩
  obtain ⟨w, hw, e⟩ := hjr'.symm.subset (hjr ▸ mem_image_of_mem j hx)
  have hev : shift j j' =ᶠ[𝓝 x] invFunOn j' Ω ∘ j := by
    filter_upwards [hΩ.mem_nhds hx] with z hz
    rw [shift, if_pos hz]
    rfl
  have hval : shift j j' x = w := by
    rw [hev.self_of_nhds, comp_apply, ← e]
    exact hji'.leftInvOn_invFunOn hw
  have hinv : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (invFunOn j' Ω) (j x) :=
    e ▸ Manifold.isLocalDiffeomorphAt_invFunOn hΩ hji' hw (hj' w hw).1
  have hio : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      X.orientation (invFunOn j' Ω) (j' w) :=
    Manifold.Orientation.PreservesAt.of_comp_right (hj' w hw).2
      ((Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq
        (eventually_of_mem (hΩ.mem_nhds hw) fun z hz => (hji'.leftInvOn_invFunOn hz).symm))
      (e ▸ hinv.mdifferentiableAt (by simp)) ((hj' w hw).1.mdifferentiableAt (by simp))
  exact ⟨hval ▸ hw, hval ▸ e, Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
    ((hj x hx).1.comp _ _ hinv) hev.symm,
    (((e ▸ hio).comp (hj x hx).2 (hinv.mdifferentiableAt (by simp))
      ((hj x hx).1.mdifferentiableAt (by simp)))).congr_of_eventuallyEq hev.symm⟩

omit [Category.{v} Cat] [MonoidalCategory Cat] [RightRigidCategory Cat] in
/-- The map between two readings rests on the boundary. -/
private theorem shift_of_notMem {x : X.carrier} (hx : x ∉ (𝓡∂ (2 + 1)).interior X.carrier) :
    shift j j' x = x :=
  if_neg hx

include hg hj₁ hj₂ hj₁' hj₂' in
omit [Category.{v} Cat] [MonoidalCategory Cat] [RightRigidCategory Cat] in
/-- The map back undoes the map between two readings. -/
private theorem shift_shift (x : X.carrier) : shift j' j (shift j j' x) = x := by
  by_cases hx : x ∈ (𝓡∂ (2 + 1)).interior X.carrier
  · obtain ⟨hm, he, -⟩ := shift_spec hg hc hc' hj₁ hj₂ hj₁' hj₂' hx
    obtain ⟨hm', he', -⟩ := shift_spec hg hc' hc hj₁' hj₂' hj₁ hj₂ hm
    exact (IsBandLevel.isBandReading hg hc hj₁ hj₂).2.1 hm' hx (he'.trans he)
  · rw [shift_of_notMem hx, shift_of_notMem hx]

include hg hj₁ hj₂ hj₁' hj₂' in
omit [Category.{v} Cat] [MonoidalCategory Cat] [RightRigidCategory Cat] in
/-- Where the levels agree near the end the map between two readings rests near the end. -/
private theorem shift_eventually_rest (hev : ∀ᶠ h in 𝓝[≤] (1 : ℝ), c h = c' h) :
    ∃ ε > (0 : ℝ), ∀ p : EuclideanHalfSpace 1 × (atomSurface g).surface.carrier,
      p.1.1 0 < ε → shift j j' (X.outCollar p) = X.outCollar p := by
  obtain ⟨εX, hεX, hend⟩ := hg.exists_outCollar
  have ht : Tendsto (fun u => 1 - BordismB.collarProfile u) (𝓝[≥] (0 : ℝ)) (𝓝[≤] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : ContinuousAt (fun u : ℝ => 1 - u / (1 + 2 * u)) 0 :=
        continuousAt_const.sub (continuousAt_id.div
          (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) (by norm_num))
      simpa [BordismB.collarProfile] using h.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu using
        sub_le_self 1 (BordismB.collarProfile_nonneg hu)
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 (ht.eventually hev)
  refine ⟨min δ εX, lt_min hδ hεX, fun ⟨a, y⟩ ha => ?_⟩
  have ha' : halfLineCoord a < min δ εX := ha
  rcases (halfLineCoord_nonneg a).eq_or_lt with h0 | h0
  · refine shift_of_notMem fun hmem => ?_
    rw [← ModelWithCorners.compl_boundary, mem_compl_iff, X.boundary_eq] at hmem
    exact hmem (Or.inr ⟨(a, y), h0.symm, rfl⟩)
  · have hx := outCollar_mem_interior (X := X) h0 y
    rw [halfLineMk_coord] at hx
    obtain ⟨hm, he, -⟩ := shift_spec hg hc hc' hj₁ hj₂ hj₁' hj₂' hx
    refine (IsBandLevel.isBandReading hg hc' hj₁' hj₂').2.1 hm hx (he.trans ?_)
    rw [← hend (a, y) (ha'.trans_le (min_le_right _ _)), hj₂, hj₂', ← halfLineMk_coord a,
      bandMap_outCollar hc h0.le, bandMap_outCollar hc' h0.le]
    have e : c (1 - BordismB.collarProfile (halfLineCoord a)) =
        c' (1 - BordismB.collarProfile (halfLineCoord a)) :=
      hsub ⟨h0.le, ha'.trans_le (min_le_left _ _)⟩
    rw [e]

include hg hj₁ hj₂ hj₁' hj₂' in
omit [Category.{v} Cat] [MonoidalCategory Cat] [RightRigidCategory Cat] in
/-- With one slope the map between two readings is an isomorphism of cobordisms. -/
private theorem exists_shiftEquiv (hev : ∀ᶠ h in 𝓝[≤] (1 : ℝ), c h = c' h) :
    ∃ ψ : X.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X.carrier,
      CGP.IsBordismEquiv X X ψ ∧ ⇑ψ = shift j j' := by
  obtain ⟨ε, hε, hrest⟩ := shift_eventually_rest hg hc hc' hj₁ hj₂ hj₁' hj₂' hev
  obtain ⟨ε', hε', hrest'⟩ := shift_eventually_rest hg hc' hc hj₁' hj₂' hj₁ hj₂
    (hev.mono fun _ h => h.symm)
  have hnear : ∀ {i i' : X.carrier → ℝ × ℝ × ℝ} {δ : ℝ}, 0 < δ →
      (∀ p : EuclideanHalfSpace 1 × (atomSurface g).surface.carrier,
        p.1.1 0 < δ → shift i i' (X.outCollar p) = X.outCollar p) →
      ∀ x ∉ (𝓡∂ (2 + 1)).interior X.carrier, shift i i' =ᶠ[𝓝 x] id := fun {_ _ δ} hδ hr x hx => by
    obtain ⟨y, rfl⟩ := exists_eq_outCollar_zero hx
    have hU : IsOpen (X.outCollar '' {p | halfLineCoord p.1 < δ}) :=
      X.isLocalDiffeomorph_outCollar.isOpenMap _
        (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const)
    filter_upwards [hU.mem_nhds (mem_image_of_mem _
      (show halfLineCoord (halfLineMk 0) < δ by
        rw [halfLineCoord_mk_of_nonneg le_rfl]; exact hδ))] with z hz
    obtain ⟨p, hp, rfl⟩ := hz
    exact hr p hp
  have hsmooth : ∀ x, ContMDiffAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (shift j j') x := fun x => by
    by_cases hx : x ∈ (𝓡∂ (2 + 1)).interior X.carrier
    · exact (shift_spec hg hc hc' hj₁ hj₂ hj₁' hj₂' hx).2.2.1.contMDiffAt
    · exact contMDiffAt_id.congr_of_eventuallyEq (hnear hε hrest x hx)
  have hsmooth' : ∀ x, ContMDiffAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (shift j' j) x := fun x => by
    by_cases hx : x ∈ (𝓡∂ (2 + 1)).interior X.carrier
    · exact (shift_spec hg hc' hc hj₁' hj₂' hj₁ hj₂ hx).2.2.1.contMDiffAt
    · exact contMDiffAt_id.congr_of_eventuallyEq (hnear hε' hrest' x hx)
  refine ⟨{ toFun := shift j j'
            invFun := shift j' j
            left_inv := shift_shift hg hc hc' hj₁ hj₂ hj₁' hj₂'
            right_inv := shift_shift hg hc' hc hj₁' hj₂' hj₁ hj₂
            contMDiff_toFun := hsmooth
            contMDiff_invFun := hsmooth' }, ⟨fun x => ?_, ⟨1, one_pos, fun p _ => ?_⟩,
    ε, hε, hrest⟩, rfl⟩
  · by_cases hx : x ∈ (𝓡∂ (2 + 1)).interior X.carrier
    · exact (shift_spec hg hc hc' hj₁ hj₂ hj₁' hj₂' hx).2.2.2
    · exact (Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq
        (hnear hε hrest x hx).symm
  · exact isEmptyElim (α := (DecoratedSurface.empty : DecoratedSurface Cat).surface.carrier) p.2

include hg hj₁ hj₂ hj₁' hj₂' in
/-- A rescaling of the collar at the end leaves a figure alone that is straight there. -/
private theorem map_shift_eq {δ ε : ℝ} {f : ℝ → ℝ} (hf : StrictMono f)
    (hfd : ∀ t, ∃ d > (0 : ℝ), HasDerivAt f d t) (hf₀ : f 0 = 0) (hfδ : ∀ t, δ ≤ t → f t = t)
    (hδ : 0 < δ) (hδε : δ < ε)
    (hεX : ∀ p, p.1.1 0 < ε →
      j₂ ((BordismB.cylinder (atomSurface g).surface).outCollar p) = X.outCollar p)
    (hcf : ∀ u, 0 ≤ u → c' (1 - BordismB.collarProfile (f u)) = c (1 - BordismB.collarProfile u))
    (hlow : ∀ h ≤ 1 / 2, c' h = c h)
    (T : CobordismGraph (S := DecoratedSurface.empty) (S' := ⟨atomSurface g, mS, fS, iS⟩) X)
    (hT : T.IsStraightBelow X.outCollar true mS ε) :
    T.figure.map (shift j j') = T.figure := by
  set Ω := (𝓡∂ (2 + 1)).interior X.carrier
  set E := X.outCollar '' ((halfLineMk '' Icc 0 δ) ×ˢ univ)
  have hji' := (IsBandLevel.isBandReading hg hc' hj₁' hj₂').2.1
  have hf0 : ∀ u, 0 < u → 0 < f u := fun u hu => hf₀ ▸ hf hu
  -- along the collar the map is the rescaling
  have hcollar : ∀ u ∈ Ioo (0 : ℝ) ε, ∀ y,
      shift j j' (X.outCollar (halfLineMk u, y)) = X.outCollar (halfLineMk (f u), y) := by
    intro u hu y
    have hfu : f u < ε := by
      rcases le_or_gt δ u with h | h
      · rw [hfδ u h]; exact hu.2
      · exact (hf h).trans (by rw [hfδ δ le_rfl]; exact hδε)
    obtain ⟨hm, he, -⟩ := shift_spec hg hc hc' hj₁ hj₂ hj₁' hj₂'
      (outCollar_mem_interior (X := X) hu.1 y)
    refine hji' hm (outCollar_mem_interior (hf0 u hu.1) y) (he.trans ?_)
    rw [← hεX _ ((halfLineCoord_mk_of_nonneg hu.1.le).trans_lt hu.2),
      ← hεX _ ((halfLineCoord_mk_of_nonneg (hf0 u hu.1).le).trans_lt hfu), hj₂, hj₂',
      bandMap_outCollar hc hu.1.le, bandMap_outCollar hc' (hf0 u hu.1).le, hcf u hu.1.le]
  -- off the collar it rests
  have hoff : ∀ x ∉ E, shift j j' x = x := fun x hxE => by
    by_cases hx : x ∈ Ω
    swap
    · exact shift_of_notMem hx
    obtain ⟨hm, he, -⟩ := shift_spec hg hc hc' hj₁ hj₂ hj₁' hj₂' hx
    refine hji' hm hx (he.trans ?_)
    rcases hg.range_union.symm.subset (mem_univ x) with ⟨w, rfl⟩ | ⟨z, rfl⟩
    · rw [hj₁, hj₁']
    rw [hj₂, hj₂']
    set D := BordismB.cylinderDiffeomorph (atomSurface g).surface
    show bandPoint g ((D z).2, c (D z).1) = bandPoint g ((D z).2, c' (D z).1)
    rcases le_or_gt ((D z).1 : ℝ) (1 / 2) with h | h
    · rw [hlow _ h]
    set u := BordismB.collarProfileInv (1 - (D z).1) with hu
    have hu0 : 0 ≤ u := BordismB.collarProfileInv_nonneg (sub_nonneg.2 (D z).1.2.2) (by linarith)
    have hh : ((D z).1 : ℝ) = 1 - BordismB.collarProfile u := by
      rw [hu, BordismB.collarProfile_collarProfileInv (by linarith)]
      ring
    rw [hh]
    rcases le_or_gt δ u with hδu | hδu
    · have := hcf u hu0
      rw [hfδ u hδu] at this
      rw [this]
    · refine absurd ⟨(halfLineMk u, (D z).2), ⟨⟨u, ⟨hu0, hδu.le⟩, rfl⟩, mem_univ _⟩, ?_⟩ hxE
      rw [← hεX _ ((halfLineCoord_mk_of_nonneg hu0).trans_lt (hδu.trans hδε))]
      refine congrArg j₂ ((BordismB.cylinderDiffeomorph _).injective
        (Prod.ext (Subtype.ext ?_) rfl))
      exact (BordismB.cylinderOutCollar_fst (halfLineMk u, (D z).2)).trans
        (by rw [halfLineCoord_mk_of_nonneg hu0, ← hh]; rfl)
  have hE : IsClosed E := ((((isCompact_Icc.image continuous_halfLineMk).prod isCompact_univ).image
    X.isLocalDiffeomorph_outCollar.contMDiff.continuous)).isClosed
  have hEε : E ⊆ X.outCollar '' {q | halfLineCoord q.1 < ε} := by
    rintro _ ⟨⟨_, y⟩, ⟨⟨u, hu, rfl⟩, -⟩, rfl⟩
    exact ⟨_, show halfLineCoord (halfLineMk u) < ε by
      rw [halfLineCoord_mk_of_nonneg hu.1]; exact hu.2.trans_lt hδε, rfl⟩
  have hrest : ∀ z ∈ T.figure.1, z.1 ∉ X.outCollar '' {q | halfLineCoord q.1 < ε} →
      shift j j' =ᶠ[𝓝 z.1] id := fun z _ hz =>
    eventually_of_mem (hE.isOpen_compl.mem_nhds fun h => hz (hEε h)) hoff
  have himg : f '' Ioo 0 ε = Ioo 0 ε := by
    rw [image_Ioo_of_hasDerivAt hf hfd (hδ.trans hδε).le, hf₀, hfδ ε hδε.le]
  have hrib := image_ribbonsOver (C := Cat) (P := mS) (Ψ := collarLine X.outCollar true)
    (I := {v | -outward true * v ∈ Ioo 0 ε}) (Ψ' := collarLine X.outCollar true)
    (j := shift j j') (f := fun v => -outward true * f (-outward true * v))
    (fun p _ v hv => (shift_spec hg hc hc' hj₁ hj₂ hj₁' hj₂'
      (outCollar_mem_interior hv.1 p.pt)).2.2.1.mdifferentiableAt (by simp))
    (fun v hv x => mdifferentiableAt_collarLine X.isLocalDiffeomorph_outCollar hv.1 x)
    (fun v hv x => mdifferentiableAt_collarLine X.isLocalDiffeomorph_outCollar
      (by rw [DGGPR.outward_mul_self]; exact hf0 _ hv.1) x)
    (fun v _ => by
      obtain ⟨d, hd0, hdt⟩ := hfd (-outward true * v)
      refine ⟨d, hd0, ?_⟩
      have h := (hdt.comp v ((hasDerivAt_id v).const_mul (-outward true))).const_mul
        (-outward true)
      exact h.congr_deriv (by simp [outward]))
    (isOpen_Ioo.preimage (by fun_prop)) fun v hv x => by
      show shift j j' (X.outCollar (_, x)) = X.outCollar (_, x)
      rw [hcollar _ hv x, DGGPR.outward_mul_self]
  have himg' : (fun v => -outward true * f (-outward true * v)) ''
      {v | -outward true * v ∈ Ioo 0 ε} = {v | -outward true * v ∈ Ioo 0 ε} := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      show -outward true * (-outward true * _) ∈ Ioo 0 ε
      rw [DGGPR.outward_mul_self, ← himg]
      exact mem_image_of_mem f hw
    · intro hv
      obtain ⟨u, hu, e⟩ := himg.symm.subset (show -outward true * v ∈ Ioo 0 ε from hv)
      refine ⟨-outward true * u, ?_, ?_⟩
      · show -outward true * (-outward true * u) ∈ Ioo 0 ε
        rwa [DGGPR.outward_mul_self]
      · simp only [DGGPR.outward_mul_self, e]
  rw [himg'] at hrib
  refine Prod.ext (Set.ext fun z => ⟨?_, fun hz => ?_⟩) ?_
  · rintro ⟨z, hz, rfl⟩
    by_cases hc₁ : z.1 ∈ X.outCollar '' {q | halfLineCoord q.1 < ε}
    · exact (hT.2.1.ge (hrib.subset ⟨z, hT.2.1.subset ⟨hz, hc₁⟩, rfl⟩)).1
    · simp only [BordismFigure.map_point_eq_self z (hrest z hz hc₁)]
      exact hz
  · by_cases hc₁ : z.1 ∈ X.outCollar '' {q | halfLineCoord q.1 < ε}
    · obtain ⟨w, hw, e⟩ := hrib.ge (hT.2.1.subset ⟨hz, hc₁⟩)
      exact ⟨w, (hT.2.1.ge hw).1, e⟩
    · exact ⟨z, hz, BordismFigure.map_point_eq_self z (hrest z hz hc₁)⟩
  · refine (image_congr fun w hw => ?_).trans (image_id' _)
    refine Prod.ext (funext fun q => hoff _ fun h => ?_) rfl
    exact disjoint_left.1 (hT.2.2 w hw) (mem_range_self q) (hEε h)

omit [MonoidalCategory Cat] [RightRigidCategory Cat] in
/-- The image of a figure under a map of the manifold is the figure of the composite. -/
private theorem map_image {R : X.carrier → X.carrier} {κ : ℝ × ℝ × ℝ → X.carrier}
    (G : Figure Cat)
    (hκ : ∀ z ∈ G.1, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) κ z.1)
    (hR : ∀ z ∈ G.1, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) R (κ z.1)) :
    BordismFigure.map R (Figure.image (𝓡∂ (2 + 1)) κ G) = Figure.image (𝓡∂ (2 + 1)) (R ∘ κ) G := by
  refine Prod.ext ?_ (Set.ext fun w => ⟨?_, ?_⟩)
  · show _ '' (_ '' G.1) = _ '' G.1
    rw [image_image]
    exact image_congr fun z hz => map_pushPoint z (hR z hz) (hκ z hz)
  · rintro ⟨w₀, ⟨q, hq, e, hs⟩, rfl⟩
    exact ⟨q, hq, e, hs.comp_left R⟩
  · rintro ⟨q, hq, e, ρ, hρ, hb⟩
    exact ⟨(κ ∘ q.1 ∘ ρ, w.2), ⟨q, hq, e, ρ, fun _ => rfl, hb⟩,
      Prod.ext (funext fun x => (hρ x).symm) rfl⟩

include hg hj₁ hj₂ hj₁' hj₂' in
/-- **The level does not matter**: a graph that the reading of one level shows as a figure is, up
to diffeomorphism, a graph that the reading of the other shows as the same figure. -/
theorem exists_relevelled (hm : 0 < m) (hm' : 0 < m')
    (T : CobordismGraph (S := DecoratedSurface.empty) (S' := ⟨atomSurface g, mS, fS, iS⟩) X)
    {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O) {κ : ℝ × ℝ × ℝ → X.carrier}
    (hκ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ κ O)
    (hκΩ : ∀ p ∈ O, κ p ∈ (𝓡∂ (2 + 1)).interior X.carrier) {G : Figure Cat}
    (hG : ∀ z ∈ G.1, z.1 ∈ O)
    (hfig : T.figure = Figure.image (𝓡∂ (2 + 1)) κ G) :
    ∃ (κ' : ℝ × ℝ × ℝ → X.carrier)
      (T' : CobordismGraph (S := DecoratedSurface.empty) (S' := ⟨atomSurface g, mS, fS, iS⟩) X),
      (∀ p ∈ O, κ' p ∈ (𝓡∂ (2 + 1)).interior X.carrier ∧ j' (κ' p) = j (κ p)) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ κ' O ∧
      (∀ n, (⟨X, T, n⟩ : DecoratedCobordism DecoratedSurface.empty
        ⟨atomSurface g, mS, fS, iS⟩).IsDiffeomorphic ⟨X, T', n⟩) ∧
      T'.figure = Figure.image (𝓡∂ (2 + 1)) κ' G := by
  obtain ⟨ε₀, hε₀, hT⟩ := T.exists_isStraightBelow_outCollar
  obtain ⟨εX, hεX, hend⟩ := hg.exists_outCollar
  -- the straight part, short
  set ε := min ε₀ εX with hεdef
  have hε : 0 < ε := lt_min hε₀ hεX
  have hsub : X.outCollar '' {q | halfLineCoord q.1 < ε} ⊆
      X.outCollar '' {q | halfLineCoord q.1 < ε₀} :=
    image_mono fun q (hq : halfLineCoord q.1 < ε) => hq.trans_le (min_le_left _ _)
  have hT' : T.IsStraightBelow X.outCollar true mS ε := by
    refine ⟨fun q hq => hT.1 q (hq.trans_le (min_le_left _ _)), ?_,
      fun w hw => (hT.2.2 w hw).mono_right hsub⟩
    ext z
    constructor
    · rintro ⟨hz, hz'⟩
      obtain ⟨p, hp, v, hv, hcore⟩ := (mem_ribbonsOver_iff).1 (hT.2.1.subset ⟨hz, hsub hz'⟩)
      refine (mem_ribbonsOver_iff).2 ⟨p, hp, v, ⟨hv.1, ?_⟩, hcore⟩
      obtain ⟨q, hq, e⟩ := hz'
      rw [fst_of_mem_coreFigure hcore] at e
      obtain rfl := X.injective_outCollar e
      exact (halfLineCoord_mk_of_nonneg hv.1.le).symm.trans_lt hq
    · intro hz
      obtain ⟨p, hp, v, hv, hcore⟩ := (mem_ribbonsOver_iff).1 hz
      refine ⟨(hT.2.1.ge ((mem_ribbonsOver_iff).2
        ⟨p, hp, v, ⟨hv.1, hv.2.trans_le (min_le_left _ _)⟩, hcore⟩)).1, ?_⟩
      rw [fst_of_mem_coreFigure hcore]
      exact ⟨_, (halfLineCoord_mk_of_nonneg hv.1.le).trans_lt hv.2, rfl⟩
  have hδ : 0 < min (ε / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
  obtain ⟨c₁, f, hc₁, hf, hfd, hf₀, hfδ, hcf, hlow⟩ :=
    hc.exists_rescaled (div_pos hm' hm) hδ (min_le_right _ _)
  have hslope : m * (m' / m) = m' := by field_simp
  rw [hslope] at hc₁
  obtain ⟨i, -, -, -, hi₁, hi₂⟩ := exists_bandReading hg
    (b := fun z => (bandMap hc₁ z).1) (fun x y e => injective_bandMap hc₁ (Subtype.ext e))
    (fun x hx => regular_bandMap hc₁ fun h =>
      disjoint_left.1 (𝓡∂ (2 + 1)).disjoint_interior_boundary hx h)
    (image_bandMap_compl_top hc₁)
    (by
      filter_upwards [eventually_bandMap_inCollar hc₁] with u hu y
      exact congrArg Subtype.val (hu y))
  have hR : T.figure.map (shift j i) = T.figure :=
    map_shift_eq hg hc hc₁ hj₁ hj₂ hi₁ hi₂ hf hfd hf₀ hfδ hδ
      ((min_le_left _ _).trans_lt (by linarith))
      (fun p hp => hend p (hp.trans_le (min_le_right _ _))) hcf hlow T hT'
  obtain ⟨ψ, hψ, hψe⟩ := exists_shiftEquiv hg hc₁ hc' hi₁ hi₂ hj₁' hj₂' (hc₁.eventually_eq hc')
  have hκd : ∀ z ∈ G.1, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) κ z.1 := fun z hz =>
    (hκ.contMDiffAt (hO.mem_nhds (hG z hz))).mdifferentiableAt (by simp)
  have hRd : ∀ z ∈ G.1, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (shift j i) (κ z.1) :=
    fun z hz => (shift_spec hg hc hc₁ hj₁ hj₂ hi₁ hi₂
      (hκΩ _ (hG z hz))).2.2.1.mdifferentiableAt (by simp)
  have hfigR : T.figure = Figure.image (𝓡∂ (2 + 1)) (shift j i ∘ κ) G := by
    conv_lhs => rw [← hR, hfig]
    exact map_image G hκd hRd
  refine ⟨ψ ∘ shift j i ∘ κ, T.map ψ hψ, fun p hp => ?_, fun p hp => ?_,
    fun n => ⟨ψ, hψ, (T.figure_map ψ hψ).symm, rfl⟩, ?_⟩
  · obtain ⟨hm₁, he₁, -⟩ := shift_spec hg hc hc₁ hj₁ hj₂ hi₁ hi₂ (hκΩ p hp)
    obtain ⟨hm₂, he₂, -⟩ := shift_spec hg hc₁ hc' hi₁ hi₂ hj₁' hj₂' hm₁
    rw [comp_apply, hψe]
    exact ⟨hm₂, he₂.trans he₁⟩
  · exact (ψ.contMDiff.contMDiffAt.comp p ((shift_spec hg hc hc₁ hj₁ hj₂ hi₁ hi₂
      (hκΩ p hp)).2.2.1.contMDiffAt.comp p (hκ.contMDiffAt (hO.mem_nhds hp)))).contMDiffWithinAt
  · rw [T.figure_map ψ hψ, hfigR]
    exact map_image G (fun z hz => (hRd z hz).comp z.1 (hκd z hz))
      fun z _ => ψ.mdifferentiable (by simp) _

end FieldTheoryResults.Orbifold

end
