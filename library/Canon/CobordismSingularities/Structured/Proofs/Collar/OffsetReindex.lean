import Canon.CobordismSingularities.Reduction.Proofs.Move
import Canon.CobordismSingularities.Structured.Proofs.Collar.OffsetPoints
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SmoothFamilies

/-!
# Offsets in other numbers of coordinates

Offsets with lifts may be read in any numbers of coordinates which suffice for the points of the
doubles and of their links, and in more coordinates for their values: padded and cut they are
offsets with lifts again, and over the parameters they give the same walls.

## Main definitions

* `CobordismSingularities.Collar.reindexOffsets M' r' ι`, `reindexLifts N' r' h`: the new data.

## Main results

* `CobordismSingularities.Collar.IsOffsetData.reindex`: they are offsets with lifts.
* `CobordismSingularities.Collar.offsetWalls_reindex`: their walls are the same.
-/

open CategoryTheory Set Canon.Bordism
open CobordismSingularities.Excision (fold verticalTangent_apply_eq_zero)
open CobordismSingularities.Structured.Excision (ConfigShape IsLinkData boxComb boxFrame)
open CobordismSingularities.StrataSmoothing (standardCoords_radial radialIndex
  coordinateProjections coordinateProjections_apply)
open HigherBord (extendZero extendZero_injective)
open CobordismSingularities.Reduction (pad extendZero_pad)
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

/-! ### Padding -/

/-- An entry of a padded vector. -/
theorem pad_apply_eq_extendZero {r R : ℕ} (v : Fin r → ℝ) (p : Fin R) :
    pad r R v p = extendZero r v p := by
  by_cases h : (p : ℕ) < r <;> simp [pad, extendZero, h]

/-- Padding a vector gives the vector with the same sequence. -/
theorem pad_eq_of_extendZero_eq {r R : ℕ} {v : Fin r → ℝ} {w : Fin R → ℝ}
    (h : extendZero r v = extendZero R w) : pad r R v = w :=
  funext fun p ↦ by rw [pad_apply_eq_extendZero, h]; simp [extendZero]

/-- Cutting undoes padding. -/
theorem pad_pad_cancel {r R : ℕ} (h : r ≤ R) (v : Fin r → ℝ) : pad R r (pad r R v) = v :=
  pad_eq_of_extendZero_eq (extendZero_pad h v)

/-- Padding keeps sequences which vanish beyond. -/
theorem extendZero_pad_of_zero {r R : ℕ} {v : Fin r → ℝ}
    (hv : ∀ q, R ≤ q → extendZero r v q = 0) : extendZero R (pad r R v) = extendZero r v :=
  funext fun q ↦ by
    rcases lt_or_ge q R with hq | hq
    · simp [extendZero, hq, pad_apply_eq_extendZero]
    · rw [show extendZero R (pad r R v) q = 0 from dif_neg hq.not_gt]
      exact (hv q hq).symm

section Coords

variable {k M R : ℕ} (hM : k ≤ M) (hR : k ≤ R)

/-- Padding keeps the radial coordinates. -/
theorem linkStrataCoords_radial_pad (i : Fin k) (v : Fin M → ℝ) :
    (linkStrataCoords hR).radial i (pad M R v) = (linkStrataCoords hM).radial i v := by
  have h : radialCoord k i < M := (radialIndex hM i).isLt
  rw [standardCoords_radial, standardCoords_radial, pad_apply_eq_extendZero]
  exact dif_pos h

/-- Padding keeps the radial directions. -/
theorem pad_linkStrataCoords_dir (i : Fin k) :
    pad M R ((linkStrataCoords hM).dir i) = (linkStrataCoords hR).dir i := by
  funext p
  show pad M R (Pi.single (radialIndex hM i) 1) p = (Pi.single (radialIndex hR i) 1 : _ → ℝ) p
  rw [pad_apply_eq_extendZero, Pi.single_apply]
  have := (radialIndex hM i).isLt
  unfold extendZero
  split_ifs with h h' h' <;> simp_all [Fin.ext_iff, radialIndex]

/-- Padding commutes with the projections to the strata. -/
theorem pad_linkStrataCoords_proj (j : Fin (k + 1)) (v : Fin M → ℝ) :
    pad M R ((linkStrataCoords hM).proj j v) = (linkStrataCoords hR).proj j (pad M R v) := by
  funext p
  show pad M R (coordinateProjections M k ∅ j v) p = coordinateProjections R k ∅ j (pad M R v) p
  rw [pad_apply_eq_extendZero, coordinateProjections_apply, pad_apply_eq_extendZero]
  unfold extendZero
  split_ifs <;> simp_all [coordinateProjections_apply]

/-- Padding commutes with the reflections. -/
theorem pad_linkStrataCoords_flip (i : Fin k) (v : Fin M → ℝ) :
    pad M R ((linkStrataCoords hM).flip i v) = (linkStrataCoords hR).flip i (pad M R v) := by
  rw [StrataSmoothing.StrataCoords.flip_apply, StrataSmoothing.StrataCoords.flip_apply, map_sub,
    map_smul, pad_linkStrataCoords_dir hM hR, linkStrataCoords_radial_pad hM hR]

/-- Padding commutes with the moves of the radial coordinates. -/
theorem pad_linkStrataCoords_slide (i : Fin k) (c : ℝ) (v : Fin M → ℝ) :
    pad M R ((linkStrataCoords hM).slide i c v) =
      (linkStrataCoords hR).slide i c (pad M R v) := by
  show pad M R (v + (c - (linkStrataCoords hM).radial i v) • (linkStrataCoords hM).dir i) =
    pad M R v + (c - (linkStrataCoords hR).radial i (pad M R v)) • (linkStrataCoords hR).dir i
  rw [map_add, map_smul, pad_linkStrataCoords_dir hM hR, linkStrataCoords_radial_pad hM hR]

end Coords

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  {Q : Set (Canon.TopologicalSimplex a.len)} {M N r : ℕ}

/-! ### Points of the doubles and of their links -/

/-- **Points with lifts lie in the doubles**, with one class and tangent vectors. -/
theorem IsClassConfig.doubleOn_of_liftStrata (hk : k < n) (hσ : IsClassConfig σ) {β : Fin m}
    {z : Point n a.len × (Excision.ConfigValue (pointShape n k) × X.Frame (Fin.last k).succ)}
    (hz : z ∈ liftStrata σ β) (hQ : z.1.2 ∈ Q) :
    z.1 ∈ doubleOn σ Q ∧ pointClasses σ z.1 = {Quotient.mk _ z.2.2} ∧
      ∀ d, z.2.1.2 d ∈ verticalTangent (doubleOn σ Q) z.1 := by
  have key : ∀ w ∈ classDouble σ β (k + 1), w ∈ classDouble σ β k ∧ 0 ≤ w.1.1 0 ∧
      ∀ {v u}, (w, (v, u)) ∈ liftStrata σ β → Excision.codim v = k + 1 →
        ∃ v', (w, (v', u)) ∈ liftStrata σ β ∧ Excision.codim v' = k := by
    intro w hw
    have hcone : ∀ {v u}, (w, (v, u)) ∈ liftStrata σ β → Excision.codim v = k + 1 →
        ∃ v', (w, (v', u)) ∈ liftStrata σ β ∧ Excision.codim v' = k := by
      intro v u hv hc
      obtain ⟨O, -, hO, c, hc', hcone⟩ := (hσ β).exists_coneLift hk
        (((hσ β).isBordismFamilyOfDim_classDouble (show k + 1 ≤ n by omega)).mem_box w hw)
      obtain ⟨v', hv', hvk, -⟩ := hcone (w, (v, u)) hv hc hO 0 le_rfl hc'
      rw [Pi.single_zero, zero_add] at hv'
      exact ⟨v', hv', hvk⟩
    obtain ⟨v, u, hv, hc⟩ := (hσ β).exists_mem_liftStrata hw
    rw [show fold (k + 1 - (k + 1)) w.1.1 = w.1.1 from funext fun q ↦ by simp [fold]] at hv
    obtain ⟨v', hv', hvk⟩ := hcone hv hc
    obtain ⟨h₁, h₂⟩ := (hσ β).mem_classDouble_of_mem_liftStrata hk.le hv' hvk
    exact ⟨h₁, h₂ 0 (by omega), hcone⟩
  have hfib : ∀ c, (c = k ∨ c = k + 1) → z.1 ∈ classDouble σ β c →
      fibre (classDouble σ β c) z.1.2 ⊆ fibre (doubleOn σ Q) z.1.2 := by
    rintro c (rfl | rfl) - w hw
    · exact ⟨hQ, β, hw⟩
    · exact ⟨hQ, β, (key _ hw).1⟩
  have hc := codim_pointShape z.2.1
  have hle : Excision.codim z.2.1 ≤ n := by rcases hc with h | h <;> omega
  obtain ⟨hd, hpos⟩ := (hσ β).mem_classDouble_of_mem_liftStrata hle hz rfl
  refine ⟨hfib _ hc hd hd, ?_, fun d ↦ ?_⟩
  · rcases hc with hc | hc
    · rw [hc] at hpos
      refine hσ.pointClasses_eq hk (β := β) (v := z.2.1) ?_ hc
      rwa [foldOne_of_nonneg (hpos 0 (by omega))]
    · obtain ⟨-, h0, hcone⟩ := key _ (hc ▸ hd)
      obtain ⟨v', hv', hvk⟩ := hcone hz hc
      refine hσ.pointClasses_eq hk (β := β) (v := v') ?_ hvk
      rwa [foldOne_of_nonneg h0]
  · exact Submodule.span_mono (tangentConeAt_mono (hfib _ hc hd))
      (((hσ β).frame_mem_liftStrata hle hz rfl).2 d).1

/-- Points of the doubles of the links in fewer or more coordinates which suffice. -/
theorem pad_mem_pointLink {M' : ℕ} {x : Point n a.len} {j : Fin (k + 1)} {e : Fin M → ℝ}
    (hlinks : ∀ b ∈ pointClasses σ x, ∀ j, ∀ e ∈ linkDoubleSet X j b, ∀ q, M' ≤ q → e q = 0)
    (he : e ∈ pointLink σ j M x) :
    pad M M' e ∈ pointLink σ j M' x ∧ pad M' M (pad M M' e) = e := by
  obtain ⟨b, hb, he'⟩ := he
  have h := extendZero_pad_of_zero (hlinks b hb j _ he')
  exact ⟨⟨b, hb, by rwa [h]⟩, pad_eq_of_extendZero_eq h⟩

/-! ### The data -/

/-- The offsets read in `M'` coordinates with values in `r'` coordinates. -/
def reindexOffsets (M' r' : ℕ) (ι : Fin (k + 1) → Point n a.len → (Fin M → ℝ) → (Fin r → ℝ))
    (j : Fin (k + 1)) (x : Point n a.len) (e : Fin M' → ℝ) : Fin r' → ℝ :=
  pad r r' (ι j x (pad M' M e))

/-- The lifts read in `N'` coordinates with values in `r'` coordinates. -/
def reindexLifts (N' r' : ℕ)
    (h : Fin (k + 1) → Point n a.len × (Fin r → ℝ) →
      (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin r → ℝ))
    (j : Fin (k + 1)) (y : Point n a.len × (Fin r' → ℝ)) :
    (Fin N' → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin r' → ℝ) :=
  (pad r r').comp ((h j (y.1, pad r' r y.2)).comp
    ((pad N' N).prodMap (ContinuousLinearMap.id ℝ (Fin n → ℝ))))

variable {M' N' r' : ℕ} {ι : Fin (k + 1) → Point n a.len → (Fin M → ℝ) → (Fin r → ℝ)}
  {h : Fin (k + 1) → Point n a.len × (Fin r → ℝ) →
    (Fin N → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin r → ℝ)}

/-- The new lifts at new offsets. -/
theorem reindexLifts_apply (hr' : r ≤ r') (j : Fin (k + 1)) (x : Point n a.len) (u : Fin r → ℝ)
    (v : (Fin N' → ℝ) × (Fin n → ℝ)) :
    reindexLifts N' r' h j (x, pad r r' u) v = pad r r' (h j (x, u) (pad N' N v.1, v.2)) := by
  show pad r r' (h j (x, pad r' r (pad r r' u)) (pad N' N v.1, v.2)) = _
  rw [pad_pad_cancel hr']

/-- A vector of finitely many coordinates, cut to fewer or padded. -/
theorem prodMap_pad_projLinear {v : Ambient n} (hv : ∀ q, N' ≤ q → v.1 q = 0) :
    (pad N' N (projLinear n N' v).1, (projLinear n N' v).2) = projLinear n N v := by
  refine Prod.ext (funext fun p ↦ ?_) rfl
  dsimp only
  rw [pad_apply_eq_extendZero]
  show extendZero N' (fun q : Fin N' ↦ v.1 q) p = v.1 p
  by_cases hp : (p : ℕ) < N'
  · simp [extendZero, hp]
  · simp [extendZero, hp, hv _ (not_lt.1 hp)]

section Reindex

variable (hk : k < n) (hσ : IsClassConfig σ) {hM : k ≤ M} {hr : k ≤ r}
  (H : IsOffsetData σ Q ι h hM hr) (hr' : r ≤ r')
  (hlinks : ∀ x ∈ doubleOn σ Q, ∀ b ∈ pointClasses σ x, ∀ j, ∀ e ∈ linkDoubleSet X j b,
    ∀ q, M' ≤ q → e q = 0)

include H hlinks in
/-- The new images are the padded ones. -/
theorem mem_offsetImages_reindex (j : Fin (k + 1)) {y : Point n a.len × (Fin r' → ℝ)}
    (hy : y.1 ∈ doubleOn σ Q) :
    (∃ e ∈ pointLink σ j M' y.1, y.2 = reindexOffsets M' r' ι j y.1 e) ↔
      ∃ u, pad r r' u = y.2 ∧ ∃ e ∈ pointLink σ j M y.1, u = ι j y.1 e := by
  constructor
  · rintro ⟨e, he, he'⟩
    exact ⟨_, he'.symm, _, (pad_mem_pointLink (H.links _ hy) he).1, rfl⟩
  · rintro ⟨_, hu, e, he, rfl⟩
    obtain ⟨h₁, h₂⟩ := pad_mem_pointLink (hlinks _ hy) he
    exact ⟨_, h₁, by rw [reindexOffsets, h₂, hu]⟩

include hk hσ H hr' hlinks in
/-- **Offsets in other numbers of coordinates.** -/
theorem IsOffsetData.reindex (hM' : k ≤ M') (hQ : IsClosed Q)
    (hbase : ∀ x ∈ doubleOn σ Q, ∀ q, N' ≤ q → x.1.1 q = 0) :
    IsOffsetData σ Q (reindexOffsets M' r' ι) (reindexLifts N' r' h) hM' (hr.trans hr') := by
  have hcut : ∀ x ∈ doubleOn σ Q, ∀ (j : Fin (k + 1)), ∀ e ∈ pointLink σ j M' x,
      pad M' M e ∈ pointLink σ j M x ∧ pad M M' (pad M' M e) = e :=
    fun x hx j e he ↦ pad_mem_pointLink (H.links x hx) he
  have hinj : Function.Injective (pad r r') :=
    Function.LeftInverse.injective (g := pad r' r) (pad_pad_cancel hr')
  have himg : ∀ (j : Fin (k + 1)) (y : Point n a.len × (Fin r' → ℝ)), y.1.2 ∈ Q →
      (y ∈ offsetImages σ Q (reindexOffsets M' r' ι) j ↔
        ∃ u, pad r r' u = y.2 ∧ (y.1, u) ∈ offsetImages σ Q ι j) := by
    intro j y _
    constructor
    · rintro ⟨hy, he⟩
      obtain ⟨u, hu, hu'⟩ := (mem_offsetImages_reindex H hlinks j hy).1 he
      exact ⟨u, hu, hy, hu'⟩
    · rintro ⟨u, hu, hy, he⟩
      exact ⟨hy, (mem_offsetImages_reindex H hlinks j (y := y) hy).2 ⟨u, hu, he⟩⟩
  refine ⟨hlinks, hbase, fun j ↦ ((H.smooth j).comp (.of_contDiff (pad M' M).contDiff)).comp_left
    (pad r r'), fun j x hx e he e' he' heq ↦ ?_, fun j x hx e he v hv h0 ↦ ?_,
    fun j x hx e he ↦ ?_, ?_, fun j x hx e he ↦ ⟨?_, fun v ↦ ?_⟩,
    fun i j hij x hx e he ↦ ⟨?_, fun v ↦ ?_⟩, fun i j hij x hx e he hpos ↦ ?_, ?_, fun j ↦ ?_,
    fun j y hy v hv ↦ ?_, fun j ↦ ?_, fun q₀ hq₀ hq₀Q ↦ ?_⟩
  · rw [← (hcut x hx j e he).2, ← (hcut x hx j e' he').2,
      H.injOn j x hx (hcut x hx j e he).1 (hcut x hx j e' he').1 (hinj heq)]
  · have hd := ((H.smooth j).1 x hx).differentiable (by norm_num) (pad M' M e)
    rw [show reindexOffsets M' r' ι j x = pad r r' ∘ ι j x ∘ pad M' M from rfl,
      fderiv_comp e (pad r r').differentiableAt (hd.comp e (pad M' M).differentiableAt),
      fderiv_comp e hd (pad M' M).differentiableAt, ContinuousLinearMap.fderiv,
      ContinuousLinearMap.fderiv] at h0
    have hv' : pad M' M v ∈
        Submodule.span ℝ (tangentConeAt ℝ (pointLink σ j M x) (pad M' M e)) := by
      refine Submodule.span_mono ?_
        (Submodule.apply_mem_span_image_of_mem_span (pad M' M).toLinearMap hv)
      rintro _ ⟨w, hw, rfl⟩
      have hsub : pad M' M '' pointLink σ j M' x ⊆ pointLink σ j M x :=
        image_subset_iff.2 fun e' he' ↦ (hcut x hx j e' he').1
      exact tangentConeAt_mono hsub
        (HasFDerivWithinAt.mapsTo_tangent_cone (pad M' M).hasFDerivWithinAt hw)
    have hv0 := H.immersive j x hx _ (hcut x hx j e he).1 _ hv' (hinj (h0.trans (map_zero _).symm))
    have hfix := fderiv_eq_of_eventuallyEq (f := (pad M M').comp (pad M' M)) (g := id)
      (ContinuousLinearMap.differentiableAt _) differentiableAt_id (hcut x hx j e he).2
      (eventuallyEq_nhdsWithin_of_eqOn fun e' he' ↦ (hcut x hx j e' he').2) hv
    rw [ContinuousLinearMap.fderiv, fderiv_id] at hfix
    rw [← show pad M M' (pad M' M v) = v from hfix, hv0, map_zero]
  · simp only [reindexOffsets]
    rw [H.fold j x hx _ (hcut x hx j e he).1]
  · rintro j ⟨x, u'⟩ hy v
    obtain ⟨u, rfl, hu⟩ := (himg j (x, u') hy.1.1).1 hy
    rw [reindexLifts_apply hr', reindexLifts_apply hr', H.lift_fold j (x, u) hu]
    congr 3
    funext q
    simp only [pad_apply_eq_extendZero, extendZero]
    split_ifs <;> simp_all
  · rw [reindexOffsets, ← pad_linkStrataCoords_proj hr (hr.trans hr'),
      (H.support j x hx _ (hcut x hx j e he).1).1]
  · rw [reindexOffsets, reindexLifts_apply hr', ← pad_linkStrataCoords_proj hr (hr.trans hr'),
      (H.support j x hx _ (hcut x hx j e he).1).2]
  · rw [reindexOffsets, reindexOffsets, pad_linkStrataCoords_flip hM' hM,
      (H.flip i j hij x hx _ (hcut x hx j e he).1).1, pad_linkStrataCoords_flip hr (hr.trans hr')]
  · rw [reindexOffsets, ← pad_linkStrataCoords_flip hr (hr.trans hr'), reindexLifts_apply hr',
      reindexLifts_apply hr', (H.flip i j hij x hx _ (hcut x hx j e he).1).2,
      pad_linkStrataCoords_flip hr (hr.trans hr')]
  · rw [reindexOffsets, linkStrataCoords_radial_pad hr (hr.trans hr')]
    exact H.sign i j hij x hx _ (hcut x hx j e he).1
      (by rwa [linkStrataCoords_radial_pad hM' hM])
  · obtain ⟨ε, hεc, hεpos, hband⟩ := H.bands
    refine ⟨ε, hεc, hεpos, fun i j hij x hx e he ↦ ?_⟩
    obtain ⟨he₁, he₂⟩ := hcut x hx j e he
    obtain ⟨hout, hin⟩ := hband i j hij x hx _ he₁
    rw [← linkStrataCoords_radial_pad hM' hM i e]
    refine ⟨fun hge ↦ ?_, fun hlt ↦ ?_⟩
    · rw [reindexOffsets, linkStrataCoords_radial_pad hr (hr.trans hr')]
      exact hout hge
    obtain ⟨hproj, hιproj, hslide, hlift⟩ := hin hlt
    have hback : ∀ j', ∀ w ∈ pointLink σ j' M x, pad M M' w ∈ pointLink σ j' M' x :=
      fun j' w hw ↦ (pad_mem_pointLink (hlinks x hx) hw).1
    refine ⟨?_, ?_, fun c hc ↦ ?_, fun v ↦ ?_⟩
    · rw [← he₂, ← pad_linkStrataCoords_proj hM hM']
      exact hback _ _ hproj
    · rw [reindexOffsets, reindexOffsets, pad_linkStrataCoords_proj hM' hM, hιproj,
        pad_linkStrataCoords_proj hr (hr.trans hr')]
    · obtain ⟨hs₁, hs₂, hs₃⟩ := hslide c hc
      refine ⟨?_, ?_, ?_⟩
      · rw [← he₂, ← pad_linkStrataCoords_slide hM hM']
        exact hback _ _ hs₁
      · rw [reindexOffsets, reindexOffsets, pad_linkStrataCoords_slide hM' hM, hs₂,
          pad_linkStrataCoords_slide hr (hr.trans hr')]
      · refine ContinuousLinearMap.ext fun v ↦ ?_
        rw [reindexOffsets, ← pad_linkStrataCoords_slide hr (hr.trans hr'),
          reindexLifts_apply hr', reindexLifts_apply hr', hs₃]
    · obtain ⟨hl₁, hl₂⟩ := hlift (pad N' N v.1, v.2)
      rw [reindexOffsets, ← pad_linkStrataCoords_proj hr (hr.trans hr'), reindexLifts_apply hr',
        reindexLifts_apply hr', linkStrataCoords_radial_pad hr (hr.trans hr'), ← hl₂,
        pad_linkStrataCoords_proj hr (hr.trans hr')]
      exact ⟨hl₁, rfl⟩
  · refine (H.family j).of_leftInverse hQ (pad r r') (pad r' r) (pad_pad_cancel hr') fun y hyQ ↦ ?_
    constructor
    · rintro ⟨hy, he⟩
      obtain ⟨u, hu, hu'⟩ := (mem_offsetImages_reindex H hlinks j ⟨hyQ, hy.2⟩).1 he
      exact ⟨u, hu, hy, hu'⟩
    · rintro ⟨u, hu, hy, he⟩
      exact ⟨hy, (mem_offsetImages_reindex H hlinks j (y := y) ⟨hyQ, hy.2⟩).2 ⟨u, hu, he⟩⟩
  · obtain ⟨x, u'⟩ := y
    obtain ⟨u, rfl, hu⟩ := (himg j (x, u') hy.1.1).1 hy
    have hv' : ∀ q, N' ≤ q → v.1 q = 0 := fun q hq ↦
      verticalTangent_apply_eq_zero (fun w hw ↦ hbase w hw q hq) hy.1 hv
    rw [reindexLifts_apply hr', prodMap_pad_projLinear hv']
    exact mem_overTangent_of_leftInverse (pad r r') (pad r' r) (pad_pad_cancel hr') (himg j)
      (x := (x, u)) hy.1.1 (H.lift j (x, u) hu v hv)
  · refine continuousOn_const.clm_comp (ContinuousOn.clm_comp ?_ continuousOn_const)
    refine (H.continuous_lift j).comp (by fun_prop) fun y hy ↦ ?_
    obtain ⟨u, hu, hu'⟩ := (himg j y hy.1.1).1 hy
    rwa [← hu, pad_pad_cancel hr']
  · obtain ⟨O, hO, hq, c, hc, hray⟩ := H.ray q₀ hq₀ hq₀Q
    refine ⟨O, hO, hq, c, hc, fun x hx hxO hxc ↦ ?_⟩
    intro x₀ j e he
    have hx₀ : x₀ ∈ doubleOn σ Q := by
      obtain ⟨b, ⟨β, z, hz, -, hzx, -⟩, -⟩ := he
      have hf : foldOne x₀ = x₀ := foldOne_of_nonneg (by simp [x₀])
      rw [hf] at hzx
      rw [← hzx]
      exact (hσ.doubleOn_of_liftStrata hk hz (show z.1.2 ∈ Q by rw [hzx]; exact hx.1)).1
    obtain ⟨h₁, h₂, h₃⟩ := hray x hx hxO hxc j _ (hcut x₀ hx₀ j e he).1
    refine ⟨congrArg (pad r r') h₁, ContinuousLinearMap.ext fun v ↦ ?_, fun v hv hv0 ↦ ?_⟩
    · simp only [reindexOffsets]
      rw [reindexLifts_apply hr', reindexLifts_apply hr', h₂]
    · simp only [reindexOffsets]
      rw [reindexLifts_apply hr', h₃ (pad N' N v.1, v.2) hv fun q hq ↦ ?_, map_zero]
      dsimp only
      rw [pad_apply_eq_extendZero]
      simp only [extendZero]
      split_ifs with hqN
      · exact hv0 _ hq
      · rfl

include hk hσ H hr' hlinks in
/-- **The walls are the same** over the parameters. -/
theorem offsetWalls_reindex (hX : IsLinkData X) (hM' : k ≤ M')
    (hbase : ∀ x ∈ doubleOn σ Q, ∀ q, N' ≤ q → x.1.1 q = 0) {z : Point n a.len} (hz : z.2 ∈ Q)
    (u : X.Frame (Fin.last k).succ) :
    offsetWalls σ (reindexOffsets M' r' ι) (reindexLifts N' r' h) z u = offsetWalls σ ι h z u := by
  funext j'
  ext w
  have hval : ∀ hj : j' < k + 1, ∀ β, ∀ zS ∈ liftStrata σ β,
      z = ((collarMove k zS.1.1.1, zS.1.1.2), zS.1.2) → zS.2.2 = u →
      ∀ rep, (w.1.1, rep) ∈ X.link (Fin.last k) u ⟨j', hj⟩ →
      w.1.2 ∈ Submodule.span ℝ (range rep.vec) →
      ∃ (e U : Fin M → ℝ) (e' U' : Fin M' → ℝ),
        (w.1.1 = extendZero M e ∧ w.1.2.1 = extendZero M U) ∧
        (w.1.1 = extendZero M' e' ∧ w.1.2.1 = extendZero M' U') ∧
        pad r r' (ι ⟨j', hj⟩ zS.1 e) = reindexOffsets M' r' ι ⟨j', hj⟩ zS.1 e' ∧
        pad r r' (fderiv ℝ (ι ⟨j', hj⟩ zS.1) e U + h ⟨j', hj⟩ (zS.1, ι ⟨j', hj⟩ zS.1 e)
            (projLinear n N (boxComb (k + 1) zS.2.1.2 w.1.2.2))) =
          fderiv ℝ (reindexOffsets M' r' ι ⟨j', hj⟩ zS.1) e' U' +
            reindexLifts N' r' h ⟨j', hj⟩ (zS.1, reindexOffsets M' r' ι ⟨j', hj⟩ zS.1 e')
              (projLinear n N' (boxComb (k + 1) zS.2.1.2 w.1.2.2)) := by
    intro hj β zS hzS hzz hu rep hrep hspan
    have hQ : zS.1.2 ∈ Q := by
      rw [show zS.1.2 = z.2 from (congrArg Prod.snd hzz).symm]
      exact hz
    obtain ⟨hx, hcls, hvec⟩ := hσ.doubleOn_of_liftStrata hk hzS hQ
    rw [hu] at hcls
    obtain ⟨e, he, -, -⟩ := exists_eq_extendZero_of_link hcls (H.links _ hx) hX hM hrep
    obtain ⟨e', he', -, -⟩ := exists_eq_extendZero_of_link hcls (hlinks _ hx) hX hM' hrep
    obtain ⟨U, -, hU, -⟩ := (mem_span_vec_iff hcls (H.links _ hx) hX (he ▸ hrep)).1 hspan
    obtain ⟨U', -, hU', -⟩ := (mem_span_vec_iff hcls (hlinks _ hx) hX (he' ▸ hrep)).1 hspan
    have hee : pad M' M e' = e := pad_eq_of_extendZero_eq (he'.symm.trans he)
    have hUU : pad M' M U' = U := pad_eq_of_extendZero_eq (hU'.symm.trans hU)
    refine ⟨e, U, e', U', ⟨he, hU⟩, ⟨he', hU'⟩, by rw [reindexOffsets, hee], ?_⟩
    have hd := ((H.smooth ⟨j', hj⟩).1 _ hx).differentiable (by norm_num) (pad M' M e')
    rw [show reindexOffsets M' r' ι ⟨j', hj⟩ zS.1 = pad r r' ∘ ι ⟨j', hj⟩ zS.1 ∘ pad M' M from rfl,
      fderiv_comp e' (pad r r').differentiableAt (hd.comp e' (pad M' M).differentiableAt),
      fderiv_comp e' hd (pad M' M).differentiableAt, ContinuousLinearMap.fderiv,
      ContinuousLinearMap.fderiv]
    simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
    rw [hee, hUU, reindexLifts_apply hr', map_add]
    congr 3
    refine (prodMap_pad_projLinear fun q hq ↦ ?_).symm
    refine verticalTangent_apply_eq_zero (fun x hx' ↦ hbase x hx' q hq) hx ?_
    refine Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _ ?_
    unfold boxFrame
    split_ifs
    exacts [hvec _, hvec _, Submodule.zero_mem _]
  constructor
  · rintro ⟨hj, β, zS, hzS, hzz, hu, rep, hrep, hspan, e', U', he', hU', hw⟩
    obtain ⟨e, U, e₁, U₁, hM₁, ⟨he₁, hU₁⟩, hoff, hlift⟩ :=
      hval hj β zS hzS hzz hu rep hrep hspan
    obtain rfl : e₁ = e' := extendZero_injective M' (he₁.symm.trans he')
    obtain rfl : U₁ = U' := extendZero_injective M' (hU₁.symm.trans hU')
    refine ⟨hj, β, zS, hzS, hzz, hu, rep, hrep, hspan, e, U, hM₁.1, hM₁.2, hw.trans ?_⟩
    rw [← hlift, ← hoff, extendZero_pad hr', extendZero_pad hr']
  · rintro ⟨hj, β, zS, hzS, hzz, hu, rep, hrep, hspan, e, U, he, hU, hw⟩
    obtain ⟨e₁, U₁, e', U', ⟨he₁, hU₁⟩, hM₁, hoff, hlift⟩ :=
      hval hj β zS hzS hzz hu rep hrep hspan
    obtain rfl : e₁ = e := extendZero_injective M (he₁.symm.trans he)
    obtain rfl : U₁ = U := extendZero_injective M (hU₁.symm.trans hU)
    refine ⟨hj, β, zS, hzS, hzz, hu, rep, hrep, hspan, e', U', hM₁.1, hM₁.2, hw.trans ?_⟩
    rw [← hlift, ← hoff, extendZero_pad hr', extendZero_pad hr']

end Reindex

end CobordismSingularities.Collar
