/-
The pieces of a model near a curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.Generic.SectionPiece
import Canon.Lemmas.BorderedFloer.Strips.Transversality.ModelDirections

/-!
# Pieces of a model

In a model, with a frame of values and linear parameters of deformation, the equation of every
admissible structure is a map between two fixed Banach spaces.  At a zero with derivative of
finite-dimensional kernel and closed range that finitely many directions complete, the zeros nearby
form a piece with the three inputs of genericity.  Where the derivative is onto at such a piece and
its index is not positive, the piece is finite.

## Main definitions

* `BorderedFloer.Strips.CurveModel.structureEquation`: the equation of a structure.
* `BorderedFloer.Strips.CurveModel.structureDeriv`: its derivative.
* `BorderedFloer.Strips.CurveModel.structureDirection`: the derivative in a direction.

## Main results

* `BorderedFloer.Strips.CurveModel.exists_modelPiece`: the piece.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover Function

noncomputable section

namespace BorderedFloer.Strips.CurveModel

open Linear

/-- Restricted along a linear map and projected to a submodule that holds the values, a smooth
family stays smooth with the restricted derivatives. -/
theorem exists_smooth_restrict {m : ℕ} {W X' L : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup L] [NormedSpace ℝ L]
    {S : Submodule ℝ L} (π : L →L[ℝ] S) (hπ : ∀ η : S, π η = η) (Λ₀ : W →L[ℝ] X')
    {F : EuclideanSpace ℝ (Fin m) → W → S} {g : EuclideanSpace ℝ (Fin m) → X' → L}
    (hF : ∀ c x, (F c x : L) = g c (Λ₀ x)) {w : W} {D₀ : W → S} {Dg : X' → L}
    (hD : ∀ ξ, (D₀ ξ : L) = Dg (Λ₀ ξ)) {B : Fin m → S} {Bg : Fin m → L}
    (hB : ∀ i, (B i : L) = Bg i)
    (h : ∃ U : Set (EuclideanSpace ℝ (Fin m) × X'), IsOpen U ∧
      ((0 : EuclideanSpace ℝ (Fin m)), Λ₀ w) ∈ U ∧ ContDiffOn ℝ ∞ (fun q => g q.1 q.2) U ∧
        ∀ (c : EuclideanSpace ℝ (Fin m)) (ξ : X'),
          fderiv ℝ (fun q : EuclideanSpace ℝ (Fin m) × X' => g q.1 q.2) (0, Λ₀ w) (c, ξ) = Dg ξ +
            ∑ i, c i • Bg i) :
    ∃ O : Set (EuclideanSpace ℝ (Fin m) × W), IsOpen O ∧
      ((0 : EuclideanSpace ℝ (Fin m)), w) ∈ O ∧ ContDiffOn ℝ ∞ (fun z => F z.1 z.2) O ∧
        ∀ (c : EuclideanSpace ℝ (Fin m)) (ξ : W),
          fderiv ℝ (fun z : EuclideanSpace ℝ (Fin m) × W => F z.1 z.2) (0, w) (c, ξ) =
            D₀ ξ + ∑ i, c i • B i := by
  obtain ⟨U, hU, h0, hsm, hder⟩ := h
  set Λ := (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m))).prodMap Λ₀
  set g' := fun q : EuclideanSpace ℝ (Fin m) × X' => g q.1 q.2
  have heq : (fun z : EuclideanSpace ℝ (Fin m) × W => F z.1 z.2) = π ∘ g' ∘ Λ :=
    funext fun ⟨c, x⟩ => by
    show F c x = π (g c (Λ₀ x))
    rw [← hF, hπ]
  refine ⟨Λ ⁻¹' U, hU.preimage Λ.continuous, h0, ?_, fun c ξ => ?_⟩
  · rw [heq]
    exact π.contDiff.comp_contDiffOn (hsm.comp Λ.contDiff.contDiffOn fun z hz => hz)
  · have hg : DifferentiableAt ℝ g' (Λ (0, w)) :=
      (hsm.contDiffAt (hU.mem_nhds h0)).differentiableAt (by simp)
    rw [heq, (π.hasFDerivAt.comp _ (hg.hasFDerivAt.comp _ Λ.hasFDerivAt)).fderiv]
    refine Eq.trans (congrArg π ?_) (hπ (D₀ ξ + ∑ i, c i • B i))
    refine (hder c (Λ₀ ξ)).trans ?_
    simp [hD, hB]

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X]
  [BorderedRiemannSurface X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) (hv : IsStripMap v Pm Pp)
  (hL : M.cover.IsFrame (M.cover.frameChange M.centre))
  {L' : Fin M.cover.size → Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
  (hL' : M.cover.IsFrame L') {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ⊤)
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] (ℓ : Q →L[ℝ] M.data.Parameter)

/-- The equation of a structure on parameters and sections. -/
def structureEquation (K : H.structuresSplitOver V)
    (w : Q × (M.cover.system hv hL).sections p) : (M.cover.system hv hL').values p :=
  sectionMap hp' (M.cover.system hv hL) (M.cover.reading hv hL) (M.cover.isProduct_glue hv hL')
    (M.pathLead K.1) (M.pathZero K.1) ℓ w

/-- Its derivative. -/
def structureDeriv (K : H.structuresSplitOver V) (w : Q × (M.cover.system hv hL).sections p) :
    Q × (M.cover.system hv hL).sections p →L[ℝ] (M.cover.system hv hL').values p :=
  sectionDeriv hp' (M.cover.system hv hL) (M.cover.reading hv hL) (M.cover.isProduct_glue hv hL')
    (M.pathLead K.1) (M.pathZero K.1) ℓ w

/-- Its derivative in a direction of perturbation. -/
def structureDirection (Y : DirectionOf H V) (K : H.structuresSplitOver V)
    (w : Q × (M.cover.system hv hL).sections p) : (M.cover.system hv hL').values p :=
  ⟨M.directionValue (M.cover.reading hv hL) (M.cover.gluing hv hL') Y K
      (sectionIncl (M.cover.system hv hL) p ℓ w),
    Submodule.sub_mem _ (gluedMap_mem_values hp' (M.cover.isProduct_glue hv hL') _)
      (gluedMap_mem_values hp' (M.cover.isProduct_glue hv hL') _)⟩

/-- The parameters and sections at which the readings are small. -/
def structureDomain : Set (Q × (M.cover.system hv hL).sections p) :=
  sectionIncl (M.cover.system hv hL) p ℓ ⁻¹'
    gluedDomain (M.cover.reading hv hL) M.params fun _ => M.radius

variable {M hv hL hL' hp' ℓ}

omit [CompactSpace X] [BorderedRiemannSurface X] in
/-- The coefficients of the admissible structures are a continuous family. -/
theorem isContinuousStripFamily_structures :
    IsContinuousStripFamily (univ : Set (H.structuresSplitOver V)) M.params (fun _ => M.radius)
      (fun _ => M.height + 1) (M.height + 1) (fun K i => M.pathLead K.1 i)
      fun K i => M.pathZero K.1 i :=
  M.isContinuousStripFamily_path continuous_subtype_val contDiffOn_coefficients_structure

/-- The domain is open. -/
theorem isOpen_structureDomain (hp : 2 < p) (hp' : p ≠ ⊤) :
    IsOpen (M.structureDomain (p := p) hv hL ℓ) :=
  (isOpen_gluedDomain hp hp' _ M.isOpen_params.2.2.1 _).preimage
    (sectionIncl (M.cover.system hv hL) p ℓ).continuous

/-- The equation is smooth on the domain. -/
theorem contDiffOn_structureEquation (hp : 2 < p) (K : H.structuresSplitOver V) :
    ContDiffOn ℝ ∞ (M.structureEquation hv hL hL' hp' ℓ K) (M.structureDomain (p := p) hv hL ℓ) :=
  contDiffOn_sectionMap (hp' := hp') (hG := M.cover.isProduct_glue hv hL') hp fun i =>
    M.isSmoothStripCoeff_path (contDiffOn_coefficients_structure K) i

/-- Its derivative on the domain. -/
theorem hasFDerivAt_structureEquation (hp : 2 < p) (K : H.structuresSplitOver V)
    {w : Q × (M.cover.system hv hL).sections p} (hw : w ∈ M.structureDomain hv hL ℓ) :
    HasFDerivAt (M.structureEquation hv hL hL' hp' ℓ K) (M.structureDeriv hv hL hL' hp' ℓ K w) w :=
  hasFDerivAt_sectionMap (hp' := hp') (hG := M.cover.isProduct_glue hv hL') hp
    (fun i => M.isSmoothStripCoeff_path (contDiffOn_coefficients_structure K) i)
    M.isOpen_params.2.2.1 hw

/-- The derivative in a direction is continuous on the domain. -/
theorem continuousAt_structureDirection (hp : 2 < p) (Y : DirectionOf H V)
    (K : H.structuresSplitOver V) {w : Q × (M.cover.system hv hL).sections p}
    (hw : w ∈ M.structureDomain hv hL ℓ) :
    ContinuousAt (fun a : H.structuresSplitOver V × (Q × (M.cover.system hv hL).sections p) =>
      M.structureDirection hv hL hL' hp' ℓ Y a.1 a.2) (K, w) := by
  refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
  exact ContinuousAt.comp
    (g := fun a : H.structuresSplitOver V ×
        (M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p)) =>
      M.directionValue (M.cover.reading hv hL) (M.cover.gluing hv hL') Y a.1 a.2)
    (f := fun a : H.structuresSplitOver V × (Q × (M.cover.system hv hL).sections p) =>
      (a.1, sectionIncl (M.cover.system hv hL) p ℓ a.2))
    (M.continuousAt_directionValue hp hp' Y hw K)
    (continuousAt_fst.prodMk ((sectionIncl _ p ℓ).continuous.continuousAt.comp continuousAt_snd))


/-- The equation seen in the families. -/
theorem coe_structureEquation (K : H.structuresSplitOver V)
    (w : Q × (M.cover.system hv hL).sections p) :
    (M.structureEquation hv hL hL' hp' ℓ K w :
        Fin M.cover.size → Lp (Fin 1 → ℂ) p (volume.restrict strip)) =
      gluedMap (M.cover.reading hv hL) (M.cover.gluing hv hL') (M.pathLead K.1) (M.pathZero K.1)
        (sectionIncl (M.cover.system hv hL) p ℓ w) :=
  rfl

/-- The derivative seen in the families. -/
theorem coe_structureDeriv (hp : 2 < p) (K : H.structuresSplitOver V)
    {w : Q × (M.cover.system hv hL).sections p} (hw : w ∈ M.structureDomain hv hL ℓ)
    (ξ : Q × (M.cover.system hv hL).sections p) :
    (M.structureDeriv hv hL hL' hp' ℓ K w ξ :
        Fin M.cover.size → Lp (Fin 1 → ℂ) p (volume.restrict strip)) =
      fderiv ℝ (gluedMap (M.cover.reading hv hL) (M.cover.gluing hv hL') (M.pathLead K.1)
        (M.pathZero K.1)) (sectionIncl (M.cover.system hv hL) p ℓ w)
        (sectionIncl (M.cover.system hv hL) p ℓ ξ) :=
  coe_sectionDeriv (hp' := hp') (hG := M.cover.isProduct_glue hv hL') hp
    (fun i => M.isSmoothStripCoeff_path (contDiffOn_coefficients_structure K) i)
    M.isOpen_params.2.2.1 hw ξ

/-- The projection of a family of classes to the values of the system. -/
def valueProjection (hL' : M.cover.IsFrame L') :
    (Fin M.cover.size → Lp (Fin 1 → ℂ) p (volume.restrict strip)) →L[ℝ]
      (M.cover.system hv hL').values p :=
  (combineValue (M.cover.system hv hL').glue p).codRestrict _ fun η => ⟨η, rfl⟩

/-- The projection fixes the values. -/
theorem valueProjection_coe (hp' : p ≠ ⊤) (η : (M.cover.system hv hL').values p) :
    M.valueProjection (p := p) (hv := hv) hL' η = η :=
  Subtype.ext (((M.cover.system hv hL').mem_values_iff hp').1 η.2)

/-- The equations of the families in given directions are smooth on parameters and sections, with
the derivatives in the directions added. -/
theorem exists_smooth_structureEquation (hp : 2 < p) (K : H.structuresSplitOver V) {m : ℕ}
    (Y : Fin m → DirectionOf H V) {w : Q × (M.cover.system hv hL).sections p}
    (hw : w ∈ M.structureDomain hv hL ℓ) :
    ∃ O : Set (EuclideanSpace ℝ (Fin m) × (Q × (M.cover.system hv hL).sections p)), IsOpen O ∧
      ((0 : EuclideanSpace ℝ (Fin m)), w) ∈ O ∧
      ContDiffOn ℝ ∞ (fun z =>
        M.structureEquation hv hL hL' hp' ℓ (directionFamily K Y z.1) z.2) O ∧
      ∀ (c : EuclideanSpace ℝ (Fin m)) (ξ : Q × (M.cover.system hv hL).sections p),
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin m) × (Q × (M.cover.system hv hL).sections p) =>
            M.structureEquation hv hL hL' hp' ℓ (directionFamily K Y z.1) z.2) (0, w) (c, ξ) =
          M.structureDeriv hv hL hL' hp' ℓ K w ξ +
            ∑ i, c i • M.structureDirection hv hL hL' hp' ℓ (Y i) K w := by
  exact exists_smooth_restrict (W := Q × (M.cover.system hv hL).sections p)
    (X' := M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p))
    (L := Fin M.cover.size → Lp (Fin 1 → ℂ) p (volume.restrict strip))
    (S := (M.cover.system hv hL').values p) (M.valueProjection (p := p) (hv := hv) hL')
    (M.valueProjection_coe hp') (sectionIncl (M.cover.system hv hL) p ℓ)
    (F := fun c => M.structureEquation hv hL hL' hp' ℓ (directionFamily K Y c))
    (g := fun c => gluedMap (M.cover.reading hv hL) (M.cover.gluing hv hL')
      (M.pathLead (directionFamily K Y c).1) (M.pathZero (directionFamily K Y c).1))
    (D₀ := M.structureDeriv hv hL hL' hp' ℓ K w)
    (Dg := fderiv ℝ (gluedMap (M.cover.reading hv hL) (M.cover.gluing hv hL')
      (M.pathLead K.1) (M.pathZero K.1)) (sectionIncl (M.cover.system hv hL) p ℓ w))
    (B := fun i => M.structureDirection hv hL hL' hp' ℓ (Y i) K w)
    (Bg := fun i => M.directionValue (M.cover.reading hv hL) (M.cover.gluing hv hL') (Y i) K
      (sectionIncl (M.cover.system hv hL) p ℓ w))
    (fun c x => by
      beta_reduce
      exact M.coe_structureEquation _ x)
    (M.coe_structureDeriv (hv := hv) (hL := hL) (hL' := hL') (hp' := hp') (ℓ := ℓ) hp K hw)
    (fun _ => rfl)
    (M.exists_smooth_directions hp hp' K Y hw)

variable [FiniteDimensional ℝ Q]

/-- **The piece of a model.**  Near a zero at which the derivative has finite-dimensional kernel
and closed range and is completed by finitely many directions, the zeros in a closed ball form
compact families over the structures, in which surjectivity persists and near which finitely many
directions make the singular parameters null. -/
theorem exists_modelPiece (hp : 2 < p) (J₀ : H.structuresSplitOver V)
    {w₀ : Q × (M.cover.system hv hL).sections p} (hw₀ : w₀ ∈ M.structureDomain hv hL ℓ)
    [FiniteDimensional ℝ (M.structureDeriv hv hL hL' hp' ℓ J₀ w₀).ker]
    (hrange : IsClosed (range (M.structureDeriv hv hL hL' hp' ℓ J₀ w₀)))
    {m₀ : ℕ} (Y₀ : Fin m₀ → DirectionOf H V)
    (hsurj : ∀ l, ∃ (c : Fin m₀ → ℝ) (ξ : Q × (M.cover.system hv hL).sections p),
      M.structureDeriv hv hL hL' hp' ℓ J₀ w₀ ξ +
        ∑ i, c i • M.structureDirection hv hL hL' hp' ℓ (Y₀ i) J₀ w₀ = l) :
    ∃ N ∈ 𝓝 J₀, ∃ δ > 0, closedBall w₀ δ ⊆ M.structureDomain hv hL ℓ ∧
      ∀ piece : H.structuresSplitOver V → Set (Q × (M.cover.system hv hL).sections p),
        (piece = fun K => {w | K ∈ N ∧ w ∈ closedBall w₀ δ ∧
          M.structureEquation hv hL hL' hp' ℓ K w = 0}) →
        let Reg := fun K w => Surjective (M.structureDeriv hv hL hL' hp' ℓ K w)
        (∀ K, IsCompact (piece K)) ∧ TR.IsSeqCompactFamily piece ∧
          TR.IsRegularityOpen piece Reg ∧
          ∀ K, ∀ w ∈ piece K, ∃ Ys : Finset (DirectionOf H V), ∃ N' ∈ 𝓝 w,
            ∀ {m : ℕ} (Y : Fin m → DirectionOf H V), (↑Ys ⊆ range Y) → ∀ w' ∈ piece K ∩ N',
              TR.IsNullSingularAt piece Reg (directionFamily K Y) w' := by
  have : FiniteDimensional ℝ (sectionDeriv hp' (M.cover.system hv hL) (M.cover.reading hv hL)
      (M.cover.isProduct_glue hv hL') (fun i => M.pathLead J₀.1 i) (fun i => M.pathZero J₀.1 i) ℓ
      w₀).ker := ‹_›
  exact Exists.imp (fun N h => ⟨h.1, h.2.2⟩) <| exists_sectionPiece (a := fun K i =>
    M.pathLead K.1 i)
    (b := fun K i => M.pathZero K.1 i) (B := M.structureDirection hv hL hL' hp' ℓ)
    hp hp' (M.cover.isProduct_glue hv hL') isOpen_univ (mem_univ J₀) M.isOpen_params.2.2.1
    M.isContinuousStripFamily_structures hw₀ hrange
    (fun Y K _ w hw => M.continuousAt_structureDirection hp Y K hw)
    (fun K _ {_} Y w hw => M.exists_smooth_structureEquation hp K Y hw) Y₀ hsurj

end BorderedFloer.Strips.CurveModel
