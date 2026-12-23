/-
The half disc of a cut level as a framed cell, and its product with an interval.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.DeathSquare
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.HalfDiscCoords
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.LevelProduct
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Slices
import Canon.Lemmas.FusionFieldTheory.Stabilisation.StrStabilisation

/-!
# Framing a half disc

In intervals that suit a half disc of a cut bridge on the side `e`, the part of the level over
`y > 0` is a framed square: with `f` the frame of the level for `e dT`, a tangent vector `u` has
the coordinates `(⟨f 1, u⟩, e ⟨f 0, u⟩)`.  Oriented by these frames it is joined to the standard
disc on the side of the birth, to the reflected one on that of the death.  Its product
with an interval, structured by a frame of the plane followed by the line, is joined to the
product of the level with any frames homotopic to that one, the vector `(u, τ)` having the
coordinates of space `u + τ ∇T`, by the joining coordinates of `HalfDiscCoords`.

## Main definitions

* `FusionFieldTheory.Handles.Tower.IsHalfDiscBox`: boxes that suit a half disc.
* `FusionFieldTheory.Handles.Tower.halfDiscGraph`: the graph of the framed half disc.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_framedHalfDisc`: **the framed half disc.**
* `FusionFieldTheory.Handles.Tower.π₀_mk_frameAt_eq_orientedDisc`,
  `FusionFieldTheory.Handles.Tower.π₀_mk_frameAt_eq_reversedDisc`: **oriented by its frames it is
  joined to the standard disc, to the reflected one.**
* `FusionFieldTheory.Handles.Tower.exists_stabilisedHalfDisc`: **the stabilised half disc is
  joined to the product of the level.**
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
open Surface.StandardModel
open Canon.Bordism (inclPoint inclPoint_eq inclPoint_injective inclLinear Point BordismFamily
  timeParam)
open CobordismLow.Opens (fieldBord)
open Canon.Bordism (structureClassType)
open FusionFieldTheory.Extension (Signs)
open FusionFieldTheory.RotationSphere (discIndex)
open scoped ContDiff Gradient RealInnerProductSpace

noncomputable section

namespace FusionFieldTheory.Handles.Tower

variable {g : ℕ} {lam : Fin g → ℝ} {t : ℝ}

/-- The point of space of a vector in the coordinates of a square, linearly. -/
def squareSpace : (Fin 1 → ℝ) × (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((EuclideanSpace.equiv (Fin 3) ℝ).symm : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
    (ContinuousLinearMap.pi
      ![(ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.snd ℝ _ _),
        (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ _ _),
        (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)])

/-- Frames over a part of a convex set are homotopic to any frame in the component of one of their
values. -/
theorem exists_frameHomotopy {X : Type} [TopologicalSpace X] {E : X → Type}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : Convex ℝ S) {Q : EuclideanSpace ℝ (Fin 3) → Prop}
    (hQ : ∀ q, Q q → q ∈ S) {f : EuclideanSpace ℝ (Fin 3) → OrthonormalFrameB 3 E}
    (hf : ContinuousOn f S) {q₀ : EuclideanSpace ℝ (Fin 3)} (hq₀ : q₀ ∈ S)
    {F : OrthonormalFrameB 3 E} (hjoin : Joined (f q₀) F) :
    ∃ H : C(ℝ × Subtype Q, OrthonormalFrameB 3 E),
      (∀ q, H (0, q) = f q) ∧ ∀ q, H (1, q) = F := by
  obtain ⟨γ⟩ := hjoin
  let clamp : ℝ → ℝ := fun s => max 0 (min 1 s)
  let seg : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun s q =>
    (1 - clamp (2 * s)) • q + clamp (2 * s) • q₀
  have hseg : ∀ s q, q ∈ S → seg s q ∈ S := fun s q hq =>
    hS hq hq₀ (sub_nonneg.2 (max_le zero_le_one (min_le_left _ _))) (le_max_left _ _) (by ring)
  refine ⟨⟨fun z => if z.1 ≤ 1 / 2 then f (seg z.1 z.2.1) else γ.extend (2 * z.1 - 1), ?_⟩,
    fun q => by simp [seg, clamp], fun q => by norm_num⟩
  refine Continuous.if_le (hf.comp_continuous (by simp only [seg, clamp]; fun_prop)
    fun z => hseg _ _ (hQ _ z.2.2)) (γ.continuous_extend.comp (by fun_prop)) continuous_fst
    continuous_const fun z hz => ?_
  simp [seg, clamp, hz]

/-- Boxes that suit a half disc of a level: its points in them lie over `y ≥ a` with a derivative
that does not point along `e dx`, off the intervals of the first direction, and vary in the slices
at those of the second. -/
structure IsHalfDiscBox (g : ℕ) (lam : Fin g → ℝ) (t e : ℝ) {k : Fin 2 → ℕ}
    (I : ∀ i, IntSimplex (k i) 0) : Prop where
  lam_nonneg : ∀ i, 0 ≤ lam i
  sign : e = 1 ∨ e = -1
  above : ∀ q : EuclideanSpace ℝ (Fin 3), height g lam q = t →
    (![q 1, q 0], ExtSimplex.vertex 0) ∈ boxFamily I → halfWidth g ≤ q 1
  ne_zero : ∀ q : EuclideanSpace ℝ (Fin 3), height g lam q = t →
    (![q 1, q 0], ExtSimplex.vertex 0) ∈ boxFamily I → fderiv ℝ (height g lam) q ≠ 0
  lt_length : ∀ q : EuclideanSpace ℝ (Fin 3), height g lam q = t →
    (![q 1, q 0], ExtSimplex.vertex 0) ∈ boxFamily I →
      e * fderiv ℝ (height g lam) q (EuclideanSpace.single 0 1) <
        √(∑ j, fderiv ℝ (height g lam) q (EuclideanSpace.single j 1) ^ 2)
  avoid : ∀ q : EuclideanSpace ℝ (Fin 3), height g lam q = t →
    (![q 1, q 0], ExtSimplex.vertex 0) ∈ boxFamily I → ∀ j,
      q 1 < (I 0).a j (ExtSimplex.vertex 0) ∨ (I 0).b j (ExtSimplex.vertex 0) < q 1
  slice : ∀ q : EuclideanSpace ℝ (Fin 3), height g lam q = t →
    (![q 1, q 0], ExtSimplex.vertex 0) ∈ boxFamily I → ∀ j,
      (I 1).a j (ExtSimplex.vertex 0) ≤ q 0 → q 0 ≤ (I 1).b j (ExtSimplex.vertex 0) →
        fderiv ℝ (height g lam) q (EuclideanSpace.single 1 1) ≠ 0 ∨
          fderiv ℝ (height g lam) q (EuclideanSpace.single 2 1) ≠ 0

variable {i : Fin g} {x₀ y₀ η : ℝ}

/-- Intervals that suit the birth half disc give suitable boxes, when the points of the level in
them are over `y > 0`. -/
theorem IsHalfDisc.isHalfDiscBox (h : IsHalfDisc g lam i t 1 x₀ y₀ η)
    {I : ∀ _ : Fin 2, IntSimplex 1 0}
    (hI : IsHalfDiscGrid g lam i t 0 1 x₀ η (toGrid I))
    (hpos : ∀ q : EuclideanSpace ℝ (Fin 3), height g lam q = t →
      (![q 1, q 0], ExtSimplex.vertex 0) ∈ boxFamily I → 0 < q 1) :
    IsHalfDiscBox g lam t 1 I := by
  let s : Canon.TopologicalSimplex 0 := stdSimplex.vertex 0
  have hs : stdToExt s = ExtSimplex.vertex 0 := Subsingleton.elim _ _
  have hmem : ∀ q : EuclideanSpace ℝ (Fin 3), height g lam q = t →
      (![q 1, q 0], ExtSimplex.vertex 0) ∈ boxFamily I →
      0 < q 1 ∧ halfWidth g < q 1 ∧ q 1 < 2 ∧ (I 1).b 0 (ExtSimplex.vertex 0) < q 0 ∧
        0 ≤ q 0 - centre g i ∧ |q 0 - centre g i| ≤ halfWidth g + η := by
    intro q hq hb
    have hp : halfDiscPoint 0 1 (q, s) ∈ halfDiscSet g lam t 0 1 (toGrid I) := by
      rw [halfDiscPoint, inclPoint_eq]
      refine ⟨mem_box_toGrid.2 ?_, q, hq, hpos q hq hb, rfl⟩
      rw [Subsingleton.elim (stdToExt _) (ExtSimplex.vertex (0 : Fin 1))]
      simpa [squarePoint, timeParam, inclLinear_eq] using hb
    obtain ⟨q', -, h1, hqq, h2, h3, h4, h5, h6⟩ := h.exists_point (by simpa using hI) hp
    rw [halfDiscPoint] at hqq
    have : q' = q := Function.LeftInverse.injective (spacePoint_inverse h.sign 0).1
      (congrArg Prod.fst (inclPoint_injective hqq))
    subst this
    refine ⟨h1, h2, h3, ?_, by simpa using h5, h6⟩
    have : (inclPoint 1 (squarePoint 0 1 q', s) : Point 2 0).2 = s := rfl
    change (I 1).b 0 (stdToExt _) < _ at h4
    simpa [Subsingleton.elim (stdToExt _) (ExtSimplex.vertex (0 : Fin 1))] using h4
  refine ⟨h.lam_nonneg, Or.inl rfl, fun q hq hb => (hmem q hq hb).2.1.le,
    fun q hq hb => ?_, fun q hq hb => ?_,
    fun q hq hb j => ?_, fun q hq hb j hja hjb => ?_⟩
  · obtain ⟨h1, -, -, -, h5, h6⟩ := hmem q hq hb
    exact (h.lt_length hq h1 (by simpa using h5) h6).1
  · obtain ⟨h1, -, -, -, h5, h6⟩ := hmem q hq hb
    simpa using (h.lt_length hq h1 (by simpa using h5) h6).2
  · obtain ⟨-, h2, h3, -, -, -⟩ := hmem q hq hb
    fin_cases j
    · exact Or.inr ((hs ▸ hI.low_y s : (I 0).b 0 (ExtSimplex.vertex 0) ≤ _).trans_lt h2)
    · exact Or.inl (h3.trans_le (hs ▸ hI.high_y s : 2 ≤ (I 0).a 1 (ExtSimplex.vertex 0)))
  · obtain ⟨h1, -, -, h4, h5, h6⟩ := hmem q hq hb
    fin_cases j
    · exact absurd hjb h4.not_ge
    · by_contra hd
      simp only [not_or, not_not] at hd
      obtain rfl := h.eq_of_partial_eq_zero hq h1 (by simpa using h5) h6 hd.1 hd.2
      have hh : x₀ < (I 1).a 1 (ExtSimplex.vertex 0) := hs ▸ hI.high s
      simp at hja
      linarith

variable (g lam t) in
/-- The graph of a framed half disc. -/
def halfDiscGraph (e : ℝ) {k : Fin 2 → ℕ} (I : ∀ i, IntSimplex (k i) 0) :
    Set (GraphInf (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 2))) 2 0) :=
  {w | ∃ q u : EuclideanSpace ℝ (Fin 3), height g lam q = t ∧ fderiv ℝ (height g lam) q u = 0 ∧
    (![q 1, q 0], ExtSimplex.vertex 0) ∈ boxFamily I ∧
    w = ((Total.toInf ((fun _ => q 2, ![q 1, q 0], ExtSimplex.vertex 0) : Total 1 2 0),
      (extendZero 1 fun _ => u 2, ![u 1, u 0])),
      (⟨PUnit.unit, sideCoords e (fderiv ℝ (height g lam) q) u⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 2))
          (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 2)))))}

/-- **The framed half disc**: the points of the level in suitable boxes, a tangent vector having
the coordinates of the frame of the level. -/
theorem exists_framedHalfDisc {e : ℝ} {L : Fin 2 → SimplexCategory}
    {I : ∀ i, IntSimplex (L i).len 0} (hbox : IsHalfDiscBox g lam t e I) :
    ∃ b : (((PBordFrGamma 2 2).obj (1 : ℕ)).obj (op L)) _⦋0⦌,
      b.1.1 = I ∧ b.1.2 0 = halfDiscGraph g lam t e I := by
  let T := height g lam
  have hT : ContDiff ℝ ∞ T := contDiff_height hbox.lam_nonneg
  let S : Ambient 1 2 0 →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    squareSpace.comp ((ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
  let F : Ambient 1 2 0 → ℝ := fun v => T (S v) - t
  have hF : ContDiff ℝ ∞ F := (hT.comp S.contDiff).sub contDiff_const
  have hdF : ∀ (y : Ambient 1 2 0) (v : (Fin 1 → ℝ) × (Fin 2 → ℝ)),
      fderiv ℝ F y (v.1, v.2, 0) = fderiv ℝ T (S y) (squareSpace v) := fun y v => by
    have h : HasFDerivAt F _ y :=
      (((hT.differentiable (by simp)) _).hasFDerivAt.comp y S.hasFDerivAt).sub_const t
    rw [h.fderiv]
    rfl
  have hlift : ∀ u : EuclideanSpace ℝ (Fin 3),
      squareSpace (fun _ => u 2, ![u 1, u 0]) = u := fun u => by
    ext j
    fin_cases j <;> simp [squareSpace]
  have hco : ∀ x : Total 1 2 0, x.2 = (![S x.toAmbient 1, S x.toAmbient 0], ExtSimplex.vertex 0) ∧
      x.1 = fun _ => S x.toAmbient 2 := fun x => by
    refine ⟨Prod.ext (funext fun j => ?_) (Subsingleton.elim _ _), funext fun j => ?_⟩
    · fin_cases j <;> simp [S, squareSpace, Total.toAmbient]
    · obtain rfl : j = 0 := Fin.fin_one_eq_zero j
      simp [S, squareSpace, Total.toAmbient]
  have hpt : ∀ x : Total 1 2 0, x.2 ∈ boxFamily I → F x.toAmbient = 0 →
      T (S x.toAmbient) = t ∧
        (![S x.toAmbient 1, S x.toAmbient 0], ExtSimplex.vertex 0) ∈ boxFamily I :=
    fun x h1 h2 => ⟨sub_eq_zero.1 h2, (hco x).1 ▸ h1⟩
  have hpair : Continuous fun z : Ambient 1 2 0 × ((Fin 1 → ℝ) × (Fin 2 → ℝ)) =>
      (fderiv ℝ T (S z.1), squareSpace z.2) :=
    Continuous.prodMk ((hT.continuous_fderiv (by simp)).comp (S.continuous.comp continuous_fst))
      (squareSpace.continuous.comp continuous_snd)
  have hcoords := (continuous_sideCoords e).comp hpair
  let e₂ : OrthonormalFrameB 2 (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 2))) :=
    .mk PUnit.unit (EuclideanSpace.basisFun (Fin 2) ℝ)
  obtain ⟨σ, hσI, -, hσ⟩ := exists_equationSimplex hF I (by
      have hp : Continuous fun q : EuclideanSpace ℝ (Fin 3) => (fun _ : Fin 1 => q 2) :=
        continuous_pi fun _ => by fun_prop
      refine ((isCompact_level (t := t) hbox.lam_nonneg).image hp).isBounded.subset ?_
      rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩
      obtain ⟨hT', hb⟩ := hpt x h1 h2
      exact ⟨_, ⟨hT', hbox.above _ hT' hb⟩, (hco x).2.symm⟩)
    (fun x h1 h2 => by
      obtain ⟨hT', hb⟩ := hpt x h1 h2
      obtain ⟨u, hu⟩ : ∃ u, fderiv ℝ T (S x.toAmbient) u ≠ 0 := by
        by_contra h
        push Not at h
        exact hbox.ne_zero _ hT' hb (ContinuousLinearMap.ext h)
      exact ⟨fun _ => u 2, ![u 1, u 0], by rwa [hdF x.toAmbient (fun _ => u 2, _), hlift]⟩)
    (fun x h1 h2 i j h3 h4 => by
      obtain ⟨hT', hb⟩ := hpt x h1 h2
      rw [(hco x).1] at h3 h4
      fin_cases i
      · rcases hbox.avoid _ hT' hb j with h | h
        exacts [absurd h3 (not_le.2 h), absurd h4 (not_le.2 h)]
      · rcases hbox.slice _ hT' hb j h3 h4 with h | h
        all_goals
          refine ⟨_, _, fun i' hi' => ?_, (hdF x.toAmbient (_, _)).trans_ne (by rwa [hlift])⟩
          obtain rfl : i' = 1 := le_antisymm (Fin.le_last i') hi'
          simp)
    (fun y => (sideCoords e (fderiv ℝ T (S y))).comp squareSpace) (by
      exact (hcoords :))
    (fun x h1 h2 v hv h => by
      obtain ⟨hT', hb⟩ := hpt x h1 h2
      rw [hdF] at hv
      have hz := eq_zero_of_sideCoords hbox.sign (hbox.lt_length _ hT' hb) hv h
      have h3 := fun i => congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w i) hz
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
        simpa [squareSpace] using h3 2
      · fin_cases i
        · simpa [squareSpace] using h3 1
        · simpa [squareSpace] using h3 0)
    ⟨fun _ => e₂, continuous_const⟩
  refine ⟨⟨(I, fun _ => σ.graphInf), ⟨1, fun _ => ⟨σ, hσI, rfl⟩⟩,
    fun β β' h => absurd (Subsingleton.elim (α := Fin 1) β β') h⟩, rfl, hσ.trans ?_⟩
  have he : ∀ z : EuclideanSpace ℝ (Fin 2), e₂.basis.repr.symm z = z := fun z => by
    refine e₂.basis.repr.injective ((e₂.basis.repr.apply_symm_apply z).trans ?_)
    ext j
    simp [e₂, OrthonormalFrameB.basis, OrthonormalFrameB.mk]
  ext w
  constructor
  · rintro ⟨x, v, hv, rfl⟩
    obtain ⟨hT', hb⟩ := hpt x.1 x.2.1 x.2.2
    rw [hdF] at hv
    refine ⟨_, squareSpace v, hT', hv, hb, Prod.ext (Prod.ext ?_ ?_) ?_⟩
    · exact congrArg Total.toInf (Prod.ext (hco x.1).2 (hco x.1).1)
    · refine Prod.ext (congrArg (extendZero 1) (show v.1 = fun _ => squareSpace v 2 from
        funext fun j => ?_)) (show v.2 = ![squareSpace v 1, squareSpace v 0] from
          funext fun j => ?_)
      · obtain rfl : j = 0 := Fin.fin_one_eq_zero j
        simp [squareSpace]
      · fin_cases j <;> simp [squareSpace]
    · exact congrArg (TotalSpace.mk _) (he _)
  · rintro ⟨q, u, hq, hu, hb, rfl⟩
    let y : Total 1 2 0 := (fun _ => q 2, ![q 1, q 0], ExtSimplex.vertex 0)
    have hy : S y.toAmbient = q := by
      ext j
      fin_cases j <;> simp [y, S, squareSpace, Total.toAmbient]
    have hy0 : F y.toAmbient = 0 := by
      show T (S y.toAmbient) - t = 0
      rw [hy, show T q = t from hq, sub_self]
    refine ⟨⟨y, hb, hy0⟩, (fun _ => u 2, ![u 1, u 0]), ?_, Prod.ext ?_ ?_⟩
    · rw [hdF, hy, hlift]
      exact hu
    · rfl
    · dsimp only [ContinuousMap.coe_mk, ContinuousLinearMap.comp_apply]
      rw [he, hlift, hy]

/-- The members of a framed half disc oriented by its frames. -/
theorem intervals_total_frameAt {e : ℝ}
    (b : (((PBordFrGamma 2 2).obj (1 : ℕ)).obj (op CobordismLow.Local.unitIndex)) _⦋0⦌)
    (hpos : ∀ q : EuclideanSpace ℝ (Fin 3), height g lam q = t →
      (![q 1, q 0], ExtSimplex.vertex 0) ∈ boxFamily b.1.1 → 0 < q 1)
    (hb : b.1.2 0 = halfDiscGraph g lam t e b.1.1)
    {z : ((fieldBord (structureClassType 2 (Signs 2))).obj discIndex) _⦋0⦌}
    (hz : z = ((Extension.frameAt (n := 2) (QuotientGroup.mk 1 : Signs 2)).app discIndex).app
        (op ⦋0⦌) (((TwoDim.toFrames 2).app discIndex).app (op ⦋0⦌) b)) :
    z.1.intervals = toGrid b.1.1 ∧ z.1.total = halfDiscSet g lam t 0 1 z.1.intervals := by
  subst hz
  have hfam := (Extension.value_frameAt (n := 2) (QuotientGroup.mk 1 : Signs 2) (d := discIndex)
    (L := op ⦋0⦌) (((TwoDim.toFrames 2).app discIndex).app (op ⦋0⦌) b)).1
  refine ⟨congrArg BordismFamily.intervals hfam, ?_⟩
  rw [congrArg BordismFamily.intervals hfam]
  refine (congrArg BordismFamily.total hfam).trans (Eq.trans (b := restrictStd
    (GraphInf.support (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 2))) (b.1.2 0))) (Subset.antisymm
    (iUnion_subset fun β => by rw [Subsingleton.elim (α := Fin 1) β 0]; exact subset_rfl)
    (subset_iUnion_of_subset (0 : Fin 1) subset_rfl)) ?_)
  ext p
  have hv : stdToExt p.2 = ExtSimplex.vertex 0 := Subsingleton.elim _ _
  change (p.1.1, p.1.2, stdToExt p.2) ∈ GraphInf.support _ _ (b.1.2 0) ↔ _
  rw [hb]
  constructor
  · rintro ⟨_, ⟨q, u, hq, -, hqb, rfl⟩, hqp⟩
    have h1 : p.1.1 = extendZero 1 fun _ => q 2 := (congrArg Prod.fst hqp).symm
    have h2 : p.1.2 = ![q 1, q 0] := (congrArg (fun y : TotalInf 2 0 => y.2.1) hqp).symm
    refine ⟨mem_box_toGrid.2 ?_, q, hq, hpos q hq hqb, ?_⟩
    · show (p.1.2, stdToExt p.2) ∈ _
      rw [h2, hv]
      exact hqb
    · rw [inclLinear_eq]
      refine Prod.ext (h1.trans ?_) (h2.trans ?_)
      · refine congrArg (extendZero 1) (funext fun j => ?_)
        obtain rfl : j = 0 := Fin.fin_one_eq_zero j
        simp [squarePoint]
      · simp [squarePoint]
  · rintro ⟨hbox, q, hq, hq₁, hpq⟩
    have hb' := mem_box_toGrid.1 hbox
    rw [inclLinear_eq] at hpq
    have h2 : p.1.2 = ![q 1, q 0] := (congrArg Prod.snd hpq).trans (by simp [squarePoint])
    have h1 : p.1.1 = extendZero 1 fun _ => q 2 := (congrArg Prod.fst hpq).trans (by
      refine congrArg (extendZero 1) (funext fun j => ?_)
      obtain rfl : j = 0 := Fin.fin_one_eq_zero j
      simp [squarePoint])
    refine ⟨_, ⟨q, 0, hq, map_zero _, ?_, rfl⟩, Prod.ext h1.symm (Prod.ext h2.symm hv.symm)⟩
    rw [← h2, ← hv]
    exact hb'

/-- **The framed birth half disc is joined to the standard disc** after orienting it by its
frames. -/
theorem π₀_mk_frameAt_eq_orientedDisc (h : IsHalfDisc g lam i t 1 x₀ y₀ η)
    (b : (((PBordFrGamma 2 2).obj (1 : ℕ)).obj (op CobordismLow.Local.unitIndex)) _⦋0⦌)
    (hI : IsHalfDiscGrid g lam i t 0 1 x₀ η (toGrid b.1.1))
    (hpos : ∀ q : EuclideanSpace ℝ (Fin 3), height g lam q = t →
      (![q 1, q 0], ExtSimplex.vertex 0) ∈ boxFamily b.1.1 → 0 < q 1)
    (hb : b.1.2 0 = halfDiscGraph g lam t 1 b.1.1) :
    SSet.π₀.mk (((Extension.frameAt (n := 2) (QuotientGroup.mk 1 : Signs 2)).app discIndex).app
        (op ⦋0⦌) (((TwoDim.toFrames 2).app discIndex).app (op ⦋0⦌) b)) =
      SSet.π₀.mk orientedDisc := by
  obtain ⟨hint, htot⟩ := intervals_total_frameAt b hpos hb rfl
  exact π₀_mk_eq_orientedDisc_of_halfDisc _ h (o := 0) (by rw [hint]; simpa using hI) htot

/-- **The framed death half disc is joined to the reflected disc** after orienting it by its
frames. -/
theorem π₀_mk_frameAt_eq_reversedDisc (h : IsHalfDisc g lam i t (-1) x₀ y₀ η)
    (b : (((PBordFrGamma 2 2).obj (1 : ℕ)).obj (op CobordismLow.Local.unitIndex)) _⦋0⦌)
    (hI : IsHalfDiscGrid g lam i t 0 (-1) (-x₀) η
      (CobordismGeneral.Values.reverseGrid (1 : Fin 2) (toGrid b.1.1)))
    (hpos : ∀ q : EuclideanSpace ℝ (Fin 3), height g lam q = t →
      (![q 1, q 0], ExtSimplex.vertex 0) ∈ boxFamily b.1.1 → 0 < q 1)
    (hb : b.1.2 0 = halfDiscGraph g lam t (-1) b.1.1) :
    SSet.π₀.mk (((Extension.frameAt (n := 2) (QuotientGroup.mk 1 : Signs 2)).app discIndex).app
        (op ⦋0⦌) (((TwoDim.toFrames 2).app discIndex).app (op ⦋0⦌) b)) =
      SSet.π₀.mk reversedDisc := by
  obtain ⟨hint, htot⟩ := intervals_total_frameAt b hpos hb rfl
  exact π₀_mk_eq_reversedDisc_of_halfDisc h _ (by rw [hint]; exact hI) htot

section Stabilised

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}

/-- **The stabilised half disc is joined to the product of its level**: the framed half disc with
a frame `β` of the plane, times the unit interval through `Φ`, shares a component with the product
of the level with the last of other intervals, framed by the coordinates `u + τ ∇T` in frames `e`
that extend over a convex set to some in the path component of the stabilised frame `β'`. -/
theorem exists_stabilisedHalfDisc (hΦ : Stabilise.IsStabilisingIso Φ) {β : OrthonormalFrameB 2 E}
    {β' : OrthonormalFrameB 3 E'} (hβ : Stabilise.IsStabilisedFrame Φ β β')
    {L : Fin 3 → SimplexCategory}
    (b : StableStrTuple (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 2))) 2 2 1
      (fun i : Fin 2 => (L i.castSucc).len) 0)
    {ε : ℝ} (hbox : IsHalfDiscBox g lam t ε b.1.1)
    (hb : b.1.2 0 = halfDiscGraph g lam t ε b.1.1)
    (I' : ∀ i, IntSimplex (L i).len 0) (hI' : ∀ i : Fin 2, I' i.castSucc = b.1.1 i)
    {P : EuclideanSpace ℝ (Fin 3) → Prop} (e : C(Subtype P, OrthonormalFrameB 3 E'))
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : Convex ℝ S)
    (hP : ∀ q : EuclideanSpace ℝ (Fin 3), height g lam q = t →
      (![q 1, q 0], ExtSimplex.vertex 0) ∈ boxFamily b.1.1 → P q ∧ q ∈ S)
    {f : EuclideanSpace ℝ (Fin 3) → OrthonormalFrameB 3 E'} (hf : ContinuousOn f S)
    (hef : ∀ q : Subtype P, q.1 ∈ S → e q = f q)
    {q₀ : EuclideanSpace ℝ (Fin 3)} (hq₀ : q₀ ∈ S) (hjoin : Joined (f q₀) β') :
    ∃ p : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E' 3 3).obj (1 : ℕ)).obj (op L)) _⦋0⦌,
      p.1.1 = I' ∧
      p.1.2 0 = levelProductGraph (height g lam) t I'
        (fun q w => w.1 + w.2 • ∇ (height g lam) q) e ∧
      SSet.π₀.mk (X := ((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E' 3 3).obj (1 : ℕ)).obj (op L))
          (Stabilise.stabiliseTuple (k := fun i => (L i).len) Φ hΦ
            (StableStrTuple.frame (ContinuousMap.const (ExtSimplex 0) β) b)) =
        SSet.π₀.mk p := by
  let T := height g lam
  have hT : ContDiff ℝ ∞ T := contDiff_height hbox.lam_nonneg
  have hdT : Continuous fun q => fderiv ℝ T q := hT.continuous_fderiv (by simp)
  let Q : EuclideanSpace ℝ (Fin 3) → Prop := fun q =>
    T q = t ∧ (![q 1, q 0], ExtSimplex.vertex 0) ∈ boxFamily b.1.1
  let I₀ : ∀ i, IntSimplex (L i).len 0 := prodIntervals b.1.1
  have hside : ∀ (i : Fin 2) j (s : ExtSimplex 1),
      ((I' i.castSucc).segment (I₀ i.castSucc)).a j s = (b.1.1 i).a j (ExtSimplex.vertex 0) ∧
      ((I' i.castSucc).segment (I₀ i.castSucc)).b j s = (b.1.1 i).b j (ExtSimplex.vertex 0) := by
    intro i j s
    rw [show I₀ i.castSucc = b.1.1 i from prodIntervals_castSucc _ i, hI' i]
    exact segment_self_apply _ j s
  have hmem : ∀ x : Total 1 3 1, x.2 ∈ boxFamily (fun i => (I' i).segment (I₀ i)) →
      T (heightSpace 1 x.toAmbient) = t → Q (heightSpace 1 x.toAmbient) := by
    refine fun x hx hT' => ⟨hT', fun i => ?_⟩
    have h := hx i.castSucc
    rw [(hside i _ _).1, (hside i _ _).2] at h
    fin_cases i <;> simpa [heightSpace, heightProjection, Total.toAmbient] using h
  -- the frames
  obtain ⟨H, hH0, hH1⟩ := exists_frameHomotopy (Q := Q) hS (fun q hq => (hP q hq.1 hq.2).2) hf hq₀
    hjoin
  -- the coordinates
  let A : ℝ → EuclideanSpace ℝ (Fin 3) →
      (EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) := fun s q =>
    sideStage ε s (fderiv ℝ T q) (∇ T q)
  have hgrad : Continuous fun q => ∇ T q :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp hdT
  have hA : Continuous fun z : (ℝ × EuclideanSpace ℝ (Fin 3)) ×
      (EuclideanSpace ℝ (Fin 3) × ℝ) => A z.1.1 z.1.2 z.2 :=
    continuous_sideStage ε hdT hgrad
  have hdgrad : ∀ q v, fderiv ℝ T q v = ⟪∇ T q, v⟫ := fun q v => by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  have hAinj : ∀ s q, Q q → T q = t → ∀ u τ, fderiv ℝ T q u = 0 → A s q (u, τ) = 0 →
      u = 0 ∧ τ = 0 := by
    refine fun s q hq _ u τ hu h => eq_zero_of_sideStage hbox.sign (hbox.lt_length q hq.1 hq.2)
      ?_ ?_ _ hu h
    · rw [hdgrad, real_inner_self_eq_norm_sq]
    · exact fun h0 => hbox.ne_zero q hq.1 hq.2 (ContinuousLinearMap.ext fun v => by
        rw [hdgrad, h0, inner_zero_left]
        rfl)
  have hbdd : Bornology.IsBounded {q | Q q} :=
    (isCompact_level hbox.lam_nonneg).isBounded.subset fun q hq =>
      ⟨hq.1, hbox.above q hq.1 hq.2⟩
  have hcut : ∀ x : Total 1 3 1, x.2 ∈ boxFamily (fun i => (I' i).segment (I₀ i)) →
      T (heightSpace 1 x.toAmbient) = t → ∀ i j,
      ((I' i).segment (I₀ i)).a j x.2.2 ≤ x.2.1 i → x.2.1 i ≤ ((I' i).segment (I₀ i)).b j x.2.2 →
      ∃ u : EuclideanSpace ℝ (Fin 3), fderiv ℝ T (heightSpace 1 x.toAmbient) u ≠ 0 ∧
        ∀ i', i ≤ i' → ![u 1, u 0, 0] i' = 0 := by
    intro x hx hT'
    obtain ⟨-, hq⟩ := hmem x hx hT'
    refine Fin.lastCases (fun j _ _ => ?_) fun i j h3 h4 => ?_
    · obtain ⟨u, hu⟩ : ∃ u, fderiv ℝ T (heightSpace 1 x.toAmbient) u ≠ 0 := by
        by_contra h
        push Not at h
        exact hbox.ne_zero _ hT' hq (ContinuousLinearMap.ext h)
      exact ⟨u, hu, fun i' hi' => by rw [le_antisymm (Fin.le_last i') hi']; rfl⟩
    · rw [(hside i j _).1] at h3
      rw [(hside i j _).2] at h4
      fin_cases i
      · rcases hbox.avoid _ hT' hq j with h | h
        · exact absurd h3 (not_le.2 (by
            simpa [heightSpace, heightProjection, Total.toAmbient] using h))
        · exact absurd h4 (not_le.2 (by
            simpa [heightSpace, heightProjection, Total.toAmbient] using h))
      · exact exists_cutVector (hbox.slice _ hT' hq j
          (by simpa [heightSpace, heightProjection, Total.toAmbient] using h3)
          (by simpa [heightSpace, heightProjection, Total.toAmbient] using h4)) (by decide)
  obtain ⟨p₁, p₂, hI₁, hG₁, hI₂, hG₂, hp⟩ := exists_levelProductEdge hT I' I₀ hbdd
    hmem (fun q hq _ => hbox.ne_zero q hq.1 hq.2) hcut A hA hAinj H
  refine ⟨p₁, hI₁, hG₁.trans (Set.ext fun w => ⟨?_, ?_⟩), ?_⟩
  · rintro ⟨⟨q, hq⟩, u, τ', τ, hTq, hu, hb', rfl⟩
    obtain ⟨hPq, hSq⟩ := hP q hq.1 hq.2
    refine ⟨⟨q, hPq⟩, u, τ', τ, hTq, hu, hb', Prod.ext rfl ?_⟩
    simp only [A, sideStage_zero hbox.sign]
    exact congrArg (fun F : OrthonormalFrameB 3 E' =>
        (⟨F.proj, F.basis.repr.symm (u + τ • ∇ T q)⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E'))
      ((hH0 ⟨q, hq⟩).trans (hef ⟨q, hPq⟩ hSq).symm)
  · rintro ⟨⟨q, hPq⟩, u, τ', τ, hTq, hu, hb', rfl⟩
    have hq : Q q := ⟨hTq, fun j => by
      have h := hb' j.castSucc
      rw [hI' j] at h
      fin_cases j <;> simpa using h⟩
    refine ⟨⟨q, hq⟩, u, τ', τ, hTq, hu, hb', Prod.ext rfl ?_⟩
    simp only [A, sideStage_zero hbox.sign]
    exact congrArg (fun F : OrthonormalFrameB 3 E' =>
        (⟨F.proj, F.basis.repr.symm (u + τ • ∇ T q)⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E'))
      ((hH0 ⟨q, hq⟩).trans (hef ⟨q, hPq⟩ (hP q hq.1 hq.2).2).symm).symm
  -- the stabilised end
  have hend : ∀ q u (τ : ℝ),
      A 1 q (u, τ) = euclideanSnoc 2 (sideCoords ε (fderiv ℝ T q) u, τ) := fun q u τ =>
    sideStage_one hbox.sign (hdgrad q) τ
  have hsnoc : ∀ (x y : ℝ) (c : ℝ), Fin.snoc (α := fun _ => ℝ) ![x, y] c = ![x, y, c] :=
    fun x y c => funext fun j => by fin_cases j <;> rfl
  have hval : ∀ (q : EuclideanSpace ℝ (Fin 3)) u τ,
      Φ (frameTotal (ContinuousMap.const (ExtSimplex 0) β) (ExtSimplex.vertex 0,
          (⟨PUnit.unit, sideCoords ε (fderiv ℝ T q) u⟩ : TotalSpace (EuclideanSpace ℝ (Fin 2))
            (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 2))))), τ) =
        (⟨β'.proj, β'.basis.repr.symm (A 1 q (u, τ))⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 3)) E') := fun q u τ => by
    rw [hend q u τ]
    exact (Stabilise.frameTotal_appendSpeed hΦ (fun _ => β) (fun _ => β') (fun _ => hβ)
      (ExtSimplex.vertex 0) _ τ).symm
  refine (congrArg SSet.π₀.mk (Subtype.ext (Prod.ext hI₂.symm (funext fun m => ?_)))).trans hp.symm
  obtain rfl : m = 0 := Subsingleton.elim (α := Fin 1) _ _
  refine Eq.trans ?_ hG₂.symm
  change Stabilise.stabiliseGraph Φ
      (GraphInf.post (frameTotal (ContinuousMap.const (ExtSimplex 0) β)) '' b.1.2 0) = _
  rw [hb]
  ext w
  constructor
  · rintro ⟨_, ⟨_, ⟨q, u, hq, hu, hqb, rfl⟩, rfl⟩, c, hc, τ, rfl⟩
    have hbox3 : (![q 1, q 0, c], ExtSimplex.vertex 0) ∈ boxFamily I₀ := by
      refine (mem_boxFamily_prodIntervals _ _).2 ⟨?_, hc.1, hc.2⟩
      convert hqb using 2
      exact funext fun j => by fin_cases j <;> rfl
    refine ⟨⟨q, hq, hqb⟩, u, c, τ, hq, hu, hbox3, Prod.ext (Prod.ext ?_ ?_) ?_⟩
    · exact Prod.ext rfl (Prod.ext (hsnoc _ _ _) rfl)
    · exact Prod.ext rfl (hsnoc _ _ _)
    · exact (hval q u τ).trans (congrArg (fun F : OrthonormalFrameB 3 E' =>
        (⟨F.proj, F.basis.repr.symm (A 1 q (u, τ))⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E'))
        (hH1 _).symm)
  · rintro ⟨⟨q, hq, hqb⟩, u, c, τ, -, hu, hbox3, rfl⟩
    have hc := ((mem_boxFamily_prodIntervals _ _).1 hbox3).2
    refine ⟨_, ⟨_, ⟨q, u, hq, hu, hqb, rfl⟩, rfl⟩, c, hc, τ, Prod.ext (Prod.ext ?_ ?_) ?_⟩
    · exact Prod.ext rfl (Prod.ext (hsnoc _ _ _).symm rfl)
    · exact Prod.ext rfl (hsnoc _ _ _).symm
    · exact (congrArg (fun F : OrthonormalFrameB 3 E' =>
        (⟨F.proj, F.basis.repr.symm (A 1 q (u, τ))⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E'))
        (hH1 _)).trans (hval q u τ).symm

end Stabilised

end FusionFieldTheory.Handles.Tower
