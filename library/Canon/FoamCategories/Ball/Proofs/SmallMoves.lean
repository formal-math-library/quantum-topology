/-
Small columns about moves have equivalences.
-/
import Canon.FoamCategories.Ball.Proofs.EventShapes
import Canon.FoamCategories.Ball.Proofs.MoveEquivs
import Canon.Lemmas.FloerLinks.DiscArcs.Proofs.CuspShape
import Canon.Lemmas.FloerLinks.DiscArcs.Proofs.TangencyShape
import Canon.Lemmas.FloerLinks.DiscArcs.Proofs.TripleShape

/-!
# Small columns about moves

About a cusp, a tangency and a triple point with three positive crossings the slices differ in
small discs by a step, so small columns there have equivalences by the maps of moves.  The other
triple points are left as an input.

## Main definitions

* `FloerLinks.LocalMaps.HasMixedTripleEquivs`: small columns about the other triple points
  have equivalences.

## Main results

* `FloerLinks.LocalMaps.hasSmallMoveEquivs`: **small columns about moves have equivalences.**
* `FloerLinks.LocalMaps.hasMoveGenerators_of_hasMoveEquivs`: the columns of moves have
  generators, the equivalences read in adapted drawings.
-/

noncomputable section

open Set Canon.LinkCobordism

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3

variable (N : ℕ)

/-- About each triple point with a crossing that is not positive some small elementary columns
have equivalences for all pairs of cuts. -/
def HasMixedTripleEquivs : Prop :=
  ∀ {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁} {t a₀ b₀ s : ℝ}
    {F : Canon.CurveFamily},
    T.IsFine → t ∈ Icc (0 : ℝ) 1 → ¬ T.IsGenericOver t univ → T.IsSliceFamily a₀ b₀ F →
    s ∈ Ioo (0 : ℝ) 1 → a₀ + s * (b₀ - a₀) = t →
    ∀ {x y z : Fin F.numComponents × ℝ}, F.IsTripleAt s x y z →
    ¬ CyclicThird.IsPositiveSigns (F.cross s x y) (F.cross s x z) (F.cross s y z) →
    ∀ δ > 0, ∃ (c : ℝ × ℝ) (r a b : ℝ), r < δ ∧ t - δ < a ∧ a < t ∧ t < b ∧ b < t + δ ∧
      ¬ T.IsGenericOver t {c} ∧ T.IsElementaryColumn c r a b 0 ∧
      ∀ {X Y : Canon.DrawnDiagram}, T.IsSliceAt a X.link → T.IsSliceAt b Y.link →
        ∀ K : T.ColumnCut c r a b X.drawing Y.drawing, ∃ φ, IsCutEquiv N K φ

variable {N}

/-- **Small columns about moves have equivalences**, given those about the triple points with a
crossing that is not positive. -/
theorem hasSmallMoveEquivs (hM : MovePlacement.HasMoveMaps N) (hp : HasMovePowers N)
    (hC : HasComparisons N) (hP : HasTransport N)
    (hmix : HasMixedTripleEquivs N) : HasSmallMoveEquivs N := by
  intro L₀ L₁ T t a₀ b₀ s F hfine ht hev hF hs hst hkind δ hδ
  have step : ∀ y : ℝ × ℝ, ¬ T.IsGenericOver t {y} → DiscArcs.HasEventShapes F s y →
      ∃ (x : ℝ × ℝ) (r a b : ℝ), r < δ ∧ t - δ < a ∧ a < t ∧ t < b ∧ b < t + δ ∧
        ¬ T.IsGenericOver t {x} ∧ T.IsElementaryColumn x r a b 0 ∧
        ∀ {X Y : Canon.DrawnDiagram}, T.IsSliceAt a X.link → T.IsSliceAt b Y.link →
          ∀ K : T.ColumnCut x r a b X.drawing Y.drawing, ∃ φ, IsCutEquiv N K φ :=
    fun y hy hsh =>
      let ⟨r, a, b, h₁, h₂, h₃, h₄, h₅, hel, hshape⟩ :=
        exists_stepShape_column hfine ht hev hF hs hst hy hsh hδ
      ⟨y, r, a, b, h₁, h₂, h₃, h₄, h₅, hy, hel, fun hX hY K =>
        exists_isCutEquiv_of_hasStepShape hM hp hC hP hel.toIsColumn hX hY (hshape hX hY K)⟩
  rcases hkind with ⟨x, hx⟩ | ⟨x, y, hxy⟩ | ⟨x, y, z, hxyz⟩
  · exact step _ (hst ▸ not_isGenericOver_cusp hF hs hx)
      (DiscArcs.hasEventShapes_of_isCuspAt hs hx)
  · exact step _ (hst ▸ not_isGenericOver_tangency hF hs hxy) (DiscArcs.hasEventShapes_of_isTangencyAt hs hxy)
  · by_cases hpos :
        CyclicThird.IsPositiveSigns (F.cross s x y) (F.cross s x z) (F.cross s y z)
    · exact step _ (hst ▸ not_isGenericOver_triple hF hs hxyz) (DiscArcs.hasEventShapes_of_isTripleAt hs hxyz hpos)
    · exact hmix hfine ht hev hF hs hst hxyz hpos δ hδ

/-- An equivalence of a pair of cuts, read in adapted drawings, is a generator. -/
theorem hasMoveGenerators_of_hasMoveEquivs (hA : HasAdaptedDrawings) (h : HasMoveEquivs N) :
    HasMoveGenerators N := by
  intro L₀ L₁ T t a₀ b₀ s F hfine ht hev hF hs hst hkind
  obtain ⟨δ, hδ, hequiv⟩ := h hfine ht hev hF hs hst hkind
  refine ⟨δ, hδ, fun {x r a b} hr ha hat htb hb hx hel hwin {X Y} hX hY K hK => ?_⟩
  obtain ⟨φ, hφ⟩ := hequiv hr ha hat htb hb hx hel hwin hX hY K hK
  obtain ⟨A, B, o, ρ, m, hAB⟩ := hA.exists_pair hel.toIsColumn hX hY K
  obtain ⟨f, -, -, hf, hp, -⟩ := (locS_ends hel.toIsColumn hX hY).2 hφ.1 A B o ρ m hAB
  exact ⟨A, B, o, ρ, m, hAB, f, hf, hp⟩

end FloerLinks.LocalMaps

end
