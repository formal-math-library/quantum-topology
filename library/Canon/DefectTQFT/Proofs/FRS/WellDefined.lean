/-
All connecting manifolds of the construction have the same vector.
-/
import Canon.DefectTQFT.Proofs.FRS.Cube.Disc
import Canon.DefectTQFT.Proofs.FRS.Existence
import Canon.DefectTQFT.Proofs.FRS.Half.Disc
import Canon.DefectTQFT.Proofs.FRS.Mark.Annulus
import Canon.DefectTQFT.Proofs.FRS.Realisation.Drawn
import Canon.DefectTQFT.Proofs.FRS.Realisation.Exchange
import Canon.DefectTQFT.Proofs.FRS.Realisation.Moves
import Canon.Lemmas.DefectTQFT.FRS.Net.DiscFace

/-!
# The vector of the construction

Networks of the prescription have the vectors of networks drawn along nets in one model.  Two such
nets are related by moves near the marks, and in models with small zones each move keeps the
vector.  So all networks of the prescription have one vector.

## Main definitions

* `DefectTQFT.FRS.Model.IsNormalModel Z P`: every network of the prescription has the vectors of a
  tidy network drawn in the model along a net with plane faces, and loops can be added around the
  fragments.

## Main results

* `DefectTQFT.FRS.isDiscInvariant`: the invariance in discs.
* `DefectTQFT.FRS.canCompare`: what the comparison uses of a model with the invariance in annuli.
* `DefectTQFT.FRS.Model.IsNormalModel.fillingVector_eq`: all choices give the same vector.
* `DefectTQFT.FRS.Model.IsNormalModel.existsUnique_isCorrelator`: one correlator in each double.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj Set Filter Metric DGGPR
open scoped ContDiff Manifold Topology

noncomputable section

universe v

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

/-- One model serves all networks of the prescription: the embedding rests near its zones, their
vectors are those of tidy networks drawn in it along nets with plane faces, and loops can be added
around its fragments. -/
structure Model.IsNormalModel (P : Model D) : Prop where
  push_eq : ∀ b, ∀ x ∈ (P.zone b).carrier, P.push =ᶠ[𝓝 x] id
  loops : HasLoops Z P
  normal : ∀ (N : Network X) (M : DecoratedCobordism DecoratedSurface.empty D.surface),
    N.IsFRS D → IsCarried D N M →
      ∃ (G V E : Set X.carrier) (disc : X.carrier → Net.Disc X.carrier) (K : Network X),
        Net.IsNet G ∧ markSet X ⊆ G ∧
        (∀ x ∉ G, Nonempty (connectedComponentIn Gᶜ x ≃ₜ ℝ × ℝ)) ∧
        IsDrawnAlong P G V E disc K ∧ P.IsTidy K ∧ P.HasStraightCuts G disc K ∧
        K.IsInRegion D ∧ HaveEqualVectors Z.map Z.unit D N K

variable [IsAlgClosed k] (hθ : TensorCat.IsModular k θ) (hd : d ^ 2 = TensorCat.premodularDim k θ)
  (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A)

include hθ hd hs hμΔ

/-- **The invariance in discs.** -/
theorem isDiscInvariant : IsDiscInvariant Z.map Z.unit D :=
  fun W hW _ _ h h' hag hiff _ _ hM hM' =>
    fillingVector_eq_of_disc Z hθ hd hs hμΔ W hW h h' hag hiff hM hM'

/-- **A model with the invariance in annuli** compares drawings. -/
theorem canCompare {P : Model D} (hann : IsAnnulusInvariant Z P) : CanCompare Z P := by
  have hhalf : IsHalfDiscInvariant Z P := isHalfDiscInvariant Z hθ hd hs hμΔ P
  have hex : CanExchange Z P :=
    canExchange (isDiscInvariant Z hθ hd hs hμΔ) hhalf hann (canDraw P)
  exact ⟨hex, canDraw P, canMoveOnBoundary hhalf hex (canDraw P),
    canMoveAtMark hann hex (canDraw P)⟩

/-- **All choices of the construction give the same vector.** -/
theorem Model.IsNormalModel.fillingVector_eq {P : Model D} (hP : P.IsNormalModel Z)
    {M M' : DecoratedCobordism DecoratedSurface.empty D.surface} (hM : IsFRSCobordism D M)
    (hM' : IsFRSCobordism D M') :
    fillingVector Z.map Z.unit M = fillingVector Z.map Z.unit M' := by
  classical
  obtain ⟨N, hN, hNM⟩ := isFRSCobordism_iff.1 hM
  obtain ⟨N', hN', hNM'⟩ := isFRSCobordism_iff.1 hM'
  obtain ⟨G, V, E, disc, K, hG, hMG, hfG, hK, hKt, hKs, hKr, e⟩ := hP.normal N M hN hNM
  obtain ⟨G', V', E', disc', K', hG', hMG', hfG', hK', hKt', hKs', hKr', e'⟩ :=
    hP.normal N' M' hN' hNM'
  -- the discs in which the embedding rests at the insertions
  have hd₀ : ∀ x : X.carrier, ∃ W : Net.Disc X.carrier, W.centrePt = x := fun x =>
    (Net.Disc.exists_centred (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source _ x)).imp
      fun _ h => h.2.2
  choose W₀ hW₀ using hd₀
  set Zd : X.carrier → Net.Disc X.carrier :=
    fun x => if h : ∃ b, X.bulkPt b = x then P.zone h.choose else W₀ x with hZd
  have hZb : ∀ b, Zd (X.bulkPt b) = P.zone b := fun b => by
    have h : ∃ b', X.bulkPt b' = X.bulkPt b := ⟨b, rfl⟩
    simp only [hZd, dif_pos h, X.bulkPt_injective h.choose_spec]
  have hrel : Net.RelatedNear Zd (markSet X) G G' :=
    Net.related_of_planeFaces X.orientation ((finite_range _).union (finite_range _))
      (fun m hm hmb => by
        rcases hm with ⟨b, rfl⟩ | ⟨i, rfl⟩
        · rw [hZb]; exact P.zone_centre b
        · exact absurd (X.bdryPt_boundary i) hmb)
      hG hG' hMG hMG' hfG hfG'
  obtain ⟨δ, hδ, h⟩ := isEquivalentNet_of_relatedNear (P := P) (isDiscInvariant Z hθ hd hs hμΔ)
    (fun b => ⟨by rw [hZb], by rw [hZb], fun x hx => P.push_zone b x (hZb b ▸ hx)⟩) hrel hG hMG
  obtain ⟨P', hP', hsmall, -, hloops, hfit⟩ := exists_shrink Z P hP.push_eq hK hKt hKs hKr hδ
  have hann : IsAnnulusInvariant Z P' := isAnnulusInvariant Z hθ hd hs hμΔ (hloops hP.loops)
  obtain ⟨K₁, hK₁, -, -, hr₁, e₁⟩ := hfit hK hKt hKs
  obtain ⟨K₁', hK₁', -, -, hr₁', e₁'⟩ := hfit hK' hKt' hKs'
  have hc : ∃ M₁, IsCarried D K₁ M₁ := (e.trans e₁).carried_iff.1 ⟨M, hNM⟩
  have hc' : ∃ M₁, IsCarried D K₁' M₁ := (e'.trans e₁').carried_iff.1 ⟨M', hNM'⟩
  exact (((e.trans e₁).trans (h P' hP' hsmall (canCompare Z hθ hd hs hμΔ hann) hK₁ (hr₁ hKr) hc
    hK₁' (hr₁' hKr') hc')).trans (e'.trans e₁').symm).vector_eq M M' hNM hNM'

/-- **A double with a normal model has exactly one correlator.** -/
theorem Model.IsNormalModel.existsUnique_isCorrelator {P : Model D} (hP : P.IsNormalModel Z) :
    ∃! x, IsCorrelator Z D x := by
  obtain ⟨M, hM⟩ := exists_isFRSCobordism D
  refine ⟨fillingVector Z.map Z.unit M, ⟨M, hM, rfl⟩, ?_⟩
  rintro _ ⟨M', hM', rfl⟩
  exact hP.fillingVector_eq Z hθ hd hs hμΔ hM' hM

end DefectTQFT.FRS

end
