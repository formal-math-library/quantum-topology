/-
Models of slides compare link minus complexes at good paths.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.HS.SlideBaseFiltering
import Canon.Lemmas.FloerAnalysis.HS.SlideQuadruples
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Filtering
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.GoodPaths
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.TopCycle
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.TriangleCondition
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.Proofs.SlideTopDegree

/-!
# Models of slides for any number of pairs

The first top generator of the model of a slide lies at the top corners of its base, so it has
the greatest degree and is a cycle of the minus complex at the numbered basepoints.  The base
filters the further points of each component as soon as the first two families do, so the periodic
classes at the top vanish on every component.  So, when the squares vanish and triangles count
into the minus complexes, the models of slides compare the minus complexes of good paths.

## Main results

* `FloerAnalysis.Link.LinkPointed.hasSlideComparison_of_models`: the comparisons.
* `FloerAnalysis.Link.LinkPointed.slideInputs_isGood`: what the reduction of handleslides takes.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

variable {k r : ℕ} {comp : Fin k → Fin r} {V : LinkPointed k → Prop}

/-- **Comparisons at good paths for slides of upper circles**, for a class of valid diagrams
filtered by components and kept by isotopies to admissible diagrams, given the models on bases,
the theorems on discs and triangles of hat complexes, vanishing squares and the triangles that
count into the minus complexes for generic families. -/
theorem hasSlideComparison_of_models
    (hmodels : ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface)
      (e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface),
      (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i)) →
      D.IsAdmissible → D'.IsAdmissible → e '' range D.w = range D'.w →
      e '' (z : Set D.Surface) = (z' : Set D'.Surface) →
      range (fun i => range (e ∘ D.lower i)) = range (range ∘ D'.lower) →
      IsSmoothHandleslide (range D'.w ∪ (z' : Set D'.Surface)) (fun i => e ∘ D.upper i) D'.upper →
      ∃ (B : HS.SlideBase D' (range D'.w ∪ (z' : Set D'.Surface))) (η : ℝ)
        (a : Fin D'.d → Circle → D'.Surface)
        (hc : ∀ i, Isotopy.IsDiagramFamily D' (B.families a η i))
        (hx : ∀ i j, i ≠ j → CurveFamily.Crosses (B.families a η i) (B.families a η j))
        (h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
          range (B.families a η i m) ∩ range (B.families a η j m') ∩
            range (B.families a η l m'') = ∅),
        η ∈ Ioc 0 (1 / 16) ∧
        IsSmoothCircleIsotopy (range D'.w ∪ (z' : Set D'.Surface)) (fun i => e ∘ D.lower i) a ∧
        IsSmoothCircleIsotopy (range D'.w ∪ (z' : Set D'.Surface)) (fun i => e ∘ D.upper i)
          B.coreCurve ∧
        IsSmoothCircleIsotopy (range D'.w ∪ (z' : Set D'.Surface)) D'.upper B.slidFamily ∧
        (HS.familiesQuadruple D' (B.families a η) hc hx h3).IsAdmissible ∧
        ∀ Δ : MultiAnalyticData (HS.familiesQuadruple D' (B.families a η) hc hx h3),
          ∃ O θ θ' θ'', HS.QuadrupleModel Δ z' O θ θ' θ'' ∧
            HS.HasPrescribedJumps (HS.familiesQuadruple D' (B.families a η) hc hx h3) θ ∧
            ∃ top, B.IsTopCorners top ∧ θ.1 = SymmetricProductSpace.mk top)
    (hsquare : ∀ D : PointedDiagram, D.IsAdmissible → ∀ A : AnalyticData D,
      A.HoldsForGenericPath fun J => D.hatDifferential J ∘ₗ D.hatDifferential J = 0)
    (htriangles : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (u : Finset M.Surface),
      M.IsAdmissible → (∀ p ∈ u, p ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
      (∀ φ, M.IsMultiPeriodicDomain φ → ∑ p ∈ u, φ p = 0) →
      Δ.HoldsForGenericPaths fun J =>
        Δ.HoldsForGenericTriangleFamilies J fun K _ => HS.TriangleFacts M u J K)
    (hends : ∀ (M : MultiDiagram 4) (w z : Fin k → M.Surface) (hinj : Function.Injective w)
      (hrange : range w = range M.w) (θ : M.Generator 1 2), M.IsAdmissible →
      (ofPair M w z hinj hrange 0 1 (by decide)).IsValid comp →
      (ofPair M w z hinj hrange 0 2 (by decide)).IsValid comp → HS.HasPrescribedJumps M θ →
      MinusMoves.IsTopOfDegree M θ → ∀ Δ : MultiAnalyticData M,
        Δ.HoldsForGenericPaths fun J => Δ.HoldsForGenericTriangleFamilies J fun K _ =>
          MinusTriangle.Ends (range ∘ M.curve 0) (range ∘ M.curve 1) (range ∘ M.curve 2)
            (J 0 1) (J 1 2) (J 0 2) (K 0 1 2) w)
    (hsq : ∀ P, V P → ∀ (A : AnalyticData P.D) (J : P.Path), IsGood P A J →
      P.differential J ∘ₗ P.differential J = 0)
    (hvalid : ∀ P, V P → P.IsValid comp) (hfiltered : ∀ P, V P → P.IsComponentFiltered comp)
    (hkeep : ∀ P Q : LinkPointed k, V P → P.IsIsotopic Q → Q.D.IsAdmissible → V Q)
    (P Q : LinkPointed k) (e : P.D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.D.Surface) (hP : V P) (hQ : V Q)
    (hm : P.Matches Q e)
    (hl : range (fun i => range (e ∘ P.D.lower i)) = range (range ∘ Q.D.lower))
    (hu : IsSmoothHandleslide (range Q.D.w ∪ range Q.z) (fun i => e ∘ P.D.upper i) Q.D.upper) :
    HasSlideComparison comp V IsGood P Q := by
  classical
  obtain ⟨B, η, a, hc, hx, h3, hη, h₀, h₁, h₂, hadm, hmodel⟩ := hmodels P.D Q.D P.furtherPoints
    Q.furtherPoints e (hvalid P hP).furtherPoints_notMem (hvalid P hP).isAdmissible
    (hvalid Q hQ).isAdmissible hm.image_range_w
    (by rw [coe_furtherPoints, coe_furtherPoints]; exact hm.image_range_z) hl
    (by rw [coe_furtherPoints]; exact hu)
  have hK : ∀ {n n' : ℕ} {γ : Fin n → Circle → Q.D.Surface} {γ' : Fin n' → Circle → Q.D.Surface},
      IsSmoothCircleIsotopy (range Q.D.w ∪ (Q.furtherPoints : Set Q.D.Surface)) γ γ' →
        IsSmoothCircleIsotopy (range Q.D.w ∪ range Q.z) γ γ' := fun h => by
    rwa [coe_furtherPoints] at h
  let F := HS.familiesQuadruple Q.D (B.families a η) hc hx h3
  let P₁ : LinkPointed k := ofPair F Q.w Q.z Q.w_injective Q.range_w 0 1 (by decide)
  let Q₁ : LinkPointed k := ofPair F Q.w Q.z Q.w_injective Q.range_w 0 2 (by decide)
  have hdis : Pairwise fun i j => Disjoint (range (e ∘ P.D.lower i)) (range (e ∘ P.D.lower j)) :=
    fun i j hij => by
      simp only [range_comp]
      exact disjoint_image_of_injective e.injective (P.D.lower_disjoint hij)
  have hiP : P.IsIsotopic P₁ := ⟨e, hm, hK h₀, hK h₁⟩
  have hiQ : Q.IsIsotopic Q₁ :=
    ⟨Diffeomorph.refl 𝓘(ℂ) Q.D.Surface ∞, fun _ => ⟨rfl, rfl⟩,
      HS.isSmoothCircleIsotopy_of_range_eq_left (hK h₀) hl.symm hdis Q.D.lower_disjoint, hK h₂⟩
  have vP : V P₁ := hkeep P P₁ hP hiP (hadm.pair (by decide))
  have vQ : V Q₁ := hkeep Q Q₁ hQ hiQ (hadm.pair (by decide))
  obtain ⟨Δ⟩ := F.nonempty_multiAnalyticData
  obtain ⟨O, θ, θ', θ'', M, hjumps, top, htop, hθ⟩ := hmodel Δ
  have hz : ∀ i a c, Q.z i ∉ range (F.curve a c) := fun i a c h =>
    M.notMem (Q.z i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      (mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨c, h⟩⟩)
  have hper : ∀ (π : WhitneyClass (torus (range ∘ F.curve 1)) (torus (range ∘ F.curve 2)) θ.1 θ.1)
      (g : F.Surface → ℤ), IsDomain (range ∘ F.curve 1) (range ∘ F.curve 2) π g →
      (∀ m, g (F.w m) = 0) →
        ∀ j, ∑ i ∈ Finset.univ.filter (fun i => comp i = j), g (Q.z i) = 0 := fun π g hg hw j => by
    have hoff : ∀ p ∈ P₁.componentPoints comp j, ∀ a c, p ∉ range (F.curve a c) := fun p hp => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
      exact hz i
    obtain ⟨L, hL⟩ := MultiDiagram.exists_isLevelSystem F
      (z := P₁.componentPoints comp j) (fun p hp h => by
        obtain ⟨a, ha⟩ := mem_iUnion.1 h
        obtain ⟨c, hc'⟩ := mem_iUnion.1 ha
        exact hoff p hp a c hc')
      fun φ hφ => B.sum_eq_zero hη subset_union_left hc hx h3 (fun p hp => ⟨by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
        exact Or.inr (Q.coe_furtherPoints ▸ mem_range_self i), fun h => by
        obtain ⟨c, hc'⟩ := mem_iUnion.1 h
        exact hoff p hp 0 c hc'⟩) ((hfiltered P₁ vP).vanishes j) hφ
    have h := HS.sum_eq_zero_of_periodic hL hoff hg hw
    rw [sum_componentPoints (P := P₁) (hfiltered P₁ vP).z_injective g j] at h
    exact_mod_cast h
  have hdeg := B.isTopOfDegree_of_isTopCorners hη subset_union_left hc hx h3 htop hθ
  have hcycle : (Δ.pairData 1 2 (by decide)).HoldsForGenericPath fun J =>
      minusDifferential (range ∘ F.curve 1) (range ∘ F.curve 2) Q.w J (Finsupp.single θ 1) = 0 := by
    obtain ⟨U, hU, hUd, hUP⟩ := M.cycle₁₂
    exact ⟨U, hU, hUd, fun J hJ => minusDifferential_eq_zero_of_isTopOfDegree Q.w_injective
      Q.range_w hjumps hdeg (hUP J hJ)⟩
  have hR : HasTriangleEquivalence comp F Q.w Q.z Q.w_injective Q.range_w Δ θ :=
    hasTriangleEquivalence_of_cycle (hvalid P₁ vP) (hvalid Q₁ vQ) hz hjumps hper
      (hfiltered P₁ vP).vanishes_furtherPoints Δ hcycle
      (hends F Q.w Q.z Q.w_injective Q.range_w θ hadm (hvalid P₁ vP) (hvalid Q₁ vQ) hjumps
        hdeg Δ)
      (fun J hJ => hsq P₁ vP _ J hJ) fun J hJ => hsq Q₁ vQ _ J hJ
  refine ⟨P₁, Q₁, Δ.pairData 0 1 (by decide), Δ.pairData 0 2 (by decide), ⟨hiP, vP⟩, ⟨hiQ, vQ⟩,
    fun G H hG hH => ?_⟩
  have hv₁ := (hfiltered P₁ vP).vanishes_furtherPoints
  have hv₂ := (hfiltered Q₁ vQ).vanishes_furtherPoints
  obtain ⟨J, K, hJG, hJH, hf, hequiv⟩ := HS.exists_quadrupleFacts_and M
    (fun i j h => hsquare _ (hadm.pair h.ne) (Δ.pairData i j h.ne))
    (fun u hu hv => htriangles _ Δ u hadm hu hv)
    (fun hv => MultiDiagram.exists_isLevelSystem _ M.notMem hv) hR G H hG hH
  exact ⟨J 0 1, J 0 2, hJG, hJH, (hf.conditional ⟨fun _ => hv₂, fun _ => hv₁⟩).1,
    fun hrev hA hB => hequiv hf hrev hA hB⟩

/-- **The inputs of the reduction at good paths**: for a class of valid diagrams filtered by
components and kept by isotopies to admissible diagrams and by the interchange of the families,
with invariance of both complexes under isotopy and comparisons for slides of upper circles. -/
theorem slideInputs_isGood
    (hiso : ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface),
      (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i)) →
      D.IsAdmissible → D'.IsAdmissible →
      D.IsIsotopic (z : Set D.Surface) D' (z' : Set D'.Surface) →
      ∀ (data : AnalyticData D) (data' : AnalyticData D'),
        AreHatEquivalentForGenericPaths data z data' z')
    (hisotopy : ∀ P Q : LinkPointed k, V P → V Q → P.IsIsotopic Q →
      AreEquivalentForGoodPaths comp IsGood P Q)
    (hvalid : ∀ P, V P → P.IsValid comp) (hdual : ∀ P, V P → V P.dual)
    (hcomp : ∀ (P Q : LinkPointed k) (e : P.D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.D.Surface),
      V P → V Q → P.Matches Q e →
      range (fun i => range (e ∘ P.D.lower i)) = range (range ∘ Q.D.lower) →
      IsSmoothHandleslide (range Q.D.w ∪ range Q.z) (fun i => e ∘ P.D.upper i) Q.D.upper →
      HasSlideComparison comp V IsGood P Q) :
    SlideInputs comp V IsGood where
  generic P _ A := P.holdsForGenericPath_isGood A
  isValid := hvalid
  isotopy := hisotopy
  hatIsotopy P Q hP hQ h := hiso P.D Q.D _ _ (hvalid P hP).furtherPoints_notMem
    (hvalid P hP).isAdmissible (hvalid Q hQ).isAdmissible h.isIsotopic
  valid_dual := hdual
  dual _ _ h := h.of_dual
  comparison := hcomp

end FloerAnalysis.Link.LinkPointed

end
