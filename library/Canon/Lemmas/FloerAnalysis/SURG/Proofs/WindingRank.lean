/-
The hat complexes of the winding diagrams: rank, square zero and odd classes.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Proofs.CirclesSpan
import Canon.Lemmas.FloerAnalysis.HAT.Generators
import Canon.Lemmas.FloerAnalysis.INV.GenusZero
import Canon.Lemmas.FloerAnalysis.ISO.IsotopyCurves
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlaneModel
import Canon.Lemmas.FloerAnalysis.SURG.CutPotentialExists
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.LowerCircles
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.RankInputs
import Canon.Lemmas.FloerAnalysis.SURG.WindingClasses
import Canon.Lemmas.FloerAnalysis.SURG.WindingTriple
import Canon.Lemmas.Surface.FirstCohomologyRank
import Canon.Lemmas.Surface.TypeCompact

/-!
# The hat complexes of the winding diagrams

For a generic path the hat differential of an admissible diagram has square zero and the homology
of the hat rank of the manifold, so a manifold of odd rank has diagrams with an odd number of
generators.  For a winding frame whose knot diagram has an odd number of generators the map to
the circle has a cut potential, so the hat differential of every winding diagram with many turns
keeps a label with odd classes.  When the winding diagram is a diagram of the surgery of slope
`a + b + 1`, its rank is that of the surgery: these are the inputs of the count of classes.

## Main results

* `FloerAnalysis.Surgery.IsHatRank.holdsForGenericPath_differential`: square zero and rank.
* `FloerAnalysis.Surgery.IsHatRank.odd_card_generator`: odd rank gives oddly many generators.
* `FloerAnalysis.Surgery.WindingFrame.exists_odd_classes`: the labels of the winding diagrams.
* `FloerAnalysis.Surgery.WindingFrame.exists_classes_rank`: labels, square zero and rank.
-/

open Set Function Module HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Surgery

open FloerAnalysis.Isotopy (IsBand)

section Rank

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {r : ℕ} {D : PointedDiagram}

/-- **Square zero and rank.**  For a generic path the hat differential of an admissible diagram
with one basepoint has square zero and the homology has the hat rank as dimension. -/
theorem IsHatRank.holdsForGenericPath_differential (h : IsHatRank o r) (I : BP.MoveInputs)
    (hk : D.k = 1) (hD : D.IsDiagramOf o) (hA : D.IsAdmissible) (A : AnalyticData D) :
    A.HoldsForGenericPath fun J =>
      D.hatDifferential J ∘ₗ D.hatDifferential J = 0 ∧
        finrank (ZMod 2) (differentialHomology (D.hatDifferential J)) = r := by
  obtain ⟨P, P', hP, hP', he⟩ :=
    BP.areEquivalentForAllData_refl I (P := ⟨D, ∅⟩) ⟨hA, fun Q _ => by simp⟩ A A
  obtain ⟨J', -, -, hJ'⟩ := A.exists_generic_near_complexStructure hP' Filter.univ_mem
  obtain ⟨G, hG, hd, hGP⟩ := A.holdsForGenericPath_forall (ι := Bool)
    (P := fun i => cond i P fun J =>
      finrank (ZMod 2) (hatFloerHomology (range ∘ D.lower) (range ∘ D.upper) D.w J) = r)
    fun i => by cases i <;> [exact h D hk hD hA A; exact hP]
  refine ⟨G, hG, hd, fun J hJ => ⟨(he _ _ (hGP J hJ true) hJ').1.1.d_comp_d, ?_⟩⟩
  have hrk := hGP J hJ false
  exact (congrArg (fun X : ModuleCat (ZMod 2) => finrank (ZMod 2) X = r)
    (INV.hatFloerHomology_diagram_eq D J.1)).mp hrk

/-- A diagram of a manifold of odd hat rank has an odd number of generators. -/
theorem IsHatRank.odd_card_generator (h : IsHatRank o r) (hr : Odd r) (I : BP.MoveInputs)
    (hk : D.k = 1) (hD : D.IsDiagramOf o) (hA : D.IsAdmissible) (A : AnalyticData D) :
    Odd (Nat.card D.Generator) := by
  obtain ⟨J, -, -, hsq, hrk⟩ := A.exists_generic_near_complexStructure
    (h.holdsForGenericPath_differential I hk hD hA A) Filter.univ_mem
  have : Finite D.Generator := D.finite_generator
  have := Fintype.ofFinite D.Generator
  set δ := D.hatDifferential J with hδ
  have hle : LinearMap.range δ ≤ LinearMap.ker δ := LinearMap.range_le_ker_iff.2 hsq
  have hq : finrank (ZMod 2) (differentialHomology δ) +
      finrank (ZMod 2) (LinearMap.range δ) = finrank (ZMod 2) (LinearMap.ker δ) :=
    (congrArg (_ + ·) (Submodule.comapSubtypeEquivOfLe hle).finrank_eq.symm).trans
      (Submodule.finrank_quotient_add_finrank _)
  have hn := δ.finrank_range_add_finrank_ker
  rw [finrank_finsupp_self, ← Nat.card_eq_fintype_card] at hn
  obtain ⟨m, hm⟩ := hr
  change finrank (ZMod 2) _ = r at hrk
  exact ⟨m + finrank (ZMod 2) (LinearMap.range δ), by omega⟩

end Rank

namespace WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  (F : WindingFrame S d)

/-- The cores cross the lower circles at finitely many angles. -/
theorem finite_core_lower (j : Fin d) : {u | ∃ i, F.core j u ∈ range (F.lower i)}.Finite := by
  refine (finite_iUnion fun i => (FloerAnalysis.finite_crossings F.isCurveFamily_lower
    F.isCurveFamily_core F.crosses_lower_core i j).image Prod.snd).subset ?_
  rintro u ⟨i, t, ht⟩
  exact mem_iUnion.2 ⟨i, (t, u), ht, rfl⟩

/-- The winding curves cross the lower circles at finitely many angles. -/
theorem finite_winding_lower (a b : ℕ) (j : Fin d) :
    {u | ∃ i, F.winding a b j u ∈ range (F.lower i)}.Finite := by
  refine (finite_iUnion fun i => (FloerAnalysis.finite_crossings F.isCurveFamily_lower
    (F.isCurveFamily_winding a b) (F.crosses_lower_winding a b) i j).image Prod.snd).subset ?_
  rintro u ⟨i, t, ht⟩
  exact mem_iUnion.2 ⟨i, (t, u), ht, rfl⟩

/-- The longitude and the translates cross the lower circles at finitely many angles. -/
theorem finite_longFamily_lower (j : Fin d) :
    {u | ∃ i, F.longFamily j u ∈ range (F.lower i)}.Finite := by
  refine (F.finite_winding_lower 0 0 j).subset ?_
  rintro u ⟨i, hi⟩
  refine ⟨i, ?_⟩
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [longFamily, update_self] at hi
    by_cases hu : ∀ θ : ℝ, |θ| < 1 / 2 → u ≠ Circle.exp θ
    · rwa [winding_self,
        F.isRadius.windingCurve_eq (F.isBand _) 0 0 isMiddle (by norm_num) hu]
    · push Not at hu
      obtain ⟨θ, hθ, rfl⟩ := hu
      rw [F.isRadius.apply_exp θ (hθ.trans (by norm_num))] at hi
      exact absurd (mem_iUnion.2 ⟨i, hi⟩) (F.notMem_lower (hθ.trans (by norm_num)))
  · rw [winding, windingFamily, update_of_ne hj]
    exact hi

/-- **The map of a frame has a cut potential, and the cores and the winding curves cross it.** -/
theorem exists_cutPotential : ∃ (Φ : S → ℝ) (R m : Fin d → ℤ), IsCutPotential F.map F.lower Φ ∧
    CrossesCut F.lower Φ R m (F.core F.μ) ∧
      ∀ a b j, CrossesCut F.lower Φ R m (F.winding a b j) := by
  have : CompactSpace S := F.isOfType.compactSpace
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := SmoothEmbedding.isManifold_real _
  have hS := Isotopy.isCircleSystem_comp_exp (K := (∅ : Set S)) F.lower_isSmoothEmbedding
    F.lower_disjoint fun _ => disjoint_empty _
  obtain ⟨G, hG, hG0, -, hGd⟩ := Isotopy.exists_isBand hS.contMDiff hS.periodic
    hS.velocity_ne_zero hS.injective hS.disjoint isClosed_empty fun _ => disjoint_empty _
  obtain ⟨T, φ, -⟩ := MOV.exists_closedSurface_diffeomorph S F.isOfType
  let c : Fin d → C(Circle, S) := fun i => ⟨F.lower i, F.isCurveFamily_lower.continuous i⟩
  obtain ⟨v, hv⟩ := CLS.exists_dual_classes T.orientation φ.symm.toHomeomorph
    (f := fun i => φ ∘ F.lower i)
    (fun i => isSmoothEmbedding_symm_comp φ (F.lower_isSmoothEmbedding i))
    (fun i j hij => by
      dsimp only
      rw [range_comp, range_comp]
      exact (F.lower_disjoint hij).image φ.injective.injOn (subset_univ _) (subset_univ _))
    (by
      have h := F.lower_isPreconnected.image φ φ.continuous.continuousOn
      rw [image_compl_eq (f := ⇑φ) φ.bijective, Manifold3.circleSet, image_iUnion] at h
      simpa only [range_comp] using h)
    (a := c) (fun i => by
      rw [range_comp, ← image_comp]
      simp [c])
    fun i => F.isCurveFamily_lower.injective i
  obtain ⟨hfin, -, hrk⟩ := F.isOfType.finrank_H1
  obtain ⟨Φ, R, m, hΦ, hB⟩ := exists_isCutPotential (a := c) hG hGd hG0
    F.lower_isPreconnected hv (hrk rfl).le fun i z => F.map_lower i z
  refine ⟨Φ, R, m, hΦ, ?_, fun a b j => ?_⟩
  · exact crossesCut_of_transverse (a := c) hG hG0 hB (F.isCurveFamily_core.contMDiff F.μ)
      fun i θ s he => F.crosses_lower_core i F.μ _ _ he
  · exact crossesCut_of_transverse (a := c) hG hG0 hB
      ((F.isCurveFamily_winding a b).contMDiff j)
      fun i θ s he => F.crosses_lower_winding a b i j _ _ he

variable [Nonempty S]

/-- **The classes of a frame.**  If the knot's diagram has an odd number of generators, the hat
differential of every winding diagram with many turns keeps a label modulo the turns with odd
classes, of which those near the middle consist of one generator over each of the knot's. -/
theorem exists_odd_classes
    (hodd : Odd (Nat.card ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)))) :
    ∃ (Hb : Fin d → ℝ → ℝ) (C B : ℤ), ∀ a b : ℕ, B < a → B ≤ b →
      ∀ J : ℝ → ∀ x : SymmetricProductSpace S d,
        TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x,
      ∃ lab : ((F.tripleW a b).pair 0 1 (by decide)).Generator → ZMod (a + b + 1),
        (∀ x y, ((F.tripleW a b).pair 0 1 (by decide)).hatDifferential J (Finsupp.single x 1) y ≠
          0 → lab y = lab x) ∧
        (∀ l, Odd (Nat.card {x // lab x ∈ ({l} : Set (ZMod (a + b + 1)))})) ∧
        ∀ t : ℤ, B - t < a → B + t ≤ b →
          ∃ E : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) ≃
              {x // lab x ∈ ({((C - a - t : ℤ) : ZMod (a + b + 1))} : Set (ZMod (a + b + 1)))},
            ∀ x, torusParam (F.winding a b) (E x).1.1 =
              windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ (torusParam F.core x.1)
                (a + baseTurns F.s₀ F.μ Hb (torusParam F.core x.1) + t).toNat := by
  obtain ⟨Hb, H, hW⟩ := F.isWindingData
  obtain ⟨Φ, R, m, hΦ, hμ, hw⟩ := F.exists_cutPotential
  obtain ⟨C, B, h⟩ := hW.exists_classes isMiddle (by norm_num) F.isCurveFamily_lower
    F.isCurveFamily_core F.finite_core_lower F.finite_longFamily_lower hΦ hμ hodd
  refine ⟨Hb, C, B, fun a b ha hb J => ?_⟩
  obtain ⟨Hw, hHw, h0⟩ :=
    exists_windingLift_init hW.isRadius hW.isBand a b isMiddle (by norm_num) (hW.isLift F.μ)
  obtain ⟨hlab, hodd, hE⟩ := h a b ha hb (F.isCurveFamily_winding a b) (hw a b)
    (F.finite_winding_lower a b) hHw h0
  exact ⟨_, hlab (fun _ : Fin 1 => F.wPoint) J, hodd, hE⟩

/-- **The inputs of the count of classes.**  For ranks `R` of the surgeries on the knot and
winding diagrams of the surgeries of slopes `a + b + 1`, the complexes of the diagrams with many
turns have for a generic path square zero, the rank `R (a + b + 1)` and a label with odd
classes. -/
theorem exists_classes_rank (I : BP.MoveInputs)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
    {R : ℤ → ℕ}
    (hR : ∀ (n : ℤ) (N : Type) [TopologicalSpace N] [T2Space N]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
      (o : Manifold.Orientation (𝓡 3) N),
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => n) (fun _ => 1)
        o → IsHatRank o (R n))
    (hdiag : ∀ a b : ℕ, ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (o : Manifold.Orientation (𝓡 3) N),
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T
        (fun _ => (a + b + 1 : ℤ)) (fun _ => 1) o ∧
      ((F.tripleW a b).pair 0 1 (by decide)).IsDiagramOf o)
    (hodd : Odd (Nat.card ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)))) :
    ∃ (Hb : Fin d → ℝ → ℝ) (C B : ℤ), ∀ a b : ℕ, B < a → B ≤ b →
      ((F.tripleW a b).pair 0 1 (by decide)).IsAdmissible →
      ∀ A : AnalyticData ((F.tripleW a b).pair 0 1 (by decide)),
      A.HoldsForGenericPath fun J =>
        ((F.tripleW a b).pair 0 1 (by decide)).hatDifferential J ∘ₗ
            ((F.tripleW a b).pair 0 1 (by decide)).hatDifferential J = 0 ∧
          finrank (ZMod 2) (differentialHomology
            (((F.tripleW a b).pair 0 1 (by decide)).hatDifferential J)) = R (a + b + 1) ∧
          ∃ lab : ((F.tripleW a b).pair 0 1 (by decide)).Generator → ZMod (a + b + 1),
            (∀ x y, ((F.tripleW a b).pair 0 1 (by decide)).hatDifferential J
              (Finsupp.single x 1) y ≠ 0 → lab y = lab x) ∧
            (∀ l, Odd (Nat.card {x // lab x ∈ ({l} : Set (ZMod (a + b + 1)))})) ∧
            ∀ t : ℤ, B - t < a → B + t ≤ b →
              ∃ E : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) ≃
                  {x // lab x ∈
                    ({((C - a - t : ℤ) : ZMod (a + b + 1))} : Set (ZMod (a + b + 1)))},
                ∀ x, torusParam (F.winding a b) (E x).1.1 =
                  windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀
                    (torusParam F.core x.1)
                    (a + baseTurns F.s₀ F.μ Hb (torusParam F.core x.1) + t).toNat := by
  obtain ⟨Hb, C, B, h⟩ := F.exists_odd_classes hodd
  refine ⟨Hb, C, B, fun a b ha hb hA A => ?_⟩
  obtain ⟨N, _, _, _, _, o, ho, hD⟩ := hdiag a b
  obtain ⟨G, hG, hd, hGP⟩ := (hR _ N o ho).holdsForGenericPath_differential I rfl hD hA A
  exact ⟨G, hG, hd, fun J hJ => ⟨(hGP J hJ).1, (hGP J hJ).2, h a b ha hb J.1⟩⟩

end WindingFrame

end FloerAnalysis.Surgery

end
