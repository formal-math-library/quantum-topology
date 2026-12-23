/-
Analytic diagrams from smooth diagrams.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.FloerAnalysis.Diag.Assembly
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructureExists
import Canon.Lemmas.FloerAnalysis.Diag.SphereThroughGenerator
import Mathlib.Order.CompletePartialOrder

/-!
# Analytic diagrams over smooth ones

* `FloerAnalysis.Diag.IsSmoothDiagram.finite_inter`: a lower and an upper circle of a smooth diagram
  meet in finitely many points.
* `FloerAnalysis.Diag.IsSmoothDiagram.exists_analyticDiagram_over`: a smooth singly pointed diagram
  has an analytic diagram over it, of the same genus and of every knot of which the smooth diagram
  is one.
* `FloerAnalysis.Diag.IsSmoothDiagram.exists_analyticDiagram`: a smooth singly pointed diagram has
  an analytic diagram over it, of the same genus, admissible when the smooth diagram is and of every
  knot of which the smooth diagram is one.
-/

open Set Function Filter Topology

open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Diag.IsSmoothDiagram

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {g k : ℕ} {oX : Manifold.Orientation (𝓡 2) X}
  {C : X × ℝ → M} {H₁ H₂ : Set M}

/-- A lower and an upper circle of a smooth diagram meet in finitely many points. -/
theorem finite_inter [T2Space X] {a b : Fin (g + k - 1) → Circle → X} {w : Fin k → X}
    (h : IsSmoothDiagram o g k oX C H₁ H₂ a b w) (i j : Fin (g + k - 1)) :
    (range (a i) ∩ range (b j)).Finite := by
  have hK : IsCompact (range (a i) ∩ range (b j)) :=
    (isCompact_range (h.lower_isSmoothEmbedding i).isEmbedding.continuous).inter
      (isCompact_range (h.upper_isSmoothEmbedding j).isEmbedding.continuous)
  refine hK.finite (isDiscrete_iff_discreteTopology.2
    (discreteTopology_subtype_iff.2 fun p hp => ?_))
  obtain ⟨⟨s, rfl⟩, t, ht⟩ := hp
  obtain ⟨c, -, hc, hc0, hA, hB⟩ := h.exists_chart i j s t ht.symm
  refine inf_principal_eq_bot.2 (eventually_nhdsWithin_iff.2 ?_)
  filter_upwards [c.open_source.mem_nhds hc, hA, hB] with z hz hza hzb
  intro hzne
  rintro ⟨hz1, hz2⟩
  refine hzne (c.injOn hz hc ?_)
  rw [hc0]
  ext n
  fin_cases n
  · exact hzb.1 hz2
  · exact hza.1 hz1

/-- A smooth singly pointed diagram has an analytic diagram over it, of the same genus and of
every knot of which the smooth diagram is one.  Its handlebodies, circles and basepoint in the
manifold are those of the smooth diagram: they have every property which these have. -/
theorem exists_analyticDiagram_over {a b : Fin (g + 1 - 1) → Circle → X} {w : Fin 1 → X}
    (h : IsSmoothDiagram o g 1 oX C H₁ H₂ a b w) :
    ∃ D : HeegaardFloer.AnalyticDiagram o, D.genus = g ∧
      (∀ Q : ∀ n : ℕ, Set M → Set M → (Fin n → Circle → M) → (Fin n → Circle → M) → M → Prop,
        Q _ H₁ H₂ (fun i => level C ∘ a i) (fun j => level C ∘ b j) (level C (w 0)) →
          Q _ D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
            (fun j => D.inclusion ∘ D.upper j) (D.inclusion D.basepoint)) ∧
      ∀ (z : X) (K : Knot.Link (𝓡 3) M 1),
        Manifold3.IsKnotDiagram g 1 H₁ H₂ (fun i => level C ∘ a i) (fun j => level C ∘ b j)
          (level C ∘ w) (level C ∘ ![z]) K →
        ∃ z' : D.Surface, Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
          (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
          (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z') K := by
  have : CompactSpace X := h.isOfType.compactSpace
  have : T2Space X := h.isOfType.t2Space
  obtain ⟨S, tS, cS, rS, hT, hne, hcpt, hconn, oS, Φ, hoS, -, hΦ, hgen⟩ :=
    exists_generic_complexStructure h.isOfType oX
      (P := ⋃ i, ⋃ j, range (a i) ∩ range (b j))
      (finite_iUnion fun i => finite_iUnion fun j => h.finite_inter i j)
  let ι : S → M := level (pullCollar Φ C)
  have hι : ∀ c : Circle → X, ι ∘ Φ.symm ∘ c = level C ∘ c := fun c =>
    funext fun u => congrArg (fun y => C (y, 0)) (Φ.apply_symm_apply (c u))
  have hw : (fun _ : Fin 1 => ι (Φ.symm (w 0))) = level C ∘ w := funext fun m => by
    rw [Subsingleton.elim m 0]
    exact congrArg (fun y => C (y, 0)) (Φ.apply_symm_apply (w 0))
  have hdis : ∀ {c : Fin (g + 1 - 1) → Circle → X},
      (Pairwise fun i i' => Disjoint (range (c i)) (range (c i'))) →
      Pairwise fun i i' => Disjoint (range (Φ.symm ∘ c i)) (range (Φ.symm ∘ c i')) :=
    fun hc i i' hne' => by
      simpa only [range_comp] using
        (disjoint_image_iff (f := ⇑Φ.symm) Φ.symm.injective).2 (hc hne')
  obtain ⟨B, V, η, hwB, hmeet, hV, hJ⟩ := exists_analyticData
    (a := fun i => Φ.symm ∘ a i) (b := fun j => Φ.symm ∘ b j)
    (isCurveFamily_of_isSmoothEmbedding
      (fun i => isSmoothEmbedding_diffeomorph_comp Φ.symm (h.lower_isSmoothEmbedding i))
      (hdis h.lower_disjoint))
    (isCurveFamily_of_isSmoothEmbedding
      (fun j => isSmoothEmbedding_diffeomorph_comp Φ.symm (h.upper_isSmoothEmbedding j))
      (hdis h.upper_disjoint))
    (h.velocity_transverse hoS hΦ) (finite_singleton (Φ.symm (w 0)))
    (disjoint_singleton_left.2 fun hm => h.basepoint_notMem 0 (by
      simpa [range_comp, ← image_iUnion, ← image_union, iUnion_union_distrib] using hm))
  have hD := h.isComplexHeegaardDiagram hoS hΦ
  simp only [← hι, ← hw] at hD
  refine ⟨{
    genus := g
    lowerBody := H₁
    upperBody := H₂
    Surface := S
    inclusion := ι
    lower := fun i => Φ.symm ∘ a i
    upper := fun j => Φ.symm ∘ b j
    basepoint := Φ.symm (w 0)
    isDiagram := hD
    sphere_eq_const := forall_eq_apply_zero_of_mem_torus_inter (hdis h.lower_disjoint)
      (Q := Φ ⁻¹' ⋃ i, ⋃ j, range (a i) ∩ range (b j)) (fun i j x hx => ?_) hgen
    marked := B
    nearDiagonal := V
    metric := η
    exists_isNearlySymmetric := hJ
    meetsEveryRegion := hmeet
    basepoint_mem_marked := hwB rfl
    disjoint_closure := hV }, rfl, fun Q hQ => ?_, fun z K hK => ⟨Φ.symm z, ?_⟩⟩
  · obtain ⟨⟨s, rfl⟩, t, ht⟩ := hx
    refine mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, ⟨s, (Φ.apply_symm_apply _).symm⟩, t, ?_⟩⟩
    exact (Φ.apply_symm_apply _).symm.trans (congrArg Φ ht)
  · show Q (g + 1 - 1) H₁ H₂ _ _ (ι (Φ.symm (w 0)))
    simp only [hι]
    rwa [show ι (Φ.symm (w 0)) = level C (w 0) from congrFun hw 0]
  · have hz : (fun _ : Fin 1 => ι (Φ.symm z)) = level C ∘ ![z] := funext fun m => by
      rw [Subsingleton.elim m 0]
      exact congrArg (fun y => C (y, 0)) (Φ.apply_symm_apply z)
    show Manifold3.IsKnotDiagram g 1 H₁ H₂ _ _ _ _ K
    simpa only [hι, hw, hz] using hK

/-- A smooth singly pointed diagram has an analytic diagram over it, of the same genus, admissible
when the smooth diagram is and of every knot of which the smooth diagram is one.  Its handlebodies,
circles and basepoint in the manifold are those of the smooth diagram: they have every property
which these have. -/
theorem exists_analyticDiagram {a b : Fin (g + 1 - 1) → Circle → X} {w : Fin 1 → X}
    (h : IsSmoothDiagram o g 1 oX C H₁ H₂ a b w)
    (hA : Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) (fun i => level C ∘ a i)
      (fun j => level C ∘ b j) (range (level C ∘ w))) :
    ∃ D : HeegaardFloer.AnalyticDiagram o, D.genus = g ∧ D.IsAdmissible ∧
      (∀ Q : ∀ n : ℕ, Set M → Set M → (Fin n → Circle → M) → (Fin n → Circle → M) → M → Prop,
        Q _ H₁ H₂ (fun i => level C ∘ a i) (fun j => level C ∘ b j) (level C (w 0)) →
          Q _ D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
            (fun j => D.inclusion ∘ D.upper j) (D.inclusion D.basepoint)) ∧
      ∀ (z : X) (K : Knot.Link (𝓡 3) M 1),
        Manifold3.IsKnotDiagram g 1 H₁ H₂ (fun i => level C ∘ a i) (fun j => level C ∘ b j)
          (level C ∘ w) (level C ∘ ![z]) K →
        ∃ z' : D.Surface, Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
          (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
          (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z') K := by
  obtain ⟨D, hg, hQ, hK⟩ := h.exists_analyticDiagram_over
  refine ⟨D, hg,
    hQ (fun _ H H' a b z => Manifold3.IsAdmissibleDiagram (H ∩ H') a b {z}) ?_, hQ, hK⟩
  rwa [show ({level C (w 0)} : Set M) = range (level C ∘ w) by
    rw [← range_const (ι := Fin 1) (c := level C (w 0))]
    exact congrArg range (funext fun m => by rw [Subsingleton.elim m 0]; rfl)]

end FloerAnalysis.Diag.IsSmoothDiagram

end
