/-
Pointed diagrams on Riemann surfaces from smooth diagrams.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.Diag.AdmissiblePullback
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.Diag.Frame
import Canon.Lemmas.FloerAnalysis.Diag.SmoothDiagram
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Surface.DiscType

/-!
# Diagrams with a complex structure from smooth diagrams

A smooth diagram of an oriented three-manifold and a diffeomorphism of a Riemann surface onto its
surface that preserves orientation give a pointed diagram on the Riemann surface which is a
diagram of the manifold, of a knot when the smooth diagram is one, and admissible when the smooth
diagram is.

## Main results

* `FloerAnalysis.Diag.IsSmoothDiagram.toPointedDiagram`: the diagram on the Riemann surface.
* `FloerAnalysis.Diag.IsSmoothDiagram.isDiagramOf`,
  `FloerAnalysis.Diag.IsSmoothDiagram.isKnotDiagramOf`: it presents the manifold and the knot.
* `FloerAnalysis.Diag.IsSmoothDiagram.isAdmissible`: admissibility is inherited.
-/

open Set Function Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Diag

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X]

/-- A diffeomorphism carries smoothly embedded circles to smoothly embedded circles. -/
theorem isSmoothEmbedding_diffeomorph_comp [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S]
    (e : X ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, ℂ)⟯ S) {c : Circle → X}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ c) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (e ∘ c) := by
  obtain ⟨h1, h2, h3⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hc
  refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
    ⟨e.contMDiff.comp h1, e.injective.comp h2, fun x => ?_⟩
  rw [mfderiv_comp x (e.contMDiff.mdifferentiable (by simp) _) (h1.mdifferentiable (by simp) _)]
  refine Injective.comp (g := mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e (c x)) ?_ (h3 x)
  rw [← e.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact (e.mfderivToContinuousLinearEquiv (by simp) (c x)).injective

namespace IsSmoothDiagram

variable [RiemannSurface S] [Nonempty S]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {g k : ℕ} {oX : Manifold.Orientation (𝓡 2) X}
  {C : X × ℝ → M} {H₁ H₂ : Set M} {a b : Fin (g + k - 1) → Circle → X} {w : Fin k → X}
  {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X)

/-- The collar read on the Riemann surface. -/
abbrev pullCollar (C : X × ℝ → M) : S × ℝ → M :=
  C ∘ Prod.map Φ id

variable {Φ}

omit [T2Space X] [Nonempty S] in
/-- The complex structure that the Riemann surface gives to the Heegaard surface. -/
theorem isSurfaceComplexStructure (h : IsSmoothDiagram o g k oX C H₁ H₂ a b w)
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oX Φ) :
    HeegaardFloer.IsSurfaceComplexStructure o g H₁ H₂ (level (pullCollar Φ C)) := by
  have hC : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) ∞ (pullCollar Φ C) :=
    (Φ.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).isLocalDiffeomorph_comp_diffeomorph_iff.2
      h.isLocalDiffeomorph
  have hP : (oS.prod lineOrientation).Preserves (oX.prod lineOrientation) (Prod.map Φ id) :=
    fun p => (hΦ p.1).prodMap (Manifold.Orientation.preservesAt_id _ p.2)
      (Φ.contMDiff.mdifferentiable (by simp) _) mdifferentiableAt_id
  refine isSurfaceComplexStructure_of_collar o hoS (oR := lineOrientation) (fun _ => rfl) hC
    (h.injective.comp (Φ.injective.prodMap injective_id))
    (fun p => Manifold.Orientation.PreservesAt.comp (h.preserves _) (hP p)
      (h.isLocalDiffeomorph.mdifferentiable (by simp) _)
      ((Φ.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).contMDiff.mdifferentiable (by simp) p))
    h.isPointed.isHeegaardSplitting (fun p t => h.mem_fst_iff _ t) (fun p t => h.mem_snd_iff _ t)
    ?_
  rw [← h.range_eq]
  rintro _ ⟨x, rfl⟩
  exact ⟨Φ.symm x, congrArg (fun y => C (y, 0)) (Φ.apply_symm_apply x)⟩

omit [Nonempty S] in
/-- On the Riemann surface the velocities of a lower and an upper circle at a common point are
independent over the reals. -/
theorem velocity_transverse (h : IsSmoothDiagram o g k oX C H₁ H₂ a b w)
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oX Φ) (i j : Fin (g + k - 1)) (s t : Circle)
    (e : Φ.symm (a i s) = Φ.symm (b j t)) :
    ((starRingEnd ℂ) (HeegaardFloer.velocity (Φ.symm ∘ a i) s) *
      HeegaardFloer.velocity (Φ.symm ∘ b j) t).im ≠ 0 := by
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  have hdis : ∀ {c : Fin (g + k - 1) → Circle → X},
      (Pairwise fun i i' => Disjoint (range (c i)) (range (c i'))) →
      Pairwise fun i i' => Disjoint (range (Φ.symm ∘ c i)) (range (Φ.symm ∘ c i')) :=
    fun hc i i' hne => by
      simpa only [range_comp] using (disjoint_image_iff (f := ⇑Φ.symm) Φ.symm.injective).2 (hc hne)
  have hv := (isCurveFamily_of_isSmoothEmbedding (c := fun i => Φ.symm ∘ a i)
    (fun i => isSmoothEmbedding_diffeomorph_comp Φ.symm (h.lower_isSmoothEmbedding i))
    (hdis h.lower_disjoint)).velocity_ne_zero i s
  have hv' := (isCurveFamily_of_isSmoothEmbedding (c := fun j => Φ.symm ∘ b j)
    (fun j => isSmoothEmbedding_diffeomorph_comp Φ.symm (h.upper_isSmoothEmbedding j))
    (hdis h.upper_disjoint)).velocity_ne_zero j t
  obtain ⟨ε, hε⟩ := h.exists_crossing i j s t (congrArg (level C) (Φ.symm.injective e))
  have hcomp : ∀ c : Circle → X, level C ∘ c = level (pullCollar Φ C) ∘ Φ.symm ∘ c := fun c =>
    funext fun u => congrArg (fun y => C (y, 0)) (Φ.apply_symm_apply (c u)).symm
  rw [hcomp, hcomp] at hε
  exact fun h0 => absurd ((h.isSurfaceComplexStructure hoS hΦ).frame _ _ s t ε hv hv' hε)
    (by simp [h0])

variable [CompactSpace X]

/-- The pointed diagram on a Riemann surface diffeomorphic to the surface of a smooth diagram
with at least one circle of each kind. -/
def toPointedDiagram (h : IsSmoothDiagram o g k oX C H₁ H₂ a b w)
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oX Φ) (hd : 0 < g + k - 1) : PointedDiagram where
  genus := g
  k := k
  d := g + k - 1
  d_add_one := by omega
  d_pos := hd
  Surface := S
  isOfType := by
    obtain ⟨f, P, h1, h2, h3, h4, ⟨e⟩⟩ := h.isOfType
    exact ⟨f, P, h1, h2, h3, h4, ⟨Φ.toHomeomorph.trans e⟩⟩
  lower i := Φ.symm ∘ a i
  upper j := Φ.symm ∘ b j
  w := Φ.symm ∘ w
  lower_isSmoothEmbedding i :=
    have : T2Space S := Φ.symm.toHomeomorph.t2Space
    isSmoothEmbedding_diffeomorph_comp Φ.symm (h.lower_isSmoothEmbedding i)
  upper_isSmoothEmbedding j :=
    have : T2Space S := Φ.symm.toHomeomorph.t2Space
    isSmoothEmbedding_diffeomorph_comp Φ.symm (h.upper_isSmoothEmbedding j)
  lower_disjoint i i' hne := by
    simpa only [range_comp] using (disjoint_image_iff (f := ⇑Φ.symm) Φ.symm.injective).2
        (h.lower_disjoint hne)
  upper_disjoint j j' hne := by
    simpa only [range_comp] using (disjoint_image_iff (f := ⇑Φ.symm) Φ.symm.injective).2
        (h.upper_disjoint hne)
  transverse := h.velocity_transverse hoS hΦ
  w_injective m m' e := h.isPointed.basepoint_injective (congrArg (level C) (Φ.symm.injective e))
  w_notMem m hm := by
    simp only [range_comp, ← image_iUnion, ← image_union, comp_apply,
      (show Injective ⇑Φ.symm from Φ.symm.injective).mem_set_image] at hm
    exact h.basepoint_notMem m hm
  lower_component p hp := component_aux h (c := a) h.isPointed.lower_component p hp
  upper_component p hp := component_aux h (c := b) h.isPointed.upper_component p hp
where
  /-- One basepoint in every component, read on the Riemann surface. -/
  component_aux (h : IsSmoothDiagram o g k oX C H₁ H₂ a b w) {c : Fin (g + k - 1) → Circle → X}
      (hc : ∀ x ∈ (H₁ ∩ H₂) \ Manifold3.circleSet (fun i => level C ∘ c i),
        ∃! m, (level C ∘ w) m ∈ connectedComponentIn
          ((H₁ ∩ H₂) \ Manifold3.circleSet (fun i => level C ∘ c i)) x)
      (p : S) (hp : p ∉ ⋃ i, range (Φ.symm ∘ c i)) :
      ∃! m, (Φ.symm ∘ w) m ∈ connectedComponentIn (⋃ i, range (Φ.symm ∘ c i))ᶜ p := by
    have hset : (⋃ i, range (Φ.symm ∘ c i))ᶜ = Φ.symm '' (⋃ i, range (c i))ᶜ := by
      rw [image_compl_eq (f := Φ.symm) Φ.symm.bijective, image_iUnion]
      simp only [range_comp]
    have hp' : p ∈ Φ.symm '' (⋃ i, range (c i))ᶜ := hset ▸ hp
    obtain ⟨x, hx, rfl⟩ := hp'
    rw [hset, ← BordismB.image_connectedComponentIn_of_isEmbedding (Φ := ⇑Φ.symm)
      Φ.symm.toHomeomorph.isEmbedding (by rfl)]
    simpa only [comp_apply, (show Injective ⇑Φ.symm from Φ.symm.injective).mem_set_image] using
      h.existsUnique_basepoint hc x hx

variable (h : IsSmoothDiagram o g k oX C H₁ H₂ a b w)
  (hoS : ∀ x, oS.toFun x =
    (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
  (hΦ : oS.Preserves oX Φ) (hd : 0 < g + k - 1)

omit [Nonempty S] in
include h hoS hΦ in
/-- The circles and basepoints of the diagram, carried to the manifold, are those of the smooth
diagram, and they form a diagram with a complex structure. -/
theorem isComplexHeegaardDiagram :
    HeegaardFloer.IsComplexHeegaardDiagram o g k H₁ H₂ (fun i => level C ∘ a i)
      (fun j => level C ∘ b j) (level C ∘ w) (level (pullCollar Φ C)) := by
  have hl : ∀ {c : Circle → X}, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ c →
      Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (level C ∘ c) := fun {c} hc => by
    obtain ⟨h1, h2, h3⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hc
    have hs : ContMDiff (𝓡 2) (𝓡 3) ∞ (level C) :=
      h.isLocalDiffeomorph.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
    refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
      ⟨hs.comp h1, h.isEmbedding_level.injective.comp h2, fun x => ?_⟩
    rw [mfderiv_comp x (hs.mdifferentiable (by simp) _) (h1.mdifferentiable (by simp) _)]
    refine Injective.comp (g := mfderiv (𝓡 2) (𝓡 3) (level C) (c x)) ?_ (h3 x)
    have hd' : HasMFDerivAt (𝓡 2) (𝓡 3) (level C) (c x)
        ((mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C (c x, 0)).comp
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prod
            (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))) :=
      (h.isLocalDiffeomorph.mdifferentiable (by simp) (c x, 0)).hasMFDerivAt.comp (c x)
        ((hasMFDerivAt_id (I := 𝓡 2) (c x)).prodMk
          (hasMFDerivAt_const (I := 𝓡 2) (I' := 𝓘(ℝ)) (0 : ℝ) (c x)))
    rw [hd'.mfderiv]
    refine Injective.comp (g := mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C (c x, 0)) ?_
      fun u v e => congrArg Prod.fst e
    rw [← IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe (h.isLocalDiffeomorph _)
      (by simp)]
    exact ((h.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).injective
  exact ⟨h.isPointed, h.isSurfaceComplexStructure hoS hΦ,
    fun i => hl (h.lower_isSmoothEmbedding i), fun j => hl (h.upper_isSmoothEmbedding j),
    h.exists_crossing⟩

omit [T2Space X] [IsManifold (𝓡 2) ∞ X] [RiemannSurface S] [Nonempty S] [TopologicalSpace M]
  [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace X] in
/-- The embedding of the Riemann surface carries the curves back to those of the smooth
diagram. -/
private theorem level_pull_comp (c : Circle → X) :
    level (pullCollar Φ C) ∘ Φ.symm ∘ c = level C ∘ c :=
  funext fun u => congrArg (fun y => C (y, 0)) (Φ.apply_symm_apply (c u))

omit [T2Space X] [IsManifold (𝓡 2) ∞ X] [RiemannSurface S] [Nonempty S] [TopologicalSpace M]
  [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [CompactSpace X] in
private theorem level_pull_comp_fin (v : Fin k → X) :
    level (pullCollar Φ C) ∘ Φ.symm ∘ v = level C ∘ v :=
  funext fun u => congrArg (fun y => C (y, 0)) (Φ.apply_symm_apply (v u))

/-- The diagram on the Riemann surface is a diagram of the manifold. -/
theorem isDiagramOf : (h.toPointedDiagram hoS hΦ hd).IsDiagramOf o := by
  refine ⟨H₁, H₂, (level (pullCollar (S := S) Φ C) : S → M), ?_⟩
  have e := h.isComplexHeegaardDiagram hoS hΦ
  rw [← funext fun i => level_pull_comp (Φ := Φ) (C := C) (a i),
    ← funext fun i => level_pull_comp (Φ := Φ) (C := C) (b i),
    ← level_pull_comp_fin (Φ := Φ) (C := C) w] at e
  exact e

/-- The diagram on the Riemann surface is a diagram of the knot of the smooth diagram. -/
theorem isKnotDiagramOf {z : Fin k → X} {K : Knot.Link (𝓡 3) M 1}
    (hK : Manifold3.IsKnotDiagram g k H₁ H₂ (fun i => level C ∘ a i) (fun j => level C ∘ b j)
      (level C ∘ w) (level C ∘ z) K) :
    (h.toPointedDiagram hoS hΦ hd).IsKnotDiagramOf o (Φ.symm ∘ z) K := by
  refine ⟨H₁, H₂, (level (pullCollar (S := S) Φ C) : S → M), ?_⟩
  have e := And.intro (h.isComplexHeegaardDiagram hoS hΦ) hK
  rw [← funext fun i => level_pull_comp (Φ := Φ) (C := C) (a i),
    ← funext fun i => level_pull_comp (Φ := Φ) (C := C) (b i),
    ← level_pull_comp_fin (Φ := Φ) (C := C) w, ← level_pull_comp_fin (Φ := Φ) (C := C) z] at e
  exact e

omit [T2Space X] [Nonempty S] [CompactSpace X] in
include h hoS hΦ in
/-- Admissibility on the Heegaard surface is admissibility on the Riemann surface, for any set of
points of the surface. -/
theorem isAdmissibleDiagram_pull {P : Set X}
    (hA : Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) (fun i => level C ∘ a i)
      (fun j => level C ∘ b j) (level C '' P)) :
    Manifold3.IsAdmissibleDiagram (univ : Set S) (fun i => Φ.symm ∘ a i)
      (fun j => Φ.symm ∘ b j) (Φ.symm '' P) := by
  refine isAdmissibleDiagram_of_image (h.isSurfaceComplexStructure hoS hΦ).isEmbedding ?_
  simp only [image_univ, (h.isSurfaceComplexStructure hoS hΦ).range_eq, level_pull_comp,
    image_image]
  convert hA using 2
  exact congrArg (fun y => C (y, 0)) (Φ.apply_symm_apply _)

/-- The diagram on the Riemann surface is admissible when the smooth diagram is. -/
theorem isAdmissible
    (hA : Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) (fun i => level C ∘ a i)
      (fun j => level C ∘ b j) (range (level C ∘ w))) :
    (h.toPointedDiagram hoS hΦ hd).IsAdmissible := by
  rw [range_comp] at hA
  have := h.isAdmissibleDiagram_pull hoS hΦ hA
  rw [← range_comp] at this
  exact this

end IsSmoothDiagram

end FloerAnalysis.Diag

end
