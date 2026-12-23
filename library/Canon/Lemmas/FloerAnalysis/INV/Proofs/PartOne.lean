/-
The hat homology of diagrams with one basepoint.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.AdmissibleDiagramExists
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.PeriodicHomology
import Canon.Lemmas.FloerAnalysis.INV.FirstBetti
import Canon.Lemmas.FloerAnalysis.INV.GenusZero
import Canon.Lemmas.FloerAnalysis.INV.Proofs.GenusOneDiagram
import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction

/-!
# Diagrams with one basepoint

A closed connected oriented three-manifold has an admissible diagram with one basepoint and a
complex structure.  Given the invariance of the hat complex along moves and the theorem that
moves connect admissible diagrams with one basepoint, one vector space is the hat homology of
all of them, with at least one circle of each kind.  A diagram with one basepoint of a manifold
with vanishing first Betti number is admissible, and every diagram with a complex structure has
data for nearly symmetric almost complex structures.

## Main results

* `FloerAnalysis.INV.exists_admissible_complexDiagram`
* `FloerAnalysis.INV.exists_isHomologyOfDiagrams`
* `FloerAnalysis.INV.exists_nearlySymmetric_data`
* `FloerAnalysis.INV.isAdmissibleDiagram_of_bettiNumber`
* `FloerAnalysis.INV.exists_data_and_holdsForGenericPath`
* `FloerAnalysis.INV.nonempty_linearEquiv_of_genusZero`
* `FloerAnalysis.INV.holdsForGenericPath_onePointed`: every diagram with one basepoint.
-/

open Set Topology HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.INV

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- The diagram in the manifold of an admissible pointed diagram is admissible. -/
theorem exists_complexDiagram_of_isDiagramOf {D : PointedDiagram} (hD : D.IsDiagramOf o)
    (hA : D.IsAdmissible) :
    ∃ (g k : ℕ) (H₁ H₂ : Set M) (α β : Fin (g + k - 1) → Circle → M) (w : Fin k → M),
      g = D.genus ∧ k = D.k ∧ Manifold3.IsPointedHeegaardDiagram g k H₁ H₂ α β w ∧
      Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (range w) ∧
      ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : IsManifold 𝓘(ℂ) ω S)
        (ι : S → M), IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι := by
  obtain ⟨H₁, H₂, ι, h⟩ := hD
  refine ⟨D.genus, D.k, H₁, H₂, _, _, _, rfl, rfl, h.isPointed, ?_, D.Surface, inferInstance,
    inferInstance, inferInstance, ι, h⟩
  have hsurj : Function.Surjective (Fin.cast D.genus_add_k_sub_one) :=
    (finCongr D.genus_add_k_sub_one).surjective
  have hc : ∀ c : Fin D.d → Circle → D.Surface,
      Manifold3.circleSet (fun i => c (Fin.cast D.genus_add_k_sub_one i)) =
        Manifold3.circleSet c := fun c => hsurj.iUnion_comp fun i => range (c i)
  have hd : 0 < D.genus + D.k - 1 := D.genus_add_k_sub_one.symm ▸ D.d_pos
  refine (PointedDiagram.isAdmissible_ofComplex_iff h hd (a := fun i => D.lower (Fin.cast _ i))
    (b := fun i => D.upper (Fin.cast _ i)) (w' := D.w) (fun i u => ⟨rfl, rfl⟩)
    fun i => rfl).1 ?_
  intro φ
  simp only [hc]
  exact hA φ

/-- A closed connected oriented three-manifold has an admissible diagram with one basepoint and
a complex structure. -/
theorem exists_admissible_complexDiagram [CompactSpace M] [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (g : ℕ) (H₁ H₂ : Set M) (α β : Fin (g + 1 - 1) → Circle → M) (w : Fin 1 → M),
      Manifold3.IsPointedHeegaardDiagram g 1 H₁ H₂ α β w ∧
      Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (Set.range w) ∧
      ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : IsManifold 𝓘(ℂ) ω S)
        (ι : S → M), IsComplexHeegaardDiagram o g 1 H₁ H₂ α β w ι := by
  obtain ⟨D, hk, hA, hD, -⟩ := Diag.exists_isDiagramOf_isAdmissible o
  obtain ⟨g, k, H₁, H₂, α, β, w, -, hk', h⟩ := exists_complexDiagram_of_isDiagramOf hD hA
  obtain rfl : k = 1 := hk'.trans hk
  exact ⟨g, H₁, H₂, α, β, w, h⟩

/-- **One homology for all admissible diagrams with one basepoint**, from invariance along
moves and from moves connecting the diagrams. -/
theorem exists_isHomologyOfDiagrams [CompactSpace M] [ConnectedSpace M] (I : BP.MoveInputs)
    (hjoin : ∀ D D' : PointedDiagram, D.k = 1 → D'.k = 1 → D.IsDiagramOf o → D'.IsDiagramOf o →
      D.IsAdmissible → D'.IsAdmissible → D.AreJoinedByAdmissibleMoves ∅ D' ∅) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V),
      ∀ g, IsHomologyOfDiagrams o g 1 V := by
  obtain ⟨D₀, hk₀, hA₀, hD₀, ⟨A₀⟩⟩ := Diag.exists_isDiagramOf_isAdmissible o
  obtain ⟨V, hi, hm, hV⟩ := exists_homology I hA₀ A₀
  exact ⟨V, hi, hm, fun g D _ hk hD hA A =>
    holdsForGenericPath_homology_of_joined I (hjoin D D₀ hk hk₀ hD hD₀ hA hA₀) A A₀ hV⟩

variable {g k : ℕ} {H₁ H₂ : Set M} {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {ι : S → M} {a b : Fin (g + k - 1) → Circle → S}

/-- A diagram with a complex structure has data for nearly symmetric almost complex
structures. -/
theorem exists_nearlySymmetric_data (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι)
    (hab : ∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u) :
    ∃ (B : Set S) (V' : Set (SymmetricProductSpace S (g + k - 1)))
      (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
        fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
      (∃ J₀, IsNearlySymmetric (range ∘ a) (range ∘ b) B V' η J₀) ∧
      MeetsEveryRegion (range ∘ a) (range ∘ b) B ∧
      Disjoint (closure V') (torus (range ∘ a) ∪ torus (range ∘ b)) := by
  have := compactSpace_surface h
  obtain ⟨ha, hb, hc⟩ := DiagramClasses.isCurveFamily_and_crosses h hab
  obtain ⟨B, V', η, -, hmeet, hdisj, hJ⟩ :=
    Diag.exists_analyticData ha hb hc finite_empty (empty_disjoint _)
  exact ⟨B, V', η, hJ, hmeet, hdisj⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- A diagram with one basepoint is admissible when the first Betti number vanishes, and so as
soon as admissibility is known for positive first Betti number. -/
theorem isAdmissibleDiagram_of_bettiNumber [ConnectedSpace M] {g : ℕ}
    {α β : Fin (g + 1 - 1) → Circle → M} {w : Fin 1 → M}
    (h : Manifold3.IsPointedHeegaardDiagram g 1 H₁ H₂ α β w)
    (hadm : 0 < AlgebraicTopology.bettiNumber 1 M →
      Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (range w)) :
    Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (range w) := by
  rcases eq_or_ne (AlgebraicTopology.bettiNumber 1 M) 0 with hb | hb
  · have : LocallyPathConnectedSpace M :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
    have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    exact Diag.isAdmissibleDiagram_of_forall_isNull (isNull_of_bettiNumber_one_eq_zero hb) h
      (mem_range_self 0)
  · exact hadm (pos_iff_ne_zero.2 hb)

/-- **Diagrams with one basepoint and at least one circle of each kind.** -/
theorem exists_data_and_holdsForGenericPath [ConnectedSpace M] {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {g : ℕ} {α β : Fin (g + 1 - 1) → Circle → M} {w : Fin 1 → M}
    {a b : Fin (g + 1 - 1) → Circle → S} {w' : Fin 1 → S} (hg : 0 < g)
    (hV : IsHomologyOfDiagrams o g 1 V) (h : IsComplexHeegaardDiagram o g 1 H₁ H₂ α β w ι)
    (hadm : 0 < AlgebraicTopology.bettiNumber 1 M →
      Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (range w))
    (hw : ∀ i, ι (w' i) = w i) (hab : ∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u) :
    (∃ (B : Set S) (V' : Set (SymmetricProductSpace S (g + 1 - 1)))
      (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
        fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
      (∃ J₀, IsNearlySymmetric (range ∘ a) (range ∘ b) B V' η J₀) ∧
      MeetsEveryRegion (range ∘ a) (range ∘ b) B ∧
      Disjoint (closure V') (torus (range ∘ a) ∪ torus (range ∘ b))) ∧
    ∀ (B : Set S) (V' : Set (SymmetricProductSpace S (g + 1 - 1)))
      (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
        fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
      ∀ hT : (∃ J₀, IsNearlySymmetric (range ∘ a) (range ∘ b) B V' η J₀),
      MeetsEveryRegion (range ∘ a) (range ∘ b) B →
      Disjoint (closure V') (torus (range ∘ a) ∪ torus (range ∘ b)) →
      HoldsForGenericPath hT fun J =>
        Nonempty (hatFloerHomology (range ∘ a) (range ∘ b) w' J ≃ₗ[ZMod 2] V) :=
  ⟨exists_nearlySymmetric_data h hab, fun _ _ _ hT hmeet hdisj =>
    holdsForGenericPath_complexDiagram hV h (by omega)
      (isAdmissibleDiagram_of_bettiNumber h.isPointed hadm) hw hab hT hmeet hdisj⟩

omit [Nonempty S] in
/-- If the manifold has a diagram without circles, the hat homology of its diagrams with one
basepoint is the field with two elements. -/
theorem nonempty_linearEquiv_of_genusZero [CompactSpace M] [ConnectedSpace M] (I : BP.MoveInputs)
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (hV : ∀ g, IsHomologyOfDiagrams o g 1 V)
    {α β : Fin (0 + 1 - 1) → Circle → M} {w : Fin 1 → M}
    (h : IsComplexHeegaardDiagram o 0 1 H₁ H₂ α β w ι) : Nonempty (ZMod 2 ≃ₗ[ZMod 2] V) := by
  obtain ⟨D, hk, -, hD, hA, ⟨_⟩⟩ := exists_isDiagramOf_genus_one h
  obtain ⟨A⟩ := Diag.nonempty_analyticData D
  obtain ⟨J, ⟨e⟩, ⟨f⟩⟩ := exists_and A.toNearlySymmetricData
    (holdsForGenericPath_homology_of_unique I hA A) (hV _ D rfl hk hD hA A)
  exact ⟨e.symm.trans f⟩

/-- **Every diagram with one basepoint**, of any genus. -/
theorem holdsForGenericPath_onePointed [CompactSpace M] [ConnectedSpace M] (I : BP.MoveInputs)
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {g : ℕ}
    {α β : Fin (g + 1 - 1) → Circle → M} {w : Fin 1 → M}
    {a b : Fin (g + 1 - 1) → Circle → S} {w' : Fin 1 → S}
    (hV : ∀ g, IsHomologyOfDiagrams o g 1 V) (h : IsComplexHeegaardDiagram o g 1 H₁ H₂ α β w ι)
    (hadm : 0 < AlgebraicTopology.bettiNumber 1 M →
      Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (range w))
    (hw : ∀ i, ι (w' i) = w i) (hab : ∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u) :
    (∃ (B : Set S) (V' : Set (SymmetricProductSpace S (g + 1 - 1)))
      (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
        fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
      (∃ J₀, IsNearlySymmetric (range ∘ a) (range ∘ b) B V' η J₀) ∧
      MeetsEveryRegion (range ∘ a) (range ∘ b) B ∧
      Disjoint (closure V') (torus (range ∘ a) ∪ torus (range ∘ b))) ∧
    ∀ (B : Set S) (V' : Set (SymmetricProductSpace S (g + 1 - 1)))
      (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
        fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
      ∀ hT : (∃ J₀, IsNearlySymmetric (range ∘ a) (range ∘ b) B V' η J₀),
      MeetsEveryRegion (range ∘ a) (range ∘ b) B →
      Disjoint (closure V') (torus (range ∘ a) ∪ torus (range ∘ b)) →
      HoldsForGenericPath hT fun J =>
        Nonempty (hatFloerHomology (range ∘ a) (range ∘ b) w' J ≃ₗ[ZMod 2] V) := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · obtain ⟨e⟩ := nonempty_linearEquiv_of_genusZero I hV h
    exact ⟨exists_nearlySymmetric_data h hab, fun _ _ _ hT _ _ =>
      holdsForGenericPath_noCircles rfl w' hT e⟩
  · exact exists_data_and_holdsForGenericPath hg (hV g) h hadm hw hab

end FloerAnalysis.INV
