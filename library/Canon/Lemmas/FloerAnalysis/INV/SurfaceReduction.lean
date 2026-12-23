/-
Hat homology of diagrams with a complex structure on a surface in any universe.
-/
import Canon.Lemmas.FloerAnalysis.INV.Chain
import Canon.Lemmas.FloerAnalysis.INV.MovedDiagram
import Canon.Lemmas.FloerAnalysis.INV.SmallSurface
import Canon.Lemmas.FloerAnalysis.INV.SurfaceCopy

/-!
# From pointed diagrams to diagrams with a complex structure

A vector space which is the hat homology of every admissible pointed diagram of a manifold, with
given genus and number of basepoints and with marked basepoints, is the hat homology of every
admissible Heegaard diagram with a complex structure on a surface in any universe, for every
choice of nearly symmetric data with a marked point in each region: the basepoints are moved to
marked points of their regions, and the surface is replaced by a small copy.

## Main results

* `FloerAnalysis.INV.holdsForGenericPath_nearlySymmetric`: the basepoints need not be marked.
* `FloerAnalysis.INV.holdsForGenericPath_complexDiagram`: the surface may lie in any universe.
-/

open Set Topology HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.INV

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- For every admissible pointed diagram of the manifold with the given genus and number of
basepoints and every analytic data, `V` is the hat homology for a generic path. -/
def IsHomologyOfDiagrams (o : Manifold.Orientation (𝓡 3) M) (g k : ℕ) (V : Type*)
    [AddCommGroup V] [Module (ZMod 2) V] : Prop :=
  ∀ D : PointedDiagram, D.genus = g → D.k = k → D.IsDiagramOf o → D.IsAdmissible →
    ∀ A : AnalyticData D, A.HoldsForGenericPath fun J =>
      Nonempty (hatFloerHomology (range ∘ D.lower) (range ∘ D.upper) D.w J ≃ₗ[ZMod 2] V)

/-- The hat homology does not change when the basepoints move inside their regions. -/
theorem hatFloerHomology_moveBasepoints (D : PointedDiagram) (w' : Fin D.k → D.Surface)
    (hw' : ∀ i, w' i ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) (D.w i))
    (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) :
    hatFloerHomology (range ∘ D.lower) (range ∘ D.upper) w' J =
      hatFloerHomology (range ∘ D.lower) (range ∘ D.upper) D.w J :=
  (hatFloerHomology_diagram_eq (Grid.moveBasepoints D w' hw') J).trans
    ((congrArg differentialHomology (Grid.hatDifferential_moveBasepoints D w' hw' J)).trans
      (hatFloerHomology_diagram_eq D J).symm)

variable {g k : ℕ} {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]

/-- The basepoints need not be among the marked points. -/
theorem holdsForGenericPath_nearlySymmetric (hW : IsHomologyOfDiagrams o g k W)
    {D : PointedDiagram} (hg : D.genus = g) (hk : D.k = k) (hD : D.IsDiagramOf o)
    (hadm : D.IsAdmissible) (A : NearlySymmetricData D)
    (hV : Disjoint (closure A.nearDiagonal)
      (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper))) :
    A.HoldsForGenericPath fun J =>
      Nonempty (hatFloerHomology (range ∘ D.lower) (range ∘ D.upper) D.w J ≃ₗ[ZMod 2] W) := by
  obtain ⟨w', hwm, hwr⟩ := Grid.exists_marked_mem_region D A
  obtain ⟨G, hG, hd, h⟩ := hW (Grid.moveBasepoints D w' hwr) hg hk
    (isDiagramOf_moveBasepoints hD hwr) ((Grid.isAdmissible_moveBasepoints D w' hwr).2 hadm)
    ⟨⟨A.marked, A.nearDiagonal, A.metric, A.isData, A.meetsEveryRegion⟩,
      hV, hwm⟩
  exact ⟨G, hG, hd, fun J hJ => (congrArg (fun X : ModuleCat (ZMod 2) => Nonempty (X ≃ₗ[ZMod 2] W))
    (hatFloerHomology_moveBasepoints D w' hwr J.1)).mp (h J hJ)⟩

variable {H₁ H₂ : Set M} {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {ι : S → M} {a b : Fin (g + k - 1) → Circle → S} {w' : Fin k → S}

omit [Nonempty S] in
/-- The surface of a diagram with a complex structure is compact. -/
theorem compactSpace_surface (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι) :
    CompactSpace S :=
  (h.complexStructure.isHeegaardSplitting.isOfType_inter.of_homeomorph
    ((h.complexStructure.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr h.complexStructure.range_eq)).symm)).compactSpace

/-- **Diagrams on surfaces in any universe.** -/
theorem holdsForGenericPath_complexDiagram (hW : IsHomologyOfDiagrams o g k W)
    (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι) (hd : 0 < g + k - 1)
    (hadm : Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (range w))
    (hw : ∀ i, ι (w' i) = w i) (hab : ∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u)
    {B : Set S} {V' : Set (SymmetricProductSpace S (g + k - 1))}
    {η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (hT : ∃ J₀, IsNearlySymmetric (range ∘ a) (range ∘ b) B V' η J₀)
    (hmeet : MeetsEveryRegion (range ∘ a) (range ∘ b) B)
    (hdisj : Disjoint (closure V') (torus (range ∘ a) ∪ torus (range ∘ b))) :
    HoldsForGenericPath hT fun J =>
      Nonempty (hatFloerHomology (range ∘ a) (range ∘ b) w' J ≃ₗ[ZMod 2] W) := by
  have := compactSpace_surface h
  obtain ⟨S₀, _, _, _, ⟨σ⟩⟩ := exists_smallSurface S
  have : Nonempty S₀ := ⟨σ.symm (Classical.arbitrary S)⟩
  have h₀ := isComplexHeegaardDiagram_comp σ h
  have hab₀ : ∀ i u, (ι ∘ σ) (σ.symm (a i u)) = α i u ∧ (ι ∘ σ) (σ.symm (b i u)) = β i u :=
    fun i u => by simpa using hab i u
  have hw₀ : ∀ i, (ι ∘ σ) (σ.symm (w' i)) = w i := fun i => by simpa using hw i
  set D := PointedDiagram.ofComplex h₀ hd hab₀ hw₀ with hD
  have himg : ∀ c : Fin (g + k - 1) → Circle → S,
      ∀ i, (range ∘ c) i = σ '' (range ∘ fun i u => σ.symm (c i u)) (Equiv.refl _ i) :=
    fun c i => by
      rw [Equiv.refl_apply, Function.comp_apply, Function.comp_apply, ← range_comp]
      exact congrArg range (funext fun u => (σ.apply_symm_apply _).symm)
  have hback : ∀ c : Fin (g + k - 1) → Circle → S,
      ∀ i, (range ∘ fun i u => σ.symm (c i u)) i = σ.symm '' (range ∘ c) (Equiv.refl _ i) :=
    fun c i => range_comp σ.symm (c i)
  obtain ⟨η₀, hη₀⟩ := Transport.exists_isImageMetric σ.symm η
  set V₀ := Transport.symMap (d := g + k - 1) σ.symm '' V' with hV₀
  have hB : B = σ '' (σ.symm '' B) := by simp [image_image]
  have hV : V' = Transport.symMap σ '' V₀ := by
    rw [hV₀, image_image]
    exact ((image_congr fun x _ => (Transport.symMap σ).apply_symm_apply x).trans
      (image_id' V')).symm
  let A : NearlySymmetricData D :=
    { marked := σ.symm '' B
      nearDiagonal := V₀
      metric := η₀
      isData :=
        (Transport.exists_isNearlySymmetric_symMap (hback a) (hback b) rfl rfl hη₀ hT).elim
          fun _ h => h.1
      meetsEveryRegion := fun x hx => by
        have hset : (⋃ i, (range ∘ D.lower) i ∪ (range ∘ D.upper) i)ᶜ =
            σ.symm '' (⋃ i, (range ∘ a) i ∪ (range ∘ b) i)ᶜ := by
          rw [image_compl_eq (f := ⇑σ.symm) σ.symm.bijective, image_iUnion]
          simp only [image_union, Function.comp_apply, ← range_comp]
          rfl
        obtain ⟨y, hy, rfl⟩ : x ∈ σ.symm '' (⋃ i, (range ∘ a) i ∪ (range ∘ b) i)ᶜ := hset ▸ hx
        obtain ⟨z, hz, hz'⟩ := hmeet y hy
        refine ⟨σ.symm z, mem_image_of_mem _ hz, ?_⟩
        rw [hset, ← BordismB.image_connectedComponentIn_of_isEmbedding
          (Φ := ⇑σ.symm) σ.symm.toHomeomorph.isEmbedding rfl y]
        exact mem_image_of_mem _ hz' }
  have hdisjA : Disjoint (closure A.nearDiagonal)
      (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper)) := by
    rw [Set.disjoint_left]
    intro x hx hxT
    have hmem : Transport.symMap σ x ∈ closure V' := by
      rw [hV]
      exact map_mem_closure (Transport.symMap σ).continuous hx fun z hz =>
        mem_image_of_mem _ hz
    exact disjoint_left.1 hdisj hmem (hxT.elim
      (fun h => Or.inl (Transport.mapsTo_symMap (himg a) h))
      fun h => Or.inr (Transport.mapsTo_symMap (himg b) h))
  have hA := holdsForGenericPath_nearlySymmetric hW rfl rfl
    (PointedDiagram.isDiagramOf_ofComplex h₀ hd hab₀ hw₀)
    ((PointedDiagram.isAdmissible_ofComplex_iff h₀ hd hab₀ hw₀).2 hadm) A hdisjA
  refine Transport.holdsForGenericPath_symMap (himg a) (himg b) hB hV hη₀.symm _ hT
    (fun J J' hJ hP => ?_) hA
  obtain ⟨e⟩ := Transport.nonempty_hatFloerHomology_equiv (himg a) (himg b) hJ
    (w := D.w) (w' := w') (by
      rw [← range_comp]
      exact congrArg range (funext fun i => σ.apply_symm_apply (w' i)))
  obtain ⟨f⟩ := hP
  exact ⟨e.symm.trans f⟩

end FloerAnalysis.INV
