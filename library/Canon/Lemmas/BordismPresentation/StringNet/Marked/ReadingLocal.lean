import Canon.Lemmas.BordismPresentation.StringNet.Marked.Reading
import Canon.Lemmas.BordismPresentation.StringNet.Normal.LocalCell

/-!
# Normal forms of graphs with marked points are local in the polygons

A disc in an open polygon is at all small heights inside the shrunk polygon and off the bands, so
the normal form depends there only on the value, and it is linear in the colour of a vertex.

## Main results

* `BordismPresentation.StringNets.eventually_isMarkedNormalAt_of_cell`: locality in a polygon.
* `BordismPresentation.StringNets.eventually_isMarkedNormalAt_recolour`: linearity in the colour of
  a vertex in a polygon.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w z s v u t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {D V E F : Type t} [Finite D]
  {M : CombinatorialMapB D V E F} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {Δ : CellDecomposition σ M base} {o : _root_.StringNet.Orientation M} {Φ : Set F} {Y : Φ → C}
  {N : Type z} {cls : ∀ X : E → C, (∀ f, lineObj (markLine Y f) ⟶
    _root_.StringNet.boundaryWord M o base.1 X f) → N}

/-- **Locality in a polygon**: graphs with marked points that agree outside a parallelogram of an
open polygon and have one value there have the same normal forms at small heights. -/
theorem eventually_isMarkedNormalAt_of_cell [Preadditive C] (hC : IsUnitCentral C)
    {G G' : ColouredGraph C σ univ} {f : F} {A : ℂ →ᵃ[ℝ] ℂ} (hA : 0 < LinearMap.det A.linear)
    (hsub : A '' unitSquare ⊆ openUnitSquare)
    (ha : G.toGraphData.AgreeOutside G'.toGraphData ((Δ.cell f ∘ A) '' unitSquare))
    {L : List (Leg C)} {y : 𝟙_ C ⟶ legsObj L}
    (hy : HasValue G.toGraphData (Δ.cell f ∘ A) unitSquare L y)
    (hy' : HasValue G'.toGraphData (Δ.cell f ∘ A) unitSquare L y)
    {H H' : ColouredGraph C σ (range Δ.point)ᶜ} {D₁ D₂ : Set S} (h₁ : IsClosed D₁)
    (h₂ : IsClosed D₂) (hH : IsTrimmed Δ Φ D₁ G H) (hH' : IsTrimmed Δ Φ D₂ G' H') :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ z, IsMarkedNormalAt Δ cls G.toGraphData H.toGraphData η z →
      IsMarkedNormalAt Δ cls G'.toGraphData H'.toGraphData η z := by
  have hK : IsCompact (A '' unitSquare) :=
    isCompact_unitSquare.image A.continuous_of_finiteDimensional
  have hd : IsEmbeddedDisc σ univ (Δ.cell f ∘ A) :=
    ((isPlaneChart_cell Δ f).disc A hA hsub).mono (subset_univ _)
  have hclosed : IsClosed ((Δ.cell f ∘ A) '' unitSquare) :=
    (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hd)).isClosed
  have hKo : ∀ x ∈ (Δ.cell f ∘ A) '' unitSquare, ∃ f', x ∈ Δ.cell f' '' openUnitSquare := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨f, mem_image_of_mem _ (hsub (mem_image_of_mem A hw))⟩
  filter_upwards [eventually_inner Δ f hK hsub,
    eventually_isBandValue_of_isTrimmed hclosed hKo ha h₁ h₂ hH hH']
    with η ⟨hη, hin, _, hface⟩ hband z hz
  rw [← image_comp] at hin
  simp only [← image_comp] at hface
  obtain ⟨T, B, c, φ, hb, hf, rfl⟩ := hz
  refine ⟨T, B, c, φ, fun d hd' => hband d _ _ _ (hb d hd'),
    fun f' => (hf f').imp fun L₁ x hx => ?_, rfl⟩
  rcases eq_or_ne f' f with rfl | hne
  · exact hasValue_of_agreeOutside_disc hC G G'
      ((isEmbeddedDisc_faceDisc Δ hη _).mono (subset_univ _)) hd
      (hin.trans (image_mono openUnitSquare_subset))
      ((image_mono openUnitSquare_subset).trans hin) ha hy hy' hx
  · exact hasValue_of_agreeOutside hclosed ha hx isPiece_unitSquare (hface f' hne)

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [AddCommGroup N] [Module k N]

/-- **Linearity at a vertex in a polygon**: at small heights the normal forms of the recoloured
graphs satisfy every relation of the colours. -/
theorem eventually_isMarkedNormalAt_recolour (hcls : LinearInFaces k cls)
    (G : ColouredGraph C σ univ) (v : Fin G.numVertices) {f : F}
    (hv : G.vertex v ∈ Δ.cell f '' openUnitSquare) {H : ColouredGraph C σ (range Δ.point)ᶜ}
    {D₀ : Set S} (h₀ : IsClosed D₀) (hH : IsTrimmed Δ Φ D₀ G H) {n : ℕ} (a : Fin n → k)
    (α : Fin n → (𝟙_ C ⟶ lineObj (G.ends v))) (hα : ∑ i, a i • α i = 0) {D' : Fin n → Set S}
    {H' : Fin n → ColouredGraph C σ (range Δ.point)ᶜ} (h' : ∀ i, IsClosed (D' i))
    (hH' : ∀ i, IsTrimmed Δ Φ (D' i) (recolourGraph G v (α i)) (H' i)) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ z, IsMarkedNormalAt Δ cls G.toGraphData H.toGraphData η z →
      ∃ z' : Fin n → N, (∀ i, IsMarkedNormalAt Δ cls (recolour G.toGraphData v (α i))
        (H' i).toGraphData η (z' i)) ∧ ∑ i, a i • z' i = 0 := by
  classical
  obtain ⟨w, hw, hwv⟩ := hv
  have hmem : G.vertex v ∈ Δ.cell f '' {w} := ⟨w, rfl, hwv⟩
  have hband : ∀ i, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ d B T c,
      IsBandValue H.toGraphData (bandDisc Δ η d) B T c →
        IsBandValue (H' i).toGraphData (bandDisc Δ η d) B T c := fun i => by
    have ha := agreeOutside_recolour G v (G.vertexColour v) (α i) (K := {G.vertex v}) (.inl rfl)
    rw [recolour_self] at ha
    exact eventually_isBandValue_of_isTrimmed (G' := recolourGraph G v (α i)) isClosed_singleton
      (fun x hx => ⟨f, w, hw, hwv.trans hx.symm⟩) ha h₀ (h' i) hH (hH' i)
  filter_upwards [eventually_inner Δ f isCompact_singleton (singleton_subset_iff.2 hw),
    eventually_all.2 hband] with η ⟨hη, hin, _, hface⟩ hband z hz
  obtain ⟨T, B, c, φ, hb, hf, -⟩ := hz
  obtain ⟨L, hL, e, hL'⟩ := hf f
  obtain ⟨g, -, hg⟩ := exists_linear_value (k := k) G
    ((isEmbeddedDisc_faceDisc Δ hη f).mono (subset_univ _)) hL' v
    isPiece_unitSquare (image_mono openUnitSquare_subset (hin hmem))
  let g' := (Linear.rightComp k _ (castLine e)).comp g
  refine ⟨fun i => sidesValue o cls T B c fun f' =>
      linePairing.bend (markLine Y f') rfl (Function.update φ f (g' (α i)) f'), fun i =>
    ⟨T, B, c, _, fun d hd => hband i d _ _ _ (hb d hd), fun f' => ?_, rfl⟩, ?_⟩
  · rcases eq_or_ne f' f with rfl | hne
    · rw [Function.update_self]
      exact ⟨L, hL, e, by simpa [g', castLine] using hg (α i)⟩
    · rw [Function.update_of_ne hne]
      exact (hf f').imp fun L y hy => hasValue_recolour_of_notMem hy v _
        fun hm => disjoint_left.1 (hface f' hne) hm hmem
  · refine hcls.sum_sidesValue a c _ f (fun i j f' hne => by
      rw [Function.update_of_ne hne, Function.update_of_ne hne]) ?_
    let b : (𝟙_ C ⟶ lineObj (oppositeLine (markLine Y f) ++
        (_root_.StringNet.walk M (base.1 f)).flatMap (sideWord o T B))) →ₗ[k]
          (lineObj (markLine Y f) ⟶
            lineObj ((_root_.StringNet.walk M (base.1 f)).flatMap (sideWord o T B))) :=
      { toFun := linePairing.bend (markLine Y f) rfl
        map_add' := linePairing.bend_add (markLine Y f) rfl
        map_smul' := linePairing.bend_smul (markLine Y f) rfl }
    have := congrArg (b.comp g') hα
    simp only [map_sum, map_smul, map_zero] at this
    simp only [Function.update_self]
    exact this

end BordismPresentation.StringNets
