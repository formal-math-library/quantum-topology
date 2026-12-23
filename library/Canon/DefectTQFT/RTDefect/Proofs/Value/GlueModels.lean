/-
The maps of models compose along gluings.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.SeamCoords
import Canon.DefectTQFT.RTDefect.Proofs.Value.Exists
import Canon.DefectTQFT.RTDefect.Proofs.Value.FillingGlue
import Canon.DefectTQFT.RTDefect.Proofs.Value.NearlyMap
import Canon.DefectTQFT.RTDefect.Proofs.Value.PicturesDetermine

/-!
# Gluing of models

Fillings through one state of a common end glue to a filling of the glued walls, whose model is
covered by the two models.  Pictures of the two models and the flip between them compose to a
graph made of networks which nearly follow the prescription on the sheets of the glued model.
When these have the vectors of prescribed networks, the graph has the map of every picture.  So
the maps of the two models compose to the map of the glued one.

## Main results

* `FieldTheoryResults.RTDefect.glueModels_of_nearlyFRS`: the assembly from the composite of two pictures
  and from the vectors of nearly prescribed networks.
-/

open Set Function Filter Topology Manifold CategoryTheory MonoidalCategory BordismB DGGPR
  DefectTQFT DefectTQFT.RTDefect DefectTQFT.FRS
open scoped Manifold ContDiff

noncomputable section

universe v

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k}

/-- **Models compose along gluings**, once two pictures compose to a graph of nearly prescribed
networks on the glued model and nearly prescribed networks on sheets of walls have the vectors
of networks of the prescription. -/
theorem glueModels_of_nearlyFRS (hθ : TensorCat.IsModular k θ)
    (hd : d ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ d)
    (hcomp : ∀ {S S' S'' : BordismB.ExtendedSurface} {P : CircleModel θ S} {Q : CircleModel θ S'}
      {R : CircleModel θ S''} (V : ExtendedBordismB S S') (V' : ExtendedBordismB S' S'')
      (X : ExtendedBordismB S S'') {j₁ : V.toBordismB.carrier → X.toBordismB.carrier}
      {j₂ : V'.toBordismB.carrier → X.toBordismB.carrier}, V.IsGluing V' X j₁ j₂ →
      ∀ (M : WallModel k P Q V.toBordismB) (M' : WallModel k Q R V'.toBordismB)
        (N : WallModel k P R X.toBordismB) (σ₁ : Fin M.count → Fin N.count)
        (φ₁ : ∀ i, (M.sheet i).carrier → (N.sheet (σ₁ i)).carrier)
        (σ₂ : Fin M'.count → Fin N.count)
        (φ₂ : ∀ i, (M'.sheet i).carrier → (N.sheet (σ₂ i)).carrier),
        IsGluedModel M M' N (fun p => ⟨σ₁ p.1, φ₁ p.1 p.2⟩) (fun p => ⟨σ₂ p.1, φ₂ p.1 p.2⟩)
          j₁ j₂ →
        ((∀ i, N.algebra (σ₁ i) = M.algebra i) ∧ ∀ i, N.algebra (σ₂ i) = M'.algebra i) →
        ((∀ i x, (∀ l z, sigmaRim M (.inr l) (halfLineMk 0, z) ≠ ⟨i, x⟩) →
            IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (φ₁ i) x) ∧
          ∀ i x, (∀ l z, sigmaRim M' (.inl l) (halfLineMk 0, z) ≠ ⟨i, x⟩) →
            IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (φ₂ i) x) →
        ∀ G G', M.IsPicture G → M'.IsPicture G' →
          ∃ (T : CobordismGraph (S := P.marked true) (S' := R.marked false) X.toBordismB)
            (D : ∀ a, Double (N.sheet a)) (H : ∀ a, Network (N.sheet a)),
            (∀ a, IsNearlyFRS (H a)) ∧
            T.figure = ⨆ a, placedFigure (N.band a) (D a).height (H a) ∧
            Z.map (S := P.marked true) (T := Q.marked false) ⟨V.toBordismB, G, V.weight⟩ ≫
                flipMap Z Q ≫
                Z.map (S := Q.marked true) (T := R.marked false)
                  ⟨V'.toBordismB, G', V'.weight⟩ =
              Z.map (S := P.marked true) (T := R.marked false) ⟨X.toBordismB, T, X.weight⟩)
    (hsub : ∀ {A : WallAlgebra θ} {Y : WorldSheet k A.obj}, IsWallSheet Y →
      ∀ (D : Double Y) {H : Network Y}, IsNearlyFRS H → ∀ B, FRS.IsCarried D H B →
        ∃ N : Network Y, N.IsFRS D ∧ HaveEqualVectors Z.map Z.unit D H N) :
    GlueModels Z := by
  intro S S' S'' Wᵢ Wₘ Wₒ V V' X W W' W'' j₁ j₂ hW hW' hW'' hgl h₁ h₂ a b c E E'
  obtain ⟨G, σ₁, φ₁, σ₂, φ₂, -, halg, hcont, hband, hdiff, hrim, hcov⟩ :=
    exists_wallFilling_glue hgl.1 h₁ h₂ E E'
  refine ⟨G, ?_⟩
  have hglued : IsGluedModel E.model E'.model G.model
      (fun p => ⟨σ₁ p.1, φ₁ p.1 p.2⟩) (fun p => ⟨σ₂ p.1, φ₂ p.1 p.2⟩) j₁ j₂ :=
    { band_left := fun p r => hband.1 p.1 p.2 r
      band_right := fun p r => hband.2 p.1 p.2 r
      rim_in := hrim.1
      rim_out := hrim.2
      cover := eq_univ_of_forall fun p => (hcov p.1 p.2).imp
        (fun ⟨i, x, h⟩ => ⟨⟨i, x⟩, h⟩) fun ⟨i, x, h⟩ => ⟨⟨i, x⟩, h⟩
      continuous_left := continuous_sigma fun i =>
        (continuous_sigmaMk (σ := fun j => (G.model.sheet j).carrier)).comp (hcont.1 i)
      continuous_right := continuous_sigma fun i =>
        (continuous_sigmaMk (σ := fun j => (G.model.sheet j).carrier)).comp (hcont.2 i) }
  have hp := picturesDetermine hθ hd Z
  obtain ⟨G₁, hG₁⟩ := exists_isPicture E.model
  obtain ⟨G₂, hG₂⟩ := exists_isPicture E'.model
  obtain ⟨G₀, hG₀⟩ := exists_isPicture G.model
  obtain ⟨T, D, H, hH, hfig, hT⟩ :=
    hcomp V V' X hgl E.model E'.model G.model σ₁ φ₁ σ₂ φ₂ hglued halg hdiff G₁ G₂ hG₁ hG₂
  rw [modelMap_eq hp E.model hG₁, modelMap_eq hp E'.model hG₂, modelMap_eq hp G.model hG₀,
    ← map_eq_of_haveEqualVectors hθ hd Z (M := G.model) hH hfig
      (fun a B hB => hsub (G.model.isWallSheet a) (D a) (hH a) B hB) hG₀ X.weight,
    ← hT, Category.assoc, Category.assoc, Category.assoc]

end FieldTheoryResults.RTDefect

end
