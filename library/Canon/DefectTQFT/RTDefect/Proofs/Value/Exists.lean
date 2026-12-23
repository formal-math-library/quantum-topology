/-
The existence of values of walls.
-/
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.WeightFactor
import Canon.DefectTQFT.RTDefect.Proofs.Marks.WallFilling
import Canon.DefectTQFT.RTDefect.Proofs.Value.FlipLaws
import Canon.DefectTQFT.RTDefect.Proofs.Value.ModelValueSum

/-!
# Values of walls

The map of the pictures of smooth models, followed by the flip, is a value of walls as soon as
pictures exist and determine it and pictures of two models which meet along circles compose to
the picture of a model of the glued walls.

## Main definitions and results

* `FieldTheoryResults.RTDefect.GlueModels`: the maps of models compose along gluings.
* `FieldTheoryResults.RTDefect.isWallValue_wallValue`: the laws of the value.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory BordismB DGGPR
open DefectTQFT DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

universe v

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k} (Z : RTTheory k θ D)

/-- Smooth models of walls over one state of a common end compose to a model of the glued walls:
their maps compose to the map of that model. -/
def GlueModels : Prop :=
  ∀ {S S' S'' : BordismB.ExtendedSurface} {Wᵢ : WallPattern θ S.surface.carrier}
    {Wₘ : WallPattern θ S'.surface.carrier} {Wₒ : WallPattern θ S''.surface.carrier}
    (V : ExtendedBordismB S S') (V' : ExtendedBordismB S' S'') (X : ExtendedBordismB S S'')
    (W : WallPattern θ V.toBordismB.carrier) (W' : WallPattern θ V'.toBordismB.carrier)
    (W'' : WallPattern θ X.toBordismB.carrier) {j₁ : V.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : V'.toBordismB.carrier → X.toBordismB.carrier},
    IsWallBordism V.toBordismB W Wᵢ Wₘ → IsWallBordism V'.toBordismB W' Wₘ Wₒ →
    IsWallBordism X.toBordismB W'' Wᵢ Wₒ → V.IsGluing V' X j₁ j₂ →
    W.IsCarried j₁ W'' → W'.IsCarried j₂ W'' →
    ∀ {a : CircleMarks Wᵢ} {b : CircleMarks Wₘ} {c : CircleMarks Wₒ} (E : WallFilling k W a b)
      (E' : WallFilling k W' b c), ∃ G : WallFilling k W'' a c,
        modelMap Z (fun _ P => flipMap Z P) E.model V.weight ≫
            modelMap Z (fun _ P => flipMap Z P) E'.model V'.weight =
          modelMap Z (fun _ P => flipMap Z P) G.model X.weight

variable {Z}

/-- **The value of walls exists.** -/
theorem isWallValue_wallValue [IsAlgClosed k] (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (hp : PicturesDetermine Z) (hg : GlueModels Z) :
    IsWallValue Z (wallValue Z fun _ P => flipMap Z P) where
  map_comp V V' X W W' W'' j₁ j₂ hW hW' hW'' hgl h₁ h₂ a b c := by
    have hE := nonempty_wallFilling k hW a b
    have hE' := nonempty_wallFilling k hW' b c
    obtain ⟨G, hG⟩ := hg V V' X W W' W'' hW hW' hW'' hgl h₁ h₂ hE.some hE'.some
    simp only [wallValue]
    rw [dif_pos hE, dif_pos hE', dif_pos ⟨G⟩, hG]
    exact (modelMap_eq_of_filling hp hW'' (Nonempty.some ⟨G⟩) G X.weight).symm
  map_congr V V' W W' e hW hW' he hc hn a b :=
    wallValue_congr hp V V' W W' e hW' he hc hn a b (nonempty_wallFilling k hW a b)
      (nonempty_wallFilling k hW' a b)
  map_sum V V' W W' hW hW' a b a' b' :=
    wallValue_sum hp V V' hW hW' (nonempty_wallFilling k hW a b)
      (nonempty_wallFilling k hW' a' b') (flipMap_sum Z b.model b'.model)
  map_plain V W a b hW hs G hG :=
    wallValue_plain hp (fun P => flipMap_eq_eqToHom Z P) V W a b (nonempty_wallFilling k hW a b)
      hs G hG
  map_reweight V W hW j a b := by
    refine wallValue_reweight hp (fun {A B} X G n m => ?_) V W j a b
    have h := DefectTQFT.RT.map_reweight hθ hD Z (S := A) (T := B) ⟨X, G, n⟩ (n + m)
    rw [add_sub_cancel_left] at h
    exact h
  map_relabelIn f hf hL hc V W W₀ hW hW₀ hcar a c φ hφ :=
    wallValue_relabelIn hp hL hc V W W₀ hW hcar a c (nonempty_wallFilling k hW₀ _ c) φ hφ
  map_renumber_in V W hW a a' b h :=
    wallValue_renumber_in hp hW V.weight (nonempty_wallFilling k hW a' b) h
  map_renumber_out V W hW a b b' h := by
    obtain ⟨σ, hσ⟩ := h.exists_equiv
    exact wallValue_renumber_out hp hW V.weight (nonempty_wallFilling k hW a b') h
      (flipMap_comp_eqToHom Z σ hσ (h.marked_eq false) (h.marked_eq true))

end FieldTheoryResults.RTDefect

end
