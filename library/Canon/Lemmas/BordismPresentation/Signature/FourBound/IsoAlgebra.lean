/-
Composing isomorphisms of fillings and renamings of ends.
-/
import Canon.Bordism.GlueAlong
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Double
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Reverse

/-!
# The calculus of isomorphisms of fillings

Isomorphisms of fillings compose and are carried along renamings of the end; renamings compose,
and renaming by the identity changes nothing.

## Main results

* `BordismPresentation.Signature.Filling.mapMapIso`, `mapReflIso`.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismPresentation.Signature.Filling

open BordismB

variable {Y Y' Y'' : ClosedOrientedManifold 3}

/-- Fillings with one diffeomorphism of the carriers which carries end to end are isomorphic. -/
def Iso.ofEnd {A B : Filling Y} (F : A.carrier ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ B.carrier)
    (hF : A.orientation.Preserves B.orientation F)
    (he : ∀ t y, F (A.endMap (t, y)) = B.endMap (t, y)) : Iso A B where
  toDiffeomorph := F
  preserves := hF
  eventually_end := ⟨0, 0, fun t y _ => by rw [he, add_zero]⟩

/-- Isomorphisms compose. -/
def Iso.trans {A B C : Filling Y} (F : Iso A B) (G : Iso B C) : Iso A C where
  toDiffeomorph := F.toDiffeomorph.trans G.toDiffeomorph
  preserves := F.preserves.diffeomorph_trans G.preserves
  eventually_end := by
    obtain ⟨a, c, h⟩ := F.eventually_end
    obtain ⟨a', c', h'⟩ := G.eventually_end
    refine ⟨max a (a' - c), c + c', fun t y ht => ?_⟩
    rw [Diffeomorph.coe_trans, comp_apply, h _ _ ((le_max_left _ _).trans_lt ht),
      h' _ _ (by linarith [(le_max_right a (a' - c)).trans_lt ht]), add_assoc]

/-- An isomorphism is one of the fillings with the end renamed. -/
def Iso.map {A B : Filling Y} (F : Iso A B) (e : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y'.carrier)
    (he : Y.orientation.Preserves Y'.orientation e) : Iso (A.map e he) (B.map e he) where
  toDiffeomorph := F.toDiffeomorph
  preserves := F.preserves
  eventually_end := by
    obtain ⟨a, c, h⟩ := F.eventually_end
    exact ⟨a, c, fun t y ht => h t _ ht⟩

/-- Renaming the end twice is renaming it by the composite. -/
def mapMapIso (A : Filling Y) (e : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y'.carrier)
    (he : Y.orientation.Preserves Y'.orientation e)
    (f : Y'.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y''.carrier)
    (hf : Y'.orientation.Preserves Y''.orientation f) :
    Iso ((A.map e he).map f hf) (A.map (e.trans f) (he.diffeomorph_trans hf)) :=
  Iso.ofEnd (Diffeomorph.refl (𝓡 4) A.carrier ∞) (Manifold.Orientation.Preserves.id _)
    fun _ _ => rfl

/-- Renamings by two diffeomorphisms which agree give isomorphic fillings. -/
def mapCongrIso (A : Filling Y) {e f : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y'.carrier}
    (he : Y.orientation.Preserves Y'.orientation e) (hf : Y.orientation.Preserves Y'.orientation f)
    (h : ∀ y, e y = f y) : Iso (A.map e he) (A.map f hf) :=
  Iso.ofEnd (Diffeomorph.refl (𝓡 4) A.carrier ∞) (Manifold.Orientation.Preserves.id _)
    fun t y => congrArg (fun z => A.endMap (t, z))
      (e.injective ((e.apply_symm_apply y).trans
        ((f.apply_symm_apply y).symm.trans (h (f.symm y)).symm)))

/-- Renaming by the identity changes nothing. -/
def mapReflIso (A : Filling Y) :
    Iso (A.map (Diffeomorph.refl (𝓡 3) Y.carrier ∞) (Manifold.Orientation.Preserves.id _)) A :=
  Iso.ofEnd (Diffeomorph.refl (𝓡 4) A.carrier ∞) (Manifold.Orientation.Preserves.id _)
    fun _ _ => rfl

/-- Renaming by the inverse changes the sign of the difference. -/
theorem delta_map_symm_eq_neg [Nonempty Y.carrier] (B : Filling Y)
    (f : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.carrier)
    (hf : Y.orientation.Preserves Y.orientation f) :
    B.delta (B.map f.symm hf.diffeomorph_symm) = -B.delta (B.map f hf) := by
  rw [← B.delta_symm (B.map f hf), ← delta_map B (B.map f.symm hf.diffeomorph_symm) f hf]
  refine delta_congr_right _ (((B.mapMapIso f.symm hf.diffeomorph_symm f hf).trans
    (B.mapCongrIso _ (Manifold.Orientation.Preserves.id _) fun y => ?_)).trans B.mapReflIso)
  exact f.apply_symm_apply y

end BordismPresentation.Signature.Filling

end
