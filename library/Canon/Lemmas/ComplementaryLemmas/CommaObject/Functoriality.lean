/-
The maps of comma objects given by maps of diagrams, and their composites.
-/
import Canon.Published2.InfinityCat.CommaObject

/-!
# Functoriality of comma objects

A map of diagrams `E ⟶ B ⟵ F` gives a map of comma objects, `Published2.CommaObject.map`. It acts
on the arrows of `B` and on the two sources, and it respects identities and composites.

## Main results

* `ComplementaryLemmas.CommaObject.map_toArrow`, `ComplementaryLemmas.CommaObject.map_toProd`,
  `ComplementaryLemmas.CommaObject.map_source`: the action.
* `ComplementaryLemmas.CommaObject.map_id`, `ComplementaryLemmas.CommaObject.map_comp`: functoriality.
* `ComplementaryLemmas.CommaObject.isIso_map`: isomorphic diagrams have isomorphic comma objects.
-/

universe u

open CategoryTheory Limits Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  SSet Published2

namespace ComplementaryLemmas.CommaObject

variable {E F B E' F' B' E'' F'' B'' : SSet.{u}} {p : E ⟶ B} {q : F ⟶ B} {p' : E' ⟶ B'}
  {q' : F' ⟶ B'} {p'' : E'' ⟶ B''} {q'' : F'' ⟶ B''} (e : E ⟶ E') (f : F ⟶ F') (b : B ⟶ B')
  (he : e ≫ p' = p ≫ b) (hf : f ≫ q' = q ≫ b)

/-- The map of comma objects given by a map of diagrams acts on arrows through the bases. -/
theorem map_toArrow : CommaObject.map e f b he hf ≫ comma.toArrow p' q' =
    comma.toArrow p q ≫ eHomWhiskerLeft SSet Δ[1] b :=
  pullback.lift_fst _ _ _

/-- The map of comma objects given by a map of diagrams acts on the two sources. -/
theorem map_toProd : CommaObject.map e f b he hf ≫ comma.toProd p' q' =
    comma.toProd p q ≫ (e ⊗ₘ f) :=
  pullback.lift_snd _ _ _

/-- The map of comma objects given by a map of diagrams acts on the first source. -/
theorem map_source : CommaObject.map e f b he hf ≫ CommaObject.source p' q' =
    CommaObject.source p q ≫ e :=
  (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ fst E' F') (map_toProd e f b he hf)).trans <|
    (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (tensorHom_fst e f)).trans
      (Category.assoc _ _ _).symm

/-- The identity of a diagram gives the identity of its comma object. -/
theorem map_id {e : E ⟶ E} {f : F ⟶ F} {b : B ⟶ B} (he : e = 𝟙 E) (hf : f = 𝟙 F) (hb : b = 𝟙 B)
    (h : e ≫ p = p ≫ b) (h' : f ≫ q = q ≫ b) : CommaObject.map e f b h h' = 𝟙 _ := by
  subst he hf hb
  exact pullback.hom_ext
    ((map_toArrow _ _ _ _ _).trans <| (congrArg _ (eHomWhiskerLeft_id SSet _ _)).trans <|
      (Category.comp_id _).trans (Category.id_comp _).symm)
    ((map_toProd _ _ _ _ _).trans <| (congrArg _ (id_tensorHom_id _ _)).trans <|
      (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Composite maps of diagrams give composite maps of comma objects. -/
theorem map_comp (e' : E' ⟶ E'') (f' : F' ⟶ F'') (b' : B' ⟶ B'') (he' : e' ≫ p'' = p' ≫ b')
    (hf' : f' ≫ q'' = q' ≫ b') {e₂ : E ⟶ E''} {f₂ : F ⟶ F''} {b₂ : B ⟶ B''} (h₁ : e₂ = e ≫ e')
    (h₂ : f₂ = f ≫ f') (h₃ : b₂ = b ≫ b') (h : e₂ ≫ p'' = p ≫ b₂) (h' : f₂ ≫ q'' = q ≫ b₂) :
    CommaObject.map e₂ f₂ b₂ h h' =
      CommaObject.map e f b he hf ≫ CommaObject.map e' f' b' he' hf' := by
  subst h₁ h₂ h₃
  refine pullback.hom_ext ?_ ?_
  · refine (map_toArrow _ _ _ _ _).trans ?_
    rw [eHomWhiskerLeft_comp, ← Category.assoc, ← map_toArrow e f b he hf, Category.assoc]
    exact (congrArg (_ ≫ ·) (map_toArrow e' f' b' he' hf')).symm.trans (Category.assoc _ _ _).symm
  · refine (map_toProd _ _ _ _ _).trans ?_
    rw [← tensorHom_comp_tensorHom, ← Category.assoc, ← map_toProd e f b he hf, Category.assoc]
    exact (congrArg (_ ≫ ·) (map_toProd e' f' b' he' hf')).symm.trans (Category.assoc _ _ _).symm

/-- Isomorphic diagrams have isomorphic comma objects. -/
theorem isIso_map [IsIso e] [IsIso f] [IsIso b] : IsIso (CommaObject.map e f b he hf) :=
  ⟨CommaObject.map (inv e) (inv f) (inv b) (by simp [he]) (by simp [hf]),
    (map_comp _ _ _ _ _ _ _ _ _ _ (IsIso.hom_inv_id e).symm (IsIso.hom_inv_id f).symm
      (IsIso.hom_inv_id b).symm (by simp) (by simp)).symm.trans (map_id rfl rfl rfl _ _),
    (map_comp _ _ _ _ _ _ _ _ _ _ (IsIso.inv_hom_id e).symm (IsIso.inv_hom_id f).symm
      (IsIso.inv_hom_id b).symm (by simp) (by simp)).symm.trans (map_id rfl rfl rfl _ _)⟩

end ComplementaryLemmas.CommaObject
