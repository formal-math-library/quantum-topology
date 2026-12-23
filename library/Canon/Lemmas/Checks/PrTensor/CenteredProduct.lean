/-
Centered structures over a product of two braided tensor categories.
-/
import Canon.Lemmas.Checks.PrTensor.CentralFunctor
import Canon.PrTensor.CenteredStructure

/-!
# Centered structures over a Deligne–Kelly product

A centered bimodule category between `A`–`B`-central algebras identifies two actions of the
Deligne–Kelly product `Q` of `A` and of `B` with the reversed braiding. In
`PrTensor.CenteredStructure` the identification is given on pairs of objects. Here it is shown that
this is the same as giving it on all of `Q`.

## Main statements

* `Checks.CenteringOver`: centered structures over a braided tensor category `Q` that acts through
  two functors to Drinfeld centres.
* `Checks.CenteringOver.restrict`: the restriction of such a structure to pairs.
* `Checks.CenteringOver.restrict_bijective`: every centered structure on pairs is the restriction
  of exactly one over `Q`.
-/

open CategoryTheory MonoidalCategory PrTensor BraidedDualizability ProductExtension TensDual

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

namespace Checks

universe v u' u

section squares

variable {S T M : Type u'} [Category.{v} S] [MonoidalCategory S] [Category.{v} T]
  [MonoidalCategory T] [Category.{v} M] [MonoidalLeftAction S M] [MonoidalRightAction T M]
  [TensorCat.BimoduleCategory S T M]

open TensorCat.BimoduleCategory (middleAssocIso middleAssocIso_hom_naturality)

private theorem middle_left {c c' : S} (f : c ⟶ c') (m : M) (d : T) :
    (f ⊵ₗ (m ⊙ᵣ d)) ≫ (middleAssocIso c' m d).inv =
      (middleAssocIso c m d).inv ≫ ((f ⊵ₗ m) ⊵ᵣ d) := by
  have h := middleAssocIso_hom_naturality f (𝟙 m) (𝟙 d)
  simp only [MonoidalRightAction.actionHom_id, MonoidalLeftAction.actionHom_id,
    MonoidalRightAction.id_actionHomLeft] at h
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

private theorem middle_right (c : S) (m : M) {d d' : T} (g : d ⟶ d') :
    (c ⊴ₗ (m ⊴ᵣ g)) ≫ (middleAssocIso c m d').inv =
      (middleAssocIso c m d).inv ≫ ((c ⊙ₗ m) ⊴ᵣ g) := by
  have h := middleAssocIso_hom_naturality (𝟙 c) (𝟙 m) g
  simp only [MonoidalRightAction.id_actionHom, MonoidalLeftAction.id_actionHom,
    MonoidalLeftAction.actionHomRight_id] at h
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

private theorem left_square {x x' c : S} {y y' : T} {m : M} (f : x ⟶ x') (g : y ⟶ y')
    {b : x ⊗ c ⟶ c ⊗ x} {b' : x' ⊗ c ⟶ c ⊗ x'} (hb : f ▷ c ≫ b' = b ≫ c ◁ f)
    {e : x ⊙ₗ m ⟶ m ⊙ᵣ y} {e' : x' ⊙ₗ m ⟶ m ⊙ᵣ y'} (he : (f ⊵ₗ m) ≫ e' = e ≫ (m ⊴ᵣ g)) :
    (f ⊵ₗ (c ⊙ₗ m)) ≫ (αₗ x' c m).inv ≫ (b' ⊵ₗ m) ≫ (αₗ c x' m).hom ≫ (c ⊴ₗ e') ≫
        (middleAssocIso c m y').inv =
      ((αₗ x c m).inv ≫ (b ⊵ₗ m) ≫ (αₗ c x m).hom ≫ (c ⊴ₗ e) ≫ (middleAssocIso c m y).inv) ≫
        ((c ⊙ₗ m) ⊴ᵣ g) := by
  have h₁ : (f ⊵ₗ (c ⊙ₗ m)) ≫ (αₗ x' c m).inv = (αₗ x c m).inv ≫ ((f ▷ c) ⊵ₗ m) := by
    simp
  have h₂ : ((f ▷ c) ⊵ₗ m) ≫ (b' ⊵ₗ m) = (b ⊵ₗ m) ≫ ((c ◁ f) ⊵ₗ m) := by
    rw [← MonoidalLeftAction.comp_actionHomLeft, hb, MonoidalLeftAction.comp_actionHomLeft]
  have h₃ : ((c ◁ f) ⊵ₗ m) ≫ (αₗ c x' m).hom = (αₗ c x m).hom ≫ (c ⊴ₗ (f ⊵ₗ m)) := by
    simp
  have h₄ : (c ⊴ₗ (f ⊵ₗ m)) ≫ (c ⊴ₗ e') = (c ⊴ₗ e) ≫ (c ⊴ₗ (m ⊴ᵣ g)) := by
    rw [← MonoidalLeftAction.actionHomRight_comp, he, MonoidalLeftAction.actionHomRight_comp]
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₄, middle_right]
  simp only [Category.assoc]

private theorem right_square {x x' : S} {y y' d : T} {m : M} (f : x ⟶ x') (g : y ⟶ y')
    {b : y ⊗ d ⟶ d ⊗ y} {b' : y' ⊗ d ⟶ d ⊗ y'} (hb : g ▷ d ≫ b' = b ≫ d ◁ g)
    {e : x ⊙ₗ m ⟶ m ⊙ᵣ y} {e' : x' ⊙ₗ m ⟶ m ⊙ᵣ y'} (he : (f ⊵ₗ m) ≫ e' = e ≫ (m ⊴ᵣ g)) :
    (f ⊵ₗ (m ⊙ᵣ d)) ≫ (middleAssocIso x' m d).inv ≫ (e' ⊵ᵣ d) ≫ (αᵣ m y' d).inv ≫
        (m ⊴ᵣ b') ≫ (αᵣ m d y').hom =
      ((middleAssocIso x m d).inv ≫ (e ⊵ᵣ d) ≫ (αᵣ m y d).inv ≫ (m ⊴ᵣ b) ≫ (αᵣ m d y).hom) ≫
        ((m ⊙ᵣ d) ⊴ᵣ g) := by
  have h₁ : ((f ⊵ₗ m) ⊵ᵣ d) ≫ (e' ⊵ᵣ d) = (e ⊵ᵣ d) ≫ ((m ⊴ᵣ g) ⊵ᵣ d) := by
    rw [← MonoidalRightAction.comp_actionHomLeft, he, MonoidalRightAction.comp_actionHomLeft]
  have h₂ : ((m ⊴ᵣ g) ⊵ᵣ d) ≫ (αᵣ m y' d).inv = (αᵣ m y d).inv ≫ (m ⊴ᵣ (g ▷ d)) := by
    simp
  have h₃ : (m ⊴ᵣ (g ▷ d)) ≫ (m ⊴ᵣ b') = (m ⊴ᵣ b) ≫ (m ⊴ᵣ (d ◁ g)) := by
    rw [← MonoidalRightAction.actionHomRight_comp, hb, MonoidalRightAction.actionHomRight_comp]
  have h₄ : (m ⊴ᵣ (d ◁ g)) ≫ (αᵣ m d y').hom = (αᵣ m d y).hom ≫ ((m ⊙ᵣ d) ⊴ᵣ g) := by
    simp
  rw [← Category.assoc, middle_left, Category.assoc, reassoc_of% h₁, reassoc_of% h₂,
    reassoc_of% h₃, h₄]
  simp only [Category.assoc]

private theorem tensor_square {x x' z z' p p' : S} {y y' w w' r r' : T} {m : M} {f : x ⟶ x'}
    {f₂ : z ⟶ z'} {g : y ⟶ y'} {g₂ : w ⟶ w'} {F : p ⟶ p'} {R : r ⟶ r'} {d : p ⟶ x ⊗ z}
    {d' : p' ⟶ x' ⊗ z'} (hd : F ≫ d' = d ≫ (f ⊗ₘ f₂)) {u : y ⊗ w ⟶ r} {u' : y' ⊗ w' ⟶ r'}
    (hu : (g ⊗ₘ g₂) ≫ u' = u ≫ R) {e : x ⊙ₗ m ⟶ m ⊙ᵣ y} {e' : x' ⊙ₗ m ⟶ m ⊙ᵣ y'}
    (he : (f ⊵ₗ m) ≫ e' = e ≫ (m ⊴ᵣ g)) {e₂ : z ⊙ₗ m ⟶ m ⊙ᵣ w} {e₂' : z' ⊙ₗ m ⟶ m ⊙ᵣ w'}
    (he₂ : (f₂ ⊵ₗ m) ≫ e₂' = e₂ ≫ (m ⊴ᵣ g₂)) :
    (F ⊵ₗ m) ≫ (d' ⊵ₗ m) ≫ (αₗ x' z' m).hom ≫ (x' ⊴ₗ e₂') ≫ (middleAssocIso x' m w').inv ≫
        (e' ⊵ᵣ w') ≫ (αᵣ m y' w').inv ≫ (m ⊴ᵣ u') =
      ((d ⊵ₗ m) ≫ (αₗ x z m).hom ≫ (x ⊴ₗ e₂) ≫ (middleAssocIso x m w).inv ≫ (e ⊵ᵣ w) ≫
        (αᵣ m y w).inv ≫ (m ⊴ᵣ u)) ≫ (m ⊴ᵣ R) := by
  have h₁ : (F ⊵ₗ m) ≫ (d' ⊵ₗ m) = (d ⊵ₗ m) ≫ ((f ⊗ₘ f₂) ⊵ₗ m) := by
    rw [← MonoidalLeftAction.comp_actionHomLeft, hd, MonoidalLeftAction.comp_actionHomLeft]
  have h₂ : ((f ⊗ₘ f₂) ⊵ₗ m) ≫ (αₗ x' z' m).hom = (αₗ x z m).hom ≫ (f ⊙ₗₘ (f₂ ⊵ₗ m)) := by
    have h := MonoidalLeftAction.actionAssocIso_hom_naturality f f₂ (𝟙 m)
    rwa [MonoidalLeftAction.actionHom_id, MonoidalLeftAction.actionHom_id] at h
  have h₃ : (f ⊙ₗₘ (f₂ ⊵ₗ m)) ≫ (x' ⊴ₗ e₂') = (x ⊴ₗ e₂) ≫ (f ⊙ₗₘ (m ⊴ᵣ g₂)) := by
    rw [← MonoidalLeftAction.id_actionHom, ← MonoidalLeftAction.id_actionHom,
      ← MonoidalLeftAction.actionHom_comp, ← MonoidalLeftAction.actionHom_comp, he₂,
      Category.comp_id, Category.id_comp]
  have h₄ : (f ⊙ₗₘ (m ⊴ᵣ g₂)) ≫ (middleAssocIso x' m w').inv =
      (middleAssocIso x m w).inv ≫ ((f ⊵ₗ m) ⊙ᵣₘ g₂) := by
    have h := middleAssocIso_hom_naturality f (𝟙 m) g₂
    rw [MonoidalLeftAction.actionHom_id, MonoidalRightAction.id_actionHom] at h
    rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  have h₅ : ((f ⊵ₗ m) ⊙ᵣₘ g₂) ≫ (e' ⊵ᵣ w') = (e ⊵ᵣ w) ≫ ((m ⊴ᵣ g) ⊙ᵣₘ g₂) := by
    rw [← MonoidalRightAction.actionHom_id, ← MonoidalRightAction.actionHom_id,
      ← MonoidalRightAction.actionHom_comp, ← MonoidalRightAction.actionHom_comp, he,
      Category.comp_id, Category.id_comp]
  have h₆ : ((m ⊴ᵣ g) ⊙ᵣₘ g₂) ≫ (αᵣ m y' w').inv = (αᵣ m y w).inv ≫ (m ⊴ᵣ (g ⊗ₘ g₂)) := by
    have h := MonoidalRightAction.actionAssocIso_hom_naturality (𝟙 m) g g₂
    rw [MonoidalRightAction.id_actionHom, MonoidalRightAction.id_actionHom] at h
    rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  have h₇ : (m ⊴ᵣ (g ⊗ₘ g₂)) ≫ (m ⊴ᵣ u') = (m ⊴ᵣ u) ≫ (m ⊴ᵣ R) := by
    rw [← MonoidalRightAction.actionHomRight_comp, hu, MonoidalRightAction.actionHomRight_comp]
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₄, reassoc_of% h₅,
    reassoc_of% h₆, h₇]
  simp only [Category.assoc]

end squares

variable {k : Type u} [Field k] {A B Q : BrTensCat k} {S T : TensCat k}

/-- A centered structure on the bimodule category `M` for functors `G` and `G'` of a braided tensor
category `Q` to the Drinfeld centres of the two tensor categories acting: isomorphisms
`G (q) ⊙ₗ m ≅ m ⊙ᵣ G' (q)` for all objects `q` of `Q`, natural and compatible with the actions and
with the tensor product of `Q`. -/
@[ext]
structure CenteringOver (G : Q.carrier ⥤ Center S.carrier) [G.Monoidal]
    (G' : Q.carrier ⥤ Center T.carrier) [G'.Monoidal] (M : BimodCatB S T) where
  /-- The isomorphisms. -/
  centering (q : Q.carrier) (m : M.carrier) : (G.obj q).1 ⊙ₗ m ≅ m ⊙ᵣ (G'.obj q).1
  centering_naturality {q q' : Q.carrier} {m m' : M.carrier} (f : q ⟶ q') (g : m ⟶ m') :
    ((G.map f).f ⊙ₗₘ g) ≫ (centering q' m').hom = (centering q m).hom ≫ (g ⊙ᵣₘ (G'.map f).f)
  centering_left (q : Q.carrier) (c : S.carrier) (m : M.carrier) :
    (centering q (c ⊙ₗ m)).hom =
      (αₗ (G.obj q).1 c m).inv ≫ (((G.obj q).2.β c).hom ⊵ₗ m) ≫ (αₗ c (G.obj q).1 m).hom ≫
        (c ⊴ₗ (centering q m).hom) ≫
          (TensorCat.BimoduleCategory.middleAssocIso c m (G'.obj q).1).inv
  centering_right (q : Q.carrier) (m : M.carrier) (d : T.carrier) :
    (centering q (m ⊙ᵣ d)).hom =
      (TensorCat.BimoduleCategory.middleAssocIso (G.obj q).1 m d).inv ≫
        ((centering q m).hom ⊵ᵣ d) ≫ (αᵣ m (G'.obj q).1 d).inv ≫
          (m ⊴ᵣ ((G'.obj q).2.β d).hom) ≫ (αᵣ m d (G'.obj q).1).hom
  centering_tensor (q q' : Q.carrier) (m : M.carrier) :
    (centering (q ⊗ q') m).hom =
      ((δ G q q').f ⊵ₗ m) ≫ (αₗ (G.obj q).1 (G.obj q').1 m).hom ≫
        ((G.obj q).1 ⊴ₗ (centering q' m).hom) ≫
          (TensorCat.BimoduleCategory.middleAssocIso (G.obj q).1 m (G'.obj q').1).inv ≫
            ((centering q m).hom ⊵ᵣ (G'.obj q').1) ≫
              (αᵣ m (G'.obj q).1 (G'.obj q').1).inv ≫ (m ⊴ᵣ (μ G' q q').f)

namespace CenteringOver

variable (P : BrTensCat.Product A B.bop Q) {G : Q.carrier ⥤ Center S.carrier} [G.Braided]
  (hG : IsCocontinuousLinear k (G ⋙ Center.forget S.carrier))
  {G' : Q.carrier ⥤ Center T.carrier} [G'.Braided]
  (hG' : IsCocontinuousLinear k (G' ⋙ Center.forget T.carrier)) {M : BimodCatB S T}

omit [G.Braided] [G'.Braided] in
/-- A centered structure is natural in the object of `Q`. -/
theorem naturality_left [G.Monoidal] [G'.Monoidal] (η : CenteringOver G G' M) {q q' : Q.carrier}
    (f : q ⟶ q') (m : M.carrier) :
    ((G.map f).f ⊵ₗ m) ≫ (η.centering q' m).hom =
      (η.centering q m).hom ≫ (m ⊴ᵣ (G'.map f).f) := by
  have h := η.centering_naturality f (𝟙 m)
  rwa [MonoidalLeftAction.actionHom_id, MonoidalRightAction.id_actionHom] at h

omit [G.Braided] [G'.Braided] in
private theorem comp_seven {𝒞 : Type*} [Category* 𝒞] {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ : 𝒞}
    (u : X₀ ⟶ X₁) (f₁ : X₁ ⟶ X₂) (f₂ : X₂ ⟶ X₃) (f₃ : X₃ ⟶ X₄) (f₄ : X₄ ⟶ X₅) (f₅ : X₅ ⟶ X₆)
    (f₆ : X₆ ⟶ X₇) (f₇ : X₇ ⟶ X₈) (v : X₈ ⟶ X₉) {w : X₀ ⟶ X₂} (hw : w = u ≫ f₁) {z : X₇ ⟶ X₉}
    (hz : z = f₇ ≫ v) :
    u ≫ (f₁ ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ f₇) ≫ v = w ≫ f₂ ≫ f₃ ≫ f₄ ≫ f₅ ≫ f₆ ≫ z := by
  simp [hw, hz]

/-- The restriction of a centered structure to pairs. -/
noncomputable def restrict (η : CenteringOver G G' M) :
    CenteredStructure (centralAlgOfBraided P G hG) (centralAlgOfBraided P G' hG') M where
  centering p m := η.centering (P.functor.obj p) m
  centering_naturality f g := η.centering_naturality (P.functor.map f) g
  centering_left p c m := η.centering_left (P.functor.obj p) c m
  centering_right p m d := η.centering_right (P.functor.obj p) m d
  centering_tensor p q m := by
    have h := η.naturality_left (μ P.functor p q) m
    have h₁ := η.centering_tensor (P.functor.obj p) (P.functor.obj q) m
    have e : (η.centering (P.functor.obj (p ⊗ q)) m).hom =
        ((G.map (δ P.functor p q)).f ⊵ₗ m) ≫
          (η.centering (P.functor.obj p ⊗ P.functor.obj q) m).hom ≫
            (m ⊴ᵣ (G'.map (μ P.functor p q)).f) := by
      rw [← h, ← MonoidalLeftAction.comp_actionHomLeft_assoc]
      have : (G.map (δ P.functor p q)).f ≫ (G.map (μ P.functor p q)).f = 𝟙 _ := by
        rw [← Center.comp_f, ← Functor.map_comp, Functor.Monoidal.δ_μ,
          CategoryTheory.Functor.map_id, Center.id_f]
      rw [this, MonoidalLeftAction.id_actionHomLeft, Category.id_comp]
    refine (e.trans (congrArg (fun t => ((G.map (δ P.functor p q)).f ⊵ₗ m) ≫ t ≫
      (m ⊴ᵣ (G'.map (μ P.functor p q)).f)) h₁)).trans ?_
    have h₂ := MonoidalLeftAction.comp_actionHomLeft (G.map (δ P.functor p q)).f
      (δ G (P.functor.obj p) (P.functor.obj q)).f m
    have h₃ := MonoidalRightAction.actionHomRight_comp m
      (μ G' (P.functor.obj p) (P.functor.obj q)).f (G'.map (μ P.functor p q)).f
    exact comp_seven _ _ _ _ _ _ _ _ _ h₂ h₃

variable {P hG hG'} in
/-- Two natural families between cocontinuous linear functors agree when they do on pairs. -/
private theorem eq_of_pairs {H H' : Q.carrier ⥤ M.carrier} (hH : IsCocontinuousLinear k H)
    (hH' : IsCocontinuousLinear k H') {φ ψ : ∀ q, H.obj q ⟶ H'.obj q}
    (hφ : ∀ {q q' : Q.carrier} (f : q ⟶ q'), H.map f ≫ φ q' = φ q ≫ H'.map f)
    (hψ : ∀ {q q' : Q.carrier} (f : q ⟶ q'), H.map f ≫ ψ q' = ψ q ≫ H'.map f)
    (h : ∀ x, φ (P.functor.obj x) = ψ (P.functor.obj x)) (q : Q.carrier) : φ q = ψ q := by
  have := M.isLocallyPresentable
  let a : H ⟶ H' := { app := φ, naturality := fun _ _ f => hφ f }
  let b : H ⟶ H' := { app := ψ, naturality := fun _ _ f => hψ f }
  have e : a = b := (isCocontDense_brProduct P).natTrans_ext hH hH' h
  exact congrArg (fun t => t.app q) e

/-- The functor `q ↦ G (q) ⊙ₗ m`. -/
private def leftFunctor (G : Q.carrier ⥤ Center S.carrier) (m : M.carrier) :
    Q.carrier ⥤ M.carrier :=
  (G ⋙ Center.forget S.carrier) ⋙ (MonoidalLeftAction.curriedAction S.carrier M.carrier).flip.obj m

/-- The functor `q ↦ m ⊙ᵣ G' (q)`. -/
private def rightFunctor (G' : Q.carrier ⥤ Center T.carrier) (m : M.carrier) :
    Q.carrier ⥤ M.carrier :=
  (G' ⋙ Center.forget T.carrier) ⋙
    (MonoidalRightAction.curriedAction T.carrier M.carrier).flip.obj m

/-- A centered structure over the product is determined by its restriction to pairs. -/
theorem restrict_injective :
    Function.Injective (restrict P hG hG' : CenteringOver G G' M → _) := by
  intro η ξ h
  refine CenteringOver.ext (funext fun q => funext fun m => Iso.ext ?_)
  refine eq_of_pairs (P := P) (H := leftFunctor G m) (H' := rightFunctor G' m)
    (hG.comp k (M.leftAction_bilinear.2 m)) (hG'.comp k (M.rightAction_bilinear.2 m))
    (φ := fun q => (η.centering q m).hom) (ψ := fun q => (ξ.centering q m).hom)
    (fun f => η.naturality_left f m) (fun f => ξ.naturality_left f m) (fun x => ?_) q
  have h₁ := congrArg (fun t => (CenteredStructure.centering t x m).hom) h
  exact h₁

/-- A natural family on pairs extends to one over the whole product. -/
private theorem exists_extension
    (ξ : CenteredStructure (centralAlgOfBraided P G hG) (centralAlgOfBraided P G' hG') M) :
    ∃ η : ∀ (q : Q.carrier) (m : M.carrier), (G.obj q).1 ⊙ₗ m ≅ m ⊙ᵣ (G'.obj q).1,
      (∀ {q q' : Q.carrier} (f : q ⟶ q') (m : M.carrier),
        ((G.map f).f ⊵ₗ m) ≫ (η q' m).hom = (η q m).hom ≫ (m ⊴ᵣ (G'.map f).f)) ∧
      (∀ (q : Q.carrier) {m m' : M.carrier} (g : m ⟶ m'),
        ((G.obj q).1 ⊴ₗ g) ≫ (η q m').hom = (η q m).hom ≫ (g ⊵ᵣ (G'.obj q).1)) ∧
      ∀ x m, η (P.functor.obj x) m = ξ.centering x m := by
  have := M.isLocallyPresentable
  let H : Q.carrier ⥤ M.carrier ⥤ M.carrier :=
    (G ⋙ Center.forget S.carrier) ⋙ MonoidalLeftAction.curriedAction S.carrier M.carrier
  let H' : Q.carrier ⥤ M.carrier ⥤ M.carrier :=
    (G' ⋙ Center.forget T.carrier) ⋙ MonoidalRightAction.curriedAction T.carrier M.carrier
  have hH : IsCocontinuousBilinear k H :=
    ⟨fun q => M.leftAction_bilinear.1 _, fun m => hG.comp k (M.leftAction_bilinear.2 m)⟩
  have hH' : IsCocontinuousBilinear k H' :=
    ⟨fun q => M.rightAction_bilinear.1 _, fun m => hG'.comp k (M.rightAction_bilinear.2 m)⟩
  let θ (x : A.carrier × B.bop.carrier) (m : M.carrier) :
      (G.obj (P.functor.obj x)).1 ⊙ₗ m ≅ m ⊙ᵣ (G'.obj (P.functor.obj x)).1 := ξ.centering x m
  have hθ {x y : A.carrier × B.bop.carrier} {m m' : M.carrier} (f : x ⟶ y) (g : m ⟶ m') :
      ((G.map (P.functor.map f)).f ⊙ₗₘ g) ≫ (θ y m').hom =
        (θ x m).hom ≫ (g ⊙ᵣₘ (G'.map (P.functor.map f)).f) := ξ.centering_naturality f g
  obtain ⟨γ, hγ⟩ := (isCocontDense_brProduct P).exists_natIso₂ (isCocontDense_id (P₁ := M.carrier))
    hH hH' θ
    (fun f m => by
      have h := hθ f (𝟙 m)
      rwa [MonoidalLeftAction.actionHom_id, MonoidalRightAction.id_actionHom] at h)
    (fun x _ _ g => by
      have h := hθ (𝟙 x) g
      rwa [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id, Center.id_f, Center.id_f, MonoidalLeftAction.id_actionHom,
        MonoidalRightAction.actionHom_id] at h)
  refine ⟨fun q m => (γ.app q).app m, fun f m => ?_, fun q {m m'} g => ?_, fun x m => ?_⟩
  · exact congrArg (fun t => t.app m) (γ.hom.naturality f)
  · exact (γ.hom.app q).naturality g
  · exact Iso.ext (hγ x m)

/-- Every centered structure on pairs extends to the product. -/
theorem restrict_surjective :
    Function.Surjective (restrict P hG hG' : CenteringOver G G' M → _) := by
  intro ξ
  obtain ⟨η, h₁, h₂, h₃⟩ := exists_extension P hG hG' ξ
  have hl (m : M.carrier) : IsCocontinuousLinear k (leftFunctor G m) :=
    hG.comp k (M.leftAction_bilinear.2 m)
  have hr (m : M.carrier) : IsCocontinuousLinear k (rightFunctor G' m) :=
    hG'.comp k (M.rightAction_bilinear.2 m)
  have e₁ (c : S.carrier) (m : M.carrier) (q : Q.carrier) :
      (η q (c ⊙ₗ m)).hom = (αₗ (G.obj q).1 c m).inv ≫ (((G.obj q).2.β c).hom ⊵ₗ m) ≫
        (αₗ c (G.obj q).1 m).hom ≫ (c ⊴ₗ (η q m).hom) ≫
          (TensorCat.BimoduleCategory.middleAssocIso c m (G'.obj q).1).inv := by
    refine eq_of_pairs (P := P) (hl (c ⊙ₗ m)) (hr (c ⊙ₗ m))
      (φ := fun q => (η q (c ⊙ₗ m)).hom)
      (ψ := fun q => (αₗ (G.obj q).1 c m).inv ≫ (((G.obj q).2.β c).hom ⊵ₗ m) ≫
        (αₗ c (G.obj q).1 m).hom ≫ (c ⊴ₗ (η q m).hom) ≫
          (TensorCat.BimoduleCategory.middleAssocIso c m (G'.obj q).1).inv)
      (fun f => h₁ f (c ⊙ₗ m)) (fun f => left_square _ _ ((G.map f).comm c) (h₁ f m))
      (fun x => ?_) q
    dsimp only
    rw [h₃, h₃]
    exact ξ.centering_left x c m
  have e₂ (m : M.carrier) (d : T.carrier) (q : Q.carrier) :
      (η q (m ⊙ᵣ d)).hom = (TensorCat.BimoduleCategory.middleAssocIso (G.obj q).1 m d).inv ≫
        ((η q m).hom ⊵ᵣ d) ≫ (αᵣ m (G'.obj q).1 d).inv ≫ (m ⊴ᵣ ((G'.obj q).2.β d).hom) ≫
          (αᵣ m d (G'.obj q).1).hom := by
    refine eq_of_pairs (P := P) (hl (m ⊙ᵣ d)) (hr (m ⊙ᵣ d))
      (φ := fun q => (η q (m ⊙ᵣ d)).hom)
      (ψ := fun q => (TensorCat.BimoduleCategory.middleAssocIso (G.obj q).1 m d).inv ≫
        ((η q m).hom ⊵ᵣ d) ≫ (αᵣ m (G'.obj q).1 d).inv ≫ (m ⊴ᵣ ((G'.obj q).2.β d).hom) ≫
          (αᵣ m d (G'.obj q).1).hom)
      (fun f => h₁ f (m ⊙ᵣ d)) (fun f => right_square _ _ ((G'.map f).comm d) (h₁ f m))
      (fun x => ?_) q
    dsimp only
    rw [h₃, h₃]
    exact ξ.centering_right x m d
  let ψ (q q' : Q.carrier) (m : M.carrier) : (G.obj (q ⊗ q')).1 ⊙ₗ m ⟶ m ⊙ᵣ (G'.obj (q ⊗ q')).1 :=
    ((δ G q q').f ⊵ₗ m) ≫ (αₗ (G.obj q).1 (G.obj q').1 m).hom ≫
      ((G.obj q).1 ⊴ₗ (η q' m).hom) ≫
        (TensorCat.BimoduleCategory.middleAssocIso (G.obj q).1 m (G'.obj q').1).inv ≫
          ((η q m).hom ⊵ᵣ (G'.obj q').1) ≫
            (αᵣ m (G'.obj q).1 (G'.obj q').1).inv ≫ (m ⊴ᵣ (μ G' q q').f)
  have hQ := Q.isPrTensor.isCocontinuousBilinear_curriedTensor
  have hψ₁ {q r : Q.carrier} (f : q ⟶ r) (q' : Q.carrier) (m : M.carrier) :
      ((G.map (f ▷ q')).f ⊵ₗ m) ≫ ψ r q' m = ψ q q' m ≫ (m ⊴ᵣ (G'.map (f ▷ q')).f) := by
    refine tensor_square (f := (G.map f).f) (f₂ := 𝟙 (G.obj q').1) (g := (G'.map f).f)
      (g₂ := 𝟙 (G'.obj q').1) ?_ ?_ (h₁ f m) (by simp)
    · rw [tensorHom_id]
      exact congrArg Center.Hom.f (δ_natural_left G f q').symm
    · rw [tensorHom_id]
      exact congrArg Center.Hom.f (μ_natural_left G' f q')
  have hψ₂ (q : Q.carrier) {q' r : Q.carrier} (f : q' ⟶ r) (m : M.carrier) :
      ((G.map (q ◁ f)).f ⊵ₗ m) ≫ ψ q r m = ψ q q' m ≫ (m ⊴ᵣ (G'.map (q ◁ f)).f) := by
    refine tensor_square (f := 𝟙 (G.obj q).1) (f₂ := (G.map f).f) (g := 𝟙 (G'.obj q).1)
      (g₂ := (G'.map f).f) ?_ ?_ (by simp) (h₁ f m)
    · rw [id_tensorHom]
      exact congrArg Center.Hom.f (δ_natural_right G q f).symm
    · rw [id_tensorHom]
      exact congrArg Center.Hom.f (μ_natural_right G' q f)
  have e₃ (x y : A.carrier × B.bop.carrier) (m : M.carrier) :
      (η (P.functor.obj x ⊗ P.functor.obj y) m).hom = ψ (P.functor.obj x) (P.functor.obj y) m := by
    have h := h₁ (μ P.functor x y) m
    have i : (G'.map (μ P.functor x y)).f ≫ (G'.map (δ P.functor x y)).f = 𝟙 _ := by
      rw [← Center.comp_f, ← Functor.map_comp, Functor.Monoidal.μ_δ, CategoryTheory.Functor.map_id,
        Center.id_f]
    have i' : (G.map (μ P.functor x y)).f ≫ (G.map (δ P.functor x y)).f = 𝟙 _ := by
      rw [← Center.comp_f, ← Functor.map_comp, Functor.Monoidal.μ_δ, CategoryTheory.Functor.map_id,
        Center.id_f]
    have e : (η (P.functor.obj (x ⊗ y)) m).hom = ((G.map (δ P.functor x y)).f ⊵ₗ m) ≫
        ψ (P.functor.obj x) (P.functor.obj y) m ≫ (m ⊴ᵣ (G'.map (μ P.functor x y)).f) := by
      refine (congrArg Iso.hom (h₃ (x ⊗ y) m)).trans ((ξ.centering_tensor x y m).trans ?_)
      rw [← h₃, ← h₃]
      exact (comp_seven _ _ _ _ _ _ _ _ _
        (MonoidalLeftAction.comp_actionHomLeft (G.map (δ P.functor x y)).f
          (δ G (P.functor.obj x) (P.functor.obj y)).f m)
        (MonoidalRightAction.actionHomRight_comp m
          (μ G' (P.functor.obj x) (P.functor.obj y)).f (G'.map (μ P.functor x y)).f)).symm
    have j : (m ⊴ᵣ (G'.map (μ P.functor x y)).f) ≫ (m ⊴ᵣ (G'.map (δ P.functor x y)).f) = 𝟙 _ := by
      rw [← MonoidalRightAction.actionHomRight_comp, i, MonoidalRightAction.actionHomRight_id]
    rw [e, ← MonoidalLeftAction.comp_actionHomLeft_assoc, i', MonoidalLeftAction.id_actionHomLeft,
      Category.id_comp] at h
    have h' := congrArg (fun t => t ≫ (m ⊴ᵣ (G'.map (δ P.functor x y)).f)) h
    simp only [Category.assoc, j, Category.comp_id] at h'
    exact h'.symm
  have e₄ (q : Q.carrier) (y : A.carrier × B.bop.carrier) (m : M.carrier) :
      (η (q ⊗ P.functor.obj y) m).hom = ψ q (P.functor.obj y) m :=
    eq_of_pairs (P := P) ((hQ.2 (P.functor.obj y)).comp k (hl m))
      ((hQ.2 (P.functor.obj y)).comp k (hr m)) (φ := fun q => (η (q ⊗ P.functor.obj y) m).hom)
      (ψ := fun q => ψ q (P.functor.obj y) m) (fun f => h₁ (f ▷ P.functor.obj y) m)
      (fun f => hψ₁ f (P.functor.obj y) m) (fun x => e₃ x y m) q
  have e₅ (q q' : Q.carrier) (m : M.carrier) : (η (q ⊗ q') m).hom = ψ q q' m :=
    eq_of_pairs (P := P) ((hQ.1 q).comp k (hl m)) ((hQ.1 q).comp k (hr m))
      (φ := fun q' => (η (q ⊗ q') m).hom) (ψ := fun q' => ψ q q' m) (fun f => h₁ (q ◁ f) m)
      (fun f => hψ₂ q f m) (fun y => e₄ q y m) q'
  refine ⟨⟨η, fun {q q' m m'} f g => ?_, fun q c m => e₁ c m q, fun q m d => e₂ m d q, e₅⟩, ?_⟩
  · rw [MonoidalLeftAction.actionHom_def', MonoidalRightAction.actionHom_def, Category.assoc, h₁,
      reassoc_of% h₂]
  · obtain ⟨c, _, _, _, _⟩ := ξ
    have : (fun x m => η (P.functor.obj x) m) = c := funext fun x => funext fun m => h₃ x m
    subst this
    rfl

/-- Centered structures over the Deligne–Kelly product are the same as centered structures on
pairs of objects. -/
theorem restrict_bijective :
    Function.Bijective (restrict P hG hG' : CenteringOver G G' M → _) :=
  ⟨restrict_injective P hG hG', restrict_surjective P hG hG'⟩

end CenteringOver

end Checks
