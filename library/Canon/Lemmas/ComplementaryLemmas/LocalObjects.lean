import Mathlib.CategoryTheory.Localization.Adjunction
import Mathlib.CategoryTheory.Localization.LocalizerMorphism
import Mathlib.CategoryTheory.ObjectProperty.Local

/-!
# Local objects from homotopical functors

Let `G ⊣ F` be an adjunction between categories with weak equivalences, both functors keeping weak
equivalences. Then the values of `F` are local, in the localised category, for the maps that `G`
takes to weak equivalences. Likewise the values of a functor `T` that keeps weak equivalences are
local for the maps that `T` takes to weak equivalences, if there are natural maps `X → T X` that
are weak equivalences for the `X` of the form `T Y`.
-/

open CategoryTheory

namespace ComplementaryLemmas

/-- If `G ⊣ F` and both functors keep weak equivalences, then in the localised category `F Z` is
local for the maps that `G` takes to weak equivalences. -/
theorem isLocal_of_adjunction {C D : Type*} [Category* C] [Category* D] {G : C ⥤ D} {F : D ⥤ C}
    (adj : G ⊣ F) (W : MorphismProperty C) (W' : MorphismProperty D) (hG : W ≤ W'.inverseImage G)
    (hF : W' ≤ W.inverseImage F) (Z : D) :
    ((W'.inverseImage G).map W.Q).isLocal (W.Q.obj (F.obj Z)) := by
  let Φ : LocalizerMorphism W W' := ⟨G, hG⟩
  let Ψ : LocalizerMorphism W' W := ⟨F, hF⟩
  let G' := Φ.localizedFunctor W.Q W'.Q
  let F' := Ψ.localizedFunctor W'.Q W.Q
  let iG : G ⋙ W'.Q ≅ W.Q ⋙ G' := (Φ.catCommSq W.Q W'.Q).iso
  let iF : F ⋙ W.Q ≅ W'.Q ⋙ F' := (Ψ.catCommSq W'.Q W.Q).iso
  let _ : CatCommSq G W.Q W'.Q G' := ⟨iG⟩
  let _ : CatCommSq F W'.Q W.Q F' := ⟨iF⟩
  let adj' : G' ⊣ F' := adj.localization W.Q W W'.Q W' G' F'
  refine W'.inverseImage G |>.map W.Q |>.isLocal.prop_of_iso (iF.app Z).symm ?_
  rintro X Y f ⟨X', Y', g, hg, ⟨e⟩⟩
  have hf : IsIso (G'.map f) := by
    have h₁ : IsIso (W'.Q.map (G.map g)) := W'.Q_inverts _ hg
    have h₂ : IsIso (G'.map (W.Q.map g)) :=
      (NatIso.isIso_map_iff iG g).1 h₁
    exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (G'.mapArrow.mapIso e)).1 h₂
  have key : (fun h : Y ⟶ F'.obj (W'.Q.obj Z) => f ≫ h) =
      adj'.homEquiv _ _ ∘ (fun h => G'.map f ≫ h) ∘ (adj'.homEquiv _ _).symm := by
    funext h
    simp [Adjunction.homEquiv_naturality_left]
  show Function.Bijective fun h : Y ⟶ F'.obj (W'.Q.obj Z) => f ≫ h
  rw [key]
  exact (Equiv.bijective _).comp (((asIso (G'.map f)).homFromEquiv.symm.bijective).comp
    (Equiv.bijective _))

/-- Let `T` keep weak equivalences and let `η : X → T X` be natural and a weak equivalence for each
`X = T Y`. Then in the localised category `T Z` is local for the maps that `T` takes to weak
equivalences. -/
theorem isLocal_of_idempotent {C : Type*} [Category* C] {T : C ⥤ C} (η : 𝟭 C ⟶ T)
    (W : MorphismProperty C) (hT : W ≤ W.inverseImage T) (hη : ∀ X, W (η.app (T.obj X))) (Z : C) :
    ((W.inverseImage T).map W.Q).isLocal (W.Q.obj (T.obj Z)) := by
  let Φ : LocalizerMorphism W W := ⟨T, hT⟩
  let T' := Φ.localizedFunctor W.Q W.Q
  let i : T ⋙ W.Q ≅ W.Q ⋙ T' := (Φ.catCommSq W.Q W.Q).iso
  let η' : 𝟭 W.Localization ⟶ T' := Localization.liftNatTrans W.Q W W.Q (W.Q ⋙ T') _ _
    (Functor.whiskerRight η W.Q ≫ i.hom)
  have hη' : ∀ X, η'.app (W.Q.obj X) = W.Q.map (η.app X) ≫ i.hom.app X := fun X => by
    simp [η']
  have : IsIso (η'.app (W.Q.obj (T.obj Z))) := by
    have : IsIso (W.Q.map (η.app (T.obj Z))) := W.Q_inverts _ (hη Z)
    rw [hη']
    infer_instance
  rintro X Y f ⟨X', Y', g, hg, ⟨e⟩⟩
  have hf : IsIso (T'.map f) := by
    have h₁ : IsIso (W.Q.map (T.map g)) := W.Q_inverts _ hg
    have h₂ : IsIso (T'.map (W.Q.map g)) := (NatIso.isIso_map_iff i g).1 h₁
    exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff (T'.mapArrow.mapIso e)).1 h₂
  have n : ∀ {X Y : W.Localization} (f : X ⟶ Y), f ≫ η'.app Y = η'.app X ≫ T'.map f :=
    fun f => η'.naturality f
  constructor
  · intro a b hab
    have h : T'.map a = T'.map b := by
      rw [← cancel_epi (T'.map f), ← Functor.map_comp, ← Functor.map_comp]
      exact congrArg _ hab
    exact (cancel_mono (η'.app (W.Q.obj (T.obj Z)))).1 ((n a).trans (h ▸ (n b).symm))
  · intro g
    refine ⟨η'.app Y ≫ inv (T'.map f) ≫ T'.map g ≫ inv (η'.app (W.Q.obj (T.obj Z))), ?_⟩
    show f ≫ _ = g
    rw [← Category.assoc, n, Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc, ← n,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id]

end ComplementaryLemmas
