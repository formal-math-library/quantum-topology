import Canon.HigherCat.ComponentCategory
import Canon.HigherCat.HoCat.Sanity
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.HigherCat.ComponentCategory
import Canon.Lemmas.HigherCat.DiscreteNerveComplete
import Canon.Lemmas.HigherCat.MonoidNerveFibre

/-!
# Tests of the category of objects and path components of arrows

For a fold Segal space the morphisms are the path components of the homotopy fibres, and
levelwise weak equivalences give equivalences. At the level of chains of a preordered monoid
the category is the preorder of chains, so its morphisms have a direction.
-/

namespace HigherCat

universe u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace

namespace ComponentCategorySanity

variable {n : ℕ} {W V : NUpleSimplicialSpace.{u} (n + 1)}

/-- The morphisms from `f` to `g` are the path components of the homotopy fibre over `(f, g)`
of the space of arrows. -/
theorem nonempty_equiv_pathComponents (hW : IsNFoldSegal W) (f g : ComponentCat W) :
    Nonempty (SSet.π₀ (mapSpace W.zeroSlice (W.objZero f) (W.objZero g)) ≃ (f ⟶ g)) :=
  ⟨(Equiv.cast (congrArg SSet.π₀
    (homSpace_ofSimplicial_obj_zero W.zeroSlice (W.objZero f) (W.objZero g))).symm).trans
      (componentHomEquiv hW f g)⟩

/-- In a complete fold Segal space the morphisms of the homotopy category are the path
components of the spaces of arrows. -/
theorem nonempty_equiv_pathComponents_hoCat (hC : IsCompleteNFoldSegal W) (x y : W.Obj) :
    Nonempty (SSet.π₀ (mapSpace W.zeroSlice (W.objZero x) (W.objZero y)) ≃
      (hoCat.mk x ⟶ hoCat.mk y)) := by
  have iff := isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace hC x y)
  let c : Quot (IsEquivalentObj (W.homSpace x y)) →
      SSet.π₀ (mapSpace W.zeroSlice (W.objZero x) (W.objZero y)) :=
    Quot.lift (fun a => SSet.π₀.mk a) fun a b h => (iff a b).1 h
  have hc : Function.Bijective c := by
    refine ⟨?_, fun d => ?_⟩
    · rintro ⟨a⟩ ⟨b⟩ h
      exact Quot.sound ((iff a b).2 h)
    · obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective d
      exact ⟨Quot.mk _ a, rfl⟩
  exact ⟨(Equiv.ofBijective c hc).symm.trans
    (Equiv.ofBijective _ ((HoCatSanity.hoCat.classes_bijective_and_comp hC.1).1 x y))⟩

/-- For a complete fold Segal space the morphisms are those of the homotopy category, where
arrows are taken up to equivalence: paths and equivalences identify the same arrows there. -/
theorem nonempty_equiv_hoCat (hC : IsCompleteNFoldSegal W) (f g : ComponentCat W) :
    Nonempty ((f ⟶ g) ≃ (hoCat.mk (X := W) f ⟶ hoCat.mk (X := W) g)) :=
  (nonempty_equiv_pathComponents hC.1 f g).elim fun e =>
    (nonempty_equiv_pathComponents_hoCat hC f g).map fun e' => e.symm.trans e'

/-- For the nerve of a category the morphisms are those of the category. -/
theorem nonempty_equiv_nerve (C : Type u) [SmallCategory C] (x y : C)
    (f g : ComponentCat (discreteSpace.obj (nerve C))) (hf : f = nerveEquiv.symm x)
    (hg : g = nerveEquiv.symm y) : Nonempty ((f ⟶ g) ≃ (x ⟶ y)) := by
  subst hf hg
  let X : NUpleSimplicialSpace.{u} (0 + 1) := discreteSpace.obj (nerve C)
  obtain ⟨e⟩ := nonempty_equiv_pathComponents (W := X) (discreteSpace.isNFoldSegal_nerve C)
    (nerveEquiv.symm x) (nerveEquiv.symm y)
  have key := discreteSpace.π₀_mk_eq_iff (nerve C) (nerveEquiv.symm x) (nerveEquiv.symm y)
  let c : SSet.π₀ (mapSpace X.zeroSlice (X.objZero (nerveEquiv.symm x))
      (X.objZero (nerveEquiv.symm y))) → (x ⟶ y) :=
    SSet.π₀.lift (fun a => discreteSpace.nerveHomEquiv x y a) fun a b h =>
      congrArg nerve.homEquiv ((key a b).1 (SSet.π₀.sound h))
  have hc : Function.Bijective c := by
    refine ⟨fun p q h => ?_, fun f => ⟨SSet.π₀.mk ((discreteSpace.nerveHomEquiv x y).symm f),
      (discreteSpace.nerveHomEquiv x y).apply_symm_apply f⟩⟩
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective p
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective q
    exact (key a b).2 (nerve.homEquiv.injective h)
  exact ⟨e.symm.trans (Equiv.ofBijective c hc)⟩

/-- The objects are the objects of `W`. -/
theorem componentCat_eq : ComponentCat W = W.Obj := rfl

/-- The composite of the components of the two arrows of a witness is the component of its
composite arrow, first arrow first, and the identity is the component of the identity arrow. -/
theorem components_compose (hW : IsNFoldSegal W) (f g h : ComponentCat W)
    (t : ((ofSimplicial.obj W.zeroSlice).compSpace (W.objZero f) (W.objZero g)
      (W.objZero h)).Obj) :
    componentHomEquiv hW f g (SSet.π₀.mk (objMap ((ofSimplicial.obj W.zeroSlice).compFirst
        (W.objZero f) (W.objZero g) (W.objZero h)) t)) ≫
      componentHomEquiv hW g h (SSet.π₀.mk (objMap ((ofSimplicial.obj W.zeroSlice).compSecond
        (W.objZero f) (W.objZero g) (W.objZero h)) t)) =
      componentHomEquiv hW f h (SSet.π₀.mk (objMap ((ofSimplicial.obj W.zeroSlice).compComposite
        (W.objZero f) (W.objZero g) (W.objZero h)) t)) ∧
    componentHomEquiv hW f f (SSet.π₀.mk
      ((ofSimplicial.obj W.zeroSlice).idHom (W.objZero f))) = 𝟙 f :=
  ⟨InducedCategory.hom_ext (hoCat.homMk_comp t), InducedCategory.hom_ext (hoCat.homMk_idHom _)⟩

/-- A levelwise weak equivalence gives an equivalence of categories. -/
theorem isEquivalence_of_levelwise (hW : IsNFoldSegal W) (hV : IsNFoldSegal V) (φ : W ⟶ V)
    (h : ∀ k, IsWeakEquivalence (φ.app k)) : (componentMap φ).IsEquivalence :=
  isEquivalence_componentMap hW hV φ h

/-- At the level of chains of the double nerve of a preordered monoid there is at most one
morphism, and one exactly from a smaller chain to a larger one. -/
theorem hom_chains {M : Type u} [Monoid M] [Preorder M] [MulLeftMono M] [MulRightMono M] {m : ℕ}
    (f g : ComponentCat ((monoidFibre.space M).curry _⦋m⦌)) :
    Subsingleton (f ⟶ g) ∧
      (Nonempty (f ⟶ g) ↔ orderNerve.pt (P := MonoidChain M m) f ≤ orderNerve.pt g) :=
  monoidFibre.hom_level monoidFibre.isNFoldSegal_space f g

/-- For the ordered natural numbers there is a morphism from `0` to `1` and none back, so the
category is not a groupoid and is not the opposite one. -/
theorem hom_zero_one :
    ∀ f g : ComponentCat (NUpleSimplicialSpace.curry (n := 1)
        (monoidNerveSet (Multiplicative ℕ) ⋙ discrete) _⦋1⦌),
      (orderNerve.pt (P := MonoidChain (Multiplicative ℕ) 1) f).1 0 1 = Multiplicative.ofAdd 0 →
      (orderNerve.pt (P := MonoidChain (Multiplicative ℕ) 1) g).1 0 1 = Multiplicative.ofAdd 1 →
        Nonempty (f ⟶ g) ∧ IsEmpty (g ⟶ f) := by
  intro f g hf hg
  refine ⟨(hom_chains f g).2.2 ?_, ⟨fun u => ?_⟩⟩
  · exact (MonoidChain.le_iff_one (M := Multiplicative ℕ) _ _).2
      (hf.le.trans ((Multiplicative.ofAdd_le.2 (Nat.zero_le 1)).trans hg.ge))
  · have h :=
      (MonoidChain.le_iff_one (M := Multiplicative ℕ) _ _).1 ((hom_chains g f).2.1 ⟨u⟩)
    exact absurd (Multiplicative.ofAdd_le.1 (hg.ge.trans (h.trans hf.le))) (by decide)

/-- Both natural numbers occur. -/
theorem exists_objects_zero_one (a : ℕ) :
    ∃ f : ComponentCat ((monoidFibre.space (Multiplicative ℕ)).curry _⦋1⦌),
      (orderNerve.pt (P := MonoidChain (Multiplicative ℕ) 1) f).1 0 1 = Multiplicative.ofAdd a :=
  ⟨OrderHom.const _ (MonoidChain.ofList [Multiplicative.ofAdd a] 1),
    MonoidChain.ofList_one_entry _⟩

end ComponentCategorySanity

end HigherCat
