import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.LayerMap
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Circles
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.ClosedSentences

/-!
# Circles at the head

An inserting layer followed by a removing one, at the empty list, names a circle; some of them in
a row name a power of it. A map of layers takes these paths to those of the images of the layers.

## Main definitions

* `CobordismLow.headCircles`, `CobordismLow.headCirclesIso`: circles at the head.
* `CobordismLow.circleEnd`: an automorphism of a path of circles acting as a given one of the
  power.

## Main results

* `CobordismLow.LayerMap.pathIso_headCircles`.
-/

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory Canon.SymmetricMonoidalComputad

universe w v u t

variable {O : Type t} {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {obj : O → M} {a b : O} {G G' : List O → List O → Type t}
  {hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}
  {hom' : ∀ {L L' : List O}, G' L L' → (nest obj L ⟶ nest obj L')}
  {e : tensorObj (obj a) (obj b) ⟶ unit} {c : unit ⟶ tensorObj (obj a) (obj b)}

/-- Some circles of an inserting and a removing layer. -/
@[reducible]
def headCircles (rem : ∀ L, G (a :: b :: L) L) (ins : ∀ L, G L (a :: b :: L)) :
    ℕ → Layers G ([] : List O) []
  | 0 => .nil []
  | k + 1 => (headCircles rem ins k).append (.cons (.of (ins [])) (.single (.of (rem []))))

variable {rem : ∀ L, G (a :: b :: L) L} {ins : ∀ L, G L (a :: b :: L)}

/-- An inserting and a removing layer at the empty list name the circle. -/
def headCircleCell (ε : ∀ L, hom (rem L) ≅ evHead e (nest obj L))
    (η : ∀ L, hom (ins L) ≅ coevHead c (nest obj L)) :
    (Layers.cons (.of (ins [])) (.single (.of (rem [])))).eval obj hom ≅ c ≫ e :=
  whiskerRightIso (η []) _ ≪≫ whiskerLeftIso _ (whiskerRightIso (ε []) _) ≪≫ circleCell obj e c

/-- The path of some circles names their power. -/
def headCirclesIso (ε : ∀ L, hom (rem L) ≅ evHead e (nest obj L))
    (η : ∀ L, hom (ins L) ≅ coevHead c (nest obj L)) :
    ∀ k : ℕ, (headCircles rem ins k).eval obj hom ≅ endoPow (c ≫ e) k
  | 0 => Iso.refl _
  | k + 1 => (headCircles rem ins k).evalAppend obj hom _ ≪≫
      whiskerRightIso (headCirclesIso ε η k) _ ≪≫ whiskerLeftIso _ (headCircleCell ε η)

/-- An automorphism of the power as one of the path of circles. -/
@[reducible]
def circleEnd (ε : ∀ L, hom (rem L) ≅ evHead e (nest obj L))
    (η : ∀ L, hom (ins L) ≅ coevHead c (nest obj L)) (k : ℕ)
    (σ : endoPow (c ≫ e) k ≅ endoPow (c ≫ e) k) :
    (headCircles rem ins k).eval obj hom ≅ (headCircles rem ins k).eval obj hom :=
  headCirclesIso ε η k ≪≫ σ ≪≫ (headCirclesIso ε η k).symm

namespace LayerMap

variable (Φ : LayerMap hom hom')

/-- The image of circles is made of the images of their layers. -/
theorem path_headCircles : ∀ k : ℕ, Φ.path (headCircles rem ins k) =
    headCircles (fun L => Φ.map (rem L)) (fun L => Φ.map (ins L)) k
  | 0 => rfl
  | k + 1 => (Φ.path_append _ _).trans
      (congrArg (fun p => Layers.append p (Layers.cons (Layer.of (Φ.map (ins [])))
        (Layers.single (Layer.of (Φ.map (rem [])))))) (path_headCircles k))

/-- The image of one circle names the same circle. -/
theorem pathIso_headCircle (ε : ∀ L, hom (rem L) ≅ evHead e (nest obj L))
    (η : ∀ L, hom (ins L) ≅ coevHead c (nest obj L)) :
    Φ.pathIso (Layers.cons (.of (ins [])) (.single (.of (rem [])))) ≪≫ headCircleCell ε η =
      headCircleCell (rem := fun L => Φ.map (rem L)) (ins := fun L => Φ.map (ins L))
        (fun L => Φ.iso (rem L) ≪≫ ε L) (fun L => Φ.iso (ins L) ≪≫ η L) := by
  have key : ∀ {B : Type u} [Bicategory.{w, v} B] {x y : B} {A A' A'' : x ⟶ y}
      {R R' R'' : y ⟶ x} {X : x ⟶ x} (γ : A ≅ A') (δ : R ≅ R') (η' : A' ≅ A'') (ε' : R' ≅ R'')
      (C : A'' ≫ R'' ≫ 𝟙 x ≅ X),
      (whiskerRightIso γ (R ≫ 𝟙 x) ≪≫
            whiskerLeftIso A' (whiskerRightIso δ (𝟙 x) ≪≫ whiskerLeftIso R' (Iso.refl (𝟙 x)))) ≪≫
          (whiskerRightIso η' (R' ≫ 𝟙 x) ≪≫ whiskerLeftIso A'' (whiskerRightIso ε' (𝟙 x)) ≪≫ C) =
        whiskerRightIso (γ ≪≫ η') (R ≫ 𝟙 x) ≪≫
          whiskerLeftIso A'' (whiskerRightIso (δ ≪≫ ε') (𝟙 x)) ≪≫ C := by
    intro B _ x y A A' A'' R R' R'' X γ δ η' ε' C
    ext
    simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom,
      Bicategory.whiskerLeft_id, Category.comp_id, comp_whiskerRight, Bicategory.whiskerLeft_comp,
      Category.assoc, whisker_exchange_assoc]
  exact key _ _ _ _ (circleCell obj e c)

/-- The image of a path of circles names the same power. -/
theorem pathIso_headCircles (ε : ∀ L, hom (rem L) ≅ evHead e (nest obj L))
    (η : ∀ L, hom (ins L) ≅ coevHead c (nest obj L)) : ∀ k : ℕ,
    Φ.pathIso (headCircles rem ins k) ≪≫ headCirclesIso ε η k =
      eqToIso (congrArg (Layers.eval obj hom') (Φ.path_headCircles k)) ≪≫
        headCirclesIso (fun L => Φ.iso (rem L) ≪≫ ε L) (fun L => Φ.iso (ins L) ≪≫ η L) k
  | 0 => by ext; simp [headCirclesIso, pathIso]
  | k + 1 => by
    have key : ∀ {p : Layers G [] []} {q : Layers G' [] []} {F E : nest obj [] ⟶ nest obj []}
        {r : Layers G [] []} (h : Φ.path p = q) (i : p.eval obj hom ≅ E)
        (j : q.eval obj hom' ≅ E) (C : r.eval obj hom ≅ F),
        Φ.pathIso p ≪≫ i = eqToIso (congrArg (Layers.eval obj hom') h) ≪≫ j →
        Φ.pathIso (p.append r) ≪≫
            (p.evalAppend obj hom r ≪≫ whiskerRightIso i _ ≪≫ whiskerLeftIso _ C) =
          eqToIso (congrArg (Layers.eval obj hom')
            ((Φ.path_append p r).trans (congrArg (fun x => Layers.append x (Φ.path r)) h))) ≪≫
            (q.evalAppend obj hom' (Φ.path r) ≪≫ whiskerRightIso j _ ≪≫
              whiskerLeftIso _ (Φ.pathIso r ≪≫ C)) := by
      intro p q F E r h i j C hij
      subst h
      obtain rfl : j = Φ.pathIso p ≪≫ i := by rw [hij]; ext; simp
      rw [pathIso_append]
      ext
      simp [whisker_exchange_assoc]
    have h := key (Φ.path_headCircles k) (headCirclesIso ε η k) _ (headCircleCell ε η)
      (pathIso_headCircles ε η k)
    rw [pathIso_headCircle] at h
    exact h

end LayerMap

end CobordismLow
