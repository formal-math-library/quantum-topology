import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.HeadRemoval
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Normal.Exchanges

/-!
# Changing the layers of paths

A map of layers keeps the 1-morphisms up to invertible 2-cells.  It maps paths, and a congruence
of cells of the paths of the target pulls back to a congruence, with the moves of exchanges and
the interchanges of inserted and removed pairs.

## Main definitions

* `CobordismLow.LayerMap`, with `path`, `pathIso` and `pullback`.

## Main results

* `CobordismLow.LayerMap.isLayerCongruence_pullback`, `pullback_slide`, `pullback_involution`,
  `pullback_braid`, `pullback_insertInterchange`, `pullback_removeInterchange`.
-/

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory Canon.SymmetricMonoidalComputad

universe w v u t

variable {O : Type t} {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {obj : O → M} {G₁ G₂ : List O → List O → Type t}

/-- A map of layers which keeps their 1-morphisms up to invertible 2-cells. -/
structure LayerMap (hom₁ : ∀ {L L' : List O}, G₁ L L' → (nest obj L ⟶ nest obj L'))
    (hom₂ : ∀ {L L' : List O}, G₂ L L' → (nest obj L ⟶ nest obj L')) where
  /-- The image of a layer. -/
  map {L L' : List O} (f : G₁ L L') : G₂ L L'
  /-- The image names the same 1-morphism. -/
  iso {L L' : List O} (f : G₁ L L') : hom₂ (map f) ≅ hom₁ f

/-- Changes of a first factor and of the two parts of the rest, regrouped. -/
theorem cons_comparison {B : Type u} [Bicategory.{w, v} B] {x y z r : B} {F F' : x ⟶ y}
    {X X' Y : y ⟶ r} {P P' : y ⟶ z} {Q Q' : z ⟶ r} (γ : F ≅ F') (E : X ≅ X') (A : X' ≅ P ≫ Q)
    (π : P ≅ P') (κ : Q ≅ Q') (C : Y ≅ P' ≫ Q') :
    (whiskerRightIso γ X ≪≫ whiskerLeftIso F'
        (E ≪≫ A ≪≫ whiskerRightIso π Q ≪≫ whiskerLeftIso P' κ ≪≫ C.symm)).hom =
      F ◁ E.hom ≫ ((whiskerLeftIso F A ≪≫ (α_ _ _ _).symm) ≪≫
        whiskerRightIso (whiskerRightIso γ P ≪≫ whiskerLeftIso F' π) Q ≪≫
          whiskerLeftIso (F' ≫ P') κ ≪≫ (whiskerLeftIso F' C ≪≫ (α_ _ _ _).symm).symm).hom := by
  simp
  rw [← whisker_exchange_assoc, ← whisker_exchange_assoc]
  simp

/-- A square between paths of two layers, with its four sides changed. -/
theorem square_comparison {B : Type u} [Bicategory.{w, v} B] {x x' y y' : B} {u₁ u₂ : x ⟶ y}
    {v₁ v₂ : x' ⟶ y'} {f₁ f₂ : x ⟶ x'} {g₁ g₂ : y ⟶ y'} (U : u₂ ≅ u₁) (V : v₂ ≅ v₁)
    (F : f₂ ≅ f₁) (G : g₂ ≅ g₁) {N₁ : BicatSquare u₁ v₁ f₁ g₁} {N₂ : BicatSquare u₂ v₂ f₂ g₂}
    (h : F.hom ▷ v₂ ≫ f₁ ◁ V.hom ≫ N₁.hom = N₂.hom ≫ U.hom ▷ g₂ ≫ u₁ ◁ G.hom) :
    (whiskerRightIso F _ ≪≫ whiskerLeftIso f₁ (whiskerRightIso V (𝟙 y') ≪≫
          whiskerLeftIso v₁ (Iso.refl _))) ≪≫
        (whiskerLeftIso f₁ (ρ_ v₁) ≪≫ N₁ ≪≫ whiskerLeftIso u₁ (ρ_ g₁).symm) ≪≫
        (whiskerRightIso U _ ≪≫ whiskerLeftIso u₁ (whiskerRightIso G (𝟙 y') ≪≫
          whiskerLeftIso g₁ (Iso.refl _))).symm =
      whiskerLeftIso f₂ (ρ_ v₂) ≪≫ N₂ ≪≫ whiskerLeftIso u₂ (ρ_ g₂).symm := by
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv]
  calc
    _ = 𝟙 _ ⊗≫ (F.hom ▷ v₂ ≫ f₁ ◁ V.hom ≫ N₁.hom) ⊗≫ u₁ ◁ G.inv ⊗≫
          U.inv ▷ g₂ ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ N₂.hom ⊗≫ U.hom ▷ g₂ ⊗≫ u₁ ◁ (G.hom ≫ G.inv) ⊗≫ U.inv ▷ g₂ ⊗≫ 𝟙 _ := by
      rw [h]; bicategory
    _ = 𝟙 _ ⊗≫ N₂.hom ⊗≫ (U.hom ≫ U.inv) ▷ g₂ ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

namespace LayerMap

variable {hom₁ : ∀ {L L' : List O}, G₁ L L' → (nest obj L ⟶ nest obj L')}
  {hom₂ : ∀ {L L' : List O}, G₂ L L' → (nest obj L ⟶ nest obj L')}
  (Φ : LayerMap hom₁ hom₂)

/-- The image of a layer behind letters. -/
@[reducible]
def layer : ∀ {L L' : List O}, Layer G₁ L L' → Layer G₂ L L'
  | _, _, .swap x y L => .swap x y L
  | _, _, .of f => .of (Φ.map f)
  | _, _, .cons x f => .cons x (layer f)

/-- The image of a layer behind letters names the same 1-morphism. -/
def layerIso : ∀ {L L' : List O} (f : Layer G₁ L L'),
    (Φ.layer f).eval obj hom₂ ≅ f.eval obj hom₁
  | _, _, .swap _ _ _ => Iso.refl _
  | _, _, .of f => Φ.iso f
  | _, _, .cons _ f => tensorIso (Iso.refl _) (layerIso f)

/-- The image of a path. -/
@[reducible]
def path : ∀ {L L' : List O}, Layers G₁ L L' → Layers G₂ L L'
  | _, _, .nil L => .nil L
  | _, _, .cons f p => .cons (Φ.layer f) (path p)

/-- The image of a path names the same 1-morphism. -/
def pathIso : ∀ {L L' : List O} (p : Layers G₁ L L'),
    (Φ.path p).eval obj hom₂ ≅ p.eval obj hom₁
  | _, _, .nil _ => Iso.refl _
  | _, _, .cons f p => whiskerRightIso (Φ.layerIso f) _ ≪≫ whiskerLeftIso _ (pathIso p)

/-- The image of a composite path. -/
theorem path_append : ∀ {L L' L'' : List O} (p : Layers G₁ L L') (q : Layers G₁ L' L''),
    Φ.path (p.append q) = (Φ.path p).append (Φ.path q)
  | _, _, _, .nil _, _ => rfl
  | _, _, _, .cons f p, q => congrArg (Layers.cons (Φ.layer f)) (path_append p q)

/-- The image of a path with a letter in front. -/
theorem path_lift (x : O) : ∀ {L L' : List O} (p : Layers G₁ L L'),
    Φ.path (p.lift x) = (Φ.path p).lift x
  | _, _, .nil _ => rfl
  | _, _, .cons f p => congrArg (Layers.cons (.cons x (Φ.layer f))) (path_lift x p)

/-- The comparison of a composite path is composed of those of the two paths. -/
theorem pathIso_append : ∀ {L L' L'' : List O} (p : Layers G₁ L L') (q : Layers G₁ L' L''),
    Φ.pathIso (p.append q) =
      eqToIso (congrArg (Layers.eval obj hom₂) (Φ.path_append p q)) ≪≫
        (Φ.path p).evalAppend obj hom₂ (Φ.path q) ≪≫ whiskerRightIso (Φ.pathIso p) _ ≪≫
          whiskerLeftIso _ (Φ.pathIso q) ≪≫ (p.evalAppend obj hom₁ q).symm
  | _, _, _, .nil _, q => by
    ext
    simp [pathIso, Layers.evalAppend]
  | _, _, _, .cons f p, q => by
    refine Iso.ext ?_
    have k := cons_comparison (Φ.layerIso f)
      (eqToIso (congrArg (Layers.eval obj hom₂) (Φ.path_append p q)))
      ((Φ.path p).evalAppend obj hom₂ (Φ.path q)) (Φ.pathIso p) (Φ.pathIso q)
      (p.evalAppend obj hom₁ q)
    rw [← pathIso_append p q] at k
    refine k.trans ?_
    simp only [eqToIso.hom]
    rw [← Layers.eqToHom_cons (Φ.layer f) (Φ.path_append p q)]
    rfl

/-- The comparison of a path with a letter in front is that of the path, tensored. -/
theorem pathIso_lift (x : O) : ∀ {L L' : List O} (p : Layers G₁ L L'),
    Φ.pathIso (p.lift x) =
      eqToIso (congrArg (Layers.eval obj hom₂) (Φ.path_lift x p)) ≪≫
        (Φ.path p).evalLift obj hom₂ x ≪≫ tensorIso (Iso.refl _) (Φ.pathIso p) ≪≫
          (p.evalLift obj hom₁ x).symm
  | _, _, .nil _ => by
    ext
    simp [pathIso, Layers.evalLift]
    erw [tensor.map₂_id]
    simp
  | _, _, .cons f p => by
    have hk := SymmetricMonoidalBicategoryData.tensor_conj (obj x) (p.evalLift obj hom₁ x)
      (Φ.layerIso f) (Φ.pathIso p)
    have key : ∀ E : (Φ.path (p.lift x)).eval obj hom₂ ≅ ((Φ.path p).lift x).eval obj hom₂,
        Φ.pathIso (p.lift x) = E ≪≫ (Φ.path p).evalLift obj hom₂ x ≪≫
          tensorIso (Iso.refl _) (Φ.pathIso p) ≪≫ (p.evalLift obj hom₁ x).symm →
        (Φ.pathIso ((Layers.cons f p).lift x)).hom =
          (Layer.cons x (Φ.layer f)).eval obj hom₂ ◁ E.hom ≫
            ((Layers.cons (Φ.layer f) (Φ.path p)).evalLift obj hom₂ x ≪≫
              tensorIso (Iso.refl _) (Φ.pathIso (.cons f p)) ≪≫
                ((Layers.cons f p).evalLift obj hom₁ x).symm).hom := by
      intro E hE
      simp only [pathIso, layerIso, hE, Layers.evalLift, Iso.trans_hom, whiskerRightIso_hom,
        whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Iso.symm_hom,
        Iso.trans_inv, whiskerLeftIso_inv, Category.assoc] at hk ⊢
      erw [hk]
      simp
      erw [← tensor.map₂_comp_assoc]
      simp
      erw [tensor.map₂_id]
      simp
      rw [← whisker_exchange_assoc, ← whisker_exchange_assoc]
    refine Iso.ext ((key _ (pathIso_lift x p)).trans ?_)
    simp only [eqToIso.hom]
    rw [← Layers.eqToHom_cons (Layer.cons x (Φ.layer f)) (Φ.path_lift x p)]
    rfl

/-- A class of cells of paths of the target, pulled back. -/
def pullback (P : ∀ {L L' : List O} {p q : Layers G₂ L L'},
      (p.eval obj hom₂ ≅ q.eval obj hom₂) → Prop)
    {L L' : List O} {p q : Layers G₁ L L'} (m : p.eval obj hom₁ ≅ q.eval obj hom₁) : Prop :=
  P (p := Φ.path p) (q := Φ.path q) (Φ.pathIso p ≪≫ m ≪≫ (Φ.pathIso q).symm)

variable {P : ∀ {L L' : List O} {p q : Layers G₂ L L'},
    (p.eval obj hom₂ ≅ q.eval obj hom₂) → Prop}

/-- The pullback of a congruence is a congruence. -/
theorem isLayerCongruence_pullback (h : IsLayerCongruence (obj := obj) (hom := hom₂) P) :
    IsLayerCongruence (obj := obj) (hom := hom₁) (fun {_ _ _ _} m => Φ.pullback P m) where
  refl p := by
    change P _
    convert h.refl (Φ.path p) using 1
    ext
    simp
  symm {_ _ p q m} hm := by
    change P _
    convert h.symm hm using 1
    ext
    simp
  trans {_ _ p q r m n} hm hn := by
    change P _
    convert h.trans hm hn using 1
    ext
    simp
  prepend {_ _ _} f {p q m} hm := by
    change P _
    convert h.prepend (Φ.layer f) hm using 1
    ext
    simp [pathIso]
    rw [← whisker_exchange_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc]
    simp
  append {_ _ _ p q m} r hm := by
    change P _
    refine (congrArg (fun i => P (p := Φ.path (p.append r)) (q := Φ.path (q.append r)) i) ?_).mpr
      (h.trans (h.eqToIso (Φ.path_append p r))
        (h.trans (h.append (Φ.path r) hm) (h.eqToIso (Φ.path_append q r).symm)))
    ext
    simp [pathIso_append, whisker_exchange_assoc]
  lift x {_ _ p q m} hm := by
    change P _
    refine (congrArg (fun i => P (p := Φ.path (p.lift x)) (q := Φ.path (q.lift x)) i) ?_).mpr
      (h.trans (h.eqToIso (Φ.path_lift x p))
        (h.trans (h.lift x hm) (h.eqToIso (Φ.path_lift x q).symm)))
    ext
    simp [pathIso_lift]
    erw [← tensor.map₂_comp_assoc, ← tensor.map₂_comp_assoc]
    simp

/-- The slide of an exchange past a layer pulls back. -/
theorem pullback_slide {x y : O} {L L' : List O} {f : Layer G₁ L L'} :
    Φ.pullback P ((Move.slide x y f).eval obj hom₁) ↔
      P ((Move.slide x y (Φ.layer f)).eval obj hom₂) := by
  refine iff_of_eq (congrArg P ?_)
  have h := swapHeadNat_natural (𝟙 (𝟙 (obj x))) (𝟙 (𝟙 (obj y))) (Φ.layerIso f).hom
  simp only [BicatSquare.IsNatural] at h
  have k := congrArg Iso.symm (square_comparison (Iso.refl (swapHead (obj x) (obj y) (nest obj L)))
    (Iso.refl (swapHead (obj x) (obj y) (nest obj L')))
    (tensorIso (Iso.refl (𝟙 (obj x))) (tensorIso (Iso.refl (𝟙 (obj y))) (Φ.layerIso f)))
    (tensorIso (Iso.refl (𝟙 (obj y))) (tensorIso (Iso.refl (𝟙 (obj x))) (Φ.layerIso f)))
    (N₁ := swapHeadNat (𝟙 (obj x)) (𝟙 (obj y)) (f.eval obj hom₁))
    (N₂ := swapHeadNat (𝟙 (obj x)) (𝟙 (obj y)) ((Φ.layer f).eval obj hom₂))
    (by simpa [tensorHom₂] using h))
  refine Eq.trans ?_ (k.trans ?_)
  · ext
    simp only [pathIso, layerIso, Move.eval, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
      Iso.symm_inv, Category.assoc]
    rfl
  · simp only [Move.eval, Iso.trans_symm, Iso.trans_assoc]
    ext
    simp

/-- The cancellation of two opposite exchanges pulls back. -/
theorem pullback_involution {x y : O} {L : List O} :
    Φ.pullback P ((Move.involution (G := G₁) x y L).eval obj hom₁) ↔
      P ((Move.involution (G := G₂) x y L).eval obj hom₂) := by
  refine iff_of_eq (congrArg P ?_)
  ext
  simp [pathIso, layerIso, Move.eval]

/-- The braid move pulls back. -/
theorem pullback_braid {x y z : O} {L : List O} :
    Φ.pullback P ((Move.braid (G := G₁) x y z L).eval obj hom₁) ↔
      P ((Move.braid (G := G₂) x y z L).eval obj hom₂) := by
  refine iff_of_eq (congrArg P ?_)
  ext
  simp only [pathIso, layerIso, tensorIso_refl]
  simp [Move.eval]

variable {a b : O}

/-- The interchange of an inserting layer pulls back from that of its image. -/
theorem pullback_insertInterchange {c : unit ⟶ tensorObj (obj a) (obj b)}
    {ins : ∀ L, G₁ L (a :: b :: L)} (η : ∀ L, hom₁ (ins L) ≅ coevHead c (nest obj L))
    {L L' : List O} {f : Layer G₁ L L'} :
    Φ.pullback P (insertInterchange η f) ↔
      P (insertInterchange (ins := fun L => Φ.map (ins L))
        (fun L => Φ.iso (ins L) ≪≫ η L) (Φ.layer f)) := by
  refine iff_of_eq (congrArg P ?_)
  have h := coevHeadNat_natural c (Φ.layerIso f).hom
  simp only [BicatSquare.IsNatural] at h
  have k := square_comparison (Φ.iso (ins L)) (Φ.iso (ins L'))
    (Φ.layerIso f)
    (tensorIso (Iso.refl (𝟙 (obj a))) (tensorIso (Iso.refl (𝟙 (obj b))) (Φ.layerIso f)))
    (N₁ := insertNat η (f.eval obj hom₁))
    (N₂ := insertNat (ins := fun L => Φ.map (ins L))
      (fun L => Φ.iso (ins L) ≪≫ η L) ((Φ.layer f).eval obj hom₂)) (by
      simp [insertNat]
      rw [← whisker_exchange_assoc, ← whisker_exchange_assoc]
      erw [reassoc_of% h]
      rw [← whisker_exchange])
  exact k

/-- The interchange of a removing layer pulls back from that of its image. -/
theorem pullback_removeInterchange {e : tensorObj (obj a) (obj b) ⟶ unit}
    {rem : ∀ L, G₁ (a :: b :: L) L} (ε : ∀ L, hom₁ (rem L) ≅ evHead e (nest obj L))
    {L L' : List O} {f : Layer G₁ L L'} :
    Φ.pullback P (removeInterchange ε f) ↔
      P (removeInterchange (rem := fun L => Φ.map (rem L))
        (fun L => Φ.iso (rem L) ≪≫ ε L) (Φ.layer f)) := by
  refine iff_of_eq (congrArg P ?_)
  have h := evHeadNat_natural e (Φ.layerIso f).hom
  simp only [BicatSquare.IsNatural] at h
  have k := square_comparison (Φ.iso (rem L)) (Φ.iso (rem L'))
    (tensorIso (Iso.refl (𝟙 (obj a))) (tensorIso (Iso.refl (𝟙 (obj b))) (Φ.layerIso f)))
    (Φ.layerIso f)
    (N₁ := removeNat ε (f.eval obj hom₁))
    (N₂ := removeNat (rem := fun L => Φ.map (rem L))
      (fun L => Φ.iso (rem L) ≪≫ ε L) ((Φ.layer f).eval obj hom₂)) (by
      simp [removeNat]
      rw [← whisker_exchange_assoc, ← whisker_exchange_assoc]
      erw [reassoc_of% h]
      rw [← whisker_exchange])
  exact k

end LayerMap

end CobordismLow
