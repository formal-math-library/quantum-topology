import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.States.PairPath

/-!
# Forms of concatenated paths

The form of a concatenation agrees with the concatenation of the forms, so agreement of forms is
preserved by a further path behind.

## Main definitions

* `CobordismLow.Extracted.append`: the concatenation of two forms.

## Main results

* `CobordismLow.agrees_extract_append`: the form of a concatenation.
* `CobordismLow.Inserted.append`: agreement is preserved by a further path behind.
-/

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory

universe w v u o

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {O : Type o} {obj : O → M} {a b : O} {G : List O → List O → Type o}

/-- The form of a path from those of two parts. -/
@[reducible]
def Extracted.append {L L' L'' : List O} (p : Layers (InsertLayer a b G) L L'') :
    Extracted a b G L L' → Extracted a b G L' L'' → Extracted a b G L L''
  | .none q, .none r => .none (q.append r)
  | .none q, .once r => .once (((q.lift b).lift a).append r)
  | .once q, .none r => .once (q.append r)
  | .once _, .once _ => .many p
  | .none _, .many _ => .many p
  | .once _, .many _ => .many p
  | .many _, .none _ => .many p
  | .many _, .once _ => .many p
  | .many _, .many _ => .many p

variable {hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}
  {d : unit ⟶ tensorObj (obj a) (obj b)}
  {C : ∀ {L L' : List O} {p q : Layers G L L'}, (p.eval obj hom ≅ q.eval obj hom) → Prop}
  {L L' L'' : List O}

variable (hom d) in
/-- A concatenation names that of the forms of its parts. -/
def Extracted.appendIso (p : Layers (InsertLayer a b G) L L')
    (r : Layers (InsertLayer a b G) L' L'') :
    ∀ (E : Extracted a b G L L'), (p.eval obj (InsertLayer.eval hom d) ≅ E.eval hom d) →
      ∀ (E' : Extracted a b G L' L''), (r.eval obj (InsertLayer.eval hom d) ≅ E'.eval hom d) →
        ((p.append r).eval obj (InsertLayer.eval hom d) ≅
          (Extracted.append (p.append r) E E').eval hom d)
  | .none q, i, .none r', i' =>
      p.evalAppend obj _ r ≪≫ (whiskerRightIso i _ ≪≫ whiskerLeftIso _ i') ≪≫
        (q.evalAppend obj hom r').symm
  | .none q, i, .once r', i' =>
      p.evalAppend obj _ r ≪≫ (whiskerRightIso i _ ≪≫ whiskerLeftIso _ i') ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (pairPath hom d q) _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (((q.lift b).lift a).evalAppend obj hom r').symm
  | .once q, i, .none r', i' =>
      p.evalAppend obj _ r ≪≫ (whiskerRightIso i _ ≪≫ whiskerLeftIso _ i') ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (q.evalAppend obj hom r').symm
  | .once _, _, .once _, _ => Iso.refl _
  | .none _, _, .many _, _ => Iso.refl _
  | .once _, _, .many _, _ => Iso.refl _
  | .many _, _, .none _, _ => Iso.refl _
  | .many _, _, .once _, _ => Iso.refl _
  | .many _, _, .many _, _ => Iso.refl _

/-- Equal forms agree along their identification. -/
theorem Agrees.eqToIso (hC : IsLayerCongruence (obj := obj) (hom := hom) C)
    {E E' : Extracted a b G L L'} (e : E = E') :
    Agrees d C E E' (CategoryTheory.eqToIso (congrArg (Extracted.eval hom d) e)) := by
  subst e
  exact (Agrees.refl hC E).of_eq (by simp)

variable (hC : IsLayerCongruence (obj := obj) (hom := hom) C)

/-- A first layer in front of two concatenated paths, both insertion free. -/
theorem none_cons_append {B : Type u} [Bicategory.{w, v} B] {x y z t : B} {f g : x ⟶ y}
    {p q : y ⟶ z} {r r' : z ⟶ t} {pr qr : y ⟶ t} (A : pr ≅ p ≫ r) (Q : qr ≅ q ≫ r')
    (j : f ≅ g) (i : p ≅ q) (i' : r ≅ r') :
    (whiskerLeftIso f A ≪≫ (α_ _ _ _).symm) ≪≫
        (whiskerRightIso (whiskerRightIso j _ ≪≫ whiskerLeftIso _ i) _ ≪≫ whiskerLeftIso _ i') ≪≫
        (whiskerLeftIso g Q ≪≫ (α_ _ _ _).symm).symm =
      whiskerRightIso j _ ≪≫
        whiskerLeftIso g (A ≪≫ (whiskerRightIso i _ ≪≫ whiskerLeftIso _ i') ≪≫ Q.symm) := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  simp
  rw [← Bicategory.whiskerLeft_comp_assoc (f := g) (i.hom ▷ r), ← whisker_exchange,
    Bicategory.whiskerLeft_comp_assoc, associator_naturality_left_assoc, Iso.inv_hom_id_assoc,
    whisker_exchange_assoc]

/-- A first layer in front of two concatenated paths, the pair in the second. -/
theorem once_cons_append {B : Type u} [Bicategory.{w, v} B] {x x' y y' z z' t : B} {f g : x ⟶ y}
    {p q : y ⟶ z} {r : z ⟶ t} {P : x ⟶ x'} {P' : y ⟶ y'} {P'' : z ⟶ z'} {g' : x' ⟶ y'}
    {q' : y' ⟶ z'} {r' : z' ⟶ t} {qr : y' ⟶ t} {pr : y ⟶ t} (A : pr ≅ p ≫ r)
    (Q : qr ≅ q' ≫ r') (N : g ≫ P' ≅ P ≫ g') (S : q ≫ P'' ≅ P' ≫ q')
        (T : (g ≫ q) ≫ P'' ≅ P ≫ g' ≫ q')
    (hT : T.hom = (α_ _ _ _).hom ≫ g ◁ S.hom ≫ (α_ _ _ _).inv ≫ N.hom ▷ q' ≫ (α_ _ _ _).hom)
    (j : f ≅ g) (i : p ≅ q) (i' : r ≅ P'' ≫ r') :
    ((whiskerRightIso j _ ≪≫ whiskerLeftIso _ (A ≪≫ (whiskerRightIso i _ ≪≫
            whiskerLeftIso _ i') ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso S _ ≪≫ α_ _ _ _ ≪≫
            whiskerLeftIso _ Q.symm)) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso N _ ≪≫
          α_ _ _ _) =
      (whiskerLeftIso f A ≪≫ (α_ _ _ _).symm) ≪≫
        (whiskerRightIso (whiskerRightIso j _ ≪≫ whiskerLeftIso _ i) _ ≪≫
          whiskerLeftIso _ i') ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso T _ ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (whiskerLeftIso g' Q ≪≫ (α_ _ _ _).symm).symm := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  rw [hT]
  calc
    _ = 𝟙 _ ⊗≫ (j.hom ▷ pr ≫ g ◁ A.hom) ⊗≫ g ◁ i.hom ▷ r ⊗≫ g ◁ q ◁ i'.hom ⊗≫
          g ◁ S.hom ▷ r' ⊗≫ ((g ≫ P') ◁ Q.inv ≫ N.hom ▷ qr) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange j.hom, whisker_exchange N.hom]; bicategory

/-- A first layer in front of two concatenated paths, the pair in the first. -/
theorem cons_once_append {B : Type u} [Bicategory.{w, v} B] {x x' y y' z t : B} {f g : x ⟶ y}
    {p : y ⟶ z} {r r' : z ⟶ t} {P : x ⟶ x'} {P' : y ⟶ y'} {g' : x' ⟶ y'} {q : y' ⟶ z}
    {pr : y ⟶ t} {qr : y' ⟶ t} (A : pr ≅ p ≫ r) (Q : qr ≅ q ≫ r') (N : g ≫ P' ≅ P ≫ g')
    (j : f ≅ g) (i : p ≅ P' ≫ q) (i' : r ≅ r') :
    ((whiskerRightIso j _ ≪≫ whiskerLeftIso _ (A ≪≫ (whiskerRightIso i _ ≪≫
            whiskerLeftIso _ i') ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ Q.symm)) ≪≫
          (α_ _ _ _).symm ≪≫ whiskerRightIso N _ ≪≫ α_ _ _ _) =
      (whiskerLeftIso f A ≪≫ (α_ _ _ _).symm) ≪≫
        (whiskerRightIso ((whiskerRightIso j _ ≪≫ whiskerLeftIso _ i) ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso N q ≪≫ α_ _ _ _) _ ≪≫
          whiskerLeftIso _ i') ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (whiskerLeftIso g' Q ≪≫ (α_ _ _ _).symm).symm := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ (j.hom ▷ pr ≫ g ◁ A.hom) ⊗≫ g ◁ i.hom ▷ r ⊗≫
          ((g ≫ P') ◁ (q ◁ i'.hom ≫ Q.inv) ≫ N.hom ▷ qr) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange j.hom, whisker_exchange N.hom]; bicategory

/-- A first layer with the pair in front of two concatenated paths. -/
theorem pair_cons_append {B : Type u} [Bicategory.{w, v} B] {x x' y z t : B} {f : x ⟶ y}
    {p q : y ⟶ z} {r r' : z ⟶ t} {P : x ⟶ x'} {post : x' ⟶ y} {pr qr : y ⟶ t} {pq : x' ⟶ z}
    {pqr pqr' : x' ⟶ t} (A : pr ≅ p ≫ r) (Q : qr ≅ q ≫ r') (A₁ : pqr ≅ post ≫ qr)
    (A₂ : pqr' ≅ pq ≫ r') (A₃ : pq ≅ post ≫ q) (E : pqr ≅ pqr')
    (hE : E.inv ≫ A₁.hom ≫ post ◁ Q.hom = A₂.hom ≫ A₃.hom ▷ r' ≫ (α_ _ _ _).hom)
    (j : f ≅ P ≫ post) (i : p ≅ q) (i' : r ≅ r') :
    ((whiskerRightIso j _ ≪≫ whiskerLeftIso _ (A ≪≫ (whiskerRightIso i _ ≪≫
            whiskerLeftIso _ i') ≪≫ Q.symm)) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso P A₁.symm).symm ≪≫
        ((whiskerLeftIso f A ≪≫ (α_ _ _ _).symm) ≪≫
          (whiskerRightIso ((whiskerRightIso j _ ≪≫ whiskerLeftIso _ i) ≪≫ α_ _ _ _ ≪≫
              whiskerLeftIso P A₃.symm) _ ≪≫ whiskerLeftIso _ i') ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso P A₂.symm) = whiskerLeftIso P E := by
  ext
  have hE' : A₃.inv ▷ r' ≫ A₂.inv = (α_ _ _ _).hom ≫ post ◁ Q.inv ≫ A₁.inv ≫ E.hom := by
    rw [← cancel_epi (A₂.hom ≫ A₃.hom ▷ r')]
    simp only [Category.assoc, hom_inv_whiskerRight_assoc, Iso.hom_inv_id]
    rw [← reassoc_of% hE]
    simp
  dsimp [whiskerLeftIso, whiskerRightIso]
  simp only [Category.assoc]
  calc
    _ = 𝟙 _ ⊗≫ P ◁ A₁.hom ⊗≫
          ((P ≫ post) ◁ (Q.hom ≫ q ◁ i'.inv ≫ i.inv ▷ r ≫ A.inv) ≫ j.inv ▷ pr) ⊗≫
          f ◁ A.hom ⊗≫ (j.hom ▷ p ≫ (P ≫ post) ◁ i.hom) ▷ r ⊗≫
          P ◁ (A₃.inv ▷ r ≫ pq ◁ i'.hom) ⊗≫ P ◁ A₂.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ P ◁ A₁.hom ⊗≫ j.inv ▷ qr ⊗≫ f ◁ Q.hom ⊗≫ f ◁ q ◁ i'.inv ⊗≫
          f ◁ (i.inv ▷ r ≫ (A.inv ≫ A.hom) ≫ i.hom ▷ r) ⊗≫ j.hom ▷ q ▷ r ⊗≫
          P ◁ ((post ≫ q) ◁ i'.hom ≫ A₃.inv ▷ r') ⊗≫ P ◁ A₂.inv ⊗≫ 𝟙 _ := by
        rw [whisker_exchange j.inv, ← whisker_exchange A₃.inv, ← whisker_exchange j.hom]; bicategory
    _ = 𝟙 _ ⊗≫ P ◁ A₁.hom ⊗≫ j.inv ▷ qr ⊗≫ f ◁ Q.hom ⊗≫
          ((f ≫ q) ◁ i'.inv ≫ (j.hom ▷ q) ▷ r) ⊗≫
          P ◁ (post ≫ q) ◁ i'.hom ⊗≫ P ◁ (A₃.inv ▷ r' ≫ A₂.inv) ⊗≫ 𝟙 _ := by
        simp only [Iso.inv_hom_id, Category.id_comp, inv_hom_whiskerRight,
          Bicategory.whiskerLeft_id]
        bicategory
    _ = 𝟙 _ ⊗≫ P ◁ A₁.hom ⊗≫ (j.inv ▷ qr ≫ f ◁ Q.hom) ⊗≫ j.hom ▷ (q ≫ r') ⊗≫
          ((P ≫ post) ≫ q) ◁ (i'.inv ≫ i'.hom) ⊗≫
          P ◁ ((α_ _ _ _).hom ≫ post ◁ Q.inv ≫ A₁.inv ≫ E.hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (j.hom ▷ q), hE']; bicategory
    _ = 𝟙 _ ⊗≫ P ◁ A₁.hom ⊗≫ (P ≫ post) ◁ Q.hom ⊗≫ (j.inv ≫ j.hom) ▷ (q ≫ r') ⊗≫
          (P ≫ post) ◁ Q.inv ⊗≫ P ◁ A₁.inv ⊗≫ P ◁ E.hom ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange j.inv, Iso.inv_hom_id i', Bicategory.whiskerLeft_id]; bicategory
    _ = 𝟙 _ ⊗≫ P ◁ (A₁.hom ≫ post ◁ (Q.hom ≫ Q.inv) ≫ A₁.inv ≫ E.hom) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id j, id_whiskerRight]; bicategory
    _ = _ := by simp; bicategory

include hC in
/-- The form of a concatenation agrees with the concatenation of the forms. -/
theorem agrees_extract_append : ∀ {L L' : List O} (p : Layers (InsertLayer a b G) L L')
    {L'' : List O} (r : Layers (InsertLayer a b G) L' L''),
    Agrees d C (extract (p.append r)) (Extracted.append (p.append r) (extract p) (extract r))
      ((extractIso hom d (p.append r)).symm ≪≫
        Extracted.appendIso hom d p r (extract p) (extractIso hom d p) (extract r)
          (extractIso hom d r)) := by
  intro L L' p
  induction p with
  | nil L =>
    intro L'' r
    change Agrees d C (extract r) (Extracted.append r (.none (.nil L)) (extract r))
      ((extractIso hom d r).symm ≪≫
        Extracted.appendIso hom d (.nil L) r (.none (.nil L)) (Iso.refl _) (extract r)
          (extractIso hom d r))
    generalize extractIso hom d r = i
    generalize extract r = E at i ⊢
    cases E with
    | none q =>
      refine (Agrees.refl hC (Extracted.none q)).of_eq ?_
      simp [Extracted.appendIso, Layers.evalAppend]
    | once q =>
      refine (Agrees.refl hC (Extracted.once q)).of_eq ?_
      simp [Extracted.appendIso, Layers.evalAppend, pairPath_nil]
    | many => exact .many _
  | @cons L L₁ L₂ f p ih =>
    intro L'' r
    refine Agrees.of_eq (Agrees.trans hC (Agrees.cons hC f (insertSplit f)
      (insertSplitIso hom d f) (extractIso hom d (p.append r))
      (Extracted.appendIso hom d p r (extract p) (extractIso hom d p) (extract r)
        (extractIso hom d r))
      (κ := Iso.refl _) ((ih r).of_eq (by simp)))
      (θ' := (Extracted.consIso hom d f (p.append r) (insertSplit f) (insertSplitIso hom d f) _
          (Extracted.appendIso hom d p r (extract p) (extractIso hom d p) (extract r)
            (extractIso hom d r))).symm ≪≫
        Extracted.appendIso hom d (.cons f p) r (extract (.cons f p))
          (extractIso hom d (.cons f p)) (extract r) (extractIso hom d r)) ?_)
              (by simp [extractIso])
    change Agrees d C _ (Extracted.append _ (Extracted.cons (.cons f p) (insertSplit f) (extract p))
      (extract r))
      ((Extracted.consIso hom d f (p.append r) (insertSplit f) (insertSplitIso hom d f) _
          (Extracted.appendIso hom d p r (extract p) (extractIso hom d p) (extract r)
            (extractIso hom d r))).symm ≪≫
        Extracted.appendIso hom d (.cons f p) r _
          (Extracted.consIso hom d f p (insertSplit f) (insertSplitIso hom d f) (extract p)
            (extractIso hom d p)) (extract r) (extractIso hom d r))
    generalize insertSplitIso hom d f = j, extractIso hom d p = i, extractIso hom d r = i'
    generalize extract p = E, extract r = E', insertSplit f = s at i i' j ⊢
    cases s with
    | base g =>
      cases E with
      | none q =>
        cases E' with
        | none r' =>
          refine (Agrees.refl hC _).of_eq ?_
          simp only [Extracted.consIso, Extracted.appendIso, Layers.evalAppend]
          rw [none_cons_append, Iso.symm_self_id, Iso.refl_hom]
        | once r' =>
          refine (Agrees.refl hC _).of_eq ?_
          simp only [Extracted.consIso, Extracted.appendIso, Layers.evalAppend]
          rw [once_cons_append _ _ _ _ (pairPath hom d (Layers.cons g q)) (pairPath_cons hom d g q),
            Iso.symm_self_id, Iso.refl_hom]
        | many => exact .many _
      | once q =>
        cases E' with
        | none r' =>
          refine (Agrees.refl hC _).of_eq ?_
          simp only [Extracted.consIso, Extracted.appendIso, Layers.evalAppend]
          rw [cons_once_append, Iso.symm_self_id, Iso.refl_hom]
        | once => exact .many _
        | many => exact .many _
      | many => cases E' <;> exact .many _
    | ins post =>
      cases E with
      | none q =>
        cases E' with
        | none r' =>
          refine (Agrees.eqToIso hC (congrArg Extracted.once
            (Layers.append_assoc post q r').symm)).of_eq ?_
          simp only [Extracted.consIso, Extracted.appendIso, Layers.evalAppend]
          rw [pair_cons_append _ _ _ _ _ (CategoryTheory.eqToIso (congrArg (Layers.eval obj hom)
              (Layers.append_assoc post q r').symm))
            (Layers.evalAppend_assoc (obj := obj) (hom := hom) post q r') _ _ _,
            CategoryTheory.eqToIso.hom, whiskerLeftIso_hom, CategoryTheory.eqToIso.hom,
            ← whiskerLeft_eqToHom]
        | once => exact .many _
        | many => exact .many _
      | once => cases E' <;> exact .many _
      | many => cases E' <;> exact .many _

/-- A cell of concatenations, conjugated through cells of the parts. -/
theorem conj_append {B : Type u} [Bicategory.{w, v} B] {x y z : B} {p p' q q' : x ⟶ y}
    {r r' : y ⟶ z} {pr pr' qr qr' : x ⟶ z} (A : pr ≅ p ≫ r) (A' : pr' ≅ p' ≫ r)
    (Q : qr ≅ q ≫ r') (Q' : qr' ≅ q' ≫ r') (i : p ≅ q) (i' : p' ≅ q') (k : r ≅ r') (m : q ≅ q') :
    (A ≪≫ (whiskerRightIso i _ ≪≫ whiskerLeftIso _ k) ≪≫ Q.symm).symm ≪≫
        (A ≪≫ whiskerRightIso (i ≪≫ m ≪≫ i'.symm) _ ≪≫ A'.symm) ≪≫
        (A' ≪≫ (whiskerRightIso i' _ ≪≫ whiskerLeftIso _ k) ≪≫ Q'.symm) =
      Q ≪≫ whiskerRightIso m _ ≪≫ Q'.symm := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  simp [← whisker_exchange_assoc]

/-- The same with the pair in the first part. -/
theorem conj_append_pair_left {B : Type u} [Bicategory.{w, v} B] {x x' y z : B} {p p' : x ⟶ y}
    {P : x ⟶ x'} {q q' : x' ⟶ y} {r r' : y ⟶ z} {pr pr' : x ⟶ z} {qr qr' : x' ⟶ z}
    (A : pr ≅ p ≫ r) (A' : pr' ≅ p' ≫ r) (Q : qr ≅ q ≫ r') (Q' : qr' ≅ q' ≫ r')
    (i : p ≅ P ≫ q) (i' : p' ≅ P ≫ q') (k : r ≅ r') (m : q ≅ q') :
    (A ≪≫ (whiskerRightIso i _ ≪≫ whiskerLeftIso _ k) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso P Q.symm).symm ≪≫
        (A ≪≫ whiskerRightIso (i ≪≫ whiskerLeftIso P m ≪≫ i'.symm) _ ≪≫ A'.symm) ≪≫
        (A' ≪≫ (whiskerRightIso i' _ ≪≫ whiskerLeftIso _ k) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso P Q'.symm) =
      whiskerLeftIso P (Q ≪≫ whiskerRightIso m _ ≪≫ Q'.symm) := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  simp
  calc
    _ = 𝟙 _ ⊗≫ P ◁ Q.hom ⊗≫ (P ≫ q) ◁ k.inv ⊗≫ ((P ◁ m.hom) ▷ r ≫ (P ≫ q') ◁ k.hom) ⊗≫
          P ◁ Q'.inv := by bicategory
    _ = 𝟙 _ ⊗≫ P ◁ Q.hom ⊗≫ (P ≫ q) ◁ (k.inv ≫ k.hom) ⊗≫ (P ◁ m.hom) ▷ r' ⊗≫
          P ◁ Q'.inv := by rw [← whisker_exchange]; bicategory
    _ = _ := by rw [Iso.inv_hom_id, Bicategory.whiskerLeft_id]; bicategory

/-- The same with the pair in the second part. -/
theorem conj_append_pair_right {B : Type u} [Bicategory.{w, v} B] {x x' y y' z : B}
    {p p' q q' : x ⟶ y} {P : x ⟶ x'} {P' : y ⟶ y'} {q₂ q₂' : x' ⟶ y'} {r : y ⟶ z}
    {r' : y' ⟶ z} {pr pr' : x ⟶ z} {qr qr' : x' ⟶ z} (A : pr ≅ p ≫ r) (A' : pr' ≅ p' ≫ r)
    (Q : qr ≅ q₂ ≫ r') (Q' : qr' ≅ q₂' ≫ r') (i : p ≅ q) (i' : p' ≅ q') (k : r ≅ P' ≫ r')
    (S : q ≫ P' ≅ P ≫ q₂) (S' : q' ≫ P' ≅ P ≫ q₂') (m : q ≅ q') (m₂ : q₂ ≅ q₂')
    (h : m.hom ▷ P' ≫ S'.hom = S.hom ≫ P ◁ m₂.hom) :
    (A ≪≫ (whiskerRightIso i _ ≪≫ whiskerLeftIso _ k) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso S _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso P Q.symm).symm ≪≫
        (A ≪≫ whiskerRightIso (i ≪≫ m ≪≫ i'.symm) _ ≪≫ A'.symm) ≪≫
        (A' ≪≫ (whiskerRightIso i' _ ≪≫ whiskerLeftIso _ k) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso S' _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso P Q'.symm) =
      whiskerLeftIso P (Q ≪≫ whiskerRightIso m₂ _ ≪≫ Q'.symm) := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  simp [← whisker_exchange_assoc]
  calc
    _ = 𝟙 _ ⊗≫ P ◁ Q.hom ⊗≫ S.inv ▷ r' ⊗≫
          (m.hom ▷ P' ≫ S'.hom) ▷ r' ⊗≫ P ◁ Q'.inv := by bicategory
    _ = 𝟙 _ ⊗≫ P ◁ Q.hom ⊗≫ (S.inv ≫ S.hom) ▷ r' ⊗≫ (P ◁ m₂.hom) ▷ r' ⊗≫
          P ◁ Q'.inv := by rw [h]; bicategory
    _ = _ := by rw [Iso.inv_hom_id, id_whiskerRight]; bicategory

include hC in
/-- A further path behind preserves agreement of forms. -/
theorem Agrees.append {p p' : Layers (InsertLayer a b G) L L'}
    (r : Layers (InsertLayer a b G) L' L'') {E₁ E₂ : Extracted a b G L L'}
    (i : p.eval obj (InsertLayer.eval hom d) ≅ E₁.eval hom d)
    (i' : p'.eval obj (InsertLayer.eval hom d) ≅ E₂.eval hom d) (E : Extracted a b G L' L'')
    (k : r.eval obj (InsertLayer.eval hom d) ≅ E.eval hom d)
    {κ : p.eval obj (InsertLayer.eval hom d) ≅ p'.eval obj (InsertLayer.eval hom d)}
    (h : Agrees d C E₁ E₂ (i.symm ≪≫ κ ≪≫ i')) :
    Agrees d C (Extracted.append (p.append r) E₁ E) (Extracted.append (p'.append r) E₂ E)
      ((Extracted.appendIso hom d p r E₁ i E k).symm ≪≫
        (p.evalAppend obj _ r ≪≫ whiskerRightIso κ _ ≪≫ (p'.evalAppend obj _ r).symm) ≪≫
        Extracted.appendIso hom d p' r E₂ i' E k) := by
  obtain ⟨θ, rfl⟩ : ∃ θ, κ = i ≪≫ θ ≪≫ i'.symm :=
    ⟨i.symm ≪≫ κ ≪≫ i', by ext; simp⟩
  replace h : Agrees d C E₁ E₂ θ := h.of_eq (by simp)
  cases h with
  | @none q q' m hm =>
    cases E with
    | none r' =>
      exact (Agrees.none (hC.append r' hm)).of_eq
        (congrArg Iso.hom (conj_append _ _ _ _ _ _ _ _)).symm
    | once r' =>
      refine (Agrees.once (hC.append r' (hC.lift a (hC.lift b hm)))).of_eq ?_
      exact (congrArg Iso.hom (conj_append_pair_right _ _ _ _ i i' k (pairPath hom d q)
        (pairPath hom d q') m _ (pairPath_natural hom d m))).symm
    | many => exact .many _
  | @once q q' m hm =>
    cases E with
    | none r' =>
      exact (Agrees.once (hC.append r' hm)).of_eq
        (congrArg Iso.hom (conj_append_pair_left _ _ _ _ i i' k m)).symm
    | once => exact .many _
    | many => exact .many _
  | many => cases E <;> exact .many _

namespace Inserted

include hC in
/-- A further path behind. -/
theorem append {p q : Layers (InsertLayer a b G) L L'}
    {κ : p.eval obj (InsertLayer.eval hom d) ≅ q.eval obj (InsertLayer.eval hom d)}
    (h : Inserted d C κ) (r : Layers (InsertLayer a b G) L' L'') :
    Inserted d C (p := p.append r) (q := q.append r)
      (p.evalAppend obj _ r ≪≫ whiskerRightIso κ _ ≪≫ (q.evalAppend obj _ r).symm) :=
  (((agrees_extract_append hC p r).trans hC (Agrees.append hC r (extractIso hom d p)
    (extractIso hom d q) (extract r) (extractIso hom d r) h)).trans hC
      ((agrees_extract_append hC q r).symm hC)).of_eq (by simp)

end Inserted

end CobordismLow
