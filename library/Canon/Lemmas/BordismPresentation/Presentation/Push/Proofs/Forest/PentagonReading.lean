/-
Cells between sentences which match identifications or exchanges of paths.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.LayerSlides
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.RightUnitPentagon
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.StructureMatched

/-!
# Identifications and exchanges of paths

A cell between sentences which matches an identification of paths in front of every list is
matched in the class of identifications.  The comparison of composites tensored with an identity
on the right is of this kind, and the interchange matches the exchange of paths.

## Main results

* `Canon.SymmetricMonoidalComputad.LayerReading.matches_compTensorRight`.
-/

universe w v u t g o

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

namespace SymmetricMonoidalBicategoryData

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M]
  {O : Type o} {obj : O → M} {G : List O → List O → Type g}
  {hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}

end SymmetricMonoidalBicategoryData

namespace SymmetricMonoidalComputad.LayerReading

variable {O : Type t} {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  {obj : O → B} {H : Word O → Word O → Type t}
  {hom : ∀ {a b : Word O}, H a b → (a.eval obj ⟶ b.eval obj)} {G : List O → List O → Type g}
  {layerHom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}
  {R : LayerReading obj hom G layerHom}

/-- Letters in front of an identity cell give an identity. -/
theorem liftCell_id : ∀ (x : Word O) {l l' : List O} (p : Layers G l l'),
    x.liftCell (𝟙 (p.eval obj layerHom)) = 𝟙 ((x.liftLayers p).eval obj layerHom)
  | .unit, _, _, _ => rfl
  | .of _, _, _, _ => by
    simp only [Word.liftCell]
    erw [HomFunctor.tensorHom₂_id, Category.id_comp, Iso.hom_inv_id]
  | .tensor x y, _, _, p => by
    simp only [Word.liftCell]
    rw [liftCell_id y p]
    exact liftCell_id x _

/-- The exchange past an empty path behind a further sentence. -/
theorem tensorCompCell_id_id {x x' x'' y : Word O} (f : Sentence H x x') (f' : Sentence H x' x'')
    (l : List O) :
    ∃ e : R.layers (.tensor (.comp f f') (.comp (.id y) (.id y))) l =
        R.layers (.comp (.tensor f (.id y)) (.tensor f' (.id y))) l,
      tensorCompCell f f' (.id y) (.id y) l =
        eqToHom (congrArg (Layers.eval obj layerHom) e) := by
  refine ⟨?_, ?_⟩
  · simp only [LayerReading.layers, Layers.append, Word.liftLayers_nil, Layers.append_nil]
  simp only [tensorCompCell]
  change _ ⊗≫ _ ◁ (exchange (R.square f' (y.flatten l)) (R.square f' (y.flatten l))
    (Layers.nil (G := G) (y.flatten l))).hom ▷ _ ⊗≫ _ = _
  rw [exchange_nil]
  have key : ∀ {L₀ L₁ L₂ : List O} (A : Layers G L₀ L₁) (A' : Layers G L₁ L₂)
      {Z : Layers G L₁ L₁} (hZ : Z = .nil _) {Z' : Layers G L₂ L₂} (hZ' : Z' = .nil _)
      (e' : Z' = Z'.append Z')
      (e : (A.append A').append Z' = (A.append Z).append (A'.append Z'))
      (z : A'.eval obj layerHom ≫ Z'.eval obj layerHom ⟶ Z.eval obj layerHom ≫
        A'.eval obj layerHom),
      z = _ ◁ eqToHom (congrArg (Layers.eval obj layerHom) hZ') ≫ (ρ_ _).hom ≫ (λ_ _).inv ≫
        eqToHom (congrArg (Layers.eval obj layerHom) hZ).symm ▷ _ →
      (((A.append A').evalAppend obj layerHom Z').hom ≫
          (A.evalAppend obj layerHom A').hom ▷ _ ≫
            _ ◁ (eqToHom (congrArg (Layers.eval obj layerHom) e') ≫
              (Z'.evalAppend obj layerHom Z').hom)) ⊗≫
        A.eval obj layerHom ◁ z ▷ Z'.eval obj layerHom ⊗≫
        ((A.evalAppend obj layerHom Z).inv ▷ _ ≫
          _ ◁ (A'.evalAppend obj layerHom Z').inv ≫
            ((A.append Z).evalAppend obj layerHom (A'.append Z')).inv) =
        eqToHom (congrArg (Layers.eval obj layerHom) e) := by
    intro L₀ L₁ L₂ A A' Z hZ Z' hZ' e' e z hz
    subst hZ hZ' hz
    have h₀ : ∀ {K K' : List O} (p : Layers G K K'),
        (p.evalAppend obj layerHom (.nil K')).hom =
            eqToHom (congrArg (Layers.eval obj layerHom) (Layers.append_nil p)) ≫ (ρ_ _).inv := by
      intro K K' p
      rw [← Layers.evalAppend_nil (obj := obj) (hom := layerHom) p]
      simp
    have h₀' : ∀ {K K' : List O} (p : Layers G K K'),
        (p.evalAppend obj layerHom (.nil K')).inv =
            (ρ_ _).hom ≫ eqToHom (congrArg (Layers.eval obj layerHom)
              (Layers.append_nil p).symm) := by
      intro K K' p
      rw [← cancel_epi (p.evalAppend obj layerHom (.nil K')).hom, Iso.hom_inv_id, h₀]
      simp
    have hv : ∀ {K K' : List O} (p : Layers G K K') {p₁ : Layers G K K'} (h : p₁ = p)
        {K'' : List O} {q q₁ : Layers G K' K''} (h' : q₁ = q),
        (p₁.evalAppend obj layerHom q₁).inv =
          eqToHom (congrArg (Layers.eval obj layerHom) h) ▷ q₁.eval obj layerHom ≫
            _ ◁ eqToHom (congrArg (Layers.eval obj layerHom) h') ≫
              (p.evalAppend obj layerHom q).inv ≫
                eqToHom (congrArg (Layers.eval obj layerHom) (congrArg₂ Layers.append h.symm
                  h'.symm)) := by
      intro K K' p p₁ h K'' q q₁ h'
      subst h h'
      simp
    rw [h₀, h₀' A, h₀' A', hv A (Layers.append_nil A) (Layers.append_nil A'), h₀ (.nil L₂)]
    simp only [eqToHom_refl, Category.id_comp, id_whiskerRight, Bicategory.whiskerLeft_id,
      Category.comp_id, Category.assoc]
    generalize Layers.append_nil A = hA, Layers.append_nil A' = hA',
      Layers.append_nil (A.append A') = hB
    revert e hA hA' hB
    generalize A.append (.nil L₁) = Q, A'.append (.nil L₂) = Q',
      (A.append A').append (.nil L₂) = W
    intro e hA hA' hB
    subst hA hA' hB
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, id_whiskerRight,
      Bicategory.whiskerLeft_id]
    generalize Q.evalAppend obj layerHom Q' = K
    calc _ = 𝟙 _ ⊗≫ (K.hom ≫ K.inv) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  exact key (R.layers f (y.flatten l)) (R.layers f' (y.flatten l)) (x'.liftLayers_nil _)
    (x''.liftLayers_nil _) (by simp [Word.liftLayers_nil])
    (by simp [Word.liftLayers_nil, Layers.append_nil]) _ rfl

/-- Composites tensored with an identity on the right match identifications. -/
theorem matches_compTensorRight {x x' x'' : Word O} (f : Sentence H x x')
    (f' : Sentence H x' x'') (y : Word O) :
    R.IsMatched (fun {_ _ _ _} m => IsIdentification (obj := obj) (hom := layerHom) m)
      (f := .comp (.tensor f (.id y)) (.tensor f' (.id y))) (g := .tensor (.comp f f') (.id y))
      (compTensorRight (f.eval obj hom) (f'.eval obj hom) (y.eval obj)) := by
  have h := isLayerCongruence_isIdentification (obj := obj) (hom := layerHom)
  have h₁ : R.IsMatched (fun {_ _ _ _} m => IsIdentification (obj := obj) (hom := layerHom) m)
      (f := .tensor (.comp f f') (.comp (.id y) (.id y)))
      (g := .comp (.tensor f (.id y)) (.tensor f' (.id y)))
      (tensor.mapComp (f.eval obj hom ×ₘ 𝟙 (y.eval obj))
        (f'.eval obj hom ×ₘ 𝟙 (y.eval obj))) := fun l => by
    obtain ⟨e, he⟩ := tensorCompCell_id_id (R := R) (y := y) f f' l
    refine ⟨eqToIso (congrArg (Layers.eval obj layerHom) e), ⟨e, rfl⟩, ?_⟩
    rw [eqToIso.hom, ← he]
    exact matches_tensorComp f f' (.id y) (.id y) l
  exact (h₁.symm h).trans h ((IsMatched.refl h (.comp f f')).tensor h
    (isMatched_idComp h (.id y)))

/-- Composites tensored with an identity on the left are matched. -/
theorem isMatched_compTensorLeft {P : ∀ {L L' : List O} {p q : Layers G L L'},
      (p.eval obj layerHom ≅ q.eval obj layerHom) → Prop}
    (h : IsLayerCongruence (obj := obj) (hom := layerHom) P) (x : Word O) {y y' y'' : Word O}
    (g : Sentence H y y') (g' : Sentence H y' y'') :
    R.IsMatched P (f := .comp (.tensor (.id x) g) (.tensor (.id x) g'))
      (g := .tensor (.id x) (.comp g g'))
      (compTensorLeft (x.eval obj) (g.eval obj hom) (g'.eval obj hom)) :=
  ((isMatched_tensorComp h (.id x) g g' (slides_id h x)).symm h).trans h
    ((isMatched_idComp h (.id x)).tensor h (IsMatched.refl h (.comp g g')))

variable {x y z : Word O}

/-- A cell matched in the identifications matches the identification of the paths. -/
theorem Matches.of_identification {f g : Sentence H x y} {η : f.eval obj hom ≅ g.eval obj hom}
    (hη : R.IsMatched (fun {_ _ _ _} m => IsIdentification (obj := obj) (hom := layerHom) m) η)
    (l : List O)
    (e : R.layers f l = R.layers g l) :
    R.Matches η.hom l (eqToHom (congrArg (Layers.eval obj layerHom) e)) := by
  obtain ⟨m, ⟨_, rfl⟩, hl⟩ := hη l
  exact hl

/-- A matching cell behind a sentence matches the cell behind its path. -/
theorem Matches.whiskerLeft (f : Sentence H x y) {g g' : Sentence H y z}
    {θ : g.eval obj hom ⟶ g'.eval obj hom} {l : List O}
    {n : (R.layers g l).eval obj layerHom ⟶ (R.layers g' l).eval obj layerHom}
    (hθ : R.Matches θ l n) :
    R.Matches (f := .comp f g) (g := .comp f g') (f.eval obj hom ◁ θ) l
      ((Layers.evalAppend obj layerHom _ _).hom ≫ _ ◁ n ≫
        (Layers.evalAppend obj layerHom _ _).inv) := by
  simpa using (Matches.refl (R := R) f l).hcomp hθ

/-- A matching cell in front of a sentence matches the cell in front of its path. -/
theorem Matches.whiskerRight {f f' : Sentence H x y} {η : f.eval obj hom ⟶ f'.eval obj hom}
    {l : List O} {m : (R.layers f l).eval obj layerHom ⟶ (R.layers f' l).eval obj layerHom}
    (hη : R.Matches η l m) (g : Sentence H y z) :
    R.Matches (f := .comp f g) (g := .comp f' g) (η ▷ g.eval obj hom) l
      ((Layers.evalAppend obj layerHom _ _).hom ≫ m ▷ _ ≫
        (Layers.evalAppend obj layerHom _ _).inv) := by
  simpa using hη.hcomp (Matches.refl (R := R) g l)

end SymmetricMonoidalComputad.LayerReading

end Canon
