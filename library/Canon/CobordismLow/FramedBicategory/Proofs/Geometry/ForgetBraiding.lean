import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Mate
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Natural
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Solve
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.Braiding
import Canon.Other.Proofs.Lemmas.Category.TensorSquare

/-!
# The braiding under a relation of cells

Let a relation between the cells of two symmetric monoidal bicategories pick out at most one cell
of the second under each cell of the first and respect the operations of a bicategory and the
tensorator. Then the braiding of two endomorphisms of the unit, each a composite through an object
of two 1-morphisms without automorphisms, lies over the braiding, provided the unitors lie over
isomorphs of the unitors. The squares of the unitors are then the only ones with their sides, so
nothing is asked of them.

## Main definitions

* `CobordismLow.CellShadow B C`: the relations of cells.

## Main results

* `CobordismLow.CellShadow.eq_endUnitBraiding`: the braiding lies over the braiding.
-/

open CategoryTheory Bicategory

universe w₁ v₁ u₁ w₂ v₂ u₂

noncomputable section

namespace CobordismLow

open Canon Canon.BicatSquare Canon.SymmetricMonoidalBicategory
open Canon.SymmetricMonoidalBicategoryData

section Squares

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [Canon.SymmetricMonoidalBicategory B]

omit [Canon.SymmetricMonoidalBicategory B] in
/-- There is one square between given sides if one side is invertible and the 1-morphism before it
has no automorphisms. -/
theorem square_eq_of_rigid {a a' b b' : B} {u : a ⟶ b} {v : a' ⟶ b'} {v₀ : b' ⟶ a'}
    (i : WeakInverse v v₀) {f : a ⟶ a'} {g : b ⟶ b'} (h : ∀ x : f ≅ f, x.hom = 𝟙 f)
    (s t : BicatSquare u v f g) : s = t := by
  have e := liftCell_whiskerRight i (s ≪≫ t.symm)
  rw [h, id_whiskerRight] at e
  ext
  simpa using (congrArg (· ≫ t.hom) e).symm

omit [Canon.SymmetricMonoidalBicategory B] in
/-- Changing the ends of a composite changes the ends of its two factors. -/
private theorem changeEnds_comp {a a' a'' b b' b'' : B} {u u' : a ⟶ b} {v : a' ⟶ b'}
    {w w' : a'' ⟶ b''} {f : a ⟶ a'} {f' : a' ⟶ a''} {g : b ⟶ b'} {g' : b' ⟶ b''} (P : u ≅ u')
    (Q : w ≅ w') (s : BicatSquare u v f g) (t : BicatSquare v w f' g') :
    changeEnds P Q (BicatSquare.comp s t) =
      BicatSquare.comp (changeEnds P (Iso.refl v) s) (changeEnds (Iso.refl v) Q t) := by
  ext
  simp

omit [Canon.SymmetricMonoidalBicategory B] in
/-- Changing the ends commutes with changing the sides. -/
private theorem changeEnds_changeSides {a a' b b' : B} {u u' : a ⟶ b} {v v' : a' ⟶ b'}
    {f f₁ : a ⟶ a'} {g g₁ : b ⟶ b'} (P : u ≅ u') (Q : v ≅ v') (p : f ≅ f₁) (q : g ≅ g₁)
    (s : BicatSquare u v f g) :
    changeEnds P Q (changeSides p q s) = changeSides p q (changeEnds P Q s) := by
  ext
  simp [whisker_exchange, whisker_exchange_assoc]

/-- The square of the second factor at a 1-morphism out of the unit. -/
abbrev sndSquareIn {P : B} (c : (unit : B) ⟶ P) :
    BicatSquare (SymmetricMonoidalBicategoryData.rightUnitor (unit : B)).hom
      (SymmetricMonoidalBicategoryData.leftUnitor P).inv c (tensorHom (𝟙 (unit : B)) c) :=
  changeEnds rightUnitorUnitIso.symm (Iso.refl _) (leftUnitorNat c).mate

/-- The square of the second factor at a 1-morphism into the unit. -/
abbrev sndSquareOut {P : B} (e : P ⟶ (unit : B)) :
    BicatSquare (SymmetricMonoidalBicategoryData.leftUnitor P).inv
      (SymmetricMonoidalBicategoryData.rightUnitor (unit : B)).hom e
      (tensorHom (𝟙 (unit : B)) e) :=
  changeEnds (Iso.refl _) rightUnitorUnitIso.symm (leftUnitorNat e).mate

/-- The square of the second factor at a composite through an object is made of those at the two
factors. -/
theorem unitSquareSnd_comp {P : B} (c : (unit : B) ⟶ P) (e : P ⟶ (unit : B)) :
    unitSquareSnd (c ≫ e) = changeSides (Iso.refl (c ≫ e)) (compTensorLeft unit c e)
      (BicatSquare.comp (sndSquareIn c) (sndSquareOut e)) := by
  rw [unitSquareSnd, SymmetricMonoidalBicategory.isTransformation.leftUnitorNat_comp' c e,
    mate_changeSides, mate_comp, changeEnds_changeSides, changeEnds_comp]

end Squares

variable (B : Type u₁) [Bicategory.{w₁, v₁} B] [Canon.SymmetricMonoidalBicategory B]
  (C : Type u₂) [Bicategory.{w₂, v₂} C] [Canon.SymmetricMonoidalBicategory C]

/-- A relation of the 1- and 2-morphisms of two symmetric monoidal bicategories which puts exactly
one 2-morphism under each 2-morphism between related ends and respects composition, whiskering,
the coherence cells, tensor products and the tensorator. -/
structure CellShadow where
  /-- A 1-morphism of the second bicategory is under one of the first. -/
  Hom : ∀ {a b : B} {a' b' : C}, (a ⟶ b) → (a' ⟶ b') → Prop
  /-- A 2-morphism of the second bicategory is under one of the first. -/
  Cell : ∀ {a b : B} {a' b' : C} {f g : a ⟶ b} {f' g' : a' ⟶ b'}, (f ⟶ g) → (f' ⟶ g') → Prop
  exists_cell : ∀ {a b : B} {a' b' : C} {f g : a ⟶ b} {f' g' : a' ⟶ b'},
    Hom f f' → Hom g g' → ∀ η : f ⟶ g, ∃ θ : f' ⟶ g', Cell η θ
  unique : ∀ {a b : B} {a' b' : C} {f g : a ⟶ b} {f' g' : a' ⟶ b'} {η : f ⟶ g}
    {θ θ' : f' ⟶ g'}, Cell η θ → Cell η θ' → θ = θ'
  id : ∀ {a b : B} {a' b' : C} {f : a ⟶ b} {f' : a' ⟶ b'}, Hom f f' → Cell (𝟙 f) (𝟙 f')
  comp : ∀ {a b : B} {a' b' : C} {f g h : a ⟶ b} {f' g' h' : a' ⟶ b'} {η : f ⟶ g} {η₁ : g ⟶ h}
    {θ : f' ⟶ g'} {θ₁ : g' ⟶ h'}, Cell η θ → Cell η₁ θ₁ → Cell (η ≫ η₁) (θ ≫ θ₁)
  hom_comp : ∀ {a b c : B} {a' b' c' : C} {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'},
    Hom f f' → Hom g g' → Hom (f ≫ g) (f' ≫ g')
  whiskerLeft : ∀ {a b c : B} {a' b' c' : C} {f : a ⟶ b} {g h : b ⟶ c} {f' : a' ⟶ b'}
    {g' h' : b' ⟶ c'} {η : g ⟶ h} {θ : g' ⟶ h'}, Hom f f' → Cell η θ → Cell (f ◁ η) (f' ◁ θ)
  whiskerRight : ∀ {a b c : B} {a' b' c' : C} {f g : a ⟶ b} {h : b ⟶ c} {f' g' : a' ⟶ b'}
    {h' : b' ⟶ c'} {η : f ⟶ g} {θ : f' ⟶ g'}, Cell η θ → Hom h h' → Cell (η ▷ h) (θ ▷ h')
  associator : ∀ {a b c d : B} {a' b' c' d' : C} {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d}
    {f' : a' ⟶ b'} {g' : b' ⟶ c'} {h' : c' ⟶ d'},
    Hom f f' → Hom g g' → Hom h h' → Cell (α_ f g h).hom (α_ f' g' h').hom
  leftUnitor : ∀ {a b : B} {a' b' : C} {f : a ⟶ b} {f' : a' ⟶ b'},
    Hom (𝟙 a) (𝟙 a') → Hom f f' → Cell (λ_ f).hom (λ_ f').hom
  rightUnitor : ∀ {a b : B} {a' b' : C} {f : a ⟶ b} {f' : a' ⟶ b'},
    Hom f f' → Hom (𝟙 b) (𝟙 b') → Cell (ρ_ f).hom (ρ_ f').hom
  hom_id_unit : Hom (𝟙 (unit : B)) (𝟙 (unit : C))
  hom_tensor : ∀ {a a₁ b b₁ : B} {a' a₁' b' b₁' : C} {f : a ⟶ a₁} {g : b ⟶ b₁} {f' : a' ⟶ a₁'}
    {g' : b' ⟶ b₁'}, Hom f f' → Hom g g' → Hom (tensorHom f g) (tensorHom f' g')
  tensor : ∀ {a a₁ b b₁ : B} {a' a₁' b' b₁' : C} {f f₁ : a ⟶ a₁} {g g₁ : b ⟶ b₁}
    {f' f₁' : a' ⟶ a₁'} {g' g₁' : b' ⟶ b₁'} {η : f ⟶ f₁} {ζ : g ⟶ g₁} {θ : f' ⟶ f₁'}
    {ξ : g' ⟶ g₁'}, Cell η θ → Cell ζ ξ → Cell (tensorHom₂ η ζ) (tensorHom₂ θ ξ)
  tensorComp : ∀ {a₁ a₂ a₃ b₁ b₂ b₃ : B} {a₁' a₂' a₃' b₁' b₂' b₃' : C} {f : a₁ ⟶ a₂}
    {g : b₁ ⟶ b₂} {h : a₂ ⟶ a₃} {k : b₂ ⟶ b₃} {f' : a₁' ⟶ a₂'} {g' : b₁' ⟶ b₂'}
    {h' : a₂' ⟶ a₃'} {k' : b₂' ⟶ b₃'}, Hom f f' → Hom g g' → Hom h h' → Hom k k' →
      Cell (SymmetricMonoidalBicategoryData.tensorComp f g h k).hom
        (SymmetricMonoidalBicategoryData.tensorComp f' g' h' k').hom

namespace CellShadow

variable {B C} (U : CellShadow B C) {a a₁ a₂ b b₁ b₂ : B} {a' a₁' a₂' b' b₁' b₂' : C}

/-- Inverses lie under inverses. -/
theorem inv {f g : a ⟶ b} {f' g' : a' ⟶ b'} {e : f ≅ g} {e' : f' ≅ g'} (hf : U.Hom f f')
    (hg : U.Hom g g') (h : U.Cell e.hom e'.hom) : U.Cell e.inv e'.inv := by
  obtain ⟨θ, hθ⟩ := U.exists_cell hg hf e.inv
  have hid : θ ≫ e'.hom = 𝟙 g' := U.unique (U.comp hθ h) (by simpa using U.id hg)
  rwa [(Iso.comp_hom_eq_id e').1 hid] at hθ

/-- Under an isomorphism is an isomorphism. -/
theorem exists_iso {f g : a ⟶ b} {f' g' : a' ⟶ b'} (hf : U.Hom f f') (hg : U.Hom g g')
    (e : f ≅ g) : ∃ e' : f' ≅ g', U.Cell e.hom e'.hom := by
  obtain ⟨θ, hθ⟩ := U.exists_cell hf hg e.hom
  obtain ⟨ξ, hξ⟩ := U.exists_cell hg hf e.inv
  exact ⟨⟨θ, ξ, U.unique (U.comp hθ hξ) (by simpa using U.id hf),
    U.unique (U.comp hξ hθ) (by simpa using U.id hg)⟩, hθ⟩

/-- Composites of squares lie under composites of squares. -/
theorem square_comp {u : a ⟶ b} {v : a₁ ⟶ b₁} {w : a₂ ⟶ b₂} {f : a ⟶ a₁} {f₁ : a₁ ⟶ a₂}
    {g : b ⟶ b₁} {g₁ : b₁ ⟶ b₂} {u' : a' ⟶ b'} {v' : a₁' ⟶ b₁'} {w' : a₂' ⟶ b₂'}
    {f' : a' ⟶ a₁'} {f₁' : a₁' ⟶ a₂'} {g' : b' ⟶ b₁'} {g₁' : b₁' ⟶ b₂'}
    {s : BicatSquare u v f g} {t : BicatSquare v w f₁ g₁} {s' : BicatSquare u' v' f' g'}
    {t' : BicatSquare v' w' f₁' g₁'} (hu : U.Hom u u') (hv : U.Hom v v') (hw : U.Hom w w')
    (hf : U.Hom f f') (hf₁ : U.Hom f₁ f₁') (hg : U.Hom g g') (hg₁ : U.Hom g₁ g₁')
    (hs : U.Cell s.hom s'.hom) (ht : U.Cell t.hom t'.hom) :
    U.Cell (BicatSquare.comp s t).hom (BicatSquare.comp s' t').hom :=
  U.comp (U.associator hf hf₁ hw) (U.comp (U.whiskerLeft hf ht)
    (U.comp (U.inv (U.hom_comp (U.hom_comp hf hv) hg₁) (U.hom_comp hf (U.hom_comp hv hg₁))
      (U.associator hf hv hg₁)) (U.comp (U.whiskerRight hs hg₁) (U.associator hu hg hg₁))))

/-- A square with changed sides lies under one with changed sides. -/
theorem square_changeSides {u : a ⟶ b} {v : a₁ ⟶ b₁} {f f₁ : a ⟶ a₁} {g g₁ : b ⟶ b₁}
    {u' : a' ⟶ b'} {v' : a₁' ⟶ b₁'} {f' f₁' : a' ⟶ a₁'} {g' g₁' : b' ⟶ b₁'}
    {p : f ≅ f₁} {q : g ≅ g₁} {p' : f' ≅ f₁'} {q' : g' ≅ g₁'} {s : BicatSquare u v f g}
    {s' : BicatSquare u' v' f' g'} (hu : U.Hom u u') (hv : U.Hom v v') (hf : U.Hom f f')
    (hf₁ : U.Hom f₁ f₁') (hs : U.Cell s.hom s'.hom) (hp : U.Cell p.hom p'.hom)
    (hq : U.Cell q.hom q'.hom) :
    U.Cell (changeSides p q s).hom (changeSides p' q' s').hom :=
  U.comp (U.whiskerRight (U.inv hf hf₁ hp) hv) (U.comp hs (U.whiskerLeft hu hq))

/-- The square of the only kind between its sides lies under a square with isomorphic ends. -/
theorem exists_square {u : a ⟶ b} {v : a₁ ⟶ b₁} {f : a ⟶ a₁} {g : b ⟶ b₁} {u' u'' : a' ⟶ b'}
    {v' v'' : a₁' ⟶ b₁'} {v₀ : b₁' ⟶ a₁'} {f' : a' ⟶ a₁'} {g' : b' ⟶ b₁'}
    (i : WeakInverse v'' v₀) (h : ∀ x : f' ≅ f', x.hom = 𝟙 f') (hu : U.Hom u u')
    (hv : U.Hom v v') (hf : U.Hom f f') (hg : U.Hom g g') (s : BicatSquare u v f g)
    (t : BicatSquare u'' v'' f' g') (k : u' ≅ u'') (k₁ : v' ≅ v'') :
    ∃ s' : BicatSquare u' v' f' g', U.Cell s.hom s'.hom ∧ IsCompatible s' t k k₁ := by
  obtain ⟨s', hs⟩ := U.exists_iso (U.hom_comp hf hv) (U.hom_comp hu hg) s
  refine ⟨s', hs, ?_⟩
  rw [← square_eq_of_rigid i h (changeEnds k k₁ s') t]
  exact isCompatible_changeEnds k k₁ s'

variable {P P' : B} {Q Q' : C}

/-- The braiding of two composites through objects lies over the braiding of the composites
underneath. -/
theorem eq_endUnitBraiding {c : (unit : B) ⟶ P} {e : P ⟶ unit} {c₁ : (unit : B) ⟶ P'}
    {e₁ : P' ⟶ unit} {c' : (unit : C) ⟶ Q} {e' : Q ⟶ unit} {c₁' : (unit : C) ⟶ Q'}
    {e₁' : Q' ⟶ unit} (hc : U.Hom c c') (he : U.Hom e e') (hc₁ : U.Hom c₁ c₁')
    (he₁ : U.Hom e₁ e₁') {R₁ : (unit : C) ⟶ tensorObj unit unit}
    (hR₁ : U.Hom (SymmetricMonoidalBicategoryData.rightUnitor (unit : B)).hom R₁)
    (k₁ : R₁ ≅ (SymmetricMonoidalBicategoryData.rightUnitor (unit : C)).hom)
    {R : Q ⟶ tensorObj Q unit}
    (hR : U.Hom (SymmetricMonoidalBicategoryData.rightUnitor P).hom R)
    (k : R ≅ (SymmetricMonoidalBicategoryData.rightUnitor Q).hom)
    {L : Q' ⟶ tensorObj unit Q'}
    (hL : U.Hom (SymmetricMonoidalBicategoryData.leftUnitor P').inv L)
    (l : L ≅ (SymmetricMonoidalBicategoryData.leftUnitor Q').inv)
    (rc : ∀ x : c' ≅ c', x.hom = 𝟙 c') (re : ∀ x : e' ≅ e', x.hom = 𝟙 e')
    (rc₁ : ∀ x : c₁' ≅ c₁', x.hom = 𝟙 c₁') (re₁ : ∀ x : e₁' ≅ e₁', x.hom = 𝟙 e₁')
    {θ : (c' ≫ e') ≫ (c₁' ≫ e₁') ⟶ (c₁' ≫ e₁') ≫ (c' ≫ e')}
    (hθ : U.Cell (endUnitBraiding (c ≫ e) (c₁ ≫ e₁)).hom θ) :
    θ = (endUnitBraiding (c' ≫ e') (c₁' ≫ e₁')).hom := by
  have h1 := U.hom_id_unit
  have hu := U.hom_comp hc he
  have hv := U.hom_comp hc₁ he₁
  obtain ⟨A, hA, cA⟩ := U.exists_square
    (WeakInverse.ofEquivalence (SymmetricMonoidalBicategoryData.rightUnitor Q)) rc hR₁ hR hc
    (U.hom_tensor hc h1) (rightUnitorNat c) (rightUnitorNat c') k₁ k
  obtain ⟨A', hA', cA'⟩ := U.exists_square unitInverse re hR hR₁ he
    (U.hom_tensor he h1) (rightUnitorNat e) (rightUnitorNat e') k k₁
  obtain ⟨D, hD, cD⟩ := U.exists_square
    (WeakInverse.ofEquivalence (SymmetricMonoidalBicategoryData.leftUnitor Q')).symm rc₁ hR₁ hL
    hc₁ (U.hom_tensor h1 hc₁) (sndSquareIn c₁) (sndSquareIn c₁') k₁ l
  obtain ⟨D', hD', cD'⟩ := U.exists_square unitInverse re₁ hL hR₁ he₁
    (U.hom_tensor h1 he₁) (sndSquareOut e₁) (sndSquareOut e₁') l k₁
  have hunit := U.leftUnitor h1 h1
  have hr := U.square_changeSides hR₁ hR₁ hu hu
    (U.square_comp hR₁ hR hR₁ hc he (U.hom_tensor hc h1) (U.hom_tensor he h1) hA hA')
    (p := Iso.refl _) (p' := Iso.refl _) (U.id hu)
    (q := compTensorRight c e (unit : B)) (q' := compTensorRight c' e' (unit : C))
    (U.comp (U.tensorComp hc h1 he h1) (U.tensor (U.id hu) hunit))
  have hl := U.square_changeSides hR₁ hR₁ hv hv
    (U.square_comp hR₁ hL hR₁ hc₁ he₁ (U.hom_tensor h1 hc₁) (U.hom_tensor h1 he₁) hD hD')
    (p := Iso.refl _) (p' := Iso.refl _) (U.id hv)
    (q := compTensorLeft (unit : B) c₁ e₁) (q' := compTensorLeft (unit : C) c₁' e₁')
    (U.comp (U.tensorComp h1 hc₁ h1 he₁) (U.tensor hunit (U.id hv)))
  rw [← SymmetricMonoidalBicategory.isTransformation.rightUnitorNat_comp' c e] at hr
  rw [← unitSquareSnd_comp c₁ e₁] at hl
  have cr := (cA.comp cA').changeSides (Iso.refl _) (compTensorRight c' e' (unit : C))
  have cl := (cD.comp cD').changeSides (Iso.refl _) (compTensorLeft (unit : C) c₁' e₁')
  rw [← SymmetricMonoidalBicategory.isTransformation.rightUnitorNat_comp' c' e'] at cr
  rw [← unitSquareSnd_comp c₁' e₁'] at cl
  have hu₁ := U.hom_tensor hu h1
  have hv₁ := U.hom_tensor h1 hv
  have hs := U.square_comp hR₁ hR₁ hR₁ hu hv hu₁ hv₁ hr hl
  have ht := U.square_comp hR₁ hR₁ hR₁ hv hu hv₁ hu₁ hl hr
  have hlu := U.inv (U.hom_comp h1 hu) hu (U.leftUnitor h1 hu)
  have hrv := U.inv (U.hom_comp hv h1) hv (U.rightUnitor hv h1)
  have hq : U.Cell (interchange (c ≫ e) (c₁ ≫ e₁)).hom
      (interchange (c' ≫ e') (c₁' ≫ e₁')).hom :=
    U.comp (U.tensorComp hu h1 h1 hv) (U.comp
      (U.tensor (U.comp (U.rightUnitor hu h1) hlu) (U.comp (U.leftUnitor h1 hv) hrv))
      (U.inv (U.hom_comp hv₁ hu₁) (U.hom_tensor (U.hom_comp h1 hu) (U.hom_comp hv h1))
        (U.tensorComp h1 hv hu h1)))
  have h₁ := U.comp (U.whiskerRight hθ hR₁) ht
  have h₂ := U.comp hs (U.whiskerLeft hR₁ hq)
  rw [isNatural_endUnitBraiding (c ≫ e) (c₁ ≫ e₁)] at h₁
  exact (IsNatural.congr (cr.comp cl) (cl.comp cr) (U.unique h₁ h₂)).unique unitInverse
    (isNatural_endUnitBraiding _ _)

end CellShadow

end CobordismLow
