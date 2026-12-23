/-
Endomorphisms passed around a loop of a dual pair, in grids of powers.
-/
import Canon.Lemmas.CobordismLow.SlidPassage
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.Faithful.Moves
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.DualEquivalence
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Linked

/-!
# Passing an endomorphism around a loop of a dual pair

A slide of an endomorphism of an object off the evaluation to a partner on the dual, and a mate of
this slide at a cup, pass the endomorphism around loops. Where the endomorphisms are powers in a
grid, the partner is the inverse power of the dual, the exchange is that of the grid and the
passage is a shift of a trace.

## Main definitions

* `CobordismLow.loopShift`: the passage, on loops of composites.
* `CobordismLow.gridMate`: the mate of the slide in the grid.

## Main results

* `CobordismLow.loopShift_eq_shift`: passages are shifts.
-/

universe w v u

open CategoryTheory Bicategory CategoryTheory.Prod

noncomputable section

namespace CobordismLow

open Canon Canon.SymmetricMonoidalBicategoryData Canon.SymmetricMonoidalBicategory

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- A loop: a cup, an endomorphism of the object and the evaluation. -/
abbrev loopThrough {a b : M} (ev : tensorObj a b ⟶ unit) (C : (unit : M) ⟶ tensorObj a b)
    (f : a ⟶ a) : (unit : M) ⟶ unit :=
  (C ≫ tensorHom f (𝟙 b)) ≫ ev

section Shift

variable {a b : M} {ev : tensorObj a b ⟶ unit} {C : (unit : M) ⟶ tensorObj a b}
  {g : a ⟶ a} {l : b ⟶ b} (slide : tensorHom g (𝟙 b) ≫ ev ≅ tensorHom (𝟙 a) l ≫ ev)
  (mate : C ≫ tensorHom g (𝟙 b) ≅ C ≫ tensorHom (𝟙 a) l) (f : a ⟶ a)

/-- The second factor of the loop of a composite passed around it. -/
def loopShift : loopThrough ev C (f ≫ g) ⟶ loopThrough ev C (g ≫ f) :=
  (C ◁ (compTensorRight f g b).inv) ▷ ev ≫ SlidPowers.passage (interchange f l) slide mate ≫
    (C ◁ (compTensorRight g f b).hom) ▷ ev

end Shift

variable {a b : M} (W : IntPowers a) (V : IntPowers b)

/-- An isomorphism with a power, on the dual alone. -/
abbrev gridPartner {l : b ⟶ b} {i : ℤ} (γ : l ≅ V.pow i) :
    tensorHom (𝟙 a) l ≅ gridPow W V (0, i) :=
  tensorIso W.zero.symm γ

/-- A 2-morphism of tensor products carried over a comparison of composites. -/
theorem gridAdd_natural {i j k : ℤ × ℤ} (h : i + j = k) {f f' : a ⟶ a} {g g' : b ⟶ b}
    (α : f ⟶ W.pow i.1) (β : g ⟶ V.pow i.2) (α' : f' ⟶ W.pow j.1) (β' : g' ⟶ V.pow j.2) :
    tensorHom₂ α β ▷ tensorHom f' g' ≫ gridPow W V i ◁ tensorHom₂ α' β' ≫
        (gridAdd W V h).hom =
      (tensorComp f g f' g').hom ≫
        tensorHom₂ (α ▷ f' ≫ W.pow i.1 ◁ α' ≫ (W.add (congrArg Prod.fst h)).hom)
          (β ▷ g' ≫ V.pow i.2 ◁ β' ≫ (V.add (congrArg Prod.snd h)).hom) := by
  rw [gridAdd_hom, reassoc_of% whiskerLeft_tensorHom₂_tensorComp _ _ α' β',
    reassoc_of% tensorHom₂_whiskerRight_tensorComp α β]
  simp only [← HomFunctor.tensorHom₂_comp]

omit [SymmetricMonoidalBicategory M] in
/-- A letter of the power zero disappears behind. -/
theorem add_zero_letter {x : M} (W : IntPowers x) {f : x ⟶ x} {i : ℤ} (χ : f ⟶ W.pow i) :
    χ ▷ 𝟙 x ≫ W.pow i ◁ W.zero.inv ≫ (W.add (Int.add_zero i)).hom = (ρ_ f).hom ≫ χ := by
  rw [W.add_zero, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp,
    rightUnitor_naturality]

omit [SymmetricMonoidalBicategory M] in
/-- A letter of the power zero disappears in front. -/
theorem zero_add_letter {x : M} (W : IntPowers x) {f : x ⟶ x} {i : ℤ} (χ : f ⟶ W.pow i) :
    W.zero.inv ▷ f ≫ W.pow 0 ◁ χ ≫ (W.add (Int.zero_add i)).hom = (λ_ f).hom ≫ χ := by
  rw [W.zero_add, ← whisker_exchange_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp, leftUnitor_naturality]

/-- The interchange is the exchange of the grid. -/
theorem interchange_gridLetter {ev : tensorObj a b ⟶ unit} {f : a ⟶ a} {i : ℤ} (χ : f ≅ W.pow i)
    {l : b ⟶ b} {j : ℤ}
    (γ : l ≅ V.pow j) {φ : ∀ k, gridPow W V (k, k) ≫ ev ≅ ev}
    (hφ : ∀ {k l m : ℤ} (h : k + l = m), ((diagPowers W V).add h).hom ▷ ev ≫ (φ m).hom =
      (α_ _ _ _).hom ≫ gridPow W V (k, k) ◁ (φ l).hom ≫ (φ k).hom) :
    (interchange f l).hom ≫ tensorHom (𝟙 a) l ◁ (gridLetter W V χ).hom ≫
        (gridPartner W V γ).hom ▷ gridPow W V (i, 0) =
      (gridLetter W V χ).hom ▷ tensorHom (𝟙 a) l ≫ gridPow W V (i, 0) ◁ (gridPartner W V γ).hom ≫
        ((gridPowers W V φ hφ).swap (i, 0) (0, j)).hom := by
  have h : ((i, 0) : ℤ × ℤ) + (0, j) = (i, j) := by simp
  have h' : ((0, j) : ℤ × ℤ) + (i, 0) = (i, j) := by simp
  have hs : ((gridPowers W V φ hφ).swap (i, 0) (0, j)).hom =
      (gridAdd W V h).hom ≫ (gridAdd W V h').inv :=
    (Iso.eq_comp_inv _).2 ((gridPowers W V φ hφ).swap_add h h')
  have key : ((interchange f l).hom ≫ tensorHom (𝟙 a) l ◁ tensorHom₂ χ.hom V.zero.inv ≫
      tensorHom₂ W.zero.inv γ.hom ▷ gridPow W V (i, 0)) ≫ (gridAdd W V h').hom =
      tensorHom₂ χ.hom V.zero.inv ▷ tensorHom (𝟙 a) l ≫
        gridPow W V (i, 0) ◁ tensorHom₂ W.zero.inv γ.hom ≫ (gridAdd W V h).hom := ?_
  · refine ((Iso.eq_comp_inv _).2 key).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg _ ?_)
    exact (Category.assoc _ _ _).trans (congrArg _ hs.symm)
  simp only [Category.assoc]
  rw [whisker_exchange_assoc]
  erw [gridAdd_natural W V h' W.zero.inv γ.hom χ.hom V.zero.inv,
    gridAdd_natural W V h χ.hom V.zero.inv W.zero.inv γ.hom]
  rw [zero_add_letter, zero_add_letter, add_zero_letter, add_zero_letter]
  change ((tensorComp f (𝟙 b) (𝟙 a) l).hom ≫
    tensorHom₂ ((ρ_ f).hom ≫ (λ_ f).inv) ((λ_ l).hom ≫ (ρ_ l).inv) ≫
      (tensorComp (𝟙 a) l f (𝟙 b)).inv) ≫ (tensorComp (𝟙 a) l f (𝟙 b)).hom ≫ _ = _
  simp [← HomFunctor.tensorHom₂_comp]

/-- Letters of composites are sums of letters. -/
theorem gridLetter_comp {f g : a ⟶ a} {i j n : ℤ} (χ : f ≅ W.pow i) (χ' : g ≅ W.pow j)
    (h : i + j = n) (h' : ((i, 0) : ℤ × ℤ) + (j, 0) = (n, 0)) :
    (gridLetter W V χ).hom ▷ tensorHom g (𝟙 b) ≫ gridPow W V (i, 0) ◁ (gridLetter W V χ').hom ≫
        (gridAdd W V h').hom =
      (compTensorRight f g b).hom ≫
        tensorHom₂ (χ.hom ▷ g ≫ W.pow i ◁ χ'.hom ≫ (W.add h).hom) V.zero.inv := by
  change tensorHom₂ χ.hom V.zero.inv ▷ tensorHom g (𝟙 b) ≫
      gridPow W V (i, 0) ◁ tensorHom₂ χ'.hom V.zero.inv ≫ _ =
    ((tensorComp f (𝟙 b) g (𝟙 b)).hom ≫ tensorHom₂ (𝟙 (f ≫ g)) (λ_ (𝟙 b)).hom) ≫ _
  refine (gridAdd_natural W V h' χ.hom V.zero.inv χ'.hom V.zero.inv).trans ?_
  rw [Category.assoc, ← HomFunctor.tensorHom₂_comp, Category.id_comp]
  exact congrArg _ (congrArg _ (zero_add_letter V V.zero.inv))

variable {d : DualData a} (W : IntPowers a) (V : IntPowers d.dual)
  {φ : ∀ k, gridPow W V (k, k) ≫ d.ev ≅ d.ev}
  (hφ : ∀ {k l m : ℤ} (h : k + l = m), ((diagPowers W V).add h).hom ▷ d.ev ≫ (φ m).hom =
    (α_ _ _ _).hom ≫ gridPow W V (k, k) ◁ (φ l).hom ≫ (φ k).hom)
  {g : a ⟶ a} {l : d.dual ⟶ d.dual} {j : ℤ} (χ' : g ≅ W.pow j)
  (slide : tensorHom g (𝟙 d.dual) ≫ d.ev ≅ tensorHom (𝟙 a) l ≫ d.ev)

/-- Where the endomorphism is a power, its partner is the inverse power of the dual, compatibly
with the slides of the grid. -/
theorem exists_gridPartner : ∃ γ : l ≅ V.pow (-j),
    slide.hom ≫ (gridPartner W V γ).hom ▷ d.ev =
      (gridLetter W V χ').hom ▷ d.ev ≫ ((gridPowers W V φ hφ).slideSide j).hom := by
  have := d.isEquivalence_evFunctor d.dual
  let s : tensorHom (𝟙 a) l ≫ d.ev ≅ tensorHom (𝟙 a) (V.pow (-j)) ≫ d.ev :=
    slide.symm ≪≫ whiskerRightIso (gridLetter W V χ') d.ev ≪≫
      (gridPowers W V φ hφ).slideSide j ≪≫
        whiskerRightIso (tensorIso W.zero (Iso.refl (V.pow (-j)))) d.ev
  refine ⟨(d.evFunctor d.dual).preimageIso s, ?_⟩
  have e : tensorHom₂ (𝟙 (𝟙 a)) ((d.evFunctor d.dual).preimageIso s).hom ▷ d.ev = s.hom :=
    (d.evFunctor d.dual).map_preimage s.hom
  generalize (d.evFunctor d.dual).preimageIso s = γ at e ⊢
  rw [show (gridPartner W V γ).hom =
      tensorHom₂ (𝟙 (𝟙 a)) γ.hom ≫ tensorHom₂ W.zero.inv (𝟙 (V.pow (-j))) from by
    rw [← HomFunctor.tensorHom₂_comp, Category.id_comp, Category.comp_id]; rfl,
    comp_whiskerRight, reassoc_of% e]
  change slide.hom ≫ (slide.inv ≫ _ ≫ _ ≫ tensorHom₂ W.zero.hom (𝟙 _) ▷ d.ev) ≫ _ = _
  simp [← comp_whiskerRight, ← HomFunctor.tensorHom₂_comp, gridPowers]
  erw [HomFunctor.tensorHom₂_id, id_whiskerRight, Category.comp_id]

variable {C : (unit : M) ⟶ tensorObj a d.dual}
  (mate : C ≫ tensorHom g (𝟙 d.dual) ≅ C ≫ tensorHom (𝟙 a) l)

/-- The mate of the slide, in the grid. -/
def gridMate :
    C ≫ (gridPowers W V φ hφ).pow (0, -j) ≅ C ≫ (gridPowers W V φ hφ).pow (j, 0) :=
  (gridPowers W V φ hφ).mateOf (gridLetter W V χ')
    (gridPartner W V (exists_gridPartner W V hφ χ' slide).choose) mate

/-- Passing an endomorphism around a loop is a shift of the trace. -/
theorem loopShift_eq_shift {f : a ⟶ a} {i n : ℤ} (χ : f ≅ W.pow i) (h : i + j = n)
    (h' : j + i = n) :
    loopShift slide mate f ≫
        (C ◁ tensorHom₂ (χ'.hom ▷ f ≫ W.pow j ◁ χ.hom ≫ (W.add h').hom) V.zero.inv) ▷ d.ev =
      (C ◁ tensorHom₂ (χ.hom ▷ g ≫ W.pow i ◁ χ'.hom ≫ (W.add h).hom) V.zero.inv) ▷ d.ev ≫
        (gridPowers W V φ hφ).shift
          ((gridPowers W V φ hφ).cupSlide (gridMate W V hφ χ' slide mate)) n := by
  have h₁ : ((i, 0) : ℤ × ℤ) + (j, 0) = (n, 0) := by simp [h]
  have h₂ : ((j, 0) : ℤ × ℤ) + (i, 0) = (n, 0) := by simp [h']
  have e : ∀ {x y : a ⟶ a} {p q : ℤ} (ξ : x ≅ W.pow p) (η : y ≅ W.pow q) (e : p + q = n)
      (e' : ((p, 0) : ℤ × ℤ) + (q, 0) = (n, 0)),
      (C ◁ tensorHom₂ (ξ.hom ▷ y ≫ W.pow p ◁ η.hom ≫ (W.add e).hom) V.zero.inv) ▷ d.ev =
        (C ◁ (compTensorRight x y d.dual).inv) ▷ d.ev ≫
          (C ◁ ((gridLetter W V ξ).hom ▷ tensorHom y (𝟙 d.dual) ≫
            gridPow W V (p, 0) ◁ (gridLetter W V η).hom ≫ (gridAdd W V e').hom)) ▷ d.ev := by
    intro x y p q ξ η e e'
    rw [gridLetter_comp W V ξ η e e', ← comp_whiskerRight, ← whiskerLeft_comp,
      Iso.inv_hom_id_assoc]
  rw [e χ' χ h' h₂, e χ χ' h h₁, loopShift, Category.assoc, Category.assoc,
    ← comp_whiskerRight_assoc (C ◁ (compTensorRight g f d.dual).hom), ← whiskerLeft_comp,
    Iso.hom_inv_id, whiskerLeft_id, id_whiskerRight, Category.id_comp]
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg _ ((gridPowers W V φ hφ).passage_eq_shift (gridLetter W V χ')
    (gridPartner W V (exists_gridPartner W V hφ χ' slide).choose)
    (exists_gridPartner W V hφ χ' slide).choose_spec mate (gridLetter W V χ)
    (interchange_gridLetter W V χ _ hφ) h₁ h₂)

end CobordismLow
