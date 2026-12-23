/-
Quantum shifts of complexes of tangles.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.Trace
import Canon.Lemmas.BarNatan.JonesWenzl.FarCommutation
import Canon.Lemmas.BarNatan.JonesWenzl.QuantumShift
import Canon.Lemmas.BarNatan.JonesWenzl.StackComplexUnits
import Canon.Lemmas.BarNatan.JonesWenzl.StackMapped

/-!
# Shifts commute with stacks and traces

Moving the quantum degree of every summand by `s` commutes with products of complexes, in
either factor, and with partial traces.  The unshifted identity tangle moved by `s` is the
identity tangle with shift `s`.

## Main results

* `BarNatan.nonempty_stackComplex_shiftBy`: products.
* `BarNatan.nonempty_stackComplex_shiftBy_top`, `BarNatan.nonempty_stackComplex_shiftBy_bot`:
  one moved factor.
* `BarNatan.nonempty_stackComplex_shiftedId_top`: the shifted identity on top.
* `BarNatan.traceComplexShiftByIso`: traces.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

open TemperleyLiebB (Diagram)
open ShiftedDotted

attribute [local instance] additive_mapMat

section Compose

universe v u u₁ u₂

variable {C : Type u} [Category.{v} C] [Preadditive C] {D : Type u₁} [Category.{v} D]
  [Preadditive D] {D' : Type u₁} [Category.{v} D'] [Preadditive D'] {E : Type u₂} [Category.{v} E]
  [Preadditive E] {sh : ComplexShape ℤ}

/-- A commutative square of additive functors, applied to every summand. -/
def mapSummandsSquareIso {F : C ⥤ D} {G : D ⥤ E} {F' : C ⥤ D'} {G' : D' ⥤ E} [F.Additive]
    [G.Additive] [F'.Additive] [G'.Additive] (η : F ⋙ G ≅ F' ⋙ G')
    (K : HomologicalComplex (Mat_ C) sh) :
    (G.mapMat_.mapHomologicalComplex sh).obj ((F.mapMat_.mapHomologicalComplex sh).obj K) ≅
      (G'.mapMat_.mapHomologicalComplex sh).obj ((F'.mapMat_.mapHomologicalComplex sh).obj K) :=
  HomologicalComplex.isoOfSummandEquiv (fun _ => Equiv.refl _) (fun i x => η.app ((K.X i).X x))
    fun i j _ x y => η.hom.naturality (K.d i j x y)

end Compose

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ} {a b c : ℕ}

variable (R) in
/-- Moving by `0` changes nothing. -/
def shiftByZeroIso (k : ℕ) : shiftBy R k 0 ≅ 𝟭 (ShiftedDotted R k) :=
  NatIso.ofComponents (fun X => eqToIso (eq_of_obj_eq rfl (add_zero X.obj.shift)))
    fun {X Y} f => by
      simp only [eqToIso.hom]
      refine eqToHom_square _ _ _ _ ?_
      exact HEq.rfl

/-- The slots of a stack of two moved tangles. -/
def stackSlotsShiftByIso (s t : ℤ) (X : ShiftedDotted R (b + c)) (Y : ShiftedDotted R (a + b)) :
    stackSlots ((shiftBy R (b + c) s).obj X) ((shiftBy R (a + b) t).obj Y) ≅
      (Functor.pi fun i => shiftBy R (stackSizes a b c i) (![s, t] i)).obj (stackSlots X Y) :=
  Pi.isoMk fun i => match i with
    | ⟨0, _⟩ => Iso.refl _
    | ⟨1, _⟩ => Iso.refl _

/-- Two moved tangles stack to the moved stack. -/
def stackObjShiftByIso (s t : ℤ) (X : ShiftedDotted R (b + c)) (Y : ShiftedDotted R (a + b)) :
    stackObj ((shiftBy R (b + c) s).obj X) ((shiftBy R (a + b) t).obj Y) ≅
      (shiftBy R (a + c) (s + t)).obj (stackObj X Y) :=
  (stackOp a b c R).mapIso (stackSlotsShiftByIso s t X Y) ≪≫
    ((stackArcs a b c).shiftedDotOpShiftIso (isDrawable_stackArcs a b c) ![s, t]).app
      (stackSlots X Y) ≪≫
    eqToIso (eq_of_obj_eq rfl (congrArg (_ + ·)
      (show ∑ i, ![s, t] i = s + t by simp)))

/-- The comparison is natural. -/
theorem stackObjShiftByIso_naturality (s t : ℤ) {X X' : ShiftedDotted R (b + c)}
    {Y Y' : ShiftedDotted R (a + b)} (f : X ⟶ X') (g : Y ⟶ Y') :
    stackMap ((shiftBy R (b + c) s).map f) ((shiftBy R (a + b) t).map g) ≫
        (stackObjShiftByIso s t X' Y').hom =
      (stackObjShiftByIso s t X Y).hom ≫ (shiftBy R (a + c) (s + t)).map (stackMap f g) := by
  have h1 : stackSlotsHom ((shiftBy R (b + c) s).map f) ((shiftBy R (a + b) t).map g) ≫
        (stackSlotsShiftByIso s t X' Y').hom =
      (stackSlotsShiftByIso s t X Y).hom ≫
        (Functor.pi fun i => shiftBy R (stackSizes a b c i) (![s, t] i)).map (stackSlotsHom f g) :=
    stackSlots_hom_ext
      ((Category.comp_id ((shiftBy R (b + c) s).map f)).trans
        (Category.id_comp ((shiftBy R (b + c) s).map f)).symm)
      ((Category.comp_id ((shiftBy R (a + b) t).map g)).trans
        (Category.id_comp ((shiftBy R (a + b) t).map g)).symm)
  have h1' := congrArg (stackOp a b c R).map h1
  rw [Functor.map_comp, Functor.map_comp] at h1'
  have h2 := ((stackArcs a b c).shiftedDotOpShiftIso (R := R) (isDrawable_stackArcs a b c)
    ![s, t]).hom.naturality (stackSlotsHom f g)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h1')).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h2)).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
  simp only [eqToIso.hom]
  refine eqToHom_square _ _ _ _ ?_
  exact HEq.rfl

/-- **Shifts commute with products of complexes**, adding up. -/
theorem nonempty_stackComplex_shiftBy (hc : StepsByOne sh) (s t : ℤ)
    {X : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh}
    {Y : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh} (hX : boundedAbove X)
    (hY : boundedAbove Y)
    (hX' : boundedAbove (((shiftBy R (b + c) s).mapMat_.mapHomologicalComplex sh).obj X))
    (hY' : boundedAbove (((shiftBy R (a + b) t).mapMat_.mapHomologicalComplex sh).obj Y)) :
    Nonempty (stackComplex hc (((shiftBy R (b + c) s).mapMat_.mapHomologicalComplex sh).obj X)
        (((shiftBy R (a + b) t).mapMat_.mapHomologicalComplex sh).obj Y) hX' hY' ≅
      ((shiftBy R (a + c) (s + t)).mapMat_.mapHomologicalComplex sh).obj
        (stackComplex hc X Y hX hY)) :=
  nonempty_stackComplex_map (G₁ := shiftBy R (b + c) s) (G₂ := shiftBy R (a + b) t)
    (G₃ := shiftBy R (a + c) (s + t)) (stackObjShiftByIso s t)
    (stackObjShiftByIso_naturality s t)
    hc hX hY hX' hY'

/-- **A moved upper factor moves the product.** -/
theorem nonempty_stackComplex_shiftBy_top (hc : StepsByOne sh) (s : ℤ)
    {X : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh}
    {Y : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh} (hX : boundedAbove X)
    (hY : boundedAbove Y)
    (hX' : boundedAbove (((shiftBy R (b + c) s).mapMat_.mapHomologicalComplex sh).obj X)) :
    Nonempty (stackComplex hc (((shiftBy R (b + c) s).mapMat_.mapHomologicalComplex sh).obj X) Y
        hX' hY ≅
      ((shiftBy R (a + c) s).mapMat_.mapHomologicalComplex sh).obj (stackComplex hc X Y hX hY)) := by
  have hY' := boundedAbove_mapMat (shiftBy R (a + b) 0) hY
  obtain ⟨e⟩ := nonempty_stackComplex_shiftBy hc s 0 hX hY hX' hY'
  exact ⟨stackComplexMapIso hc hX' hY hX' hY' (Iso.refl _)
      ((mapSummandsIso (shiftByZeroIso R (a + b)) Y ≪≫ mapSummandsIdIso Y).symm) ≪≫ e ≪≫
    mapSummandsIso (eqToIso (congrArg (shiftBy R (a + c)) (add_zero s))) _⟩

/-- **A moved lower factor moves the product.** -/
theorem nonempty_stackComplex_shiftBy_bot (hc : StepsByOne sh) (s : ℤ)
    {X : HomologicalComplex (Mat_ (ShiftedDotted R (b + c))) sh}
    {Y : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh} (hX : boundedAbove X)
    (hY : boundedAbove Y)
    (hY' : boundedAbove (((shiftBy R (a + b) s).mapMat_.mapHomologicalComplex sh).obj Y)) :
    Nonempty (stackComplex hc X (((shiftBy R (a + b) s).mapMat_.mapHomologicalComplex sh).obj Y)
        hX hY' ≅
      ((shiftBy R (a + c) s).mapMat_.mapHomologicalComplex sh).obj (stackComplex hc X Y hX hY)) := by
  have hX' := boundedAbove_mapMat (shiftBy R (b + c) 0) hX
  obtain ⟨e⟩ := nonempty_stackComplex_shiftBy hc 0 s hX hY hX' hY'
  exact ⟨stackComplexMapIso hc hX hY' hX' hY'
      ((mapSummandsIso (shiftByZeroIso R (b + c)) X ≪≫ mapSummandsIdIso X).symm) (Iso.refl _) ≪≫
    e ≪≫ mapSummandsIso (eqToIso (congrArg (shiftBy R (a + c)) (zero_add s))) _⟩

/-- A moved complex of one summand. -/
def shiftByOneSummandIso {k : ℕ} (r s t : ℤ) (O : Smoothing k) :
    ((shiftBy R k s).mapMat_.mapHomologicalComplex sh).obj (oneSummand sh r (of R O t)) ≅
      oneSummand sh r (of R O (t + s)) :=
  mapOneSummandIso (shiftBy R k s) r (of R O t)

/-- **The shifted identity tangle on top moves a complex.** -/
theorem nonempty_stackComplex_shiftedId_top (hc : StepsByOne sh) (s : ℤ)
    {Y : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) sh} (hY : boundedAbove Y) :
    Nonempty (stackComplex hc (oneSummand sh 0 (of R (Smoothing.ofDiagram (Diagram.id b)) s)) Y
        (boundedAbove_oneSummand 0 _) hY ≅
      ((shiftBy R (a + b) s).mapMat_.mapHomologicalComplex sh).obj Y) := by
  have hI := boundedAbove_diagramComplex R sh (Smoothing.ofDiagram (Diagram.id b))
  have hI' := boundedAbove_mapMat (shiftBy R (b + b) s) hI
  obtain ⟨e⟩ := nonempty_stackComplex_shiftBy_top hc s hI hY hI'
  obtain ⟨u⟩ := nonempty_stackComplex_id_left hc Y hI hY
  exact ⟨stackComplexMapIso hc _ hY hI' hY
      ((((shiftBy R (b + b) s).mapMat_.mapHomologicalComplex sh).mapIso
        (diagramIsoOneSummand _) ≪≫ shiftByOneSummandIso 0 s 0 _ ≪≫
          eqToIso (by rw [zero_add])).symm) (Iso.refl _) ≪≫ e ≪≫
    ((shiftBy R (a + b) s).mapMat_.mapHomologicalComplex sh).mapIso u⟩

/-- Shifts commute with partial traces. -/
def traceFunctorShiftByIso (a b l : ℕ) (s : ℤ) :
    shiftBy R ((a + l) + (b + l)) s ⋙ traceFunctor a b l R ≅
      traceFunctor a b l R ⋙ shiftBy R (a + b) s :=
  NatIso.ofComponents
    (fun X => eqToIso (eq_of_obj_eq rfl
      ((Fin.sum_univ_one fun _ : Fin 1 => X.obj.shift + s).trans
        (congrArg (· + s) (Fin.sum_univ_one fun _ : Fin 1 => X.obj.shift).symm))))
    fun {X Y} f => by
      simp only [eqToIso.hom]
      refine eqToHom_square _ _ _ _ ?_
      exact HEq.rfl

/-- **Partial traces of moved complexes.** -/
def traceComplexShiftByIso {l : ℕ} (s : ℤ)
    (K : HomologicalComplex (Mat_ (ShiftedDotted R ((a + l) + (b + l)))) sh) :
    traceComplex (((shiftBy R ((a + l) + (b + l)) s).mapMat_.mapHomologicalComplex sh).obj K) ≅
      ((shiftBy R (a + b) s).mapMat_.mapHomologicalComplex sh).obj (traceComplex K) :=
  mapSummandsSquareIso (traceFunctorShiftByIso a b l s) K

end BarNatan

end
