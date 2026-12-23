/-
Splitting a filtration in two, on the filtered derived category.
-/
import Canon.Lemmas.ComplementaryLemmas.FilteredImage.Split
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Splitting a filtration in two, on the filtered derived category

The functor `K ↦ F^1 K ⊕ K/F^1 K` of finitely filtered complexes descends to the filtered derived
category. It does not change the graded pieces, but it is not isomorphic to the identity: the cone
of the identity of an object `M`, filtered with `F^1 = M` and `F^2 = 0`, is acyclic, and its image
contains `M` as a summand. So a functor of filtered derived categories is not determined by its
effect on the graded pieces.

## Main definitions

* `derivedSplit`: the functor.
* `derivedSplitGrIso`: it does not change the graded pieces.
* `coneFiltered`: the cone of the identity of a complex `K`, filtered with `F^1 = K` and `F^2 = 0`.

## Main results

* `isEmpty_derivedSplit_iso`: it changes an acyclic filtered complex whose `F^1` is not acyclic.
-/

noncomputable section

namespace ComplementaryLemmas.FilteredSplit

open CategoryTheory Limits Opposite CochainComplex ZeroObject

universe w v u

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- Splitting a filtration in two, on the filtered derived category. -/
def derivedSplit : FilteredDerivedCategory C ⥤ FilteredDerivedCategory C :=
  Localization.lift (split C ⋙ (Filtered.quasiIso C).Q)
    (fun _ _ f hf ↦ Localization.inverts (Filtered.quasiIso C).Q (Filtered.quasiIso C) _
      (quasiIso_split f hf)) (Filtered.quasiIso C).Q

/-- It is computed by splitting filtered complexes. -/
def derivedSplitFac :
    (Filtered.quasiIso C).Q ⋙ derivedSplit C ≅ split C ⋙ (Filtered.quasiIso C).Q :=
  Localization.fac _ _ _

section HasDerivedCategory

variable [HasDerivedCategory.{w} C]

/-- The graded pieces of a filtered complex. -/
def grFac (p : ℤ) : (Filtered.quasiIso C).Q ⋙ FilteredDerivedCategory.gr p ≅
    (IsFiniteFiltration C).ι ⋙ gr p ⋙ DerivedCategory.Q :=
  eqToIso (Localization.Construction.fac _ _)

/-- **Splitting in two does not change the graded pieces.** -/
def derivedSplitGrIso (p : ℤ) :
    derivedSplit C ⋙ FilteredDerivedCategory.gr p ≅ FilteredDerivedCategory.gr p :=
  Localization.liftNatIso (Filtered.quasiIso C).Q (Filtered.quasiIso C)
    ((Filtered.quasiIso C).Q ⋙ derivedSplit C ⋙ FilteredDerivedCategory.gr p)
    ((Filtered.quasiIso C).Q ⋙ FilteredDerivedCategory.gr p) _ _
    (Functor.isoWhiskerRight (derivedSplitFac C) (FilteredDerivedCategory.gr p) ≪≫
      Functor.isoWhiskerLeft (split C) (grFac C p) ≪≫
      Functor.isoWhiskerLeft (IsFiniteFiltration C).ι
        (Functor.isoWhiskerRight (grIso p) DerivedCategory.Q) ≪≫ (grFac C p).symm)

variable {C}

/-- A complex is zero in the derived category exactly when it is acyclic. -/
theorem isZero_Q_obj_iff (K : CochainComplex C ℤ) :
    IsZero (DerivedCategory.Q.obj K) ↔ K.Acyclic := by
  refine ⟨fun h n ↦ ?_, fun h ↦ ?_⟩
  · rw [K.exactAt_iff_isZero_homology]
    exact (((DerivedCategory.homologyFunctor C n).map_isZero h).of_iso
      ((DerivedCategory.homologyFunctorFactors C n).app K).symm)
  · have : QuasiIso (0 : K ⟶ K) := ⟨fun n ↦ by
      rw [quasiIsoAt_iff_isIso_homologyMap]
      have := (K.exactAt_iff_isZero_homology n).1 (h n)
      exact isIso_of_source_target_iso_zero _ this.isoZero this.isoZero⟩
    have h₀ := (DerivedCategory.isIso_Q_map_iff_quasiIso C (0 : K ⟶ K)).2 this
    rw [Functor.map_zero] at h₀
    exact (IsZero.iff_id_eq_zero _).2 (isIsoZeroSelfEquiv _ h₀)

/-- **Splitting in two changes a filtered complex** that is acyclic and has a part `F^1` that is
not. -/
theorem isEmpty_derivedSplit_iso {X : Filtered C} (h : (X.obj.obj (op ⊥)).Acyclic)
    (h' : ¬ (X.obj.obj (op one)).Acyclic) :
    IsEmpty ((derivedSplit C).obj ((Filtered.quasiIso C).Q.obj X) ≅
      (Filtered.quasiIso C).Q.obj X) := by
  refine ⟨fun e ↦ h' ?_⟩
  let e' : DerivedCategory.Q.obj ((sum.obj X.obj).obj (op ⊥)) ≅
      DerivedCategory.Q.obj (X.obj.obj (op ⊥)) :=
    (FilteredDerivedCategory.forget C).mapIso (((derivedSplitFac C).app X).symm ≪≫ e)
  have hs := ((isZero_Q_obj_iff _).2 h).of_iso e'
  have hi : (biprod.inl : sub ⟶ sum).app X.obj ≫ (biprod.fst : sum ⟶ sub).app X.obj = 𝟙 _ :=
    congr_app (biprod.inl_fst (X := sub) (Y := quot)) X.obj
  have : IsSplitMono (((biprod.inl : sub ⟶ sum).app X.obj).app (op ⊥)) :=
    ⟨⟨_, congr_app hi (op ⊥)⟩⟩
  have hz := hs.of_mono (DerivedCategory.Q.map (((biprod.inl : sub ⟶ sum).app X.obj).app (op ⊥)))
  have := isIso_map_of_eq X.obj (le_max_right ⊥ one) (max_eq_right bot_le).symm
  exact (isZero_Q_obj_iff _).1 (hz.of_iso
    (DerivedCategory.Q.mapIso (asIso (X.obj.map (homOfLE (le_max_right ⊥ one)).op)).symm))

end HasDerivedCategory

section TwoStep

variable {C} {A B : CochainComplex C ℤ} (f : A ⟶ B)

/-- The place of an index: up to 0, up to 1, above 1. -/
def place (i : WithBot (WithTop ℤ)) : Fin 3 :=
  if i ≤ ((0 : ℤ) : WithTop ℤ) then 0 else if i ≤ one then 1 else 2

/-- The place grows with the index. -/
theorem monotone_place : Monotone place := by
  intro i j h
  by_cases hi : i ≤ ((0 : ℤ) : WithTop ℤ)
  · rw [place, if_pos hi]
    exact Fin.zero_le _
  · have hj : ¬ j ≤ ((0 : ℤ) : WithTop ℤ) := fun hj ↦ hi (h.trans hj)
    by_cases hj' : j ≤ one
    · rw [place, place, if_neg hi, if_neg hj, if_pos (h.trans hj'), if_pos hj']
    · rw [place.eq_def j, if_neg hj, if_neg hj']
      exact Fin.le_last _

/-- The diagram `B ⊇ A ⊇ 0` of a map `A ⟶ B`. -/
def twoStepDiagram : (Fin 3)ᵒᵖ ⥤ CochainComplex C ℤ :=
  (ComposableArrows.mk₂ f.op (0 : op A ⟶ op (0 : CochainComplex C ℤ))).leftOp

/-- The maps of the diagram between equal places are isomorphisms. -/
theorem isIso_twoStepDiagram_map {a b : Fin 3} (u : a ⟶ b) (h : a = b) :
    IsIso ((twoStepDiagram f).map u.op) := by
  subst h
  rw [Subsingleton.elim u (𝟙 a), op_id, CategoryTheory.Functor.map_id]
  infer_instance

/-- The last object of the diagram is zero. -/
theorem isZero_twoStepDiagram_obj : IsZero ((twoStepDiagram f).obj (op 2)) :=
  isZero_zero (CochainComplex C ℤ)

/-- The maps of the diagram of a monomorphism are monomorphisms. -/
theorem mono_twoStepDiagram_map [Mono f] {a b : Fin 3} (u : a ⟶ b) :
    Mono ((twoStepDiagram f).map u.op) := by
  by_cases h : a = b
  · have := isIso_twoStepDiagram_map f u h
    infer_instance
  by_cases hb : b = 2
  · subst hb
    exact ⟨fun _ _ _ ↦ (isZero_twoStepDiagram_obj f).eq_of_tgt _ _⟩
  obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 1 := by
    have := leOfHom u
    omega
  exact inferInstanceAs (Mono f)

/-- A monomorphism `A ⟶ B` of complexes as the finite filtration of `B` with `F^1 = A` and
`F^2 = 0`. -/
def twoStep [Mono f] : Filtered C :=
  ⟨monotone_place.functor.op ⋙ twoStepDiagram f,
    fun _ _ _ ↦ mono_twoStepDiagram_map f _, 0, 2, fun i hi ↦
      isIso_twoStepDiagram_map f _ (show place ⊥ = place i by
        rw [place, place, if_pos bot_le, if_pos hi]), fun i hi ↦ by
        have h₀ : ¬ i ≤ ((0 : ℤ) : WithTop ℤ) := fun h ↦ by
          have := hi.trans h
          norm_cast at this
        have h₁ : ¬ i ≤ one := fun h ↦ by
          have := hi.trans h
          rw [one] at this
          norm_cast at this
        have : place i = 2 := (if_neg h₀).trans (if_neg h₁)
        change IsZero ((twoStepDiagram f).obj (op (place i)))
        rw [this]
        exact isZero_twoStepDiagram_obj f⟩

/-- The whole complex is at place 0. -/
theorem place_bot : place ⊥ = 0 := if_pos bot_le

/-- The part `F^1` is at place 1. -/
theorem place_one : place one = 1 :=
  (if_neg (by rw [one]; norm_cast)).trans (if_pos le_rfl)

/-- The whole of `twoStep f` is `B`. -/
def twoStepBot [Mono f] : (twoStep f).obj.obj (op ⊥) ≅ B :=
  eqToIso (congrArg (fun a ↦ (twoStepDiagram f).obj (op a)) place_bot)

/-- The part `F^1` of `twoStep f` is `A`. -/
def twoStepOne [Mono f] : (twoStep f).obj.obj (op one) ≅ A :=
  eqToIso (congrArg (fun a ↦ (twoStepDiagram f).obj (op a)) place_one)

end TwoStep

section Cone

variable {C} (K : CochainComplex C ℤ)

instance mono_inr_id : Mono (mappingCone.inr (𝟙 K)) :=
  HomologicalComplex.mono_of_mono_f _ fun n ↦
    mono_of_mono_fac (mappingCone.inr_f_snd_v (𝟙 K) n)

/-- The cone of the identity of `K`, filtered with `F^1 = K` and `F^2 = 0`. -/
def coneFiltered : Filtered C := twoStep (mappingCone.inr (𝟙 K))

/-- The whole of `coneFiltered K` is the cone of the identity, so it is acyclic. -/
theorem acyclic_coneFiltered : ((coneFiltered K).obj.obj (op ⊥)).Acyclic := fun n ↦ by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  have h : IsZero ((mappingCone (𝟙 K)).homology n) := by
    rw [IsZero.iff_id_eq_zero, ← HomologicalComplex.homologyMap_id,
      (mappingCone.homotopyToZeroOfId K).homologyMap_eq, HomologicalComplex.homologyMap_zero]
  exact h.of_iso ((HomologicalComplex.homologyFunctor C _ n).mapIso
    (twoStepBot (mappingCone.inr (𝟙 K))))

/-- The part `F^1` of `coneFiltered K` is `K`. -/
def coneFilteredOne : (coneFiltered K).obj.obj (op one) ≅ K := twoStepOne _

/-- A nonzero object, as a complex, is not acyclic. -/
theorem not_acyclic_single {M : C} (h : ¬ IsZero M) (L : CochainComplex C ℤ)
    (e : L ≅ (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj M) : ¬ L.Acyclic := fun hL ↦
  h (((L.exactAt_iff_isZero_homology 0).1 (hL 0)).of_iso
    (((HomologicalComplex.homologyFunctor C _ 0).mapIso e ≪≫
      HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 M).symm))

end Cone

end ComplementaryLemmas.FilteredSplit

end
