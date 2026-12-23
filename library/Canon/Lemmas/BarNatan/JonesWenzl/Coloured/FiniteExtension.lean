/-
Complexes that are a given complex up to finitely many summands with a property.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.SplittingTrans
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.SummandSplitting

/-!
# Finite extensions

`BarNatan.IsFiniteExtension P A K` says that `K` is homotopy equivalent to a twisted sum with
subcomplex `A` whose quotient has finite length and only summands satisfying `P`.  The relation is
reflexive and transitive, invariant under homotopy equivalences of both complexes, and carried
along additive functors.

## Main results

* `BarNatan.IsFiniteExtension.of_splitting`: a split extension by a quotient with such a model.
* `BarNatan.IsFiniteExtension.trans`: transitivity.
* `BarNatan.IsFiniteExtension.map`: additive functors.
-/

open CategoryTheory Limits

noncomputable section

namespace BarNatan

universe v u u'

variable {C : Type u} [Category.{v} C] [Preadditive C] {c : ComplexShape ℤ}

open TwistedSum

attribute [local instance] additive_mapMat

/-- An additive functor on the summands carries split extensions to split extensions. -/
def TwistedSum.Splitting.mapFunctor {D : Type u'} [Category.{v} D] [Preadditive D] (F : C ⥤ D)
    [F.Additive] {A B K : HomologicalComplex (Mat_ C) c} (s : Splitting A B K) :
    Splitting ((F.mapMat_.mapHomologicalComplex c).obj A)
      ((F.mapMat_.mapHomologicalComplex c).obj B) ((F.mapMat_.mapHomologicalComplex c).obj K) where
  incl := (F.mapMat_.mapHomologicalComplex c).map s.incl
  proj := (F.mapMat_.mapHomologicalComplex c).map s.proj
  ret i := F.mapMat_.map (s.ret i)
  sec i := F.mapMat_.map (s.sec i)
  incl_ret i :=
    ((F.mapMat_.map_comp _ _).symm.trans (congrArg F.mapMat_.map (s.incl_ret i))).trans
      (F.mapMat_.map_id _)
  sec_proj i :=
    ((F.mapMat_.map_comp _ _).symm.trans (congrArg F.mapMat_.map (s.sec_proj i))).trans
      (F.mapMat_.map_id _)
  total i :=
    ((congrArg₂ (· + ·) (F.mapMat_.map_comp _ _).symm (F.mapMat_.map_comp _ _).symm).trans
      (F.mapMat_.map_add).symm).trans
      ((congrArg F.mapMat_.map (s.total i)).trans (F.mapMat_.map_id _))
  incl_proj i :=
    ((F.mapMat_.map_comp _ _).symm.trans (congrArg F.mapMat_.map (s.incl_proj i))).trans
      (F.mapMat_.map_zero _ _)

/-- `K` is homotopy equivalent to a twisted sum with subcomplex `A` and a quotient of finite
length every summand of which satisfies `P`. -/
def IsFiniteExtension (P : C → Prop) (A K : HomologicalComplex (Mat_ C) c) : Prop :=
  ∃ (Q : HomologicalComplex (Mat_ C) c) (t : Twist A Q), {i | Nonempty (Q.X i).ι}.Finite ∧
    (∀ i x, P ((Q.X i).X x)) ∧ Nonempty (HomotopyEquiv K (twistedSum t))

namespace IsFiniteExtension

variable {P : C → Prop} {A A' B K K' : HomologicalComplex (Mat_ C) c}

/-- A split extension whose quotient has a model with summands in `P`. -/
theorem of_splitting (s : Splitting A B K) (hB : HasModel (fun _ => P) B) :
    IsFiniteExtension P A K := by
  obtain ⟨Q, ⟨e⟩, hf, hP⟩ := hB
  obtain ⟨t, ht⟩ := s.exists_replace (HomotopyEquiv.refl A) e
  exact ⟨Q, t, hf, hP, ht⟩

/-- Every complex is an extension of itself. -/
theorem refl (A : HomologicalComplex (Mat_ C) c) : IsFiniteExtension P A A := by
  let Z : HomologicalComplex (Mat_ C) c :=
    { X := fun _ => ⟨PEmpty, PEmpty.elim⟩
      d := fun _ _ => 0 }
  let s : Splitting A Z A :=
    { incl := 𝟙 A
      proj := 0
      ret := fun i => 𝟙 _
      sec := fun i => 0
      incl_ret := fun i => Category.id_comp _
      sec_proj := fun i => by ext x; exact x.elim
      total := fun i => by simp
      incl_proj := fun i => comp_zero }
  exact of_splitting s (HasModel.self (Set.finite_empty.subset fun _ ⟨x⟩ => x.elim)
    fun _ x => x.elim)

/-- Homotopy equivalent complexes at both ends. -/
theorem congr (h : IsFiniteExtension P A K) (eA : HomotopyEquiv A A') (eK : HomotopyEquiv K K') :
    IsFiniteExtension P A' K' := by
  obtain ⟨Q, t, hf, hP, ⟨e⟩⟩ := h
  obtain ⟨t', ⟨e'⟩⟩ := TwistedSum.exists_replace t eA (HomotopyEquiv.refl Q)
  exact ⟨Q, t', hf, hP, ⟨(eK.symm.trans e).trans e'⟩⟩

/-- **Transitivity.** -/
theorem trans (h₁ : IsFiniteExtension P A B) (h₂ : IsFiniteExtension P B K) :
    IsFiniteExtension P A K := by
  obtain ⟨Q₁, t₁, hf₁, hP₁, ⟨e₁⟩⟩ := h₁
  obtain ⟨Q₂, t₂, hf₂, hP₂, ⟨e₂⟩⟩ := h₂
  obtain ⟨t₃, ⟨e₃⟩⟩ := TwistedSum.exists_replace t₂ e₁ (HomotopyEquiv.refl Q₂)
  let s := (twistedSumSplitting t₁).trans (twistedSumSplitting t₃)
  refine (of_splitting s (HasModel.self ((hf₁.union hf₂).subset ?_) fun i x => ?_)).congr
    (HomotopyEquiv.refl A) (e₂.trans e₃).symm
  · rintro i ⟨x | x⟩
    exacts [Or.inl ⟨x⟩, Or.inr ⟨x⟩]
  · rcases x with x | x
    exacts [hP₁ i x, hP₂ i x]

/-- **Additive functors carry extensions along.** -/
theorem map {D : Type u'} [Category.{v} D] [Preadditive D] (F : C ⥤ D) [F.Additive]
    {P' : D → Prop} (h : IsFiniteExtension P A K) (hP : ∀ X, P X → P' (F.obj X)) :
    IsFiniteExtension P' ((F.mapMat_.mapHomologicalComplex c).obj A)
      ((F.mapMat_.mapHomologicalComplex c).obj K) := by
  obtain ⟨Q, t, hf, hPQ, ⟨e⟩⟩ := h
  exact (of_splitting ((twistedSumSplitting t).mapFunctor F)
    (HasModel.map (H := fun _ => P') F (G := fun _ => P) (HasModel.self hf hPQ)
      fun _ X => hP X)).congr (HomotopyEquiv.refl _) (F.mapMat_.mapHomotopyEquiv e).symm

end IsFiniteExtension

end BarNatan

end
