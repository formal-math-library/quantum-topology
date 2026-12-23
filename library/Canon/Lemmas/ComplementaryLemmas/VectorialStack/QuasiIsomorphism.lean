/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.InfinityCat.Cofinal
import Canon.Lemmas.ComplementaryLemmas.TensorQuasiIso
import Canon.Lemmas.ComplementaryLemmas.VectorialStack.SimplicialHomotopy
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Homology.Embedding.TruncLEHomology
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.CategoryTheory.Monoidal.Limits.Preserves

/-!
# Quasi-isomorphisms of complexes of vector spaces and simplicial sets

By the Dold-Kan correspondence a cochain complex of vector spaces has a simplicial set, that of its
part in degrees `≤ 0`. A quasi-isomorphism gives a homotopy equivalence of the simplicial sets.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory HomologicalComplex

noncomputable section

namespace ComplementaryLemmas

/-- Chain homotopic maps give homotopic maps of simplicial sets. -/
def simplicialSetHomotopy {k : Type u} [CommRing k] {C D : ChainComplex (ModuleCat.{u} k) ℕ}
    {f g : C ⟶ D} (h : Homotopy f g) :
    SSet.Homotopy ((simplicialSetOf k).map f) ((simplicialSetOf k).map g) :=
  have hm (f : C ⟶ D) : ((chainsAdjoint k).homEquiv _ _).symm ((simplicialSetOf k).map f) =
      (chainsAdjoint k).counit.app C ≫ f := by
    rw [Adjunction.homEquiv_counit]
    exact (chainsAdjoint k).counit.naturality f
  homotopyOfChains ((Homotopy.ofEq (hm f)).trans
    ((h.compLeft _).trans (Homotopy.ofEq (hm g).symm)))

/-- A homotopy equivalence of complexes gives one of simplicial sets. -/
theorem isHomotopyEquivalence_simplicialSetOf {k : Type u} [CommRing k]
    {C D : ChainComplex (ModuleCat.{u} k) ℕ} (e : HomotopyEquiv C D) :
    InfinityCat.IsHomotopyEquivalence ((simplicialSetOf k).map e.hom) := by
  refine ⟨(simplicialSetOf k).map e.inv, ⟨?_⟩, ⟨?_⟩⟩
  · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact simplicialSetHomotopy e.homotopyHomInvId
  · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact simplicialSetHomotopy e.homotopyInvHomId

variable {k : Type u} [Field k]

/-- A quasi-isomorphism of complexes of vector spaces is a homotopy equivalence. -/
theorem homotopyEquivalences_of_quasiIso {ι : Type} {c : ComplexShape ι}
    {C D : HomologicalComplex (ModuleCat.{u} k) c} (f : C ⟶ D) [QuasiIso f] :
    homotopyEquivalences _ _ f := by
  obtain ⟨a⟩ := FieldTheoryResults.BlobGluing.exists_homotopyEquiv_homology C
  obtain ⟨b⟩ := FieldTheoryResults.BlobGluing.exists_homotopyEquiv_homology D
  have h : IsIso (a.inv ≫ f ≫ b.hom) := isIso_of_quasiIso (fun _ _ => rfl) (fun _ _ => rfl) _
  have ha := (isIso_quotient_map_iff_homotopyEquivalences a.inv).2 ⟨a.symm, rfl⟩
  have hb := (isIso_quotient_map_iff_homotopyEquivalences b.hom).2 ⟨b, rfl⟩
  have hc : IsIso ((HomotopyCategory.quotient _ c).map (a.inv ≫ f ≫ b.hom)) := inferInstance
  rw [Functor.map_comp, Functor.map_comp, isIso_comp_left_iff, isIso_comp_right_iff] at hc
  exact (isIso_quotient_map_iff_homotopyEquivalences f).1 hc

/-- The truncation of a quasi-isomorphism is a quasi-isomorphism. -/
theorem truncLE'Map_quasiIso {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    {C : Type*} [Category* C] [Abelian C] {K L : HomologicalComplex C c'} (f : K ⟶ L) [QuasiIso f]
    (e : c.Embedding c') [e.IsTruncLE] : QuasiIso (truncLE'Map f e) := by
  have h := (quasiIso_truncGEMap_iff ((opFunctor C c').map f.op) e.op).2 fun i i' _ =>
    (quasiIsoAt_opFunctor_map_iff f i').2 inferInstance
  exact (quasiIso_unopFunctor_map_iff _).2 ((quasiIso_extendMap_iff _ e.op).1 h)

/-- **A quasi-isomorphism of complexes of vector spaces gives a homotopy equivalence of simplicial
sets.** -/
theorem isHomotopyEquivalence_spaceOf {V W : CochainComplex (ModuleCat.{u} k) ℤ} (f : V ⟶ W)
    [QuasiIso f] : InfinityCat.IsHomotopyEquivalence ((spaceOf k).map f) := by
  have := truncLE'Map_quasiIso f ComplexShape.embeddingDownNat
  obtain ⟨e, he⟩ := homotopyEquivalences_of_quasiIso
    (truncLE'Map f ComplexShape.embeddingDownNat)
  have h := isHomotopyEquivalence_simplicialSetOf e
  rw [he] at h
  exact h

variable (V : CochainComplex (ModuleCat.{u} k) ℤ)

/-- Tensoring with a complex on the left. -/
def tensorFrom : CochainComplex (ModuleCat.{u} k) ℤ ⥤ CochainComplex (ModuleCat.{u} k) ℤ :=
  (curriedTensor (ModuleCat.{u} k)).map₂CochainComplex.obj V

/-- Over a field the tensor product of a complex with a quasi-isomorphism is a quasi-isomorphism. -/
theorem quasiIso_id_tensorHom {X Y : CochainComplex (ModuleCat.{u} k) ℤ} (f : X ⟶ Y) [QuasiIso f] :
    QuasiIso (HomologicalComplex.tensorHom (𝟙 V) f) := by
  obtain ⟨e, rfl⟩ := homotopyEquivalences_of_quasiIso f
  have h {X Y : CochainComplex (ModuleCat.{u} k) ℤ} {f g : X ⟶ Y} (h : Homotopy f g) :
      Homotopy ((tensorFrom V).map f) ((tensorFrom V).map g) :=
    mapBifunctorMapHomotopy₂ (𝟙 V) h (curriedTensor (ModuleCat.{u} k)) (ComplexShape.up ℤ)
  let e' : HomotopyEquiv ((tensorFrom V).obj X) ((tensorFrom V).obj Y) :=
    { hom := (tensorFrom V).map e.hom
      inv := (tensorFrom V).map e.inv
      homotopyHomInvId := (Homotopy.ofEq ((tensorFrom V).map_comp _ _).symm).trans
        ((h e.homotopyHomInvId).trans (Homotopy.ofEq ((tensorFrom V).map_id _)))
      homotopyInvHomId := (Homotopy.ofEq ((tensorFrom V).map_comp _ _).symm).trans
        ((h e.homotopyInvHomId).trans (Homotopy.ofEq ((tensorFrom V).map_id _))) }
  exact e'.quasiIso_hom

/-- A quasi-isomorphism tensored with a complex on the right gives a homotopy equivalence. -/
theorem isHomotopyEquivalence_whiskerRight {V W : CochainComplex (ModuleCat.{u} k) ℤ} (f : V ⟶ W)
    [QuasiIso f] (X : CochainComplex (ModuleCat.{u} k) ℤ) :
    InfinityCat.IsHomotopyEquivalence ((spaceOf k).map (f ▷ X)) :=
  have : QuasiIso (f ▷ X) := quasiIso_tensorHom X f
  isHomotopyEquivalence_spaceOf (f ▷ X)

/-- A quasi-isomorphism tensored with a complex on the left gives a homotopy equivalence. -/
theorem isHomotopyEquivalence_whiskerLeft {X Y : CochainComplex (ModuleCat.{u} k) ℤ} (f : X ⟶ Y)
    [QuasiIso f] : InfinityCat.IsHomotopyEquivalence ((spaceOf k).map (V ◁ f)) :=
  have : QuasiIso (V ◁ f) := quasiIso_id_tensorHom V f
  isHomotopyEquivalence_spaceOf (V ◁ f)

end ComplementaryLemmas
