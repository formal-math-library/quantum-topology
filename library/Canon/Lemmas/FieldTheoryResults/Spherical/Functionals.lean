/-
Functionals on finite semisimple linear categories.
-/
import Canon.Lemmas.Semisimple.Multiplicity
import Canon.Lemmas.Semisimple.TensorClass
import Canon.Lemmas.TensorCat.Finite.HomAdjunction
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.Lemmas.TensorCat.ModuleAdjoint.AdjointChain
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.Lemmas.TensorCat.TCSep.VectSeparable

/-!
# Functionals on semisimple categories

Over any field an object of a semisimple locally finite category is determined by the dimensions
of the spaces of morphisms out of it, and a right exact linear functor from a finite semisimple
category to vector spaces is corepresented. So two such functors are isomorphic as soon as their
values have equal dimensions.

## Main results

* `FieldTheoryResults.Spherical.nonempty_iso_of_finrank_hom_eq`: objects.
* `FieldTheoryResults.Spherical.exists_corepresenting`: the corepresenting object.
* `FieldTheoryResults.Spherical.nonempty_iso_of_finrank_obj_eq`: functionals.

This file contains lemmas and auxiliary definitions only.
-/

open CategoryTheory CategoryTheory.Limits TensorCat Module

namespace FieldTheoryResults.Spherical

variable {k : Type} [Field k] {C : Type 1} [Category.{0} C] [Preadditive C] [Linear k C]
  [IsFiniteAbelian k C] [IsSemisimple C]

/-- **An object is determined by the dimensions of the morphisms out of it.** -/
theorem nonempty_iso_of_finrank_hom_eq {A B : C}
    (h : ∀ W : C, finrank k (A ⟶ W) = finrank k (B ⟶ W)) : Nonempty (A ≅ B) := by
  classical
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨n, S, _, hS, ⟨eA⟩⟩ :=
    IsSemisimpleObject.exists_iso_biproduct (exists_bicone_simple k A)
  obtain ⟨m, T, _, hT, ⟨eB⟩⟩ :=
    IsSemisimpleObject.exists_iso_biproduct (exists_bicone_simple k B)
  have key : ∀ {j : ℕ} (U : Fin j → C) (_ : ∀ i, Simple (U i)) {X : C} (_ : X ≅ ⨁ U) (W : C)
      (_ : Simple W), finrank k (X ⟶ W) =
        Fintype.card {i // Nonempty (U i ≅ W)} * finrank k (W ⟶ W) := by
    intro j U hU X e W _
    rw [(Linear.homCongr k e (Iso.refl W)).finrank_eq, Semisimple.finrank_biproduct_hom_eq_sum,
      Fintype.card_subtype, ← Finset.sum_const_nat (m := finrank k (W ⟶ W))
        (f := fun _ => finrank k (W ⟶ W)) fun _ _ => rfl, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · exact (Linear.homCongr k hi.some (Iso.refl W)).finrank_eq
    · have : Subsingleton (U i ⟶ W) := ⟨fun f g => by
        have := hU i
        have hz : ∀ f : U i ⟶ W, f = 0 := fun f => by
          by_contra hf
          have := isIso_of_hom_simple hf
          exact hi ⟨asIso f⟩
        rw [hz f, hz g]⟩
      exact finrank_zero_of_subsingleton
  let cl : C → Quotient (isIsomorphicSetoid C) := Quotient.mk _
  have hcard : ∀ w, Fintype.card {i // cl (S i) = w} = Fintype.card {j // cl (T j) = w} := by
    refine Quotient.ind fun W => ?_
    have hiff : ∀ X : C, cl X = cl W ↔ Nonempty (X ≅ W) := fun X => Quotient.eq
    rw [Fintype.card_congr (Equiv.subtypeEquivRight fun i => hiff (S i)),
      Fintype.card_congr (Equiv.subtypeEquivRight fun j => hiff (T j))]
    by_cases hW : Simple W
    · have hpos : 0 < finrank k (W ⟶ W) :=
        finrank_pos_iff_exists_ne_zero.2 ⟨𝟙 _, id_nonzero _⟩
      have h' := h W
      rw [key S hS eA W hW, key T hT eB W hW] at h'
      exact Nat.eq_of_mul_eq_mul_right hpos h'
    · have : IsEmpty {i // Nonempty (S i ≅ W)} := ⟨fun ⟨i, ⟨e⟩⟩ =>
        hW (have := hS i; Simple.of_iso e.symm)⟩
      have : IsEmpty {j // Nonempty (T j ≅ W)} := ⟨fun ⟨j, ⟨e⟩⟩ =>
        hW (have := hT j; Simple.of_iso e.symm)⟩
      rw [Fintype.card_eq_zero, Fintype.card_eq_zero]
  let σ : Fin n ≃ Fin m := Equiv.ofFiberEquiv (f := fun i => cl (S i))
    (g := fun j => cl (T j)) fun w => Fintype.equivOfCardEq (hcard w)
  have hσ : ∀ i, Nonempty (T (σ i) ≅ S i) := fun i =>
    Quotient.exact (Equiv.ofFiberEquiv_map (f := fun i => cl (S i)) (g := fun j => cl (T j))
      (fun w => Fintype.equivOfCardEq (hcard w)) i)
  exact ⟨eA ≪≫ biproduct.mapIso (fun i => (hσ i).some.symm) ≪≫ biproduct.reindex σ T ≪≫
    eB.symm⟩

/-- **A right exact linear functional is corepresented**, by a universal vector. -/
theorem exists_corepresenting {F : C ⥤ FGModuleCat.{0} k} (hF : IsRightExactLinear k F) :
    ∃ (X : C) (v : F.obj X), ∀ x, Function.Bijective fun g : X ⟶ x => (F.map g).hom.hom v := by
  have : IsFiniteAbelian k (FGModuleCat.{0} k) := (FinTensorCat.vect k).isFiniteAbelian
  obtain ⟨L, ⟨adj⟩, -⟩ := IsFiniteAbelian.exists_leftAdjoint_of_isSemisimple (k := k) hF
  let K : FGModuleCat.{0} k := FGModuleCat.of k k
  refine ⟨L.obj K, (adj.unit.app K).hom.hom (1 : k), fun x => ?_⟩
  have hh : Function.Bijective fun f : K ⟶ F.obj x => f.hom.hom (1 : k) := by
    constructor
    · intro f g hfg
      exact FGModuleCat.hom_ext (LinearMap.ext_ring hfg)
    · intro w
      exact ⟨FGModuleCat.ofHom (LinearMap.toSpanSingleton k _ w),
        LinearMap.toSpanSingleton_apply_one k _ w⟩
  convert hh.comp (adj.homEquiv K x).bijective using 1
  funext g
  simp [Adjunction.homEquiv_unit]

omit [IsFiniteAbelian k C] [IsSemisimple C] in
/-- The bijections of a corepresented functional, linearly. -/
theorem exists_linearEquiv_of_corepresenting {F : C ⥤ FGModuleCat.{0} k}
    (hF : IsRightExactLinear k F) {X : C} {v : F.obj X}
    (hv : ∀ x, Function.Bijective fun g : X ⟶ x => (F.map g).hom.hom v) :
    ∃ e : ∀ x, (X ⟶ x) ≃ₗ[k] F.obj x, ∀ x g, e x g = (F.map g).hom.hom v := by
  obtain ⟨hadd, hlin, -⟩ := hF
  exact ⟨fun x => LinearEquiv.ofBijective
    { toFun := fun g => (F.map g).hom.hom v
      map_add' := fun g g' => by simp [F.map_add]; rfl
      map_smul' := fun r g => by simp [F.map_smul]; rfl } (hv x), fun x g => rfl⟩

/-- **Functionals with values of equal dimensions are isomorphic.** -/
theorem nonempty_iso_of_finrank_obj_eq {F F' : C ⥤ FGModuleCat.{0} k}
    (hF : IsRightExactLinear k F) (hF' : IsRightExactLinear k F')
    (h : ∀ x, finrank k (F.obj x) = finrank k (F'.obj x)) : Nonempty (F ≅ F') := by
  obtain ⟨X, v, hv⟩ := exists_corepresenting hF
  obtain ⟨X', v', hv'⟩ := exists_corepresenting hF'
  obtain ⟨e, he⟩ := exists_linearEquiv_of_corepresenting hF hv
  obtain ⟨e', he'⟩ := exists_linearEquiv_of_corepresenting hF' hv'
  obtain ⟨i⟩ := nonempty_iso_of_finrank_hom_eq fun W : C =>
    (e W).finrank_eq.trans ((h W).trans (e' W).finrank_eq.symm)
  refine ⟨NatIso.ofComponents (fun x => LinearEquiv.toFGModuleCatIso
    ((e x).symm.trans ((Linear.homCongr k i (Iso.refl x)).trans (e' x)))) fun {x y} f => ?_⟩
  refine FGModuleCat.hom_ext (LinearMap.ext fun z => ?_)
  obtain ⟨g, rfl⟩ := (e x).surjective z
  have hg : (F.map f).hom.hom (e x g) = e y (g ≫ f) := by simp [he]
  change e' y (Linear.homCongr k i (Iso.refl y) ((e y).symm ((F.map f).hom.hom (e x g)))) =
    (F'.map f).hom.hom (e' x (Linear.homCongr k i (Iso.refl x) ((e x).symm (e x g))))
  rw [hg, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  simp [he', Linear.homCongr_apply]

end FieldTheoryResults.Spherical
