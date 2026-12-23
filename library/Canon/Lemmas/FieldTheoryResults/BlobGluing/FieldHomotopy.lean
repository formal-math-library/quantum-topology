/-
Homotopy types of chain complexes of vector spaces.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Chain complexes of vector spaces

Over a field every differential has a generalised inverse, so a chain complex contracts onto its
homology.  Two complexes with isomorphic homology in each degree are therefore homotopy
equivalent, and so are the ends of a quasi-isomorphism.

## Main results

* `FieldTheoryResults.BlobGluing.exists_homotopyEquiv_homology`: a complex of vector spaces is homotopy
  equivalent to its homology with zero differential.
* `FieldTheoryResults.BlobGluing.nonempty_homotopyEquiv_of_homology_iso`: equal homology gives a homotopy
  equivalence.
-/

open CategoryTheory CategoryTheory.Limits

universe w

noncomputable section

namespace FieldTheoryResults.BlobGluing

variable {K : Type w} [Field K]

/-- A linear map of vector spaces has a generalised inverse. -/
theorem exists_comp_comp_eq {V W : ModuleCat.{w} K} (d : V ⟶ W) :
    ∃ s : W ⟶ V, d ≫ s ≫ d = d := by
  obtain ⟨r, hr⟩ := Module.projective_lifting_property d.hom.rangeRestrict LinearMap.id
    d.hom.surjective_rangeRestrict
  obtain ⟨π, hπ⟩ := (LinearMap.id : LinearMap.range d.hom →ₗ[K] _).exists_extend
  refine ⟨ModuleCat.ofHom (r ∘ₗ π), ModuleCat.hom_ext (LinearMap.ext fun v => ?_)⟩
  have h₁ : π (d.hom v) = d.hom.rangeRestrict v :=
    LinearMap.congr_fun hπ (d.hom.rangeRestrict v)
  have h₂ := congrArg Subtype.val (LinearMap.congr_fun hr (d.hom.rangeRestrict v))
  show d.hom (r (π (d.hom v))) = d.hom v
  rw [h₁]
  exact h₂

variable {ι : Type} {c : ComplexShape ι}

/-- The homology of a complex, as a complex with zero differential. -/
def homologyComplex (C : HomologicalComplex (ModuleCat.{w} K) c) :
    HomologicalComplex (ModuleCat.{w} K) c where
  X i := C.homology i
  d _ _ := 0

/-- A complex of vector spaces is homotopy equivalent to its homology with zero differential. -/
theorem exists_homotopyEquiv_homology (C : HomologicalComplex (ModuleCat.{w} K) c) :
    Nonempty (HomotopyEquiv C (homologyComplex C)) := by
  classical
  choose s hs using fun i j => exists_comp_comp_eq (C.d i j)
  let σ : ∀ i j, C.X i ⟶ C.X j := fun i j => if c.Rel j i then s j i else 0
  have hσ : ∀ i j, ¬c.Rel j i → σ i j = 0 := fun i j h => if_neg h
  let e : C ⟶ C := 𝟙 C - Homotopy.nullHomotopicMap σ
  have hd : ∀ i j, C.d i j ≫ σ j i ≫ C.d i j = C.d i j := fun i j => by
    by_cases h : c.Rel i j
    · simp only [σ, if_pos h]
      exact hs i j
    · simp [C.shape _ _ h]
  have hde : ∀ i j, C.d i j ≫ e.f j = 0 := fun i j => by
    by_cases h : c.Rel i j
    · rw [HomologicalComplex.sub_f_apply, HomologicalComplex.id_f, Preadditive.comp_sub,
        Category.comp_id]
      show C.d i j - C.d i j ≫ (dNext j σ + prevD j σ) = 0
      rw [Preadditive.comp_add, prevD_eq σ h, hd]
      have : C.d i j ≫ dNext j σ = 0 := by
        rw [show dNext j σ = C.d j (c.next j) ≫ σ (c.next j) j from rfl, C.d_comp_d_assoc,
          zero_comp]
      rw [this, zero_add, sub_self]
    · rw [C.shape _ _ h, zero_comp]
  have hed : ∀ i j, e.f i ≫ C.d i j = 0 := fun i j => by rw [e.comm, hde]
  let p : C ⟶ homologyComplex C :=
    { f := fun i => C.liftCycles (e.f i) (c.next i) rfl (hed _ _) ≫ C.homologyπ i
      comm' := fun i j _ => by
        have h0 : C.d i j ≫ C.liftCycles (e.f j) (c.next j) rfl (hed _ _) = 0 := by
          rw [← cancel_mono (C.iCycles j), Category.assoc, HomologicalComplex.liftCycles_i, hde,
            zero_comp]
        show _ ≫ (0 : C.homology i ⟶ C.homology j) =
          C.d i j ≫ C.liftCycles (e.f j) (c.next j) rfl (hed _ _) ≫ C.homologyπ j
        exact (comp_zero.trans zero_comp.symm).trans
          ((congrArg (· ≫ C.homologyπ j) h0.symm).trans (Category.assoc _ _ _)) }
  have hτ : ∀ i, C.toCycles (c.prev i) i ≫ C.iCycles i ≫ e.f i = 0 := fun i => by
    rw [C.toCycles_i_assoc, hde]
  let desc : ∀ i, C.homology i ⟶ C.X i := fun i =>
    (C.homologyIsCokernel (c.prev i) i rfl).desc
      (CokernelCofork.ofπ (C.iCycles i ≫ e.f i) (hτ i))
  have hdesc : ∀ i, C.homologyπ i ≫ desc i = C.iCycles i ≫ e.f i := fun i =>
    (C.homologyIsCokernel (c.prev i) i rfl).fac
      (CokernelCofork.ofπ (C.iCycles i ≫ e.f i) (hτ i)) WalkingParallelPair.one
  let q : homologyComplex C ⟶ C :=
    { f := desc
      comm' := fun i j _ => by
        show desc i ≫ C.d i j = (0 : C.homology i ⟶ C.homology j) ≫ _
        rw [zero_comp, ← cancel_epi (C.homologyπ i), reassoc_of% hdesc, hed, comp_zero,
          comp_zero] }
  have hfix : ∀ i, C.iCycles i ≫ e.f i =
      C.iCycles i - C.iCycles i ≫ prevD i σ := fun i => by
    rw [HomologicalComplex.sub_f_apply, HomologicalComplex.id_f, Preadditive.comp_sub,
      Category.comp_id]
    show C.iCycles i - C.iCycles i ≫ (dNext i σ + prevD i σ) = _
    rw [Preadditive.comp_add, show dNext i σ = C.d i (c.next i) ≫ σ (c.next i) i from rfl,
      C.iCycles_d_assoc, zero_comp, zero_add]
  have hqp : q ≫ p = 𝟙 _ := by
    refine HomologicalComplex.hom_ext _ _ fun i => ?_
    show desc i ≫ C.liftCycles (e.f i) (c.next i) rfl (hed _ _) ≫ C.homologyπ i = 𝟙 _
    rw [← cancel_epi (C.homologyπ i), reassoc_of% hdesc]
    have key : C.iCycles i ≫ e.f i ≫ C.liftCycles (e.f i) (c.next i) rfl (hed _ _) =
        𝟙 _ - C.iCycles i ≫ (σ i (c.prev i) ≫ C.toCycles (c.prev i) i +
          e.f i ≫ σ i (c.prev i) ≫ C.toCycles (c.prev i) i) := by
      rw [← cancel_mono (C.iCycles i)]
      simp only [Category.assoc, Preadditive.sub_comp, Preadditive.add_comp, Preadditive.comp_add,
        HomologicalComplex.liftCycles_i, HomologicalComplex.toCycles_i, Category.id_comp]
      have hee : e.f i ≫ e.f i = e.f i - e.f i ≫ prevD i σ := by
        conv_lhs => arg 2; rw [HomologicalComplex.sub_f_apply, HomologicalComplex.id_f]
        rw [Preadditive.comp_sub, Category.comp_id]
        show e.f i - e.f i ≫ (dNext i σ + prevD i σ) = _
        rw [Preadditive.comp_add, show dNext i σ = C.d i (c.next i) ≫ σ (c.next i) i from rfl,
          reassoc_of% hed, zero_comp, zero_add]
      rw [show σ i (c.prev i) ≫ C.d (c.prev i) i = prevD i σ from rfl, hee, Preadditive.comp_sub,
        hfix]
      abel
    rw [← Category.assoc, ← Category.assoc, Category.assoc (C.iCycles i), key]
    simp only [Preadditive.sub_comp, Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
      HomologicalComplex.toCycles_comp_homologyπ, comp_zero, add_zero, sub_zero,
      Category.id_comp, Category.comp_id]
  have hpq : p ≫ q = e ≫ e := by
    refine HomologicalComplex.hom_ext _ _ fun i => ?_
    show (C.liftCycles (e.f i) (c.next i) rfl (hed _ _) ≫ C.homologyπ i) ≫ desc i = _
    rw [Category.assoc, hdesc, HomologicalComplex.liftCycles_i_assoc]
    rfl
  have he : Homotopy e (𝟙 C) :=
    Homotopy.equivSubZero.symm ((Homotopy.ofEq (show e - 𝟙 C = Homotopy.nullHomotopicMap (-σ) by
      refine HomologicalComplex.hom_ext _ _ fun i => ?_
      show 𝟙 _ - (dNext i σ + prevD i σ) - 𝟙 _ = dNext i (-σ) + prevD i (-σ)
      rw [map_neg, map_neg]
      abel)).trans (Homotopy.nullHomotopy (-σ) fun i j h => by simp [hσ i j h]))
  exact ⟨{
    hom := p
    inv := q
    homotopyHomInvId := (Homotopy.ofEq hpq).trans
      ((he.compRight e).trans ((Homotopy.ofEq (Category.id_comp e)).trans he))
    homotopyInvHomId := Homotopy.ofEq hqp }⟩

/-- Complexes of vector spaces with isomorphic homology in each degree are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_of_homology_iso {C D : HomologicalComplex (ModuleCat.{w} K) c}
    (φ : ∀ i, Nonempty (C.homology i ≅ D.homology i)) : Nonempty (HomotopyEquiv C D) := by
  obtain ⟨a⟩ := exists_homotopyEquiv_homology C
  obtain ⟨b⟩ := exists_homotopyEquiv_homology D
  let i : homologyComplex C ≅ homologyComplex D :=
    HomologicalComplex.Hom.isoOfComponents (fun j => (φ j).some) fun j k _ => by
      show _ ≫ (0 : D.homology j ⟶ D.homology k) = (0 : C.homology j ⟶ C.homology k) ≫ _
      rw [comp_zero, zero_comp]
  exact ⟨(a.trans (HomotopyEquiv.ofIso i)).trans b.symm⟩

/-- The source and target of a quasi-isomorphism of complexes of vector spaces are homotopy
equivalent. -/
theorem nonempty_homotopyEquiv_of_quasiIso {C D : HomologicalComplex (ModuleCat.{w} K) c}
    (f : C ⟶ D) [QuasiIso f] : Nonempty (HomotopyEquiv C D) :=
  nonempty_homotopyEquiv_of_homology_iso fun i => ⟨isoOfQuasiIsoAt f i⟩

end FieldTheoryResults.BlobGluing

end
