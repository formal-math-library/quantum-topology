/-
The operations of planar arc diagrams on formal complexes of dotted cobordisms are associative.
-/
import Canon.Lemmas.BarNatan.DottedPlanarLaws
import Canon.Lemmas.BarNatan.OperationLaws

/-!
# Associativity of the operations of planar arc diagrams on complexes of dotted cobordisms

Placing dotted cobordisms into the holes of planar arc diagrams `E i`, and the results into the
holes of a planar arc diagram `D`, gives the dotted cobordism obtained by placing them into the
holes of the diagram `D.subst E`, up to the renaming of the closed curves of the glued
smoothings.  The product cobordisms of these renamings have degree `0`, and a morphism of
degree `0` between smoothings with degree shifts is a sum of multiples of classes of dotted
cobordisms of degree `0` between them.  So the renamings form a natural isomorphism between the
composite of the functors of the diagrams `E i` and `D` on the categories
`BarNatan.ShiftedDotted` and the functor of the diagram `D.subst E`, and the operations on the
formal complexes over the dotted cobordisms of degree `0` are associative up to isomorphism of
complexes: the associativity law of a planar algebra (Bar-Natan, *Khovanov's homology for
tangles and cobordisms*, Theorem 2, for the category `Cob³•/l` of Section 11.2).

## Main results

* `BarNatan.ShiftedDotted.hom_induction`: the morphisms of degree `0` between two shifted
  smoothings are the sums of multiples of classes of dotted cobordisms of degree `0`.
* `BarNatan.ShiftedDotted.naturality_of_smul_homMk`: naturality between functors additive in
  each slot may be checked on the multiples of classes of dotted cobordisms.
* `BarNatan.ArcDiagram.dotlMap_smul_homMk`: the operation of a planar arc diagram on multiples
  of classes of dotted cobordisms.
* `BarNatan.ArcDiagram.shiftedDotOpSubstIso`: the functor of `D` composed with the functors of
  the `E i` is naturally isomorphic to the functor of `D.subst E`.
* `BarNatan.ArcDiagram.nonempty_dottedComplexOp_subst_iso`,
  `BarNatan.PlanarArcDiagram.nonempty_dottedComplexOp_subst_iso`: the associativity law for the
  operations on formal complexes of dotted cobordisms.
-/

open CategoryTheory

namespace BarNatan

universe v u

variable (R : Type) [CommRing R]

namespace ShiftedDotted

variable {k : ℕ}

/-- To prove a property of all morphisms of degree `0` between two smoothings with degree
shifts, it suffices to prove it for zero, for the multiples of the classes of dotted cobordisms
that have degree `0` between them, and for sums. -/
theorem hom_induction {X Y : ShiftedDotted R k} {P : (X ⟶ Y) → Prop} (zero : P 0)
    (smul_homMk : ∀ (a : R) (C : DottedCobordism (Cob3Dotl.smoothing R X.obj.obj)
        (Cob3Dotl.smoothing R Y.obj.obj))
      (hC : Cob3Dotl.homMk R C ∈ Cob3Dotl.shiftedHom R X.obj Y.obj),
      P (a • homMk R (Cob3Dotl.homMk R C) hC))
    (add : ∀ f g, P f → P g → P (f + g)) (f : X ⟶ Y) : P f := by
  have key : ∀ (g : X.obj.obj ⟶ Y.obj.obj) (hg : g ∈ Cob3Dotl.shiftedHom R X.obj Y.obj) (a : R),
      P (a • homMk R g hg) := by
    intro g hg
    unfold Cob3Dotl.shiftedHom Cob3Dotl.homogeneous at hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨C, hC, rfl⟩ := hg
      intro a
      exact smul_homMk a C _
    | zero =>
      intro a
      have h : a • homMk R (0 : X.obj.obj ⟶ Y.obj.obj) (Submodule.zero_mem _) = (0 : X ⟶ Y) :=
        smul_zero a
      exact (congrArg P h).mpr zero
    | add g g' hg hg' h h' =>
      intro a
      have e : a • homMk R (g + g') (Submodule.add_mem _ hg hg') =
          a • homMk R g hg + a • homMk R g' hg' := smul_add a (homMk R g hg) (homMk R g' hg')
      exact (congrArg P e).mpr (add _ _ (h a) (h' a))
    | smul b g hg h =>
      intro a
      have e : a • homMk R (b • g) (Submodule.smul_mem _ b hg) = (a * b) • homMk R g hg :=
        (mul_smul a b (homMk R g hg)).symm
      exact (congrArg P e).mpr (h (a * b))
  exact (congrArg P (one_smul R f)).mp (key f.hom f.property 1)

variable {ι : Type} [DecidableEq ι] {ks : ι → ℕ} {E : Type u} [Category.{v} E] [Preadditive E]

/-- Morphisms between the values of two functors on a product of the categories
`ShiftedDotted`, both additive in each slot, that are natural with respect to the families of
multiples of classes of dotted cobordisms are natural with respect to all families of
morphisms. -/
theorem naturality_of_smul_homMk [Finite ι] {G G' : (∀ i, ShiftedDotted R (ks i)) ⥤ E}
    (hG : IsSlotAdditive G) (hG' : IsSlotAdditive G')
    (α : ∀ X : ∀ i, ShiftedDotted R (ks i), G.obj X ⟶ G'.obj X)
    (hα : ∀ (X Y : ∀ i, ShiftedDotted R (ks i)) (a : ι → R)
      (C : ∀ i, DottedCobordism (Cob3Dotl.smoothing R (X i).obj.obj)
        (Cob3Dotl.smoothing R (Y i).obj.obj))
      (hC : ∀ i, Cob3Dotl.homMk R (C i) ∈ Cob3Dotl.shiftedHom R (X i).obj (Y i).obj),
      G.map (X := X) (Y := Y) (fun i => a i • homMk R (Cob3Dotl.homMk R (C i)) (hC i)) ≫ α Y =
        α X ≫ G'.map (X := X) (Y := Y)
          (fun i => a i • homMk R (Cob3Dotl.homMk R (C i)) (hC i)))
    {X Y : ∀ i, ShiftedDotted R (ks i)} (f : X ⟶ Y) : G.map f ≫ α Y = α X ≫ G'.map f := by
  have key : ∀ (S : Finset ι) (f : ∀ i, X i ⟶ Y i),
      (∀ i ∉ S, ∃ (a : R) (C : DottedCobordism (Cob3Dotl.smoothing R (X i).obj.obj)
        (Cob3Dotl.smoothing R (Y i).obj.obj))
        (hC : Cob3Dotl.homMk R C ∈ Cob3Dotl.shiftedHom R (X i).obj (Y i).obj),
        f i = a • homMk R (Cob3Dotl.homMk R C) hC) →
      G.map (f : X ⟶ Y) ≫ α Y = α X ≫ G'.map (f : X ⟶ Y) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro f hf
      choose a C hC hf using fun i => hf i (Finset.notMem_empty i)
      obtain rfl : f = fun i => a i • homMk R (Cob3Dotl.homMk R (C i)) (hC i) := funext hf
      exact hα X Y a C hC
    | insert i₀ S hi₀ ih =>
      intro f hf
      have hupd : ∀ g : X i₀ ⟶ Y i₀,
          G.map (Function.update f i₀ g : X ⟶ Y) ≫ α Y =
            α X ≫ G'.map (Function.update f i₀ g : X ⟶ Y) := by
        intro g
        refine hom_induction R
          (P := fun g => G.map (Function.update f i₀ g : X ⟶ Y) ≫ α Y =
            α X ≫ G'.map (Function.update f i₀ g : X ⟶ Y)) ?_ ?_ ?_ g
        · rw [hG.map_update_zero, hG'.map_update_zero, Limits.zero_comp, Limits.comp_zero]
        · intro a C hC
          refine ih _ fun i hi => ?_
          by_cases h : i = i₀
          · subst h
            exact ⟨a, C, hC, Function.update_self ..⟩
          · obtain ⟨a', C', hC', hf'⟩ := hf i fun hmem => (Finset.mem_insert.1 hmem).elim h hi
            exact ⟨a', C', hC', (Function.update_of_ne h _ _).trans hf'⟩
        · intro g₁ g₂ h₁ h₂
          rw [hG X Y f i₀, hG' X Y f i₀, Preadditive.add_comp, Preadditive.comp_add, h₁, h₂]
      have h := hupd (f i₀)
      rwa [Function.update_eq_self] at h
  cases nonempty_fintype ι
  exact key Finset.univ f fun i hi => absurd (Finset.mem_univ i) hi

end ShiftedDotted

namespace ArcDiagram

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}

/-- The operation of a planar arc diagram on multiples of classes of dotted cobordisms: the
product of the scalars times the class of the dotted cobordism glued from them. -/
theorem dotlMap_smul_homMk (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    {P P' : ∀ i, Smoothing (ks i)} (a : ι → R) (C : ∀ i, DottedCobordism (P i) (P' i)) :
    D.dotlMap R hD (X := fun i => Cob3Dotl.of R (P i)) (Y := fun i => Cob3Dotl.of R (P' i))
        (fun i => a i • Cob3Dotl.homMk R (C i)) =
      (∏ i, a i) • Cob3Dotl.homMk R (D.dotMap C) :=
  ((D.dotlMultilinear R hD (fun i => Cob3Dotl.of R (P i))
    (fun i => Cob3Dotl.of R (P' i))).map_smul_univ a fun i => Cob3Dotl.homMk R (C i)).trans
    (congrArg ((∏ i, a i) • ·) (D.dotlMap_homMk R hD C))

variable {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}
  {ι' : Type} [Fintype ι'] [DecidableEq ι']

/-- **The operations of planar arc diagrams on the morphisms of `Cob³•/l` are associative**, on
multiples of classes of dotted cobordisms and up to the renaming of loops: placing them into the
holes of planar arc diagrams `E i` and the results into the holes of a planar arc diagram `D`
gives the morphism obtained by placing them into the holes of the diagram `D.subst E` with its
holes renamed along a bijection `e`. -/
theorem dotlMap_dotlMap_smul_homMk_comp (D : ArcDiagram ι ks k)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (hD : D.IsDrawable) (hE : ∀ i, (E i).IsDrawable)
    (e : (Σ i, κ i) ≃ ι') (h : ((D.subst E).reindex e).IsDrawable)
    {O O' : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)} (a : (Σ i, κ i) → R)
    (C : ∀ x, DottedCobordism (O x) (O' x)) :
    D.dotlMap R hD (X := fun i => Cob3Dotl.of R ((E i).smoothing fun j => O ⟨i, j⟩))
        (Y := fun i => Cob3Dotl.of R ((E i).smoothing fun j => O' ⟨i, j⟩))
        (fun i => (E i).dotlMap R (hE i) (X := fun j => Cob3Dotl.of R (O ⟨i, j⟩))
          (Y := fun j => Cob3Dotl.of R (O' ⟨i, j⟩))
          (fun j => a ⟨i, j⟩ • Cob3Dotl.homMk R (C ⟨i, j⟩))) ≫
        (Cob3Dotl.homMk R (DottedCobordism.ofCobordism (Cobordism.ofIso (nestIso D E
            (fun i => (hE i).smoothing_pair) hD.smoothing_pair (hD.subst hE).smoothing_pair O'))) ≫
          Cob3Dotl.homMk R (DottedCobordism.ofCobordism
            (Cobordism.ofIso (reindexIso e (D.subst E) O').symm))) =
      (Cob3Dotl.homMk R (DottedCobordism.ofCobordism (Cobordism.ofIso (nestIso D E
            (fun i => (hE i).smoothing_pair) hD.smoothing_pair (hD.subst hE).smoothing_pair O))) ≫
          Cob3Dotl.homMk R (DottedCobordism.ofCobordism
            (Cobordism.ofIso (reindexIso e (D.subst E) O).symm))) ≫
        ((D.subst E).reindex e).dotlMap R h (X := fun c => Cob3Dotl.of R (O (e.symm c)))
          (Y := fun c => Cob3Dotl.of R (O' (e.symm c)))
          (fun c => a (e.symm c) • Cob3Dotl.homMk R (C (e.symm c))) := by
  have h1 : (fun i => (E i).dotlMap R (hE i) (X := fun j => Cob3Dotl.of R (O ⟨i, j⟩))
      (Y := fun j => Cob3Dotl.of R (O' ⟨i, j⟩))
      (fun j => a ⟨i, j⟩ • Cob3Dotl.homMk R (C ⟨i, j⟩))) =
      fun i => (∏ j, a ⟨i, j⟩) • Cob3Dotl.homMk R ((E i).dotMap fun j => C ⟨i, j⟩) :=
    funext fun i => (E i).dotlMap_smul_homMk R (hE i) (fun j => a ⟨i, j⟩) fun j => C ⟨i, j⟩
  have h2 := D.dotlMap_smul_homMk R hD (fun i => ∏ j, a ⟨i, j⟩)
    fun i => (E i).dotMap fun j => C ⟨i, j⟩
  have h3 := ((D.subst E).reindex e).dotlMap_smul_homMk R h (fun c => a (e.symm c))
    fun c => C (e.symm c)
  have hp : ∏ c, a (e.symm c) = ∏ i, ∏ j, a ⟨i, j⟩ :=
    (Equiv.prod_comp e.symm a).trans (Fintype.prod_sigma _)
  have s1 := (Cob3Dotl.homMk_comp R _ _).trans ((congrArg (Cob3Dotl.homMk R)
    (ofIso_nestIso_comp D E hD hE C)).trans (Cob3Dotl.homMk_comp R _ _).symm)
  have s2 := (Cob3Dotl.homMk_comp R _ _).trans ((congrArg (Cob3Dotl.homMk R)
    (ofIso_reindexIso_symm_comp e (D.subst E) (hD.subst hE) C)).trans
    (Cob3Dotl.homMk_comp R _ _).symm)
  have key := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Cob3Dotl.homMk R
    (DottedCobordism.ofCobordism (Cobordism.ofIso (reindexIso e (D.subst E) O').symm)))
    s1.symm).trans ((Category.assoc _ _ _).trans ((congrArg (Cob3Dotl.homMk R
      (DottedCobordism.ofCobordism (Cobordism.ofIso (nestIso D E
        (fun i => (hE i).smoothing_pair) hD.smoothing_pair (hD.subst hE).smoothing_pair O))) ≫ ·)
      s2.symm).trans (Category.assoc _ _ _).symm)))
  refine (congrArg (· ≫ _) ((congrArg (D.dotlMap R hD
    (X := fun i => Cob3Dotl.of R ((E i).smoothing fun j => O ⟨i, j⟩))
    (Y := fun i => Cob3Dotl.of R ((E i).smoothing fun j => O' ⟨i, j⟩))) h1).trans h2)).trans ?_
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (h3.trans (congrArg (· • Cob3Dotl.homMk R
    (((D.subst E).reindex e).dotMap fun c => C (e.symm c))) hp)).symm)
  exact (Linear.smul_comp _ _ _ _ _ _).trans
    ((congrArg ((∏ i, ∏ j, a ⟨i, j⟩) • ·) key).trans (Linear.comp_smul _ _ _ _ _ _).symm)

end ArcDiagram

section Assoc

variable {k : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι] {ks : ι → ℕ}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, LinearOrder (κ i)] {ls : ∀ i, κ i → ℕ}
  {ι' : Type} [Fintype ι'] [LinearOrder ι']

/-- The functor of a planar arc diagram `D` composed with the functors of planar arc diagrams
`E i` placed into its holes is naturally isomorphic to the functor of the diagram `D.subst E`
with its holes renamed along a bijection `e`, through the renamings of loops `nestIso` and
`reindexIso`. -/
noncomputable def ArcDiagram.shiftedDotOpSubstIso (D : ArcDiagram ι ks k)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (hD : D.IsDrawable) (hE : ∀ i, (E i).IsDrawable)
    (e : (Σ i, κ i) ≃ ι') (h : ((D.subst E).reindex e).IsDrawable) :
    sigmaComp (C := fun x : Σ i, κ i => ShiftedDotted R (ls x.1 x.2)) (Equiv.refl _)
        (fun i => (E i).shiftedDotOp (R := R) (hE i)) (D.shiftedDotOp (R := R) hD) ≅
      slotComp (C := fun x : Σ i, κ i => ShiftedDotted R (ls x.1 x.2)) e.symm
        (((D.subst E).reindex e).shiftedDotOp (R := R) h) :=
  NatIso.ofComponents
    (fun X => ShiftedDotted.isoOfIso R (ArcDiagram.nestIso D E (fun i => (hE i).smoothing_pair)
        hD.smoothing_pair (hD.subst hE).smoothing_pair
        fun x => Cob3Dotl.smoothing R (X x).obj.obj)
        (Fintype.sum_sigma (fun x : Σ i, κ i => (X x).obj.shift)).symm ≪≫
      ShiftedDotted.isoOfIso R (ArcDiagram.reindexIso e (D.subst E)
        fun x => Cob3Dotl.smoothing R (X x).obj.obj).symm
        (Equiv.sum_comp e.symm fun x => (X x).obj.shift).symm)
    (by
      intro X Y f
      have hα : ∀ (X Y : ∀ x : Σ i, κ i, ShiftedDotted R (ls x.1 x.2)) (a : (Σ i, κ i) → R)
          (C : ∀ x, DottedCobordism (Cob3Dotl.smoothing R (X x).obj.obj)
            (Cob3Dotl.smoothing R (Y x).obj.obj))
          (hC : ∀ x, Cob3Dotl.homMk R (C x) ∈ Cob3Dotl.shiftedHom R (X x).obj (Y x).obj),
          (sigmaComp (C := fun x : Σ i, κ i => ShiftedDotted R (ls x.1 x.2)) (Equiv.refl _)
              (fun i => (E i).shiftedDotOp (R := R) (hE i)) (D.shiftedDotOp (R := R) hD)).map
              (X := X) (Y := Y)
              (fun x => a x • ShiftedDotted.homMk R (Cob3Dotl.homMk R (C x)) (hC x)) ≫
            (ShiftedDotted.isoOfIso R (ArcDiagram.nestIso D E (fun i => (hE i).smoothing_pair)
              hD.smoothing_pair (hD.subst hE).smoothing_pair
              fun x => Cob3Dotl.smoothing R (Y x).obj.obj)
              (Fintype.sum_sigma (fun x : Σ i, κ i => (Y x).obj.shift)).symm ≪≫
            ShiftedDotted.isoOfIso R (ArcDiagram.reindexIso e (D.subst E)
              fun x => Cob3Dotl.smoothing R (Y x).obj.obj).symm
              (Equiv.sum_comp e.symm fun x => (Y x).obj.shift).symm).hom =
          (ShiftedDotted.isoOfIso R (ArcDiagram.nestIso D E (fun i => (hE i).smoothing_pair)
              hD.smoothing_pair (hD.subst hE).smoothing_pair
              fun x => Cob3Dotl.smoothing R (X x).obj.obj)
              (Fintype.sum_sigma (fun x : Σ i, κ i => (X x).obj.shift)).symm ≪≫
            ShiftedDotted.isoOfIso R (ArcDiagram.reindexIso e (D.subst E)
              fun x => Cob3Dotl.smoothing R (X x).obj.obj).symm
              (Equiv.sum_comp e.symm fun x => (X x).obj.shift).symm).hom ≫
            (slotComp (C := fun x : Σ i, κ i => ShiftedDotted R (ls x.1 x.2)) e.symm
              (((D.subst E).reindex e).shiftedDotOp (R := R) h)).map (X := X) (Y := Y)
              (fun x => a x • ShiftedDotted.homMk R (Cob3Dotl.homMk R (C x)) (hC x)) := by
        intro X Y a C hC
        refine (ShiftedDotted.forget R k).map_injective ?_
        exact ArcDiagram.dotlMap_dotlMap_smul_homMk_comp R D E hD hE e h a C
      let lo : LinearOrder (Σ i, κ i) :=
        sigmaLexOrder fun i => (inferInstance : LinearOrder (κ i))
      exact ShiftedDotted.naturality_of_smul_homMk R
        (isSlotAdditive_sigmaComp (Equiv.refl _)
          (fun i => ArcDiagram.isSlotAdditive_shiftedDotOp R (E i) (hE i))
          (ArcDiagram.isSlotAdditive_shiftedDotOp R D hD))
        (isSlotAdditive_slotComp e.symm (ArcDiagram.isSlotAdditive_shiftedDotOp R _ h)) _ hα f)

end Assoc

section Laws

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {n : Fin d → ℕ} {ls : ∀ i, Fin (n i) → ℕ}

/-- **The operations of planar arc diagrams on formal complexes of dotted cobordisms are
associative**, up to isomorphism of complexes: placing planar arc diagrams `E i` into the holes
of `D`, and formal complexes over the dotted cobordisms of degree `0` into the holes of the
resulting diagram, its holes listed one diagram `E i` after the other, gives a complex
isomorphic to the one obtained by letting first the diagrams `E i` act and then `D`. -/
theorem ArcDiagram.nonempty_dottedComplexOp_subst_iso (D : ArcDiagram (Fin d) ks k)
    (hD : D.IsDrawable) (E : ∀ i, ArcDiagram (Fin (n i)) (ls i) (ks i))
    (hE : ∀ i, (E i).IsDrawable) (h : ((D.subst E).reindex finSigmaFinEquiv).IsDrawable)
    (Ω : ∀ i j, Kom (Mat_ (ShiftedDotted R (ls i j)))) :
    Nonempty (((D.subst E).reindex finSigmaFinEquiv).dottedComplexOp h
        (fun c => Ω (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) ≅
      D.dottedComplexOp hD fun i => (E i).dottedComplexOp (hE i) (Ω i)) := by
  let lo : LinearOrder (Σ i, Fin (n i)) :=
    sigmaLexOrder fun i => (inferInstance : LinearOrder (Fin (n i)))
  have hG := ArcDiagram.isSlotAdditive_shiftedDotOp R D hD
  have hF := fun i => ArcDiagram.isSlotAdditive_shiftedDotOp R (E i) (hE i)
  have hH := ArcDiagram.isSlotAdditive_shiftedDotOp R _ h
  have i1 : complexOperation (slotComp
      (C := fun x : Σ i, Fin (n i) => ShiftedDotted R (ls x.1 x.2)) finSigmaFinEquiv.symm
      (((D.subst E).reindex finSigmaFinEquiv).shiftedDotOp (R := R) h))
      (fun x : Σ i, Fin (n i) => Ω x.1 x.2) ≅
      complexOperation (((D.subst E).reindex finSigmaFinEquiv).shiftedDotOp (R := R) h)
        (fun c => Ω (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) :=
    complexOperationSlotIso finSigmaFinEquiv.symm
      (sigmaLexOrder_symm_lt finSigmaFinEquiv
        (fun i i' j j' hi => finSigmaFinEquiv_lt_of_fst_lt i i' j j' hi)
        (fun i j j' hj => finSigmaFinEquiv_lt_of_snd_lt i j j' hj)) hH
      (fun x : Σ i, Fin (n i) => Ω x.1 x.2)
  have i2 : complexOperation (slotComp
      (C := fun x : Σ i, Fin (n i) => ShiftedDotted R (ls x.1 x.2)) finSigmaFinEquiv.symm
      (((D.subst E).reindex finSigmaFinEquiv).shiftedDotOp (R := R) h))
      (fun x : Σ i, Fin (n i) => Ω x.1 x.2) ≅
      complexOperation (sigmaComp (C := fun x : Σ i, Fin (n i) => ShiftedDotted R (ls x.1 x.2))
        (Equiv.refl _) (fun i => (E i).shiftedDotOp (R := R) (hE i))
        (D.shiftedDotOp (R := R) hD)) (fun x : Σ i, Fin (n i) => Ω x.1 x.2) :=
    complexOperationCongr (isSlotAdditive_slotComp finSigmaFinEquiv.symm hH)
      (isSlotAdditive_sigmaComp (Equiv.refl _) hF hG)
      (ArcDiagram.shiftedDotOpSubstIso R D E hD hE finSigmaFinEquiv h).symm
      (fun x => Ω x.1 x.2)
  have i3 : complexOperation (sigmaComp
      (C := fun x : Σ i, Fin (n i) => ShiftedDotted R (ls x.1 x.2))
        (Equiv.refl _) (fun i => (E i).shiftedDotOp (R := R) (hE i))
        (D.shiftedDotOp (R := R) hD)) (fun x : Σ i, Fin (n i) => Ω x.1 x.2) ≅
      complexOperation (D.shiftedDotOp (R := R) hD) fun i =>
        complexOperation ((E i).shiftedDotOp (R := R) (hE i)) (Ω i) :=
    complexOperationSigmaIso (C := fun x : Σ i, Fin (n i) => ShiftedDotted R (ls x.1 x.2))
      (D := fun i => ShiftedDotted R (ks i)) (E := ShiftedDotted R k)
      (F := fun i => (E i).shiftedDotOp (R := R) (hE i)) (G := D.shiftedDotOp (R := R) hD)
      (Equiv.refl _) (fun i i' j j' h => sigmaLexOrder_lt_of_lt
        (fun i => (inferInstance : LinearOrder (Fin (n i)))) i i' j j' h)
      (fun i j j' h => (sigmaLexOrder_lt_iff
        (fun i => (inferInstance : LinearOrder (Fin (n i)))) i j j').2 h) hF hG
      (fun x => Ω x.1 x.2)
  exact ⟨i1.symm ≪≫ i2 ≪≫ i3⟩

/-- **The associativity of the operations of planar arc diagrams on formal complexes of dotted
cobordisms**: when the planar arc diagram `F` is the result of placing the planar arc diagrams
`E i` into the holes of `D`, the complex that `F` makes of formal complexes over the dotted
cobordisms of degree `0` is isomorphic to the complex obtained by letting first the diagrams
`E i` act and then `D`. -/
theorem PlanarArcDiagram.nonempty_dottedComplexOp_subst_iso
    (D : PlanarArcDiagram (Fin d) ks k) (E : ∀ i, PlanarArcDiagram (Fin (n i)) (ls i) (ks i))
    (F : PlanarArcDiagram (Fin (∑ i, n i))
      (fun c => ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) k)
    (h : D.IsSubst E finSigmaFinEquiv F) (Ω : ∀ i j, Kom (Mat_ (ShiftedDotted R (ls i j)))) :
    Nonempty (F.dottedComplexOp
        (fun c => Ω (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) ≅
      D.dottedComplexOp fun i => (E i).dottedComplexOp (Ω i)) := by
  obtain ⟨d₀, e₀, f₀, rfl, he, rfl, hF, -⟩ := h
  obtain rfl : (fun i => PlanarArcDiagram.mk (e₀ i)) = E := funext he
  have key : ∀ (G : ArcDiagram (Fin (∑ i, n i))
      (fun c => ls (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) k)
      (hG : G.IsDrawable),
      G = (d₀.toArcDiagram.subst fun i => (e₀ i).toArcDiagram).reindex finSigmaFinEquiv →
      Nonempty (G.dottedComplexOp hG
          (fun c => Ω (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) ≅
        d₀.toArcDiagram.dottedComplexOp (PlanarArcDiagram.mk d₀).planar fun i =>
          (e₀ i).toArcDiagram.dottedComplexOp (PlanarArcDiagram.mk (e₀ i)).planar (Ω i)) := by
    rintro G hG rfl
    exact ArcDiagram.nonempty_dottedComplexOp_subst_iso R d₀.toArcDiagram _
      (fun i => (e₀ i).toArcDiagram) _ hG Ω
  exact key f₀.toArcDiagram (PlanarArcDiagram.mk f₀).planar hF

end Laws

end BarNatan
