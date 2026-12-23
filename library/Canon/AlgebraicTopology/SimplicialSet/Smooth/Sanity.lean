/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/AlgebraicTopology/SimplicialSet/KanComplex.lean
  Copyright (c) 2023 Johan Commelin. Authors: Johan Commelin, Joël Riou
-/
import Canon.AlgebraicTopology.SimplicialSet.Smooth
import Canon.AlgebraicTopology.HomotopyColimit.Basic
import Canon.Geometry.Manifold.StructuredManifold.FamilySite
import Canon.Lemmas.FurtherNotions.CechNonempty.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

section
open CategoryTheory Limits MonoidalCategory Opposite Simplicial
open scoped Manifold ContDiff

noncomputable section

universe u v

/-- The empty simplicial set. -/
def SSet.emptySSet : SSet.{u} := (Functor.const _).obj PEmpty

/-- The empty simplicial set is a Kan complex (every horn in it is vacuous). -/
theorem SSet.kanComplex_emptySSet : SSet.KanComplex SSet.emptySSet.{u} := by
  rw [SSet.KanComplex.iff]
  intro n i f _
  obtain ⟨j, hj⟩ := exists_ne i
  exact PEmpty.elim (SSet.yonedaEquiv (f j hj))

/-- Identity maps of simplicial sets are weak equivalences. -/
theorem SSet.weakEquivalences_id (X : SSet.{u}) : SSet.weakEquivalences (𝟙 X) := by
  intro Z _
  refine ⟨fun g => ⟨g, ?_⟩, fun h h' H => ?_⟩
  · simpa only [Category.id_comp] using
      (⟨RelativeMorphism.Homotopy.refl _⟩ : Nonempty (SSet.Homotopy g g))
  · simpa only [Category.id_comp] using H

/-- No map from the empty simplicial set to the point is a weak equivalence. -/
theorem SSet.not_weakEquivalences_empty_to_point (f : SSet.emptySSet.{u} ⟶ Δ[0]) :
    ¬ SSet.weakEquivalences f := by
  intro h
  obtain ⟨k, -⟩ := (h _ SSet.kanComplex_emptySSet).1 (𝟙 _)
  exact PEmpty.elim (SSet.yonedaEquiv k)

namespace SSet

open CartesianMonoidalCategory

/-- The vertices `x` and `y` of `Y` are joined by an edge from `x` to `y`. -/
def EdgeRel {Y : SSet.{u}} (x y : Δ[0] ⟶ Y) : Prop :=
  ∃ e : Δ[1] ⟶ Y, stdSimplex.δ 1 ≫ e = x ∧ stdSimplex.δ 0 ≫ e = y

/-- In a Kan complex, edges compose (filling `Λ[2, 1]`). -/
theorem EdgeRel.trans {Y : SSet.{u}} [KanComplex Y] {x y z : Δ[0] ⟶ Y}
    (h : EdgeRel x y) (h' : EdgeRel y z) : EdgeRel x z := by
  obtain ⟨e, he₁, he₀⟩ := h
  obtain ⟨e', he₁', he₀'⟩ := h'
  let f : ∀ j : Fin 3, j ≠ 1 → (Δ[1] ⟶ Y) := fun j _ => if j = 0 then e' else e
  have hf : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k
    all_goals first | (exfalso; revert hjk hj hk; decide) | skip
    show stdSimplex.δ 1 ≫ e' = stdSimplex.δ 0 ≫ e
    rw [he₁', he₀]
  obtain ⟨φ, hφ⟩ := hf.exists_lift_of_kanComplex
  refine ⟨stdSimplex.δ 1 ≫ φ, ?_, ?_⟩
  · have h2 := hφ 2 (by decide)
    have : (stdSimplex.δ 1 ≫ stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
        stdSimplex.δ 1 ≫ stdSimplex.δ 2 := by decide
    rw [← Category.assoc, this, Category.assoc, h2]
    exact he₁
  · have h0 := hφ 0 (by decide)
    have : (stdSimplex.δ 0 ≫ stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
        stdSimplex.δ 0 ≫ stdSimplex.δ 0 := by decide
    rw [← Category.assoc, this, Category.assoc, h0]
    exact he₀'

/-- In a Kan complex, edges reverse (filling `Λ[2, 0]`). -/
theorem EdgeRel.symm {Y : SSet.{u}} [KanComplex Y] {x y : Δ[0] ⟶ Y}
    (h : EdgeRel x y) : EdgeRel y x := by
  obtain ⟨e, he₁, he₀⟩ := h
  let f : ∀ j : Fin 3, j ≠ 0 → (Δ[1] ⟶ Y) := fun j _ =>
    if j = 1 then stdSimplex.isTerminalObj₀.from _ ≫ x else e
  have hδ : ∀ i : Fin 2, stdSimplex.δ i ≫ stdSimplex.isTerminalObj₀.{u}.from Δ[1] = 𝟙 _ :=
    fun _ => stdSimplex.isTerminalObj₀.hom_ext _ _
  have hf : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k
    all_goals first | (exfalso; revert hjk hj hk; decide) | skip
    show stdSimplex.δ 1 ≫ stdSimplex.isTerminalObj₀.from _ ≫ x = stdSimplex.δ 1 ≫ e
    rw [reassoc_of% hδ 1, he₁]
  obtain ⟨φ, hφ⟩ := hf.exists_lift_of_kanComplex
  refine ⟨stdSimplex.δ 0 ≫ φ, ?_, ?_⟩
  · have h2 := hφ 2 (by decide)
    have : (stdSimplex.δ 1 ≫ stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
        stdSimplex.δ 0 ≫ stdSimplex.δ 2 := by decide
    rw [← Category.assoc, this, Category.assoc, h2]
    exact he₀
  · have h1 := hφ 1 (by decide)
    have : (stdSimplex.δ 0 ≫ stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
        stdSimplex.δ 0 ≫ stdSimplex.δ 1 := by decide
    rw [← Category.assoc, this, Category.assoc, h1]
    show stdSimplex.δ 0 ≫ stdSimplex.isTerminalObj₀.from _ ≫ x = x
    rw [reassoc_of% hδ 0]

/-- `X ◁ (δ 1 : Δ[0] ⟶ Δ[1])` is `ι₀` after the projection `X ⊗ Δ[0] ⟶ X`. -/
theorem whiskerLeft_δ_one (X : SSet.{u}) :
    X ◁ stdSimplex.δ (1 : Fin 2) = fst X Δ[0] ≫ ι₀ := by
  ext1
  · simp only [Nat.reduceAdd, Fin.isValue, whiskerLeft_fst, Category.assoc, ι₀_fst,
      Category.comp_id]
  · rw [whiskerLeft_snd, stdSimplex.δ_one_eq_const]
    simp only [Nat.reduceAdd, Fin.isValue, stdSimplex.obj₀Equiv_symm_apply, comp_const, ι₀,
      comp_lift, Category.comp_id, lift_snd]

/-- `X ◁ (δ 0 : Δ[0] ⟶ Δ[1])` is `ι₁` after the projection `X ⊗ Δ[0] ⟶ X`. -/
theorem whiskerLeft_δ_zero (X : SSet.{u}) :
    X ◁ stdSimplex.δ (0 : Fin 2) = fst X Δ[0] ≫ ι₁ := by
  ext1
  · simp only [Nat.reduceAdd, Fin.isValue, whiskerLeft_fst, Category.assoc, ι₁_fst,
      Category.comp_id]
  · rw [whiskerLeft_snd, stdSimplex.δ_zero_eq_const]
    simp only [Nat.reduceAdd, Fin.isValue, stdSimplex.obj₀Equiv_symm_apply, comp_const, ι₁,
      comp_lift, Category.comp_id, lift_snd]

/-- The vertex of the mapping space `ihom X K` given by a map `X ⟶ K`. -/
def homVertex {X K : SSet.{u}} (a : X ⟶ K) : Δ[0] ⟶ (ihom X).obj K :=
  MonoidalClosed.curry (fst X Δ[0] ≫ a)

/-- Homotopies `a ≃ b : X ⟶ K` are the edges from `a` to `b` of `ihom X K`. -/
theorem nonempty_homotopy_iff {X K : SSet.{u}} (a b : X ⟶ K) :
    Nonempty (Homotopy a b) ↔ EdgeRel (homVertex a) (homVertex b) := by
  constructor
  · rintro ⟨H⟩
    refine ⟨MonoidalClosed.curry H.h, ?_, ?_⟩
    · rw [← MonoidalClosed.curry_natural_left, whiskerLeft_δ_one, Category.assoc, H.h₀]
      rfl
    · rw [← MonoidalClosed.curry_natural_left, whiskerLeft_δ_zero, Category.assoc, H.h₁]
      rfl
  · rintro ⟨e, he₁, he₀⟩
    let p : X ⟶ X ⊗ Δ[0] := lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X)
    have hp : p ≫ fst X Δ[0] = 𝟙 X := lift_fst _ _
    have key : ∀ (i : Fin 2) (c : X ⟶ K) (ι : X ⟶ X ⊗ Δ[1]),
        X ◁ stdSimplex.δ i = fst X Δ[0] ≫ ι → stdSimplex.δ i ≫ e = homVertex c →
          ι ≫ MonoidalClosed.uncurry e = c := by
      intro i c ι hι hc
      calc ι ≫ MonoidalClosed.uncurry e
          = p ≫ fst X Δ[0] ≫ ι ≫ MonoidalClosed.uncurry e := by rw [reassoc_of% hp]
        _ = p ≫ MonoidalClosed.uncurry (stdSimplex.δ i ≫ e) := by
            rw [MonoidalClosed.uncurry_natural_left, ← reassoc_of% hι]
        _ = c := by
            rw [hc, homVertex, MonoidalClosed.uncurry_curry, reassoc_of% hp]
    exact ⟨{ h := MonoidalClosed.uncurry e
             h₀ := key 1 a ι₀ (whiskerLeft_δ_one X) he₁
             h₁ := key 0 b ι₁ (whiskerLeft_δ_zero X) he₀
             rel := by
               ext n ⟨⟨x, hx⟩, _⟩
               simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] at hx }⟩

/-- Into a Kan complex, the equivalence relation generated by `Δ[1]`-homotopy is
`Δ[1]`-homotopy itself. -/
theorem nonempty_homotopy_of_eqvGen {X K : SSet.{u}} [KanComplex K] {a b : X ⟶ K}
    (h : Relation.EqvGen (fun a b : X ⟶ K ↦ Nonempty (Homotopy a b)) a b) :
    Nonempty (Homotopy a b) := by
  induction h with
  | rel _ _ h => exact h
  | refl a => exact ⟨RelativeMorphism.Homotopy.refl _⟩
  | symm _ _ _ ih =>
      exact (nonempty_homotopy_iff _ _).2 ((nonempty_homotopy_iff _ _).1 ih).symm
  | trans _ _ _ _ _ ih ih' =>
      exact (nonempty_homotopy_iff _ _).2
        (((nonempty_homotopy_iff _ _).1 ih).trans ((nonempty_homotopy_iff _ _).1 ih'))

/-- `SSet.weakEquivalences` agrees with Canon's `SSet.IsWeakEquivalence`
(`Canon.AlgebraicTopology.HomotopyColimit.Basic`, ht-def-weak-equivalence-of-simplicial-sets). -/
theorem weakEquivalences_iff_isWeakEquivalence {X Y : SSet.{u}} (f : X ⟶ Y) :
    SSet.weakEquivalences f ↔ SSet.IsWeakEquivalence f := by
  constructor
  · intro hf K _
    obtain ⟨hs, hi⟩ := hf K inferInstance
    refine ⟨fun g => ?_, fun h h' H => ?_⟩
    · obtain ⟨k, hk⟩ := hs g
      exact ⟨k, .rel _ _ hk⟩
    · exact .rel _ _ (hi h h' (nonempty_homotopy_of_eqvGen H))
  · intro hf Z hZ
    obtain ⟨hs, hi⟩ := @hf Z hZ
    refine ⟨fun g => ?_, fun h h' H => ?_⟩
    · obtain ⟨k, hk⟩ := hs g
      exact ⟨k, nonempty_homotopy_of_eqvGen hk⟩
    · exact nonempty_homotopy_of_eqvGen (hi h h' (.rel _ _ H))

end SSet

/-- Injective cofibrations of `J ⥤ sSet` are exactly the monomorphisms. -/
theorem SimplicialPresheaf.injectiveCofibrations_iff_mono {J : Type u} [Category.{v} J]
    {X Y : J ⥤ SSet.{u}} (f : X ⟶ Y) :
    SimplicialPresheaf.injectiveCofibrations J f ↔ Mono f := by
  rw [SimplicialPresheaf.injectiveCofibrations, MorphismProperty.functorCategory_monomorphisms]

/-- The unique map `Δ[1] ⟶ Δ[0]` is not a monomorphism: it identifies the two vertices. -/
theorem SSet.not_mono_stdSimplex_one_to_point :
    ¬ Mono (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) := by
  intro h
  have h1 : (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) :=
    (cancel_mono (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))).1
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have h2 := congrArg (fun t : (Δ[1] : SSet.{u}) ⟶ Δ[1] =>
    SSet.stdSimplex.obj₀Equiv (t.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1))) h1
  simp only [Nat.reduceAdd, Fin.isValue, SSet.stdSimplex.obj₀Equiv_symm_apply, SSet.const_app,
    SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id, id_apply,
    TypeCat.ofHom_apply, SSet.stdSimplex.obj₀Equiv_apply] at h2
  exact absurd h2 (by decide)

/-- `injectiveCofibrations` on constant diagrams: over every category `J` the constant
transformation on the inclusion of the vertex `0` of `Δ[1]` is an injective cofibration, and over
a category with an object the constant transformation on `Δ[1] ⟶ Δ[0]` is not. -/
theorem SimplicialPresheaf.injectiveCofibrations_const (J : Type u) [Category.{v} J] :
    SimplicialPresheaf.injectiveCofibrations J ((Functor.const J).map
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) ∧
      (Nonempty J → ¬ SimplicialPresheaf.injectiveCofibrations J
        ((Functor.const J).map (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})))) :=
  have hvp : (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
      SSet.stdSimplex.isTerminalObj₀.from Δ[1] = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hmono : Mono (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
    mono_of_mono_fac hvp
  ⟨fun _ => hmono, fun ⟨j⟩ h => SSet.not_mono_stdSimplex_one_to_point (h j)⟩

/-- Every simplicial presheaf is injectively cofibrant: each transformation out of the empty
diagram is an `injectiveCofibrations` map. -/
theorem SimplicialPresheaf.injectiveCofibrations_of_empty {J : Type u} [Category.{v} J]
    {X : J ⥤ SSet.{u}} (f : (Functor.const J).obj SSet.emptySSet.{u} ⟶ X) :
    SimplicialPresheaf.injectiveCofibrations J f :=
  fun _ => ⟨fun g _ _ => by ext n w; exact PEmpty.elim (g.app n w)⟩

/-- `injectiveCofibrations` asks for a monomorphism at every object, not at one: over the
discrete category on two objects, the transformation to the constant diagram on `Δ[0]` from the
diagram with values `Δ[0]` and `Δ[1]` is an isomorphism at the first object and is not an
injective cofibration. -/
theorem SimplicialPresheaf.not_injectiveCofibrations_of_component :
    IsIso ((Discrete.natTrans (F := Discrete.functor fun b : ULift.{u} Bool =>
        (if b.down then Δ[0] else Δ[1] : SSet.{u}))
        (G := (Functor.const _).obj (Δ[0] : SSet.{u}))
        fun _ => SSet.stdSimplex.isTerminalObj₀.from _).app ⟨⟨true⟩⟩) ∧
      ¬ SimplicialPresheaf.injectiveCofibrations (Discrete (ULift.{u} Bool))
        (Discrete.natTrans (F := Discrete.functor fun b : ULift.{u} Bool =>
          (if b.down then Δ[0] else Δ[1] : SSet.{u}))
          (G := (Functor.const _).obj (Δ[0] : SSet.{u}))
          fun _ => SSet.stdSimplex.isTerminalObj₀.from _) := by
  refine ⟨?_, fun h => SSet.not_mono_stdSimplex_one_to_point.{u} ?_⟩
  · exact ⟨SSet.stdSimplex.isTerminalObj₀.from _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _,
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  · exact h ⟨⟨false⟩⟩

/-- Identities of simplicial presheaves are injective weak equivalences. -/
theorem SimplicialPresheaf.injectiveWeakEquivalences_id {J : Type u} [Category.{v} J]
    (X : J ⥤ SSet.{u}) : SimplicialPresheaf.injectiveWeakEquivalences J (𝟙 X) :=
  fun j => by simpa only [NatTrans.id_app] using SSet.weakEquivalences_id (X.obj j)

/-- The external product of representables is the representable of the pair. -/
theorem Presheaf.externalProduct_yoneda {C : Type u} [Category.{u} C] {D : Type u}
    [Category.{u} D] (a : C) (b : D) :
    Nonempty (Presheaf.externalProduct (yoneda.obj a) (yoneda.obj b) ≅ yoneda.obj (a, b)) :=
  ⟨NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)⟩

/-- The external product with the empty presheaf is empty at every object. -/
theorem Presheaf.externalProduct_empty {C : Type u} [Category.{v} C] {D : Type u}
    [Category.{v} D] (G : Dᵒᵖ ⥤ Type u) (c : (C × D)ᵒᵖ) :
    IsEmpty ((Presheaf.externalProduct ((Functor.const Cᵒᵖ).obj PEmpty) G).obj c) :=
  ⟨fun x => PEmpty.elim x.1⟩

/-- The order carried by the values of a smooth poset is antisymmetric (not just a preorder). -/
theorem SmoothPoset.le_antisymm (X : SmoothPoset.{u}) (U : CartesianSpaceᵒᵖ) (a b : X.obj U)
    (h : a ≤ b) (h' : b ≤ a) : a = b :=
  _root_.le_antisymm h h'

/-- The corestriction `ℝⁿ → ⊤` to the whole space is smooth. -/
theorem CartesianSpace.contMDiff_mk_top (n : ℕ) :
    ContMDiff (𝓡 n) (𝓡 n) ∞ (fun x => ⟨x, trivial⟩ :
      EuclideanSpace ℝ (Fin n) → (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))) :=
  fun x => (ContMDiffAt.subtypeVal_comp_iff (I := 𝓡 n) (I' := 𝓡 n) ⊤ _ x).1 contMDiffAt_id

/-- The cartesian space `ℝ¹`, the whole of `EuclideanSpace ℝ (Fin 1)`. -/
abbrev CartesianSpace.line : CartesianSpace where
  dim := 1
  carrier := ⊤
  diffeomorphic := ⟨
    { toFun := Subtype.val
      invFun := fun x => ⟨x, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      contMDiff_toFun := contMDiff_subtype_val
      contMDiff_invFun := CartesianSpace.contMDiff_mk_top 1 }⟩

/-- The plots of the representable smooth set `Y(U)` at `V` are exactly the smooth maps
`V → U`. -/
theorem SmoothSet.exists_yoneda_plot_iff (U V : CartesianSpace) (f : V.carrier → U.carrier) :
    (∃ p : (yoneda.obj U : SmoothSet.{0}).obj (op V), ⇑(show V ⟶ U from p) = f) ↔
      ContMDiff (𝓡 V.dim) (𝓡 U.dim) ∞ f :=
  ⟨fun ⟨p, hp⟩ => hp ▸ p.contMDiff, fun h => ⟨⟨f, h⟩, rfl⟩⟩

/-- The continuous map `x ↦ |x|` of `ℝ¹` is not a plot of the representable smooth set `Y(ℝ¹)`. -/
theorem SmoothSet.not_exists_yoneda_plot_abs :
    ¬ ∃ p : (yoneda.obj CartesianSpace.line : SmoothSet.{0}).obj (op CartesianSpace.line),
      ⇑(show CartesianSpace.line ⟶ CartesianSpace.line from p) =
        fun x => ⟨EuclideanSpace.single 0 |x.1 0|, trivial⟩ := by
  rw [SmoothSet.exists_yoneda_plot_iff]
  intro h
  have h1 : ContDiff ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 1) => EuclideanSpace.single (0 : Fin 1) |x 0|) :=
    contMDiff_iff_contDiff.1
      (contMDiff_subtype_val.comp (h.comp (CartesianSpace.contMDiff_mk_top 1)))
  have hF := h1.differentiable
    (by simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true])
  set F := fun x : EuclideanSpace ℝ (Fin 1) => EuclideanSpace.single (0 : Fin 1) |x 0| with hFdef
  let L := EuclideanSpace.equiv (Fin 1) ℝ
  have h2 : DifferentiableAt ℝ (fun t : ℝ => L (F (L.symm fun _ => t)) 0) 0 := by
    fun_prop
  refine not_differentiableAt_abs_zero ?_
  convert h2 using 1
  funext t
  simp only [hFdef, Fin.isValue, PiLp.continuousLinearEquiv_symm_apply,
    PiLp.continuousLinearEquiv_apply, PiLp.single_eq_same, L]

/-- The constant plot `U → ℝ⁰` of the representable `Y(ℝ⁰)`. -/
def CartesianSpace.toZero (U : CartesianSpace) : U ⟶ ExtendedSimplex.cartesianSpace 0 :=
  ⟨fun _ => ⟨0, trivial⟩, contMDiff_const⟩

/-- Every plot `U → ℝ⁰` is the constant one. -/
theorem CartesianSpace.eq_toZero {U : CartesianSpace}
    (f : U ⟶ ExtendedSimplex.cartesianSpace 0) : f = CartesianSpace.toZero U :=
  ContMDiffMap.ext fun _ => Subtype.ext (Subsingleton.elim _ _)

/-- The representable smooth set `Y(ℝ⁰)` is terminal in `C∞Set`: at every `U` its only plot is
the constant map `U → ℝ⁰`. -/
theorem SmoothSet.nonempty_isTerminal_yoneda_zero :
    Nonempty (IsTerminal (yoneda.obj (ExtendedSimplex.cartesianSpace 0) : SmoothSet.{0})) :=
  ⟨IsTerminal.ofUniqueHom
    (fun _ => { app := fun U => ↾fun _ => CartesianSpace.toZero U.unop
                naturality := fun _ _ _ => by ext; exact CartesianSpace.eq_toZero _ })
    (fun _ _ => by ext; exact CartesianSpace.eq_toZero _)⟩

/-- A generating cofibration `(∂∆^m → ∆^m) ⊠̄ (∂∆̄^n → ∆̄^n)`, constant over `C`, is a
cofibration of `C∞PSh∆(C)`. -/
theorem SmoothSimplicialPresheaf.cofibrations_const {C : Type u} [SmallCategory C] (m n : ℕ) :
    SmoothSimplicialPresheaf.cofibrations.{u, v} C ((Functor.const Cᵒᵖ).map
      (Functor.PushoutObjObj.ofHasPushout SmoothSSet.boxProduct.{v} ∂Δ[m].ι
        (ExtendedSimplex.boundaryInclusion.{v} n)).ι) :=
  fun _ => MorphismProperty.le_llp_rlp _ _ (MorphismProperty.ofHoms.mk (m, n))

/-- Identities of `C∞PSh∆(C)` are injective weak equivalences. -/
theorem SmoothSimplicialPresheaf.weakEquivalences_id {C : Type u} [SmallCategory C]
    (X : Cᵒᵖ ⥤ SmoothSSet.{u}) : SmoothSimplicialPresheaf.weakEquivalences C (𝟙 X) := fun c => by
  simp only [NatTrans.id_app, SmoothSSet.weakEquivalences, MorphismProperty.inverseImage_iff]
  exact SSet.weakEquivalences_id _

/-- Isomorphisms of simplicial sets are weak equivalences. -/
theorem SSet.weakEquivalences_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    SSet.weakEquivalences f := by
  intro Z _
  refine ⟨fun g => ⟨inv f ≫ g, ?_⟩, fun h h' ⟨H⟩ => ?_⟩
  · simpa only [IsIso.hom_inv_id_assoc] using
      (⟨RelativeMorphism.Homotopy.refl _⟩ : Nonempty (SSet.Homotopy g g))
  · have H' : SSet.Homotopy (inv f ≫ f ≫ h) (inv f ≫ f ≫ h') :=
      { h := MonoidalCategory.whiskerRight (inv f) Δ[1] ≫ H.h
        h₀ := by rw [SSet.ι₀_comp_assoc, SSet.Homotopy.h₀]; rfl
        h₁ := by rw [SSet.ι₁_comp_assoc, SSet.Homotopy.h₁]; rfl
        rel := by
          ext n ⟨⟨x, hx⟩, _⟩
          simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] at hx }
    simpa only [IsIso.inv_hom_id_assoc] using (⟨H'⟩ : Nonempty _)

/-- The weak-equivalence carrier of the injective model structure on `C∞PSh∆(C)` contains every
isomorphism of `C∞PSh∆(C)`, at any universe of values. -/
theorem SmoothSimplicialPresheaf.weakEquivalences_of_isIso {C : Type u} [SmallCategory C]
    {X Y : SmoothSimplicialPresheaf.{u, v} C} (f : X ⟶ Y) [IsIso f] :
    SmoothSimplicialPresheaf.weakEquivalences C f := fun c =>
  SSet.weakEquivalences_of_isIso (SmoothSSet.singular.map (f.app c))

/-- The empty smooth simplicial set. -/
abbrev SmoothSSet.empty : SmoothSSet.{0} := (Functor.const CartesianSpaceᵒᵖ).obj SSet.emptySSet

/-- The discrete smooth simplicial set `Y(U)` on a cartesian space `U`. -/
abbrev SmoothSSet.discreteYoneda (U : CartesianSpace) : SmoothSSet.{0} :=
  yoneda.obj U ⋙ Functor.const SimplexCategoryᵒᵖ

/-- The map from the empty smooth simplicial set to `Y(ℝ⁰)` is not a weak equivalence: its
smooth singular complex is `∅ → Sing Y(ℝ⁰)`, and `Sing Y(ℝ⁰)` has the vertex `∆̄^0 → ℝ⁰`. -/
theorem SmoothSSet.not_weakEquivalences_empty
    (f : SmoothSSet.empty ⟶ SmoothSSet.discreteYoneda (ExtendedSimplex.cartesianSpace 0)) :
    ¬ SmoothSSet.weakEquivalences f := by
  intro h
  let g : SmoothSSet.singular.obj SmoothSSet.empty ⟶ SSet.emptySSet :=
    { app := fun _ => ↾fun x => x
      naturality := fun _ _ _ => rfl }
  obtain ⟨k, -⟩ := (h _ SSet.kanComplex_emptySSet).1 g
  exact PEmpty.elim (k.app (op ⦋0⦌) (CartesianSpace.toZero _))

/-- `∆̄^1` contains a point with a negative coordinate (it is not the topological simplex). -/
theorem ExtendedSimplex.exists_neg : ∃ t : ExtendedSimplex 1, t.1 1 < 0 :=
  ⟨⟨![2, -1], by
    simp only [Nat.reduceAdd, Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val_zero,
      Finset.univ_unique, Fin.default_eq_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one,
      Finset.sum_neg_distrib, Finset.sum_const, Finset.card_singleton, one_smul]
    norm_num⟩, by norm_num⟩

/-- The affine map `∆̄^m → ∆̄^n` of `f : [m] → [n]` sends the vertex `eᵢ` to `e_{f i}`. -/
theorem ExtendedSimplex.map_vertex {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (i : Fin (m + 1))
    (h : ∑ j, (Pi.single i 1 : Fin (m + 1) → ℝ) j = 1) :
    (ExtendedSimplex.map f ⟨Pi.single i 1, h⟩).1 = Pi.single (f i) 1 := by
  ext j
  simp only [ExtendedSimplex.map, FunOnFinite.linearMap_apply_apply, Pi.single_apply,
    Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hj : f i = j
  · simp only [hj, if_true]
  · simp only [hj, if_false, Ne.symm hj]

/-- Every vertex `eᵢ` of the standard simplex lies in `∆̄^l`. -/
theorem ExtendedSimplex.vertex_mem (l : ℕ) (i : Fin (l + 1)) :
    ∃ t : ExtendedSimplex l, t.1 = Pi.single i 1 :=
  ⟨⟨Pi.single i 1, by simp only [Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]⟩, rfl⟩

/-- `∆̄^0` is a single point. -/
theorem ExtendedSimplex.subsingleton_zero : Subsingleton (ExtendedSimplex 0) :=
  ⟨fun a b => by
    ext i
    have ha := a.2
    have hb := b.2
    rw [Fin.sum_univ_one] at ha hb
    refine Fin.cases ?_ (fun j => j.elim0) i
    rw [ha, hb]⟩

/-- `∆̄^l` is a smooth (`C^∞`) manifold modelled on `ℝ^l`. -/
theorem ExtendedSimplex.isManifold (l : ℕ) : IsManifold (𝓡 l) ∞ (ExtendedSimplex l) :=
  inferInstance

/-- The Čech nerve of the empty family is empty in every degree and at every object. -/
theorem Presheaf.cechNerve_empty {C : Type u} [Category.{v} C] {U : PEmpty.{v + 1} → C} {V : C}
    (f : ∀ i, U i ⟶ V) (c : Cᵒᵖ) (m : SimplexCategoryᵒᵖ) :
    IsEmpty (((Presheaf.cechNerve f).obj c).obj m) :=
  ⟨fun x => by
    let φ : (Presheaf.cechNerveArrow f).cechNerve.obj m ⟶ (Functor.const Cᵒᵖ).obj PEmpty.{v + 1} :=
      WidePullback.π _ 0 ≫ Sigma.desc fun i => PEmpty.elim i
    exact PEmpty.elim ((φ.app c) x)⟩

/-- The arrow of the empty family starts at the empty presheaf: its source has no element at any
object, whatever `V` is. -/
theorem Presheaf.isEmpty_cechNerveArrow_left_empty {C : Type u} [Category.{v} C]
    {U : PEmpty.{v + 1} → C} {V : C} (f : ∀ i, U i ⟶ V) (c : Cᵒᵖ) :
    IsEmpty ((Presheaf.cechNerveArrow f).left.obj c) :=
  ⟨fun x => by
    let φ : (Presheaf.cechNerveArrow f).left ⟶ (Functor.const Cᵒᵖ).obj PEmpty.{v + 1} :=
      Sigma.desc fun i => PEmpty.elim i
    exact PEmpty.elim ((φ.app c) x)⟩

/-- The Čech nerve of the cover `{𝟙 V}` has a simplex over `V` in every degree. -/
theorem Presheaf.cechNerve_id_nonempty {C : Type u} [Category.{v} C] (V : C)
    (m : SimplexCategoryᵒᵖ) :
    Nonempty (((Presheaf.cechNerve fun _ : PUnit.{v + 1} => 𝟙 V).obj (op V)).obj m) :=
  ⟨((WidePullback.lift (arrows := fun _ : Fin (m.unop.len + 1) =>
      (Presheaf.cechNerveArrow fun _ : PUnit.{v + 1} => 𝟙 V).hom) (𝟙 (yoneda.obj V))
      (fun _ => Sigma.ι (fun _ : PUnit.{v + 1} => yoneda.obj V) PUnit.unit)
      (fun _ => by
        simp only [Presheaf.cechNerveArrow, Arrow.mk_right, Arrow.mk_left, Arrow.mk_hom,
          CategoryTheory.Functor.map_id, colimit.ι_desc, Cofan.mk_pt, Cofan.mk_ι_app])).app
        (op V)) (𝟙 V)⟩

/-- For subsets `U_a ⊆ V`, `U_α` is the intersection `⋂ᵢ U_{α i}` over all indices. -/
theorem coverIntersection_eq_iInter {X A : Type u} (V : Set X) (U : A → Set X)
    (hU : ∀ a, U a ≤ V) {n : ℕ} (α : Fin (n + 1) → A) :
    coverIntersection (fun a => homOfLE (hU a)) α = ⋂ i, U (α i) :=
  le_antisymm (Set.subset_iInter fun i => (WidePullback.π _ i).le)
    (WidePullback.lift (objs := fun i => U (α i)) (arrows := fun i => homOfLE (hU (α i)))
      (homOfLE ((Set.iInter_subset (fun i => U (α i)) 0).trans (hU _)))
      (fun i => homOfLE (Set.iInter_subset (fun i => U (α i)) i))
      (fun _ => Subsingleton.elim _ _)).le

/-- For a constant multi-index `α = (a, …, a)`, `U_α = U_a`. -/
theorem coverIntersection_const {X A : Type u} (V : Set X) (U : A → Set X)
    (hU : ∀ a, U a ≤ V) (n : ℕ) (a : A) :
    coverIntersection (fun a => homOfLE (hU a)) (fun _ : Fin (n + 1) => a) = U a := by
  rw [coverIntersection_eq_iInter, Set.iInter_const]

/-- Every simplicial presheaf is an ∞-sheaf for the precoverage with no covering families. -/
theorem SimplicialPresheaf.isInfinitySheaf_bot {C : Type u} [SmallCategory C]
    (X : Cᵒᵖ ⥤ SSet.{u}) : SimplicialPresheaf.IsInfinitySheaf ⟨fun _ => ∅⟩ X := by
  intro _ _ _ _ _ _ hS
  simp only [Set.mem_empty_iff_false] at hS

/-- Being an ∞-sheaf is inherited by smaller precoverages. -/
theorem SimplicialPresheaf.isInfinitySheaf_mono {C : Type u} [SmallCategory C]
    {K K' : Precoverage C} (h : K ≤ K') (X : Cᵒᵖ ⥤ SSet.{u})
    (hX : SimplicialPresheaf.IsInfinitySheaf K' X) : SimplicialPresheaf.IsInfinitySheaf K X :=
  fun R j hj hR V S hS => hX R j hj hR V S (h V hS)

/-- The constant empty simplicial presheaf. -/
abbrev SimplicialPresheaf.empty (C : Type u) [SmallCategory C] : Cᵒᵖ ⥤ SSet.{u} :=
  (Functor.const Cᵒᵖ).obj SSet.emptySSet

/-- The empty simplicial presheaf is injectively fibrant: a trivial cofibration out of an
objectwise empty source has an objectwise empty target. -/
theorem SimplicialPresheaf.injectiveFibrations_empty (C : Type u) [SmallCategory C] :
    SimplicialPresheaf.injectiveFibrations Cᵒᵖ (terminal.from (SimplicialPresheaf.empty C)) := by
  intro A B i hi
  refine ⟨fun {f g} sq => ⟨⟨{ l := ?_, fac_left := ?_, fac_right := ?_ }⟩⟩⟩
  · have hB : ∀ c n, IsEmpty ((B.obj c).obj n) := fun c n => by
      obtain ⟨k, -⟩ := (hi.2 c _ SSet.kanComplex_emptySSet).1 (f.app c)
      exact ⟨fun b => PEmpty.elim ((k.app n) b)⟩
    exact { app := fun c => { app := fun n => ↾fun b => isEmptyElim (α := (B.obj c).obj n) b
                              naturality := fun _ _ _ => by ext b; exact isEmptyElim b }
            naturality := fun _ _ _ => by ext _ b; exact isEmptyElim b }
  · ext c n a; exact PEmpty.elim ((f.app c).app n a)
  · exact terminal.hom_ext _ _

/-- The Čech nerve of a family indexed by an empty type is empty in every degree and object. -/
theorem Presheaf.cechNerve_isEmpty {C : Type u} [Category.{u} C] {I : Type u} [IsEmpty I]
    {U : I → C} {V : C} (f : ∀ i, U i ⟶ V) (c : Cᵒᵖ) (m : SimplexCategoryᵒᵖ) :
    IsEmpty (((Presheaf.cechNerve f).obj c).obj m) :=
  ⟨fun x => by
    let φ : (Presheaf.cechNerveArrow f).cechNerve.obj m ⟶ (Functor.const Cᵒᵖ).obj PEmpty.{u + 1} :=
      WidePullback.π _ 0 ≫ Sigma.desc fun i => isEmptyElim i
    exact PEmpty.elim ((φ.app c) x)⟩

/-- The empty simplicial presheaf is not an ∞-sheaf for a precoverage with an empty covering
presieve: `Map(Y_V, ∅)` is empty while `Map(c_S, ∅)` has a vertex, since `c_S` is empty. -/
theorem SimplicialPresheaf.not_isInfinitySheaf_empty {C : Type u} [SmallCategory C]
    (K : Precoverage C) {V : C} {S : Presieve V} (hS : S ∈ K.coverings V)
    (hempty : ∀ ⦃W⦄ (f : W ⟶ V), ¬ S f) :
    ¬ SimplicialPresheaf.IsInfinitySheaf K (SimplicialPresheaf.empty C) := by
  intro h
  have hw := h _ (𝟙 _) (SimplicialPresheaf.injectiveWeakEquivalences_id _)
    (SimplicialPresheaf.injectiveFibrations_empty C) V S hS
  have : IsEmpty S.uncurry := ⟨fun i => hempty _ i.2⟩
  have hsrc : ∀ n, IsEmpty ((SimplicialPresheaf.mappingSpace
      ((Functor.const SimplexCategoryᵒᵖ).obj (yoneda.obj V)).flip
      (SimplicialPresheaf.empty C)).obj n) := fun n => ⟨fun x =>
    PEmpty.elim ((((Enriched.FunctorCategory.enrichedHomπ SSet.{u} _ _ (op V)).app n x).app n
      (𝟙 _)) (𝟙 V))⟩
  let g : SimplicialPresheaf.mappingSpace
      ((Functor.const SimplexCategoryᵒᵖ).obj (yoneda.obj V)).flip
      (SimplicialPresheaf.empty C) ⟶ SSet.emptySSet :=
    { app := fun n => ↾fun x => isEmptyElim (α := _) x
      naturality := fun _ _ _ => by ext x; exact isEmptyElim x }
  obtain ⟨k, -⟩ := (hw _ SSet.kanComplex_emptySSet).1 g
  let e : Presheaf.cechNerve (fun i : S.uncurry => i.1.2) ⟶ SimplicialPresheaf.empty C :=
    { app := fun c => { app := fun m => ↾fun x =>
        (Presheaf.cechNerve_isEmpty (fun i : S.uncurry => i.1.2) c m).elim x
                        naturality := fun _ _ _ => by
                          ext x; exact (Presheaf.cechNerve_isEmpty _ _ _).elim x }
      naturality := fun _ _ _ => by ext _ x; exact (Presheaf.cechNerve_isEmpty _ _ _).elim x }
  exact PEmpty.elim ((Enriched.FunctorCategory.homEquiv SSet.{u} e ≫ k).app (op ⦋0⦌)
    PUnit.unit)

end

end

section
open CategoryTheory Limits MonoidalCategory Opposite Simplicial
open scoped Manifold ContDiff

noncomputable section

universe u

namespace SSet

namespace SmoothSanity

open CartesianMonoidalCategory

/-- The constant simplicial set on a type `S`. -/
abbrev discrete (S : Type u) : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj S

/-- A map from a standard simplex to a constant simplicial set is constant. -/
theorem app_eq_yonedaEquiv {S : Type u} {m : ℕ} (g : Δ[m] ⟶ discrete S)
    (k : SimplexCategoryᵒᵖ) (y : Δ[m].obj k) : g.app k y = SSet.yonedaEquiv g := by
  conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply g]
  rfl

/-- A constant simplicial set is a Kan complex. -/
theorem kanComplex_discrete (S : Type u) : KanComplex (discrete S) := by
  rw [KanComplex.iff]
  intro n i f hf
  have key : ∀ (j k : Fin (n + 2)) (hj : j ≠ i) (hk : k ≠ i),
      SSet.yonedaEquiv (f j hj) = SSet.yonedaEquiv (f k hk) := by
    obtain _ | n := n
    · intro j k hj hk
      obtain rfl : j = k := by omega
      rfl
    · have hlt : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i), j < k →
          SSet.yonedaEquiv (f j hj) = SSet.yonedaEquiv (f k hk) := fun j k hj hk hjk ↦ by
        have h := ConcreteCategory.congr_hom
          (NatTrans.congr_app (hf j k hj hk hjk) (op ⦋n⦌)) (SSet.yonedaEquiv (𝟙 _))
        simp only [NatTrans.comp_app_apply] at h
        rwa [app_eq_yonedaEquiv, app_eq_yonedaEquiv] at h
      intro j k hj hk
      rcases lt_trichotomy j k with h | rfl | h
      · exact hlt j k hj hk h
      · rfl
      · exact (hlt k j hk hj h).symm
  let j₀ : Fin (n + 2) := if i = 0 then 1 else 0
  have hj₀ : j₀ ≠ i := by
    simp only [j₀]; split_ifs with h
    · rw [h]; exact Fin.zero_ne_one.symm
    · exact Ne.symm h
  let x : S := SSet.yonedaEquiv (f j₀ hj₀)
  refine ⟨(SSet.yonedaEquiv (X := discrete S) (n := ⦋n + 1⦌)).symm x, fun j hj ↦ ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [← app_eq_yonedaEquiv (stdSimplex.δ j ≫ _) (op ⦋n⦌) (SSet.yonedaEquiv (𝟙 _)),
    NatTrans.comp_app_apply, app_eq_yonedaEquiv, Equiv.apply_symm_apply, key]

/-- Precomposing a map into a constant simplicial set does not move its vertex value. -/
theorem yonedaEquiv_comp_discrete {S : Type u} {m n : ℕ} (c : Δ[m] ⟶ Δ[n])
    (g : Δ[n] ⟶ discrete S) : SSet.yonedaEquiv (c ≫ g) = SSet.yonedaEquiv g := by
  rw [← app_eq_yonedaEquiv (c ≫ g) (op ⦋m⦌) (SSet.yonedaEquiv (𝟙 _)),
    NatTrans.comp_app_apply, app_eq_yonedaEquiv]

/-- A map `Δ[0] ⊗ Δ[1] ⟶ K(S)` takes one value at both ends of `Δ[1]`. -/
theorem ι₀_comp_eq_ι₁_comp_discrete {S : Type u} (φ : Δ[0] ⊗ Δ[1] ⟶ discrete S) :
    ι₀ ≫ φ = ι₁ ≫ φ := by
  let p : (Δ[1] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1] := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  have hsp : snd _ _ ≫ p = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by simp only [p, Category.assoc, lift_snd, Category.comp_id, Category.id_comp])
  have key : ∀ c : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1], c ≫ φ = (c ≫ snd _ _) ≫ (p ≫ φ) :=
    fun c => by rw [Category.assoc, ← Category.assoc (snd _ _), hsp, Category.id_comp]
  apply SSet.yonedaEquiv.injective
  rw [key ι₀, key ι₁, yonedaEquiv_comp_discrete, yonedaEquiv_comp_discrete]

/-- Transport of a homotopy along equalities of its ends. -/
def homotopyCongr {X Y : SSet.{u}} {a a' b b' : X ⟶ Y} (ha : a = a') (hb : b = b')
    (H : Homotopy a b) : Homotopy a' b' :=
  ha ▸ hb ▸ H

/-- Precomposing a homotopy with a map. -/
def homotopyPrecomp {W X K : SSet.{u}} (s : W ⟶ X) {a b : X ⟶ K}
    (H : Homotopy a b) : Homotopy (s ≫ a) (s ≫ b) :=
  RelativeMorphism.Homotopy.precomp H (RelativeMorphism.botEquiv.symm s)
    (Subcomplex.isInitialBot.hom_ext _ _)

/-- Postcomposing a homotopy with a map. -/
def homotopyPostcomp {X Y K : SSet.{u}} {a b : X ⟶ Y} (H : Homotopy a b)
    (g : Y ⟶ K) : Homotopy (a ≫ g) (b ≫ g) :=
  RelativeMorphism.Homotopy.postcomp H (RelativeMorphism.botEquiv.symm g)
    (Subcomplex.isInitialBot.hom_ext _ _)

/-- Homotopic maps from `Δ[0]` into a constant simplicial set are equal. -/
theorem eq_of_homotopy_discrete {S : Type u} {a b : (Δ[0] : SSet.{u}) ⟶ discrete S}
    (H : Homotopy a b) : a = b :=
  calc a = ι₀ ≫ H.h := H.h₀.symm
    _ = ι₁ ≫ H.h := ι₀_comp_eq_ι₁_comp_discrete H.h
    _ = b := H.h₁

/-- `min : Δ¹ × Δ¹ ⟶ Δ¹`, the nerve of `min : [1] × [1] ⟶ [1]`. -/
def minMap : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app _ := ↾fun z => stdSimplex.objMk
    ((stdSimplex.objEquiv z.1).toOrderHom ⊓ (stdSimplex.objEquiv z.2).toOrderHom)

/-- `min(s, 0) = 0`. -/
theorem ι₀_minMap : ι₀ ≫ minMap.{u} = const (stdSimplex.obj₀Equiv.symm 0) := by
  ext n x
  obtain ⟨n⟩ := n
  induction n using SimplexCategory.rec with | _ n => ?_
  ext i
  exact inf_of_le_right (Fin.zero_le _)

/-- `min(s, 1) = s`. -/
theorem ι₁_minMap : ι₁ ≫ minMap.{u} = 𝟙 _ := by
  ext n x
  obtain ⟨n⟩ := n
  induction n using SimplexCategory.rec with | _ n => ?_
  ext i
  exact inf_of_le_left (Fin.le_last _)

/-- `min` contracts `Δ[1]` onto its vertex `0`. -/
def minHomotopy :
    Homotopy (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) (𝟙 _) where
  h := minMap
  h₀ := ι₀_minMap
  h₁ := ι₁_minMap
  rel := by
    ext n ⟨⟨x, hx⟩, _⟩
    simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] at hx

end SmoothSanity

end SSet

/-- The constant plot `ℝ¹ → ℝ¹` at the point `2`. -/
def CartesianSpace.lineConstTwo : CartesianSpace.line ⟶ CartesianSpace.line :=
  ⟨fun _ => ⟨EuclideanSpace.single 0 2, trivial⟩, contMDiff_const⟩

/-- The point `(3, -1, -1)` of `∆̄^2` (its coordinates sum to `1`). -/
def ExtendedSimplex.samplePoint : ExtendedSimplex 2 :=
  ⟨![3, -1, -1], by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ]; norm_num⟩

namespace SSet

/-- `SSet.weakEquivalences` at two maps to the point. The map `Δ[1] ⟶ Δ[0]` is a weak equivalence
(`Δ[1]` contracts onto a vertex through `min`), and the map `K(Bool) ⟶ Δ[0]` from the constant
simplicial set on two points is not (into the Kan complex `K(Bool)` the identity is homotopic to
no constant map).
Catalogue: qt-not-presheaf-notation-psh-c-v-psh-c-psh-c-and-day-convolution. -/
theorem weakEquivalences_test_stdSimplex_one :
    SSet.weakEquivalences (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})) ∧
      ¬ SSet.weakEquivalences (stdSimplex.isTerminalObj₀.from
        ((CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool))) := by
  refine ⟨fun Z _ => ⟨fun g => ⟨const (stdSimplex.obj₀Equiv.symm 0) ≫ g, ⟨?_⟩⟩,
    fun h h' ⟨H⟩ => ⟨?_⟩⟩, fun hw => ?_⟩
  · refine SmoothSanity.homotopyCongr ?_ (Category.id_comp g)
      (SmoothSanity.homotopyPostcomp SmoothSanity.minHomotopy g)
    rw [← Category.assoc, comp_const]
  · have hir : (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
        stdSimplex.isTerminalObj₀.from Δ[1] = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
    exact SmoothSanity.homotopyCongr (by rw [reassoc_of% hir]) (by rw [reassoc_of% hir])
      (SmoothSanity.homotopyPrecomp (const (stdSimplex.obj₀Equiv.symm 0)) H)
  · obtain ⟨k, ⟨H⟩⟩ := (hw _ (SmoothSanity.kanComplex_discrete (ULift.{u} Bool))).1 (𝟙 _)
    let x : ULift.{u} Bool → ((Δ[0] : SSet.{u}) ⟶ SmoothSanity.discrete (ULift.{u} Bool)) :=
      fun b => (SSet.yonedaEquiv (X := SmoothSanity.discrete (ULift.{u} Bool)) (n := ⦋0⦌)).symm b
    have hk : ∀ b : ULift.{u} Bool, x b = k := fun b => by
      have e := SmoothSanity.eq_of_homotopy_discrete (SmoothSanity.homotopyPrecomp (x b) H)
      rw [Category.comp_id, ← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext (x b ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _),
        Category.id_comp] at e
      exact e.symm
    have h2 := (hk ⟨false⟩).trans (hk ⟨true⟩).symm
    exact absurd (congrArg ULift.down (SSet.yonedaEquiv.symm.injective h2)) Bool.false_ne_true

end SSet

/-- `SmoothObject` at `D = Type`, on the representable `Y(ℝ¹)` (plots `U → ℝ¹`): a smooth object
is contravariant in smooth maps, and restricting the identity plot along the constant map
`c : ℝ¹ → ℝ¹` at `2` gives `c`, whose value at `0` is `2`, not `0`. A discrete or covariant
`SmoothObject`, or one whose restriction maps are identities, fails it.
Catalogue: qt-def-smooth-c-objects-smooth-sets-posets-and-simplicial-sets. -/
theorem SmoothObject.test_yoneda_line_restrict :
    (show CartesianSpace.line ⟶ CartesianSpace.line from
        (yoneda.obj CartesianSpace.line : SmoothObject (Type)).map CartesianSpace.lineConstTwo.op
          (𝟙 CartesianSpace.line)) ⟨0, trivial⟩ =
        (⟨EuclideanSpace.single 0 2, trivial⟩ : CartesianSpace.line.carrier) ∧
      (show CartesianSpace.line ⟶ CartesianSpace.line from
        (yoneda.obj CartesianSpace.line : SmoothObject (Type)).map CartesianSpace.lineConstTwo.op
          (𝟙 CartesianSpace.line)) ≠ 𝟙 CartesianSpace.line := by
  refine ⟨rfl, fun h => ?_⟩
  have h0 := congrArg (fun f : CartesianSpace.line ⟶ CartesianSpace.line =>
    (f ⟨0, trivial⟩ : EuclideanSpace ℝ (Fin 1)) 0) h
  change (EuclideanSpace.single (0 : Fin 1) (2 : ℝ)) 0 = (0 : EuclideanSpace ℝ (Fin 1)) 0 at h0
  rw [PiLp.single_eq_same] at h0
  norm_num at h0

/-- `ExtendedSimplex.chart 2` at explicit points: it sends `(3, -1, -1) ∈ ∆̄^2` to `(-1, -1)` (it
drops the `0`-th coordinate), and its inverse sends `(5, 7)` to `(1 - 12, 5, 7) = (-11, 5, 7)`.
A constant or zero chart, or one that dropped another coordinate, fails it.
Catalogue: qt-def-extended-l-simplex-smooth-manifold-model. -/
theorem ExtendedSimplex.test_chart :
    EuclideanSpace.equiv (Fin 2) ℝ (ExtendedSimplex.chart 2 ExtendedSimplex.samplePoint) =
        ![-1, -1] ∧
      ((ExtendedSimplex.chart 2).symm ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![5, 7])).1 =
        ![-11, 5, 7] := by
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i <;> rfl
  · ext i
    fin_cases i
    · show (1 : ℝ) - ∑ i, ![5, 7] i = -11
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      norm_num
    · rfl
    · rfl

/-- In the affine charts the two vertices `∆̄^0 → ∆̄^1` are the points `0` and `1` of the line. -/
theorem ExtendedSimplex.cartesianMap_vertex (i : Fin 2)
    (x : (ExtendedSimplex.cartesianSpace 0).carrier) :
    ((ExtendedSimplex.cartesianMap fun _ : Fin 1 => i).1 x).1 0 = (i : ℕ) := by
  have h : ((ExtendedSimplex.chart 0).symm x.1).1 0 = 1 := by
    change (1 : ℝ) - ∑ i : Fin 0, _ = 1
    simp
  change FunOnFinite.linearMap ℝ ℝ (fun _ : Fin 1 => i) ((ExtendedSimplex.chart 0).symm x.1).1 1 = _
  fin_cases i <;> simp [FunOnFinite.linearMap_apply_apply, h]

end

end

section
open CategoryTheory Limits MonoidalCategory Opposite Simplicial

noncomputable section

universe u

namespace SimplicialPresheaf

namespace SheafSanity

/-- Weak equivalences of simplicial sets compose. -/
theorem weakEquivalences_comp {X Y W : SSet.{u}} {f : X ⟶ Y} {g : Y ⟶ W}
    (hf : SSet.weakEquivalences f) (hg : SSet.weakEquivalences g) :
    SSet.weakEquivalences (f ≫ g) := by
  intro Z hZ
  have : SSet.KanComplex Z := hZ
  obtain ⟨hfs, hfi⟩ := hf Z hZ
  obtain ⟨hgs, hgi⟩ := hg Z hZ
  refine ⟨fun a => ?_, fun h h' H => ?_⟩
  · obtain ⟨b, ⟨Hb⟩⟩ := hfs a
    obtain ⟨k, ⟨Hk⟩⟩ := hgs b
    refine ⟨k, ?_⟩
    rw [Category.assoc]
    exact SSet.nonempty_homotopy_of_eqvGen (.trans _ _ _
      (.rel _ _ ⟨SSet.SmoothSanity.homotopyPrecomp f Hk⟩) (.rel _ _ ⟨Hb⟩))
  · rw [Category.assoc, Category.assoc] at H
    exact hgi h h' (hfi _ _ H)

/-- Precomposition `Map(B, X) ⟶ Map(A, X)` with an isomorphism is an isomorphism. -/
theorem isIso_mappingSpacePrecomp {J : Type u} [SmallCategory J] {A B : J ⥤ SSet.{u}}
    (i : A ⟶ B) [IsIso i] (X : J ⥤ SSet.{u}) :
    IsIso (SimplicialPresheaf.mappingSpacePrecomp i X) := by
  let _ := Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{u} SSet.{u} J
  have e : ∀ {A B : J ⥤ SSet.{u}} (i : A ⟶ B),
      SimplicialPresheaf.mappingSpacePrecomp i X = eHomWhiskerRight SSet.{u} i X := fun _ => rfl
  refine ⟨SimplicialPresheaf.mappingSpacePrecomp (inv i) X, ?_, ?_⟩
  · rw [e, e, ← eHomWhiskerRight_comp, IsIso.inv_hom_id, eHomWhiskerRight_id]
    rfl
  · rw [e, e, ← eHomWhiskerRight_comp, IsIso.hom_inv_id, eHomWhiskerRight_id]
    rfl

/-- The base of a wide pullback of copies of an isomorphism is an isomorphism. -/
theorem isIso_widePullback_base {D : Type*} [Category* D] (f : Arrow D) [IsIso f.hom] (n : ℕ)
    [HasWidePullback f.right (fun _ : Fin (n + 1) => f.left) fun _ => f.hom] :
    IsIso (WidePullback.base fun _ : Fin (n + 1) => f.hom) := by
  refine ⟨WidePullback.lift (𝟙 _) (fun _ => inv f.hom) (fun _ => by simp), ?_, ?_⟩
  · refine WidePullback.hom_ext _ _ _ (fun j => ?_) ?_
    · rw [Category.assoc, WidePullback.lift_π, ← WidePullback.π_arrow _ j, Category.assoc,
        IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, WidePullback.lift_base, Category.comp_id, Category.id_comp]
  · exact WidePullback.lift_base _ _ _ _

/-- For the covering family `{𝟙 V}`, the map `∐ Y(V) ⟶ Y(V)` is an isomorphism (its
index has one element). -/
theorem isIso_cechNerveArrow_singleton_id {C : Type u} [SmallCategory C] (V : C) :
    IsIso (Presheaf.cechNerveArrow fun i : (Presieve.singleton (𝟙 V)).uncurry => i.1.2).hom := by
  let i₀ : (Presieve.singleton (𝟙 V)).uncurry := ⟨⟨V, 𝟙 V⟩, Presieve.singleton_self _⟩
  have hi : ∀ i, i = i₀ := fun i => by
    have h : i.1 ∈ ({⟨V, 𝟙 V⟩} : Set (Σ W, W ⟶ V)) := by
      rw [← Presieve.uncurry_singleton]
      exact i.2
    exact Subtype.ext (Set.mem_singleton_iff.1 h)
  refine ⟨Sigma.ι (fun i : (Presieve.singleton (𝟙 V)).uncurry => yoneda.obj i.1.1) i₀, ?_, ?_⟩
  · refine Sigma.hom_ext _ _ fun i => ?_
    obtain rfl := hi i
    simp [Presheaf.cechNerveArrow, i₀]
  · simp [Presheaf.cechNerveArrow, i₀]

/-- For the covering family `{𝟙 V}`, the augmentation `c_S ⟶ Y_V` is an isomorphism. -/
theorem isIso_cechNerveAugmentation_singleton_id {C : Type u} [SmallCategory C] (V : C) :
    IsIso (Presheaf.cechNerveAugmentation
      fun i : (Presieve.singleton (𝟙 V)).uncurry => i.1.2) := by
  have := isIso_cechNerveArrow_singleton_id V
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun c => ?_
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun m => ?_
  have := isIso_widePullback_base
    (Presheaf.cechNerveArrow fun i : (Presieve.singleton (𝟙 V)).uncurry => i.1.2) m.unop.len
  exact NatIso.isIso_app_of_isIso (WidePullback.base fun _ : Fin (m.unop.len + 1) =>
    (Presheaf.cechNerveArrow fun i : (Presieve.singleton (𝟙 V)).uncurry => i.1.2).hom) c

end SheafSanity

end SimplicialPresheaf

/-- Every simplicial presheaf is an ∞-sheaf for the precoverage whose only covering family of
each `V` is `{𝟙 V}`: its Čech nerve is `Y_V` in every degree, so `Map(Y_V, R) → Map(c_S, R)` is
an isomorphism for every replacement `R`, with no fibrancy asked of `X`.
Catalogue: qt-def-sheaf. -/
theorem SimplicialPresheaf.isInfinitySheaf_singleton_id {C : Type u} [SmallCategory C]
    (X : Cᵒᵖ ⥤ SSet.{u}) :
    SimplicialPresheaf.IsInfinitySheaf ⟨fun V => {Presieve.singleton (𝟙 V)}⟩ X := by
  intro R j hj hR V S hS
  obtain rfl : S = Presieve.singleton (𝟙 V) := hS
  have := SimplicialPresheaf.SheafSanity.isIso_cechNerveAugmentation_singleton_id V
  have := SimplicialPresheaf.SheafSanity.isIso_mappingSpacePrecomp
    (Presheaf.cechNerveAugmentation fun i : (Presieve.singleton (𝟙 V)).uncurry => i.1.2) R
  exact SSet.weakEquivalences_of_isIso _

namespace SimplicialPresheaf

open CategoryTheory.SimplicialPresheaf

/-- Being an ∞-sheaf passes along injective weak equivalences `X ⟶ X'`: a replacement
`X' ⟶ R` composes to a replacement `X ⟶ R`, as weak equivalences of simplicial sets compose.
Catalogue: qt-def-sheaf. -/
theorem isInfinitySheaf_of_injectiveWeakEquivalences {C : Type u} [SmallCategory C]
    (K : Precoverage C) {X X' : Cᵒᵖ ⥤ SSet.{u}} (f : X ⟶ X')
    (hf : injectiveWeakEquivalences Cᵒᵖ f) (hX : IsInfinitySheaf K X) : IsInfinitySheaf K X' :=
  fun R j hj hR V S hS => hX R (f ≫ j)
    (fun c => by
      simpa only [NatTrans.comp_app] using SheafSanity.weakEquivalences_comp (hf c) (hj c))
    hR V S hS

end SimplicialPresheaf

end

end

section
open CategoryTheory Limits Opposite Simplicial

noncomputable section

universe u v

namespace CategoryTheory.Presheaf.CechSanity

variable {C : Type u} [Category.{v} C] {I : Type v} {U : I → C} {V : C}

/-- The points over `W` of a coproduct of presheaves are the pairs of a summand and a
point of it over `W`. -/
theorem sigma_ι_app_bijective {J : Type v} (G : J → Cᵒᵖ ⥤ Type v) (W : Cᵒᵖ) :
    Function.Bijective fun p : Σ j, (G j).obj W => (Sigma.ι G p.1).app W p.2 := by
  let hc := isColimitOfPreserves ((evaluation Cᵒᵖ (Type v)).obj W)
    (colimit.isColimit (Discrete.functor G))
  refine ⟨fun p q h => ?_, fun x => ?_⟩
  · let s : Cocone (Discrete.functor G ⋙ (evaluation Cᵒᵖ (Type v)).obj W) :=
      { pt := Σ j, (G j).obj W
        ι := Discrete.natTrans fun j => ↾fun y => ⟨j.as, y⟩ }
    have e : ∀ p : Σ j, (G j).obj W, hc.desc s ((Sigma.ι G p.1).app W p.2) = p :=
      fun p => ConcreteCategory.congr_hom (hc.fac s ⟨p.1⟩) p.2
    rw [← e p, ← e q]
    exact congrArg _ h
  · obtain ⟨⟨j⟩, y, rfl⟩ := Types.jointly_surjective_of_isColimit hc x
    exact ⟨⟨j, y⟩, rfl⟩

/-- The `(m + 1)`-tuples of an index `α k` and a map `g k : W ⟶ U (α k)` whose composites
`g k ≫ f (α k) : W ⟶ V` all agree. -/
abbrev Tuple (f : ∀ i, U i ⟶ V) (W : C) (m : ℕ) : Type v :=
  {p : Fin (m + 1) → Σ i, (W ⟶ U i) // ∀ k l, (p k).2 ≫ f (p k).1 = (p l).2 ≫ f (p l).1}

/-- The `k`-th vertex of a simplex of the Čech nerve over `W`: a point over `W` of `∐ᵢ Y(Uᵢ)`. -/
def vertex (f : ∀ i, U i ⟶ V) {W : C} {m : ℕ} (x : ((cechNerve f).obj (op W)).obj (op ⦋m⦌))
    (k : Fin (m + 1)) : (∐ fun i => yoneda.obj (U i)).obj (op W) :=
  (WidePullback.π (fun _ : Fin (m + 1) => (cechNerveArrow f).hom) k).app (op W) x

/-- The vertices of a compatible tuple lie over its common composite. -/
theorem tuple_comp_hom (f : ∀ i, U i ⟶ V) {W : C} {m : ℕ} (p : Tuple f W m) (k : Fin (m + 1)) :
    (yoneda.map (p.1 k).2 ≫ Sigma.ι (fun i => yoneda.obj (U i)) (p.1 k).1) ≫
      (cechNerveArrow f).hom = yoneda.map ((p.1 0).2 ≫ f (p.1 0).1) := by
  simp only [cechNerveArrow, Arrow.mk_right, Arrow.mk_hom, Category.assoc,
    colimit.ι_desc, Cofan.mk_pt, Cofan.mk_ι_app, ← Functor.map_comp]
  rw [p.2 k 0]

/-- The simplex over `W` of the Čech nerve with vertices `p 0, …, p m`. -/
def simplex (f : ∀ i, U i ⟶ V) {W : C} {m : ℕ} (p : Tuple f W m) :
    ((cechNerve f).obj (op W)).obj (op ⦋m⦌) :=
  (WidePullback.lift (arrows := fun _ : Fin (m + 1) => (cechNerveArrow f).hom)
    (yoneda.map ((p.1 0).2 ≫ f (p.1 0).1))
    (fun k => yoneda.map (p.1 k).2 ≫ Sigma.ι (fun i => yoneda.obj (U i)) (p.1 k).1)
    (tuple_comp_hom f p)).app (op W) (𝟙 W)

/-- The vertices of `simplex f p` are the entries of `p`. -/
theorem vertex_simplex (f : ∀ i, U i ⟶ V) {W : C} {m : ℕ} (p : Tuple f W m) (k : Fin (m + 1)) :
    vertex f (simplex f p) k =
      (Sigma.ι (fun i => yoneda.obj (U i)) (p.1 k).1).app (op W) (p.1 k).2 := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (WidePullback.lift_π
    (arrows := fun _ : Fin (m + 1) => (cechNerveArrow f).hom)
    (yoneda.map ((p.1 0).2 ≫ f (p.1 0).1))
    (fun k => yoneda.map (p.1 k).2 ≫ Sigma.ι (fun i => yoneda.obj (U i)) (p.1 k).1)
    (tuple_comp_hom f p) k) (op W)) (𝟙 W)).trans ?_
  exact congrArg ((Sigma.ι (fun i => yoneda.obj (U i)) (p.1 k).1).app (op W))
    (Category.id_comp (p.1 k).2)

/-- A point of a wide pullback of presheaves is determined by its components. -/
theorem widePullback_app_ext {J : Type} {B : Cᵒᵖ ⥤ Type v} {F : J → Cᵒᵖ ⥤ Type v}
    (g : ∀ j, F j ⟶ B) [HasWidePullback B F g] (j₀ : J) {W : C}
    {x y : (widePullback B F g).obj (op W)}
    (h : ∀ j, (WidePullback.π g j).app (op W) x = (WidePullback.π g j).app (op W) y) : x = y := by
  have hπ : ∀ j, yonedaEquiv.symm x ≫ WidePullback.π g j =
      yonedaEquiv.symm y ≫ WidePullback.π g j := by
    intro j
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, h j]
  apply yonedaEquiv.symm.injective
  refine WidePullback.hom_ext g _ _ hπ ?_
  rw [← WidePullback.π_arrow g j₀, ← Category.assoc, ← Category.assoc, hπ j₀]

/-- A simplex of the Čech nerve is determined by its vertices. -/
theorem simplex_ext (f : ∀ i, U i ⟶ V) {W : C} {m : ℕ}
    {x y : ((cechNerve f).obj (op W)).obj (op ⦋m⦌)} (h : ∀ k, vertex f x k = vertex f y k) :
    x = y :=
  widePullback_app_ext (fun _ : Fin (m + 1) => (cechNerveArrow f).hom) 0 h

/-- The map `∐ᵢ Y(Uᵢ) ⟶ Y(V)` whose Čech nerve is taken sends the point `g : W ⟶ U i` of the
`i`-th summand to `g ≫ f i`. -/
theorem cechNerveArrow_hom_app_ι (f : ∀ i, U i ⟶ V) (i : I) {W : C} (g : W ⟶ U i) :
    (cechNerveArrow f).hom.app (op W) ((Sigma.ι (fun i => yoneda.obj (U i)) i).app (op W) g) =
      g ≫ f i :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (Sigma.ι_desc (fun i => yoneda.map (f i)) i) (op W)) g

/-- The augmentation sends a simplex over `W` to the image in `Y(V)` of any of its vertices. -/
theorem cechNerveAugmentation_app_eq (f : ∀ i, U i ⟶ V) {W : C} {m : ℕ}
    (x : ((cechNerve f).obj (op W)).obj (op ⦋m⦌)) (k : Fin (m + 1)) :
    ((cechNerveAugmentation f).app (op W)).app (op ⦋m⦌) x =
      (cechNerveArrow f).hom.app (op W) (vertex f x k) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app
    (WidePullback.π_arrow (fun _ : Fin (m + 1) => (cechNerveArrow f).hom) k) (op W)) x).symm

/-- The augmentation `c_U ⟶ Y_V` sends the simplex with vertices `(α k, g k)` to the common
composite `g k ≫ f (α k) : W ⟶ V`: on the summand of `α` it is induced by
`U_{α 0} ×_V ⋯ ×_V U_{α m} ⟶ V`. -/
theorem cechNerveAugmentation_simplex (f : ∀ i, U i ⟶ V) {W : C} {m : ℕ} (p : Tuple f W m)
    (k : Fin (m + 1)) :
    ((cechNerveAugmentation f).app (op W)).app (op ⦋m⦌) (simplex f p) =
      (p.1 k).2 ≫ f (p.1 k).1 := by
  rw [cechNerveAugmentation_app_eq f _ k, vertex_simplex, cechNerveArrow_hom_app_ι]

/-- The simplices over `W` in degree `m` are exactly the compatible `(m + 1)`-tuples: the
presheaf of `m`-simplices is `∐_α Y(U_{α 0}) ×_{Y V} ⋯ ×_{Y V} Y(U_{α m})`. -/
theorem simplex_bijective (f : ∀ i, U i ⟶ V) (W : C) (m : ℕ) :
    Function.Bijective (simplex f : Tuple f W m → ((cechNerve f).obj (op W)).obj (op ⦋m⦌)) := by
  constructor
  · intro p q hpq
    refine Subtype.ext (funext fun k => ?_)
    refine (sigma_ι_app_bijective (fun i => yoneda.obj (U i)) (op W)).1 ?_
    exact (vertex_simplex f p k).symm.trans ((congrArg (vertex f · k) hpq).trans
      (vertex_simplex f q k))
  · intro x
    choose q hq using fun k => (sigma_ι_app_bijective (fun i => yoneda.obj (U i)) (op W)).2
      (vertex f x k)
    have hc : ∀ k, (q k).2 ≫ f (q k).1 =
        ((cechNerveAugmentation f).app (op W)).app (op ⦋m⦌) x := fun k => by
      rw [cechNerveAugmentation_app_eq f x k, ← hq k]
      exact (cechNerveArrow_hom_app_ι f (q k).1 (q k).2).symm
    refine ⟨⟨q, fun k l => (hc k).trans (hc l).symm⟩, simplex_ext f fun k => ?_⟩
    rw [vertex_simplex]
    exact hq k

/-- The simplicial operator of `θ : [n] ⟶ [m]` reindexes the vertices along `θ`. -/
theorem vertex_map (f : ∀ i, U i ⟶ V) {W : C} {m n : ℕ} (θ : ⦋n⦌ ⟶ ⦋m⦌)
    (x : ((cechNerve f).obj (op W)).obj (op ⦋m⦌)) (j : Fin (n + 1)) :
    vertex f (((cechNerve f).obj (op W)).map θ.op x) j = vertex f x (θ.toOrderHom j) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (WidePullback.lift_π
    (arrows := fun _ : Fin (n + 1) => (cechNerveArrow f).hom) _ _ _ j) (op W)) x

/-- The `k`-th face of a simplex omits its `k`-th vertex. -/
theorem vertex_δ (f : ∀ i, U i ⟶ V) {W : C} {n : ℕ} (k : Fin (n + 2))
    (x : ((cechNerve f).obj (op W)).obj (op ⦋n + 1⦌)) (j : Fin (n + 1)) :
    vertex f (((cechNerve f).obj (op W)).δ k x) j = vertex f x (k.succAbove j) :=
  vertex_map f (SimplexCategory.δ k) x j

/-- The `k`-th degeneracy of a simplex repeats its `k`-th vertex. -/
theorem vertex_σ (f : ∀ i, U i ⟶ V) {W : C} {n : ℕ} (k : Fin (n + 1))
    (x : ((cechNerve f).obj (op W)).obj (op ⦋n⦌)) (j : Fin (n + 2)) :
    vertex f (((cechNerve f).obj (op W)).σ k x) j = vertex f x (k.predAbove j) :=
  vertex_map f (SimplexCategory.σ k) x j

/-- The `k`-th face map sends the summand of `(α 0, …, α (n + 1))` to that of the tuple with the
entry `α k` removed, forgetting the `k`-th map. -/
theorem δ_simplex (f : ∀ i, U i ⟶ V) {W : C} {n : ℕ} (k : Fin (n + 2))
    (p : Tuple f W (n + 1)) :
    ((cechNerve f).obj (op W)).δ k (simplex f p) =
      simplex f ⟨fun j => p.1 (k.succAbove j), fun _ _ => p.2 _ _⟩ :=
  simplex_ext f fun j => by rw [vertex_δ, vertex_simplex, vertex_simplex]

/-- The `k`-th degeneracy map sends the summand of `(α 0, …, α n)` to that of the tuple with the
entry `α k` repeated, repeating the `k`-th map. -/
theorem σ_simplex (f : ∀ i, U i ⟶ V) {W : C} {n : ℕ} (k : Fin (n + 1)) (p : Tuple f W n) :
    ((cechNerve f).obj (op W)).σ k (simplex f p) =
      simplex f ⟨fun j => p.1 (k.predAbove j), fun _ _ => p.2 _ _⟩ :=
  simplex_ext f fun j => by rw [vertex_σ, vertex_simplex, vertex_simplex]

/-- Restriction along `h : W' ⟶ W` precomposes every map of a tuple with `h`. -/
theorem map_simplex (f : ∀ i, U i ⟶ V) {W W' : C} (h : W' ⟶ W) {m : ℕ} (p : Tuple f W m) :
    ((cechNerve f).map h.op).app (op ⦋m⦌) (simplex f p) =
      simplex f ⟨fun k => ⟨(p.1 k).1, h ≫ (p.1 k).2⟩, fun k l => by
        simp only [Category.assoc, p.2 k l]⟩ := by
  refine simplex_ext f fun k => ?_
  rw [vertex_simplex]
  refine (ConcreteCategory.congr_hom ((WidePullback.π
    (fun _ : Fin (m + 1) => (cechNerveArrow f).hom) k).naturality h.op) (simplex f p)).trans ?_
  refine (congrArg ((∐ fun i => yoneda.obj (U i)).map h.op) (vertex_simplex f p k)).trans ?_
  exact (ConcreteCategory.congr_hom
    ((Sigma.ι (fun i => yoneda.obj (U i)) (p.1 k).1).naturality h.op) (p.1 k).2).symm

/-- Where the fibre product `U_{α 0} ×_V ⋯ ×_V U_{α m}` exists in `C`, the simplices over `W`
whose `k`-th vertex lies in the summand `Y(U (α k))` for every `k` are the maps from `W` to it:
the summand of `α` in degree `m` is `Y(U_{α 0} ∩ ⋯ ∩ U_{α m})`. -/
theorem existsUnique_hom_coverIntersection (f : ∀ i, U i ⟶ V) {W : C} {m : ℕ}
    (α : Fin (m + 1) → I) [HasWidePullback V (fun k => U (α k)) fun k => f (α k)]
    (x : ((cechNerve f).obj (op W)).obj (op ⦋m⦌)) :
    (∀ k, ∃ g : W ⟶ U (α k),
        vertex f x k = (Sigma.ι (fun i => yoneda.obj (U i)) (α k)).app (op W) g) ↔
      ∃! h : W ⟶ coverIntersection f α, ∀ k, vertex f x k =
        (Sigma.ι (fun i => yoneda.obj (U i)) (α k)).app (op W)
          (h ≫ WidePullback.π (fun k => f (α k)) k) := by
  refine ⟨fun hx => ?_, fun ⟨h, hh, _⟩ k => ⟨_, hh k⟩⟩
  choose g hg using hx
  have hc : ∀ k, g k ≫ f (α k) = ((cechNerveAugmentation f).app (op W)).app (op ⦋m⦌) x :=
    fun k => by rw [cechNerveAugmentation_app_eq f x k, hg k, cechNerveArrow_hom_app_ι]
  refine ⟨WidePullback.lift _ g hc, fun k => by rw [WidePullback.lift_π, hg k], fun h' hh' => ?_⟩
  have hπ : ∀ k, h' ≫ WidePullback.π (fun k => f (α k)) k = g k := fun k =>
    eq_of_heq (Sigma.mk.inj_iff.1 ((sigma_ι_app_bijective (fun i => yoneda.obj (U i)) (op W)).1
      ((hh' k).symm.trans (hg k)))).2
  refine WidePullback.hom_ext (fun k => f (α k)) _ _ (fun k => ?_) ?_
  · rw [hπ k, WidePullback.lift_π]
  · rw [WidePullback.lift_base, ← WidePullback.π_arrow (fun k => f (α k)) 0, ← Category.assoc,
      hπ 0, hc 0]

/-- On the summand `Y(U_{α 0} ∩ ⋯ ∩ U_{α m})` the augmentation is induced by the canonical map
`U_{α 0} ×_V ⋯ ×_V U_{α m} ⟶ V`. -/
theorem cechNerveAugmentation_coverIntersection (f : ∀ i, U i ⟶ V) {W : C} {m : ℕ}
    (α : Fin (m + 1) → I) [HasWidePullback V (fun k => U (α k)) fun k => f (α k)]
    (x : ((cechNerve f).obj (op W)).obj (op ⦋m⦌)) (h : W ⟶ coverIntersection f α)
    (hx : ∀ k, vertex f x k = (Sigma.ι (fun i => yoneda.obj (U i)) (α k)).app (op W)
      (h ≫ WidePullback.π (fun k => f (α k)) k)) :
    ((cechNerveAugmentation f).app (op W)).app (op ⦋m⦌) x =
      h ≫ WidePullback.base (fun k => f (α k)) := by
  rw [cechNerveAugmentation_app_eq f x 0, hx 0, cechNerveArrow_hom_app_ι, Category.assoc,
    WidePullback.π_arrow]

/-- Degree zero of the Čech nerve, with its canonical map to `Y_V`, is the arrow
`∐ᵢ Y(Uᵢ) ⟶ Y(V)`: taking the vertex is a bijection from the `0`-simplices over `W` to the points
over `W` of the source of the arrow, and it carries the augmentation to the arrow. -/
theorem vertex_zero_bijective_and_augmentation (f : ∀ i, U i ⟶ V) (W : C) :
    Function.Bijective (fun x : ((cechNerve f).obj (op W)).obj (op ⦋0⦌) =>
        (vertex f x 0 : (cechNerveArrow f).left.obj (op W))) ∧
      ∀ x : ((cechNerve f).obj (op W)).obj (op ⦋0⦌),
        ((cechNerveAugmentation f).app (op W)).app (op ⦋0⦌) x =
          (cechNerveArrow f).hom.app (op W) (vertex f x 0) := by
  refine ⟨⟨fun x y h => simplex_ext f fun k => ?_, fun y => ?_⟩,
    fun x => cechNerveAugmentation_app_eq f x 0⟩
  · rw [Fin.fin_one_eq_zero k]
    exact h
  · obtain ⟨⟨i, g⟩, rfl⟩ := (sigma_ι_app_bijective (fun i => yoneda.obj (U i)) (op W)).2 y
    exact ⟨simplex f ⟨fun _ => ⟨i, g⟩, fun _ _ => rfl⟩, vertex_simplex f _ 0⟩

/-- The members `{0, 1}` and `{1, 2}` of a cover of a three-point set, in its poset of subsets. -/
def pair : Fin 2 → Set (Fin 3) := ![{0, 1}, {1, 2}]

/-- The two-member cover `{0, 1}, {1, 2}` of the three-point set: the inclusions into it. -/
def twoCover (i : Fin 2) : pair i ⟶ (Set.univ : Set (Fin 3)) := homOfLE (Set.subset_univ _)

/-- Over a poset, a compatible tuple is a tuple of indices of members containing `W`. -/
def tupleEquiv {P : Type} [Preorder P] {J : Type} {U : J → P} {V : P} (f : ∀ i, U i ⟶ V)
    (W : P) (m : ℕ) : Tuple f W m ≃ (Fin (m + 1) → {i // W ≤ U i}) where
  toFun p k := ⟨(p.1 k).1, leOfHom (p.1 k).2⟩
  invFun q := ⟨fun k => ⟨(q k).1, homOfLE (q k).2⟩, fun _ _ => Subsingleton.elim _ _⟩
  left_inv _ := Subtype.ext (funext fun _ => Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _)))
  right_inv _ := rfl

/-- Over a poset, the number of simplices of the Čech nerve over `W` in degree `m`. -/
theorem card_simplices {P : Type} [Preorder P] {J : Type} {U : J → P} {V : P} (f : ∀ i, U i ⟶ V)
    (W : P) (m : ℕ) :
    Nat.card (((cechNerve f).obj (op W)).obj (op ⦋m⦌)) = Nat.card {i // W ≤ U i} ^ (m + 1) := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (simplex_bijective f W m)),
    Nat.card_congr (tupleEquiv f W m), Nat.card_fun, Nat.card_fin]

/-- The Čech nerve of the cover `{0, 1}, {1, 2}` has `2 ^ (m + 1)` simplices of degree `m` over
the intersection `{1}`: all tuples of the two indices. -/
theorem card_twoCover_inter (m : ℕ) :
    Nat.card (((cechNerve twoCover).obj (op ({1} : Set (Fin 3)))).obj (op ⦋m⦌)) = 2 ^ (m + 1) := by
  rw [card_simplices twoCover {1} m]
  congr 1
  have h : ∀ i, ({1} : Set (Fin 3)) ≤ pair i := fun i => by
    fin_cases i <;> simp [pair]
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv h), Nat.card_fin]

/-- It has exactly one simplex of each degree over `{0}`, which lies in the member `{0, 1}`
only. -/
theorem card_twoCover_left (m : ℕ) :
    Nat.card (((cechNerve twoCover).obj (op ({0} : Set (Fin 3)))).obj (op ⦋m⦌)) = 1 := by
  rw [card_simplices twoCover {0} m]
  have h : ∀ i, ({0} : Set (Fin 3)) ≤ pair i ↔ i = 0 := fun i => by
    fin_cases i <;> simp [pair]
  have : Nat.card {i // ({0} : Set (Fin 3)) ≤ pair i} = 1 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_unique]
  rw [this, one_pow]

/-- It has no simplex over `{0, 2}`, which lies in neither member. -/
theorem isEmpty_twoCover_outside (m : ℕ) :
    IsEmpty (((cechNerve twoCover).obj (op ({0, 2} : Set (Fin 3)))).obj (op ⦋m⦌)) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨p, -⟩ := (simplex_bijective twoCover {0, 2} m).2 x
  obtain ⟨i, hi⟩ := tupleEquiv twoCover {0, 2} m p 0
  fin_cases i
  · exact absurd (hi (Set.mem_insert_of_mem 0 rfl)) (by simp [pair])
  · exact absurd (hi (Set.mem_insert 0 _)) (by simp [pair])

/-- The augmentation of the two-member cover is not an isomorphism: over `{1}` there are two
vertices and one map to the whole set. -/
theorem not_isIso_cechNerveAugmentation_twoCover : ¬ IsIso (cechNerveAugmentation twoCover) := by
  intro h
  have h0 : IsIso (((cechNerveAugmentation twoCover).app (op ({1} : Set (Fin 3)))).app (op ⦋0⦌)) :=
    inferInstance
  have hinj := ((isIso_iff_bijective _).1 h0).1
  have hsub : Subsingleton (((cechNerve twoCover).obj (op ({1} : Set (Fin 3)))).obj (op ⦋0⦌)) :=
    ⟨fun x y => hinj (Subsingleton.elim (α := ({1} : Set (Fin 3)) ⟶ Set.univ) _ _)⟩
  have hc := card_twoCover_inter 0
  have : Finite (((cechNerve twoCover).obj (op ({1} : Set (Fin 3)))).obj (op ⦋0⦌)) :=
    Nat.finite_of_card_ne_zero (by rw [hc]; norm_num)
  have := Finite.card_le_one_iff_subsingleton.2 hsub
  omega

/-- The source of the arrow is the coproduct of the `Y(Uᵢ)` and not their image in `Y(V)`: for
the family of two copies of the identity of `V`, two different points over `V` have the same
image, so the arrow is not injective on points. -/
theorem exists_ne_cechNerveArrow_hom_app_eq (V : C) :
    ∃ x y : (cechNerveArrow fun _ : ULift.{v} Bool => 𝟙 V).left.obj (op V), x ≠ y ∧
      (cechNerveArrow fun _ : ULift.{v} Bool => 𝟙 V).hom.app (op V) x =
        (cechNerveArrow fun _ : ULift.{v} Bool => 𝟙 V).hom.app (op V) y := by
  refine ⟨(Sigma.ι (fun _ : ULift.{v} Bool => yoneda.obj V) ⟨false⟩).app (op V) (𝟙 V),
    (Sigma.ι (fun _ : ULift.{v} Bool => yoneda.obj V) ⟨true⟩).app (op V) (𝟙 V), fun h => ?_, ?_⟩
  · have h' := (sigma_ι_app_bijective (fun _ : ULift.{v} Bool => yoneda.obj V) (op V)).1
      (a₁ := ⟨⟨false⟩, 𝟙 V⟩) (a₂ := ⟨⟨true⟩, 𝟙 V⟩) h
    exact Bool.false_ne_true (congrArg ULift.down (congrArg Sigma.fst h'))
  · exact (cechNerveArrow_hom_app_ι (fun _ : ULift.{v} Bool => 𝟙 V) ⟨false⟩ (𝟙 V)).trans
      (cechNerveArrow_hom_app_ι (fun _ : ULift.{v} Bool => 𝟙 V) ⟨true⟩ (𝟙 V)).symm

end CategoryTheory.Presheaf.CechSanity

end

end

section
open CategoryTheory Limits MonoidalCategory Opposite Simplicial

noncomputable section

universe u v

namespace SSet

/-- The inclusion of the vertex `0` of `Δ[1]` is a weak equivalence (`Δ[1]` contracts onto that
vertex through `min`), although it is not an isomorphism. -/
theorem weakEquivalences_const_vertex :
    SSet.weakEquivalences
      (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  intro Z hZ
  have : KanComplex Z := hZ
  have hvp : (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
      stdSimplex.isTerminalObj₀.from Δ[1] = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  have key : ∀ k : (Δ[1] : SSet.{u}) ⟶ Z, Nonempty (Homotopy
      (stdSimplex.isTerminalObj₀.from Δ[1] ≫ const (stdSimplex.obj₀Equiv.symm 0) ≫ k) k) :=
    fun k => ⟨SmoothSanity.homotopyCongr (by rw [← Category.assoc, comp_const])
      (Category.id_comp k) (SmoothSanity.homotopyPostcomp SmoothSanity.minHomotopy k)⟩
  refine ⟨fun g => ⟨stdSimplex.isTerminalObj₀.from Δ[1] ≫ g, ⟨?_⟩⟩, fun h h' ⟨H⟩ => ?_⟩
  · exact SmoothSanity.homotopyCongr (by rw [reassoc_of% hvp]) rfl
      (RelativeMorphism.Homotopy.refl _)
  · exact nonempty_homotopy_of_eqvGen (.trans _ _ _ (.symm _ _ (.rel _ _ (key h)))
      (.trans _ _ _ (.rel _ _ ⟨SmoothSanity.homotopyPrecomp (stdSimplex.isTerminalObj₀.from Δ[1]) H⟩)
        (.rel _ _ (key h'))))

end SSet

/-- `injectiveWeakEquivalences` on constant diagrams: over every category `J` the constant
transformation on `Δ[1] ⟶ Δ[0]` is an injective weak equivalence, and over a category with an
object the constant transformation on `K(Bool) ⟶ Δ[0]`, from the constant simplicial set on two
points, is not. -/
theorem SimplicialPresheaf.injectiveWeakEquivalences_const (J : Type u) [Category.{v} J] :
    SimplicialPresheaf.injectiveWeakEquivalences J
        ((Functor.const J).map (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))) ∧
      (Nonempty J → ¬ SimplicialPresheaf.injectiveWeakEquivalences J
        ((Functor.const J).map (SSet.stdSimplex.isTerminalObj₀.from
          ((CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} Bool))))) :=
  ⟨fun _ => SSet.weakEquivalences_test_stdSimplex_one.1,
    fun ⟨j⟩ h => SSet.weakEquivalences_test_stdSimplex_one.2 (h j)⟩

/-- Isomorphisms of simplicial presheaves are injective fibrations. -/
theorem SimplicialPresheaf.injectiveFibrations_of_isIso {J : Type u} [Category.{v} J]
    {X Y : J ⥤ SSet.{u}} (p : X ⟶ Y) [IsIso p] : SimplicialPresheaf.injectiveFibrations J p :=
  fun _ _ _ _ => inferInstance

/-- Over a category with an object, the constant transformation on the inclusion of the vertex
`0` of `Δ[1]` is not an injective fibration: it is itself a monomorphism and a weak equivalence
at every object, and a lift of the identity square would retract `Δ[1]` onto that vertex. -/
theorem SimplicialPresheaf.not_injectiveFibrations_const_vertex (J : Type u) [Category.{v} J]
    [Nonempty J] :
    ¬ SimplicialPresheaf.injectiveFibrations J ((Functor.const J).map
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) := by
  intro h
  have hvp : (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫
      SSet.stdSimplex.isTerminalObj₀.from Δ[1] = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hmono : Mono (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
    mono_of_mono_fac hvp
  have hi : (SimplicialPresheaf.injectiveCofibrations J ⊓
      SimplicialPresheaf.injectiveWeakEquivalences J) ((Functor.const J).map
        (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) :=
    ⟨fun _ => hmono, fun _ => SSet.weakEquivalences_const_vertex⟩
  have := h _ hi
  have sq : CommSq (𝟙 ((Functor.const J).obj (Δ[0] : SSet.{u})))
      ((Functor.const J).map (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)))
      ((Functor.const J).map (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)))
      (𝟙 ((Functor.const J).obj (Δ[1] : SSet.{u}))) := ⟨by simp⟩
  obtain ⟨j⟩ := ‹Nonempty J›
  have h1 : sq.lift.app j ≫ (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) :
      (Δ[0] : SSet.{u}) ⟶ Δ[1]) = 𝟙 _ := congrArg (fun t => t.app j) sq.fac_right
  rw [SSet.comp_const] at h1
  have h2 := congrArg (fun t : (Δ[1] : SSet.{u}) ⟶ Δ[1] =>
    SSet.stdSimplex.obj₀Equiv (t.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1))) h1
  simp only [Nat.reduceAdd, Functor.const_obj_obj, Fin.isValue,
    SSet.stdSimplex.obj₀Equiv_symm_apply, SSet.const_app, SimplexCategory.const_eq_id, op_id,
    CategoryTheory.Functor.map_id, id_apply, TypeCat.ofHom_apply, SSet.stdSimplex.obj₀Equiv_apply,
    NatTrans.id_app] at h2
  exact absurd h2 (by decide)

end

end

section
open scoped Manifold ContDiff

noncomputable section

namespace ExtendedSimplex

/-- The linear map `ℝ^{l+1} → ℝ^l` forgetting the zeroth coordinate. -/
def tail (l : ℕ) : (Fin (l + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin l) :=
  (EuclideanSpace.equiv (Fin l) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin l =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (l + 1) => ℝ) i.succ)

/-- The affine retraction `x ↦ (1 - ∑_{i ≥ 1} xᵢ, x₁, …, x_l)` of `ℝ^{l+1}` onto the
hyperplane `∆̄^l`. -/
def retraction (l : ℕ) (x : Fin (l + 1) → ℝ) : ExtendedSimplex l :=
  ⟨Fin.cons (1 - ∑ i : Fin l, x i.succ) fun i => x i.succ, by
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, sub_add_cancel]⟩

/-- `ExtendedSimplex.chart` is affine: it is the restriction to the hyperplane of the linear map
`ℝ^{l+1} → ℝ^l` forgetting `t₀`. -/
theorem chart_eq_tail (l : ℕ) (t : ExtendedSimplex l) :
    ExtendedSimplex.chart l t = tail l t.1 := rfl

/-- `ExtendedSimplex.chart` at the vertices of the standard simplex: `e₀` goes to the origin of
`ℝ^l` and `e_{i+1}` to the `i`-th basis vector. A chart forgetting another coordinate, or with
another sign or scale, fails it. -/
theorem chart_vertex (l : ℕ) :
    (∀ t : ExtendedSimplex l, t.1 = Pi.single 0 1 → ExtendedSimplex.chart l t = 0) ∧
      ∀ (i : Fin l) (t : ExtendedSimplex l), t.1 = Pi.single i.succ 1 →
        ExtendedSimplex.chart l t = EuclideanSpace.single i 1 := by
  refine ⟨fun t ht => ?_, fun i t ht => ?_⟩
  · ext j
    change t.1 j.succ = 0
    rw [ht, Pi.single_eq_of_ne (Fin.succ_ne_zero j)]
  · ext j
    change t.1 j.succ = (EuclideanSpace.single i (1 : ℝ)) j
    rw [ht, PiLp.single_apply, Pi.single_apply]
    simp only [Fin.succ_inj]

/-- `ExtendedSimplex.chart` respects affine combinations of points of the hyperplane. -/
theorem chart_affine (l : ℕ) (t t' : ExtendedSimplex l) (a : ℝ)
    (h : ∑ i, (a • t.1 + (1 - a) • t'.1) i = 1) :
    ExtendedSimplex.chart l ⟨a • t.1 + (1 - a) • t'.1, h⟩ =
      a • ExtendedSimplex.chart l t + (1 - a) • ExtendedSimplex.chart l t' := by
  rw [chart_eq_tail, chart_eq_tail, chart_eq_tail, map_add, map_smul, map_smul]

/-- The inverse of `ExtendedSimplex.chart` sends the origin of `ℝ^l` to the vertex `e₀`. -/
theorem chart_symm_zero (l : ℕ) : ((ExtendedSimplex.chart l).symm 0).1 = Pi.single 0 1 := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change (1 : ℝ) - ∑ i : Fin l, (0 : EuclideanSpace ℝ (Fin l)) i = _
    simp only [PiLp.zero_apply, Finset.sum_const_zero, sub_zero, Pi.single_eq_same]
  · change (0 : EuclideanSpace ℝ (Fin l)) j = _
    rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j), PiLp.zero_apply]

/-- `ExtendedSimplex.chart` is smooth for the manifold structure of `∆̄^l`. -/
theorem contMDiff_chart (l : ℕ) : ContMDiff (𝓡 l) (𝓡 l) ∞ (ExtendedSimplex.chart l) := by
  intro t
  have h := contMDiffOn_chart (I := 𝓡 l) (n := ∞) (x := t)
  exact (h.contMDiffAt (by simp [chartAt, ChartedSpace.chartAt])).congr_of_eventuallyEq (by rfl)

/-- The inverse of `ExtendedSimplex.chart` is smooth, so the chart is a diffeomorphism of `∆̄^l`
onto `ℝ^l`. -/
theorem contMDiff_chart_symm (l : ℕ) :
    ContMDiff (𝓡 l) (𝓡 l) ∞ (ExtendedSimplex.chart l).symm := by
  intro s
  have h := contMDiffOn_chart_symm (I := 𝓡 l) (n := ∞) (x := (ExtendedSimplex.chart l).symm s)
  exact (h.contMDiffAt (by simp [chartAt, ChartedSpace.chartAt])).congr_of_eventuallyEq (by rfl)

/-- The inverse of `ExtendedSimplex.chart`, followed by the inclusion into `ℝ^{l+1}`, is the
smooth (affine) map `s ↦ (1 - ∑ sᵢ, s)`. -/
theorem contDiff_coe_chart_symm (l : ℕ) :
    ContDiff ℝ ∞ fun s : EuclideanSpace ℝ (Fin l) => ((ExtendedSimplex.chart l).symm s).1 := by
  have : (fun s : EuclideanSpace ℝ (Fin l) => ((ExtendedSimplex.chart l).symm s).1) =
      fun s => (Fin.cons (1 - ∑ i, s i) (fun i => s i) : Fin (l + 1) → ℝ) := rfl
  rw [this]
  refine contDiff_pi.2 fun i => Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]; fun_prop
  · simp only [Fin.cons_succ]; fun_prop

/-- The inclusion of the extended simplex into `ℝ^{l+1}` is smooth. -/
theorem contMDiff_coe (l : ℕ) :
    ContMDiff (𝓡 l) 𝓘(ℝ, Fin (l + 1) → ℝ) ∞ (fun t : ExtendedSimplex l => t.1) := by
  have h : (fun t : ExtendedSimplex l => t.1) =
      (fun s : EuclideanSpace ℝ (Fin l) => ((ExtendedSimplex.chart l).symm s).1) ∘
        ExtendedSimplex.chart l := by
    funext t; simp
  rw [h]
  exact (contDiff_coe_chart_symm l).contMDiff.comp (contMDiff_chart l)

/-- The affine retraction is a left inverse of the inclusion of the hyperplane. -/
theorem retraction_val (l : ℕ) (t : ExtendedSimplex l) : retraction l t.1 = t := by
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have h := t.2
    rw [Fin.sum_univ_succ] at h
    simp only [retraction, Fin.cons_zero]
    linarith
  · simp only [retraction, Fin.cons_succ]

/-- The affine retraction of `ℝ^{l+1}` onto the extended simplex is smooth; with `contMDiff_coe`
and `retraction_val`, the inclusion of `∆̄^l` is a smooth embedding with a smooth left inverse. -/
theorem contMDiff_retraction (l : ℕ) :
    ContMDiff 𝓘(ℝ, Fin (l + 1) → ℝ) (𝓡 l) ∞ (retraction l) := by
  have : retraction l = (ExtendedSimplex.chart l).symm ∘ tail l := rfl
  rw [this]
  exact (contMDiff_chart_symm l).comp (tail l).contDiff.contMDiff

section
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The smooth structure that `ExtendedSimplex.chart` gives `∆̄^l` is the one induced from
`ℝ^{l+1}`: a map from a manifold into `∆̄^l` is smooth exactly when it is smooth as a map into
`ℝ^{l+1}`. -/
theorem contMDiff_iff_val (l : ℕ) (f : N → ExtendedSimplex l) :
    ContMDiff I' (𝓡 l) ∞ f ↔ ContMDiff I' 𝓘(ℝ, Fin (l + 1) → ℝ) ∞ fun x => (f x).1 := by
  refine ⟨fun h => (contMDiff_coe l).comp h, fun h => ?_⟩
  have h1 : ContMDiff I' (𝓡 l) ∞ fun x => ExtendedSimplex.chart l (f x) := by
    have : (fun x => ExtendedSimplex.chart l (f x)) = tail l ∘ fun x => (f x).1 := rfl
    rw [this]
    exact (tail l).contDiff.contMDiff.comp h
  have h2 : f = (ExtendedSimplex.chart l).symm ∘ fun x => ExtendedSimplex.chart l (f x) := by
    funext x; simp
  rw [h2]
  exact (contMDiff_chart_symm l).comp h1

end

/-- The smooth structure is the canonical one: a manifold `M` modelled on `ℝ^l` with a bijection
`φ` onto the hyperplane, for which the inclusion into `ℝ^{l+1}` and the affine retraction onto the
hyperplane are smooth, is diffeomorphic to `∆̄^l` through `φ`. -/
theorem contMDiff_equiv_of_val_of_retraction (l : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin l)) M] (φ : M ≃ ExtendedSimplex l)
    (hval : ContMDiff (𝓡 l) 𝓘(ℝ, Fin (l + 1) → ℝ) ∞ fun x => (φ x).1)
    (hretr : ContMDiff 𝓘(ℝ, Fin (l + 1) → ℝ) (𝓡 l) ∞ fun y => φ.symm (retraction l y)) :
    ContMDiff (𝓡 l) (𝓡 l) ∞ φ ∧ ContMDiff (𝓡 l) (𝓡 l) ∞ φ.symm := by
  refine ⟨(contMDiff_iff_val l φ).2 hval, ?_⟩
  have h : (φ.symm : ExtendedSimplex l → M) =
      (fun y => φ.symm (retraction l y)) ∘ fun t : ExtendedSimplex l => t.1 := by
    funext t
    simp only [Function.comp_apply, retraction_val]
  rw [h]
  exact hretr.comp (contMDiff_coe l)

/-- A continuous path in `∆̄^1` that is not smooth: `x ↦ (1 - |x|, |x|)`. -/
theorem not_contMDiff_abs :
    ∃ f : ℝ → ExtendedSimplex 1, (∀ x, (f x).1 = ![1 - |x|, |x|]) ∧ Continuous f ∧
      ¬ ContMDiff 𝓘(ℝ) (𝓡 1) ∞ f := by
  refine ⟨fun x => ⟨![1 - |x|, |x|], by simp⟩, fun x => rfl, ?_, fun h => ?_⟩
  · refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    fin_cases i
    · change Continuous fun x : ℝ => 1 - |x|
      fun_prop
    · change Continuous fun x : ℝ => |x|
      fun_prop
  · have h1 := (contMDiff_coe 1).comp h
    have h2 : ContDiff ℝ ∞ fun x : ℝ => (![1 - |x|, |x|] : Fin 2 → ℝ) := h1.contDiff
    have h3 : ContDiff ℝ ∞ fun x : ℝ => |x| := (contDiff_pi.1 h2) 1
    exact not_differentiableAt_abs_zero ((h3.differentiable (by simp)) 0)

end ExtendedSimplex

end

end

namespace CategoryTheory.SimplicialPresheaf.MappingSanity

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

universe u

variable {J : Type u} [SmallCategory J]

/-- The vertices of `Map(A, X)` are the maps `A ⟶ X`. -/
noncomputable def mappingSpaceVertexEquiv (A X : J ⥤ SSet.{u}) :
    (A ⟶ X) ≃ (mappingSpace A X) _⦋0⦌ :=
  (Enriched.FunctorCategory.homEquiv SSet.{u}).trans (SSet.unitHomEquiv _)

/-- The leg at `j` of the vertex of `Map(A, X)` given by `τ : A ⟶ X` is the vertex of the
internal hom from `A j` to `X j` given by the component `τ j`. -/
theorem enrichedHomπ_mappingSpaceVertexEquiv {A X : J ⥤ SSet.{u}} (τ : A ⟶ X) (j : J) :
    (Enriched.FunctorCategory.enrichedHomπ SSet.{u} A X j).app _ (mappingSpaceVertexEquiv A X τ) =
      SSet.unitHomEquiv _ (eHomEquiv SSet.{u} (τ.app j)) := by
  rw [← Enriched.FunctorCategory.homEquiv_apply_π]
  rfl

/-- `mappingSpacePrecomp` is Mathlib's precomposition in an enriched category,
`CategoryTheory.eHomWhiskerRight`, for Mathlib's `SSet`-enriched structure
`Enriched.FunctorCategory.enrichedOrdinaryCategory` on the category of diagrams `J ⥤ SSet`. -/
theorem mappingSpacePrecomp_eq_eHomWhiskerRight {A B : J ⥤ SSet.{u}} (i : A ⟶ B)
    (X : J ⥤ SSet.{u}) :
    mappingSpacePrecomp i X =
      @eHomWhiskerRight SSet.{u} _ _ (J ⥤ SSet.{u}) _
        (Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{u} SSet.{u} J) _ _ i X :=
  rfl

/-- Precomposition with the identity is the identity of `Map(A, X)`. -/
theorem mappingSpacePrecomp_id (A X : J ⥤ SSet.{u}) :
    mappingSpacePrecomp (𝟙 A) X = 𝟙 (mappingSpace A X) := by
  let _ := Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{u} SSet.{u} J
  exact eHomWhiskerRight_id SSet.{u} A X

/-- Precomposition is contravariantly functorial: `(i ≫ k)^* = k^* ≫ i^*`. -/
theorem mappingSpacePrecomp_comp {A B D : J ⥤ SSet.{u}} (i : A ⟶ B) (k : B ⟶ D)
    (X : J ⥤ SSet.{u}) :
    mappingSpacePrecomp (i ≫ k) X = mappingSpacePrecomp k X ≫ mappingSpacePrecomp i X := by
  let _ := Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{u} SSet.{u} J
  exact eHomWhiskerRight_comp SSet.{u} i k X

/-- On vertices, precomposition with `i : A ⟶ B` sends `g : B ⟶ X` to `i ≫ g`. -/
theorem mappingSpacePrecomp_vertex {A B : J ⥤ SSet.{u}} (i : A ⟶ B) {X : J ⥤ SSet.{u}}
    (g : B ⟶ X) :
    (mappingSpacePrecomp i X).app _ (mappingSpaceVertexEquiv B X g) =
      mappingSpaceVertexEquiv A X (i ≫ g) := by
  have h : Enriched.FunctorCategory.homEquiv SSet.{u} g ≫ mappingSpacePrecomp i X =
      Enriched.FunctorCategory.homEquiv SSet.{u} (i ≫ g) := by
    rw [Enriched.FunctorCategory.homEquiv_comp, mappingSpacePrecomp, tensorHom_def',
      leftUnitor_inv_naturality_assoc]
    simp only [Category.assoc]
  change (mappingSpacePrecomp i X).app _ (SSet.unitHomEquiv _
    (Enriched.FunctorCategory.homEquiv SSet.{u} g)) =
      SSet.unitHomEquiv _ (Enriched.FunctorCategory.homEquiv SSet.{u} (i ≫ g))
  rw [← h]
  rfl

/-- The empty diagram of simplicial sets. -/
abbrev emptyDiagram (J : Type u) [SmallCategory J] : J ⥤ SSet.{u} :=
  (Functor.const J).obj SSet.emptySSet

/-- `Map(∅, X)` has exactly one vertex: the hom is contravariant in its first argument. -/
theorem existsUnique_vertex_mappingSpace_empty (X : J ⥤ SSet.{u}) :
    ∃! _ : (mappingSpace (emptyDiagram J) X) _⦋0⦌, True := by
  let τ : emptyDiagram J ⟶ X :=
    { app := fun j => { app := fun n => ↾fun x => PEmpty.elim x
                        naturality := fun _ _ _ => by ext x; exact PEmpty.elim x }
      naturality := fun _ _ _ => by ext _ x; exact PEmpty.elim x }
  refine ⟨mappingSpaceVertexEquiv _ X τ, trivial, fun y _ => ?_⟩
  obtain ⟨σ, rfl⟩ := (mappingSpaceVertexEquiv _ X).surjective y
  congr 1
  ext j n x
  exact PEmpty.elim x

/-- `Map(A, ∅)` has no vertex as soon as some `A j` has a simplex: the hom is covariant in its
second argument. -/
theorem isEmpty_vertex_mappingSpace_empty {A : J ⥤ SSet.{u}} {j : J} {n : SimplexCategoryᵒᵖ}
    (a : (A.obj j).obj n) : IsEmpty ((mappingSpace A (emptyDiagram J)) _⦋0⦌) :=
  ⟨fun y => PEmpty.elim ((((mappingSpaceVertexEquiv A _).symm y).app j).app n a)⟩

/-- The discrete simplicial presheaf `Y_V` on a representable presheaf. -/
abbrev discreteYoneda {C : Type u} [SmallCategory C] (V : C) : Cᵒᵖ ⥤ SSet.{u} :=
  ((Functor.const SimplexCategoryᵒᵖ).obj (yoneda.obj V)).flip

/-- Yoneda for simplicial presheaves: a map `Y_V ⟶ X` is a vertex of `X(V)`, the image of the
identity of `V`. -/
noncomputable def discreteYonedaEquiv {C : Type u} [SmallCategory C] (V : C)
    (X : Cᵒᵖ ⥤ SSet.{u}) : (discreteYoneda V ⟶ X) ≃ (X.obj (op V)) _⦋0⦌ where
  toFun τ := (τ.app (op V)).app (op ⦋0⦌) (𝟙 V)
  invFun x :=
    { app := fun c =>
        { app := fun n => ↾fun f : c.unop ⟶ V =>
            (X.map f.op).app n ((X.obj (op V)).map (SimplexCategory.const n.unop ⦋0⦌ 0).op x)
          naturality := fun n m θ => by
            ext f
            have hθ : (SimplexCategory.const n.unop ⦋0⦌ 0).op ≫ θ =
                (SimplexCategory.const m.unop ⦋0⦌ 0).op :=
              Quiver.Hom.unop_inj (Subsingleton.elim _ _)
            change (X.map (@Quiver.Hom.op C _ c.unop V f)).app m
                ((X.obj (op V)).map (SimplexCategory.const m.unop ⦋0⦌ 0).op x) =
              (X.obj c).map θ ((X.map (@Quiver.Hom.op C _ c.unop V f)).app n
                ((X.obj (op V)).map (SimplexCategory.const n.unop ⦋0⦌ 0).op x))
            rw [← NatTrans.naturality_apply, ← Functor.map_comp_apply, hθ] }
      naturality := fun c d g => by
        ext n f
        change (X.map (@Quiver.Hom.op C _ d.unop V (g.unop ≫ f))).app n
            ((X.obj (op V)).map (SimplexCategory.const n.unop ⦋0⦌ 0).op x) =
          (X.map g).app n ((X.map (@Quiver.Hom.op C _ c.unop V f)).app n
            ((X.obj (op V)).map (SimplexCategory.const n.unop ⦋0⦌ 0).op x))
        rw [op_comp, Quiver.Hom.op_unop, Functor.map_comp, NatTrans.comp_app]
        rfl }
  left_inv τ := by
    ext c n f
    change (X.map (@Quiver.Hom.op C _ c.unop V f)).app n
        ((X.obj (op V)).map (SimplexCategory.const n.unop ⦋0⦌ 0).op
          ((τ.app (op V)).app (op ⦋0⦌) (𝟙 V))) = (τ.app c).app n f
    have h1 := NatTrans.naturality_apply (τ.app (op V)) (SimplexCategory.const n.unop ⦋0⦌ 0).op
      (𝟙 V)
    have h2 := congrArg (fun φ => φ.app n (𝟙 V))
      (τ.naturality (@Quiver.Hom.op C _ c.unop V f))
    rw [← h1]
    exact h2.symm.trans (congrArg ((τ.app c).app n) (Category.comp_id _))
  right_inv x := by
    change (X.map (𝟙 V).op).app (op ⦋0⦌)
      ((X.obj (op V)).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x) = x
    rw [SimplexCategory.const_eq_id]
    simp

/-- Yoneda evaluation: the vertices of `Map(Y_V, X)` are the vertices of `X(V)`. -/
noncomputable def mappingSpaceYonedaVertexEquiv {C : Type u} [SmallCategory C] (V : C)
    (X : Cᵒᵖ ⥤ SSet.{u}) : (mappingSpace (discreteYoneda V) X) _⦋0⦌ ≃ (X.obj (op V)) _⦋0⦌ :=
  (mappingSpaceVertexEquiv _ X).symm.trans (discreteYonedaEquiv V X)

/-- The map `Y_V ⟶ Y_W` of discrete simplicial presheaves given by `g : V ⟶ W`. -/
abbrev discreteYonedaMap {C : Type u} [SmallCategory C] {V W : C} (g : V ⟶ W) :
    discreteYoneda V ⟶ discreteYoneda W :=
  (flipFunctor _ _ _).map ((Functor.const SimplexCategoryᵒᵖ).map (yoneda.map g))

/-- Under the Yoneda evaluation, precomposition with `Y_V ⟶ Y_W` is the restriction
`X(W) → X(V)` of `X` along `g : V ⟶ W`. -/
theorem mappingSpaceYonedaVertexEquiv_precomp {C : Type u} [SmallCategory C] {V W : C}
    (g : V ⟶ W) (X : Cᵒᵖ ⥤ SSet.{u}) (y : (mappingSpace (discreteYoneda W) X) _⦋0⦌) :
    mappingSpaceYonedaVertexEquiv V X ((mappingSpacePrecomp (discreteYonedaMap g) X).app _ y) =
      (X.map g.op).app _ (mappingSpaceYonedaVertexEquiv W X y) := by
  obtain ⟨τ, rfl⟩ := (mappingSpaceVertexEquiv _ X).surjective y
  rw [mappingSpacePrecomp_vertex]
  change discreteYonedaEquiv V X ((mappingSpaceVertexEquiv _ X).symm
      (mappingSpaceVertexEquiv _ X (discreteYonedaMap g ≫ τ))) =
    (X.map g.op).app _ (discreteYonedaEquiv W X ((mappingSpaceVertexEquiv _ X).symm
      (mappingSpaceVertexEquiv _ X τ)))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  change (τ.app (op V)).app (op ⦋0⦌) (𝟙 V ≫ g) =
    (X.map g.op).app _ ((τ.app (op W)).app (op ⦋0⦌) (𝟙 W))
  have h := congrArg (fun φ => φ.app (op ⦋0⦌) (𝟙 W)) (τ.naturality g.op)
  refine Eq.trans ?_ h
  exact congrArg ((τ.app (op V)).app (op ⦋0⦌)) ((Category.id_comp g).trans (Category.comp_id g).symm)

/-- Over the one-object category, the leg of the end at the one object is an
isomorphism. -/
theorem isIso_enrichedHomπ_punit (A X : Discrete PUnit.{u + 1} ⥤ SSet.{u}) :
    IsIso (Enriched.FunctorCategory.enrichedHomπ SSet.{u} A X ⟨PUnit.unit⟩) := by
  refine ⟨end_.lift (fun j => match j with | ⟨⟨⟩⟩ => 𝟙 _) (fun i j g => ?_), ?_, ?_⟩
  · obtain ⟨⟨⟩⟩ := i
    obtain ⟨⟨⟩⟩ := j
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    rw [CategoryTheory.Functor.map_id, op_id, CategoryTheory.Functor.map_id, NatTrans.id_app]
  · apply end_.hom_ext
    rintro ⟨⟨⟩⟩
    rw [Category.assoc, end_.lift_π, Category.id_comp]
    exact Category.comp_id _
  · exact end_.lift_π _ _ _

/-- A value: for diagrams on the one-object category, `Map(A, X)` is the function complex of
simplicial sets, the internal hom from `A(∗)` to `X(∗)`. -/
theorem nonempty_mappingSpace_punit_iso (A X : Discrete PUnit.{u + 1} ⥤ SSet.{u}) :
    Nonempty (mappingSpace A X ≅ (ihom (A.obj ⟨PUnit.unit⟩)).obj (X.obj ⟨PUnit.unit⟩)) :=
  ⟨@asIso _ _ _ _ (Enriched.FunctorCategory.enrichedHomπ SSet.{u} A X ⟨PUnit.unit⟩)
    (isIso_enrichedHomπ_punit A X)⟩

/-- Naturality counts: over the one-object category of the group of permutations of `Bool`, the
point (trivial action) has no equivariant map to `Bool` with its permutation action, so the
mapping space of these two diagrams has no vertex, although the function complex at the one
object has two. -/
theorem isEmpty_vertex_mappingSpace_perm_bool :
    IsEmpty ((mappingSpace ((Functor.const (SingleObj (Equiv.Perm Bool))).obj (𝟙_ SSet.{0}))
      (actionAsFunctor (Equiv.Perm Bool) Bool ⋙
        (Functor.const SimplexCategoryᵒᵖ : Type ⥤ SSet.{0}))) _⦋0⦌) := by
  refine ⟨fun y => ?_⟩
  have hnat := congrArg (fun f => f.app (op ⦋0⦌) (PUnit.unit : (𝟙_ SSet.{0}) _⦋0⦌))
    (((mappingSpaceVertexEquiv _ _).symm y).naturality (X := SingleObj.star _)
      (Y := SingleObj.star _) (Equiv.swap true false : Equiv.Perm Bool))
  have hb : ∀ b : Bool, b ≠ Equiv.swap true false b := by decide
  exact hb _ hnat

end CategoryTheory.SimplicialPresheaf.MappingSanity

namespace CategoryTheory.SimplicialPresheaf.FibrationSanity

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

universe u

/-- The simplicial set whose `n`-simplices are all `(n+1)`-tuples of elements of `S`,
with faces and degeneracies by reindexing: the nerve of the groupoid with object set `S` and
exactly one arrow between any two objects. -/
def tuples (S : Type u) : SSet.{u} where
  obj n := Fin (n.unop.len + 1) → S
  map f := ↾fun x => x ∘ f.unop.toOrderHom

variable {S : Type u}

/-- The map into `tuples S` with prescribed values on vertices. -/
def tuplesLift {X : SSet.{u}} (v : X _⦋0⦌ → S) : X ⟶ tuples S where
  app n := ↾fun x k => v (X.map (SimplexCategory.const ⦋0⦌ n.unop k).op x)
  naturality m n f := by
    ext x
    funext k
    show v (X.map (SimplexCategory.const ⦋0⦌ n.unop k).op (X.map f x)) =
      v (X.map (SimplexCategory.const ⦋0⦌ m.unop (f.unop.toOrderHom k)).op x)
    rw [← Functor.map_comp_apply]
    rfl

/-- On vertices `tuplesLift v` is `v`. -/
theorem tuplesLift_app_zero {X : SSet.{u}} (v : X _⦋0⦌ → S) (x : X _⦋0⦌) :
    (tuplesLift v).app (op ⦋0⦌) x 0 = v x := by
  show v (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x) = v x
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _]
  simp

/-- An entry of a simplex of `tuples S` is the value at the corresponding vertex. -/
theorem tuples_app_apply {X : SSet.{u}} (γ : X ⟶ tuples S) (n : SimplexCategoryᵒᵖ)
    (x : X.obj n) (k : Fin (n.unop.len + 1)) :
    γ.app n x k = γ.app (op ⦋0⦌) (X.map (SimplexCategory.const ⦋0⦌ n.unop k).op x) 0 :=
  (congrFun (ConcreteCategory.congr_hom
    (γ.naturality (SimplexCategory.const ⦋0⦌ n.unop k).op) x) 0).symm

/-- Two maps into `tuples S` that agree on vertices are equal. -/
theorem tuples_hom_ext {X : SSet.{u}} {g g' : X ⟶ tuples S}
    (h : ∀ x : X _⦋0⦌, g.app (op ⦋0⦌) x 0 = g'.app (op ⦋0⦌) x 0) : g = g' := by
  ext n x
  funext k
  exact (tuples_app_apply g n x k).trans ((h _).trans (tuples_app_apply g' n x k).symm)

/-- Every map into `tuples S` extends along every monomorphism. -/
theorem exists_extension_tuples [Nonempty S] {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    (t : A ⟶ tuples S) : ∃ l : B ⟶ tuples S, i ≫ l = t := by
  have hi : Function.Injective (i.app (op ⦋0⦌)) := by
    have : Mono (i.app (op ⦋0⦌)) := inferInstance
    exact (mono_iff_injective _).1 this
  refine ⟨tuplesLift (Function.extend (i.app (op ⦋0⦌)) (fun a => t.app (op ⦋0⦌) a 0)
    fun _ => Classical.arbitrary S), tuples_hom_ext fun a => ?_⟩
  rw [NatTrans.comp_app_apply, tuplesLift_app_zero, hi.extend_apply]

open HomotopicalAlgebra in
/-- `tuples S` is a Kan complex. -/
theorem kanComplex_tuples [Nonempty S] : SSet.KanComplex (tuples S) := by
  open SSet.modelCategoryQuillen in
  refine (isFibrant_iff _).2 ⟨?_⟩
  rw [fibrations_eq]
  intro _ _ _ hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  refine ⟨fun {t _} _ ↦ ?_⟩
  obtain ⟨l, hl⟩ := exists_extension_tuples (SSet.horn (n + 1) i).ι t
  exact ⟨⟨{ l := l, fac_left := hl, fac_right := by subsingleton }⟩⟩

open HomotopicalAlgebra in
/-- The point `Δ[0]` is a Kan complex. -/
theorem kanComplex_point : SSet.KanComplex (Δ[0] : SSet.{u}) := by
  open SSet.modelCategoryQuillen in
  refine (isFibrant_iff _).2 ⟨?_⟩
  rw [fibrations_eq]
  intro _ _ _ hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  refine ⟨fun {t _} _ ↦ ?_⟩
  exact ⟨⟨{ l := SSet.stdSimplex.isTerminalObj₀.from _
            fac_left := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
            fac_right := by subsingleton }⟩⟩

/-- A map `f` with a retraction `r` and a homotopy from `r ≫ f` to the identity is a
weak equivalence. -/
theorem weakEquivalences_of_homotopy {X Y : SSet.{u}} (f : X ⟶ Y) (r : Y ⟶ X)
    (hfr : f ≫ r = 𝟙 X) (H : SSet.Homotopy (r ≫ f) (𝟙 Y)) : SSet.weakEquivalences f := by
  intro Z hZ
  have : SSet.KanComplex Z := hZ
  have key : ∀ k : Y ⟶ Z, Nonempty (SSet.Homotopy (r ≫ f ≫ k) k) :=
    fun k => ⟨SSet.SmoothSanity.homotopyCongr (Category.assoc _ _ _) (Category.id_comp k)
      (SSet.SmoothSanity.homotopyPostcomp H k)⟩
  refine ⟨fun g => ⟨r ≫ g, ⟨?_⟩⟩, fun h h' ⟨H'⟩ => ?_⟩
  · exact SSet.SmoothSanity.homotopyCongr (by rw [reassoc_of% hfr]) rfl
      (SSet.RelativeMorphism.Homotopy.refl _)
  · exact SSet.nonempty_homotopy_of_eqvGen (.trans _ _ _ (.symm _ _ (.rel _ _ (key h)))
      (.trans _ _ _ (.rel _ _ ⟨SSet.SmoothSanity.homotopyPrecomp r H'⟩) (.rel _ _ (key h'))))

/-- The contraction of `tuples S` onto its vertex `s`: at time `0` every vertex goes to
`s`, at time `1` it stays. -/
def tuplesContraction (s : S) :
    SSet.Homotopy (tuplesLift fun _ => s : tuples S ⟶ tuples S) (𝟙 _) where
  h := tuplesLift fun p => if (SSet.stdSimplex.objEquiv p.2).toOrderHom 0 = 0 then s else p.1 0
  h₀ := tuples_hom_ext fun x => by
    rw [NatTrans.comp_app_apply, tuplesLift_app_zero]
    exact (if_pos rfl).trans (tuplesLift_app_zero (fun _ => s) x).symm
  h₁ := tuples_hom_ext fun x => by
    rw [NatTrans.comp_app_apply, tuplesLift_app_zero]
    exact if_neg (show ¬ ((1 : Fin 2) = 0) by decide)
  rel := by
    ext n ⟨⟨x, hx⟩, _⟩
    simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] at hx

/-- The inclusion of a vertex of `tuples S` is a weak equivalence. -/
theorem weakEquivalences_tuplesLift (s : S) :
    SSet.weakEquivalences (tuplesLift fun _ => s : (Δ[0] : SSet.{u}) ⟶ tuples S) :=
  weakEquivalences_of_homotopy _ (SSet.stdSimplex.isTerminalObj₀.from _)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (SSet.SmoothSanity.homotopyCongr (tuples_hom_ext fun x => by
      rw [NatTrans.comp_app_apply, tuplesLift_app_zero, tuplesLift_app_zero]) rfl
      (tuplesContraction s))

/-- Over the arrow category `Fin 2`, the diagram `Δ[0] ⟶ tuples S` that sends the point
to the vertex `s`. -/
abbrev vertexDiagram (s : S) : Fin 2 ⥤ SSet.{u} :=
  ComposableArrows.mk₁ (tuplesLift fun _ => s : (Δ[0] : SSet.{u}) ⟶ tuples S)

/-- Injective fibrations are not the objectwise Kan fibrations. Over the arrow category the
diagram `Δ[0] ⟶ tuples S`, a point sent to the vertex `s` of the nerve of the groupoid with
object set `S` and one arrow between any two objects, is a Kan complex at both objects; but as
soon as `S` has a second element `t`, its map to the terminal diagram is not an injective
fibration. The transformation from it to the identity diagram of `tuples S` is a monomorphism and
a weak equivalence at both objects, and a lift of the identity square along it would factor the
identity of `tuples S` through the point. -/
theorem kanComplex_and_not_injectiveFibrations_vertexDiagram {s t : S} (hst : s ≠ t) :
    (∀ j, SSet.KanComplex ((vertexDiagram s).obj j)) ∧
      ¬ injectiveFibrations (Fin 2) (terminal.from (vertexDiagram s)) := by
  have : Nonempty S := ⟨s⟩
  refine ⟨fun j => ?_, fun h => ?_⟩
  · fin_cases j
    · exact kanComplex_point
    · exact kanComplex_tuples
  have hfr : (tuplesLift fun _ => s : (Δ[0] : SSet.{u}) ⟶ tuples S) ≫
      SSet.stdSimplex.isTerminalObj₀.from _ = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hmono : Mono (tuplesLift fun _ => s : (Δ[0] : SSet.{u}) ⟶ tuples S) :=
    mono_of_mono_fac hfr
  let i : vertexDiagram s ⟶ ComposableArrows.mk₁ (𝟙 (tuples S)) :=
    ComposableArrows.homMk₁ (tuplesLift fun _ => s) (𝟙 _) rfl
  have hi : (injectiveCofibrations (Fin 2) ⊓ injectiveWeakEquivalences (Fin 2)) i := by
    refine ⟨fun j => ?_, fun j => ?_⟩
    · fin_cases j
      · exact hmono
      · exact (inferInstance : Mono (𝟙 (tuples S)))
    · fin_cases j
      · exact weakEquivalences_tuplesLift s
      · exact SSet.weakEquivalences_id _
  have := h _ hi
  have sq : CommSq (𝟙 (vertexDiagram s)) i (terminal.from _) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  have h1 : sq.lift.app 1 = 𝟙 (tuples S) :=
    (Category.id_comp _).symm.trans (NatTrans.congr_app sq.fac_left 1)
  have hnat : sq.lift.app 1 = sq.lift.app 0 ≫ tuplesLift fun _ => s :=
    (Category.id_comp _).symm.trans
      (sq.lift.naturality (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))
  exact hst (congrArg (fun g : tuples S ⟶ tuples S => g.app (op ⦋0⦌) (fun _ => t) 0)
    (h1.symm.trans hnat)).symm

/-- Some diagram of Kan complexes over the arrow category does not map to the terminal diagram
by an injective fibration: objectwise Kan fibrations need not be injective fibrations. -/
theorem exists_kanComplex_and_not_injectiveFibrations :
    ∃ X : Fin 2 ⥤ SSet.{u}, (∀ j, SSet.KanComplex (X.obj j)) ∧
      ¬ injectiveFibrations (Fin 2) (terminal.from X) :=
  ⟨vertexDiagram (ULift.up false), kanComplex_and_not_injectiveFibrations_vertexDiagram
    (t := ULift.up true) (by simp)⟩

universe v w

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- A Kan fibration lifts the target of an edge whose source it covers. -/
theorem exists_comp_eq_of_edgeRel {E B : SSet.{u}} (ρ : E ⟶ B) [Fibration ρ] (x : Δ[0] ⟶ E)
    {y : Δ[0] ⟶ B} (h : SSet.EdgeRel (x ≫ ρ) y) : ∃ x' : Δ[0] ⟶ E, x' ≫ ρ = y := by
  obtain ⟨e, he₁, he₀⟩ := h
  have hl : HasLiftingProperty (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι ρ :=
    SSet.anodyneExtensions.horn_ι (n := 1) 0 ρ (by
      rw [← HomotopicalAlgebra.fibration_iff]; infer_instance)
  have sq : CommSq (SSet.stdSimplex.isTerminalObj₀.from _ ≫ x)
      (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι ρ e := ⟨by
    apply SSet.horn.hom_ext
    intro j hj
    obtain rfl : j = 1 := by
      fin_cases j
      · exact absurd rfl hj
      · rfl
    rw [← SSet.horn.yonedaEquiv_ι, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp,
      SSet.horn.ι_ι_assoc, he₁, ← Category.assoc, ← Category.assoc,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.horn.ι 0 1 hj ≫
        SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _), Category.id_comp]⟩
  exact ⟨SSet.stdSimplex.δ 0 ≫ sq.lift, by rw [Category.assoc, sq.fac_right, he₀]⟩

/-- Restriction along `i` sends the vertex of `k` to the vertex of `i ≫ k`. -/
theorem homVertex_comp_pre {A B K : SSet.{u}} (i : A ⟶ B) (k : B ⟶ K) :
    SSet.homVertex k ≫ (MonoidalClosed.pre i).app K = SSet.homVertex (i ≫ k) := by
  rw [SSet.homVertex, MonoidalClosed.curry_pre_app, SSet.homVertex, ← Category.assoc,
    CartesianMonoidalCategory.whiskerRight_fst, Category.assoc]

/-- Every vertex of the function complex is the vertex of a map, and of one map only. -/
theorem existsUnique_homVertex_eq {X K : SSet.{u}} (w : Δ[0] ⟶ (ihom X).obj K) :
    ∃! l : X ⟶ K, SSet.homVertex l = w := by
  have h : CartesianMonoidalCategory.fst X Δ[0] ≫ CartesianMonoidalCategory.lift (𝟙 X)
      (SSet.stdSimplex.isTerminalObj₀.from X) = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine ⟨CartesianMonoidalCategory.lift (𝟙 X) (SSet.stdSimplex.isTerminalObj₀.from X) ≫
    MonoidalClosed.uncurry w, ?_, fun l hl => ?_⟩
  · beta_reduce
    unfold SSet.homVertex
    rw [reassoc_of% h, MonoidalClosed.curry_uncurry]
  · subst hl
    unfold SSet.homVertex
    rw [MonoidalClosed.uncurry_curry, CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- Helper (homotopy extension): a map into a Kan complex that extends along a monomorphism up
to homotopy extends. Restriction between the function complexes is a Kan fibration, and the
homotopy is an edge of the function complex from the source of the monomorphism. -/
theorem exists_extension_of_homotopy {A B K : SSet.{u}} [SSet.KanComplex K] (i : A ⟶ B) [Mono i]
    {g : A ⟶ K} {h : B ⟶ K} (H : Nonempty (SSet.Homotopy (i ≫ h) g)) :
    ∃ l : B ⟶ K, i ≫ l = g := by
  obtain ⟨w, hw⟩ := exists_comp_eq_of_edgeRel ((MonoidalClosed.pre i).app K) (SSet.homVertex h)
    (y := SSet.homVertex g) (by rw [homVertex_comp_pre]; exact (SSet.nonempty_homotopy_iff _ _).1 H)
  obtain ⟨l, rfl, -⟩ := existsUnique_homVertex_eq w
  refine ⟨l, ?_⟩
  rw [homVertex_comp_pre] at hw
  exact (existsUnique_homVertex_eq (SSet.homVertex g)).unique hw rfl

/-- `Δ[m]` contracts onto its vertex `0`: the homotopy takes the minimum with the edge
from the first vertex to the last. -/
def contraction (m : ℕ) : SSet.Homotopy
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[m] : SSet.{u}) ⟶ Δ[m]) (𝟙 _) where
  h := { app := fun _ => ↾fun z => SSet.stdSimplex.objMk
          ((SSet.stdSimplex.objEquiv z.1).toOrderHom ⊓
            (SSet.stdSimplex.objEquiv z.2 ≫
              SimplexCategory.mkOfLe 0 (Fin.last m) (Fin.zero_le _)).toOrderHom) }
  h₀ := by
    ext n x
    obtain ⟨n⟩ := n
    induction n using SimplexCategory.rec with | _ n => ?_
    ext i
    exact inf_of_le_right (Fin.zero_le _)
  h₁ := by
    ext n x
    obtain ⟨n⟩ := n
    induction n using SimplexCategory.rec with | _ n => ?_
    ext i
    exact inf_of_le_left (Fin.le_last _)
  rel := by
    ext n ⟨⟨x, hx⟩, _⟩
    simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] at hx

/-- The horn inclusions are weak equivalences. Into a Kan complex a map from a horn extends to
the simplex, and two maps from the simplex are homotopic as soon as their restrictions to the
horn are: the simplex contracts onto a vertex, and the horn has a vertex. -/
theorem weakEquivalences_horn_ι (n : ℕ) (i : Fin (n + 2)) :
    SSet.weakEquivalences (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι := by
  intro Z hZ
  have : SSet.KanComplex Z := hZ
  refine ⟨fun g => ?_, fun h h' ⟨H⟩ => ?_⟩
  · obtain ⟨σ, hσ⟩ := SSet.KanComplex.hornFilling g
    exact ⟨σ, ⟨SSet.SmoothSanity.homotopyCongr hσ rfl (SSet.RelativeMorphism.Homotopy.refl _)⟩⟩
  · obtain ⟨j, hj⟩ := exists_ne i
    let w : (Δ[n + 1] : SSet.{u}) ⟶ Λ[n + 1, i] := SSet.stdSimplex.isTerminalObj₀.from _ ≫
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ SSet.horn.ι i j hj
    have key : ∀ k : (Δ[n + 1] : SSet.{u}) ⟶ Z,
        Nonempty (SSet.Homotopy (w ≫ Λ[n + 1, i].ι ≫ k) k) := fun k => by
      have c := SSet.SmoothSanity.homotopyPostcomp (contraction.{u} (n + 1)) k
      refine SSet.nonempty_homotopy_of_eqvGen (.trans _ _ _ (.symm _ _ (.rel _ _
        ⟨SSet.SmoothSanity.homotopyCongr ?_ ?_
          (SSet.SmoothSanity.homotopyPrecomp (w ≫ Λ[n + 1, i].ι) c)⟩)) (.rel _ _ ⟨c⟩))
      · rw [← Category.assoc, SSet.comp_const]
      · rw [Category.id_comp, Category.assoc]
    exact SSet.nonempty_homotopy_of_eqvGen (.trans _ _ _ (.symm _ _ (.rel _ _ (key h)))
      (.trans _ _ _ (.rel _ _ ⟨SSet.SmoothSanity.homotopyPrecomp w H⟩) (.rel _ _ (key h'))))

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- Over a category with an object, a constant diagram that is injectively fibrant is constant
at a Kan complex: a horn is filled by lifting along the horn inclusion of constant diagrams,
which is a monomorphism and a weak equivalence at every object. -/
theorem kanComplex_of_injectiveFibrations_const {C : Type v} [Category.{w} C] (c : C)
    (K : SSet.{u}) (h : injectiveFibrations C (terminal.from ((Functor.const C).obj K))) :
    SSet.KanComplex K := by
  refine (isFibrant_iff _).2 ⟨?_⟩
  rw [fibrations_eq]
  intro _ _ _ hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  refine ⟨fun {t _} _ => ?_⟩
  have hi : (injectiveCofibrations C ⊓ injectiveWeakEquivalences C)
      ((Functor.const C).map (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι) :=
    ⟨fun _ => inferInstanceAs (Mono (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι),
      fun _ => weakEquivalences_horn_ι n i⟩
  have := h _ hi
  have sq : CommSq ((Functor.const C).map t)
      ((Functor.const C).map (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι)
      (terminal.from ((Functor.const C).obj K)) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  exact ⟨⟨{ l := sq.lift.app c
            fac_left := congrArg (fun φ => φ.app c) sq.fac_left
            fac_right := terminal.hom_ext _ _ }⟩⟩

/-- Nontrivial injectively fibrant objects. Over a category with a terminal object, the constant
diagram at a simplicial set `K` maps to the terminal diagram by an injective fibration exactly
when `K` is a Kan complex: a map from a diagram `B` to the constant diagram is its component at
the terminal object, and into a Kan complex a map extends along a monomorphism that is a weak
equivalence. -/
theorem injectiveFibrations_const_iff_kanComplex {J : Type v} [Category.{w} J] {t : J}
    (ht : IsTerminal t) (K : SSet.{u}) :
    injectiveFibrations J (terminal.from ((Functor.const J).obj K)) ↔ SSet.KanComplex K := by
  refine ⟨kanComplex_of_injectiveFibrations_const t K, fun _ A B i hi => ?_⟩
  have : Mono (i.app t) := hi.1 t
  refine ⟨fun {f g} _ => ?_⟩
  obtain ⟨h, H⟩ := (hi.2 t K inferInstance).1 (f.app t)
  obtain ⟨l₀, hl₀⟩ := exists_extension_of_homotopy (i.app t) H
  have hnat : ∀ ⦃j j' : J⦄ (φ : j ⟶ j'), B.map φ ≫ B.map (ht.from j') ≫ l₀ =
      (B.map (ht.from j) ≫ l₀) ≫ ((Functor.const J).obj K).map φ := fun j j' φ => by
    rw [← Category.assoc, ← B.map_comp, ht.hom_ext (φ ≫ ht.from j') (ht.from j)]
    exact (Category.comp_id _).symm
  let l : B ⟶ (Functor.const J).obj K :=
    { app := fun j => B.map (ht.from j) ≫ l₀, naturality := hnat }
  refine ⟨⟨⟨l, ?_, terminal.hom_ext _ _⟩⟩⟩
  ext j : 2
  have hf : A.map (ht.from j) ≫ f.app t = f.app j :=
    (f.naturality (ht.from j)).trans (Category.comp_id _)
  change i.app j ≫ B.map (ht.from j) ≫ l₀ = f.app j
  rw [← Category.assoc, ← i.naturality, Category.assoc, hl₀, hf]

/-- On the subsets of any type, the constant simplicial presheaf at the nerve `tuples S` of the
groupoid with object set `S ≠ ∅` and one arrow between any two objects is injectively fibrant
(the empty subset is terminal in the opposite of the subsets). -/
theorem injectiveFibrations_const_tuples (X : Type v) (S : Type u) [Nonempty S] :
    injectiveFibrations (Set X)ᵒᵖ (terminal.from ((Functor.const (Set X)ᵒᵖ).obj (tuples S))) :=
  (injectiveFibrations_const_iff_kanComplex (terminalOpOfInitial isInitialBot) _).2
    kanComplex_tuples

/-- On the subsets of any type, the constant presheaf of sets at any set `S`, as a simplicial
presheaf, is injectively fibrant. -/
theorem injectiveFibrations_const_discrete (X : Type v) (S : Type u) :
    injectiveFibrations (Set X)ᵒᵖ (terminal.from ((Functor.const (Set X)ᵒᵖ).obj
      ((Functor.const SimplexCategoryᵒᵖ).obj S : SSet.{u}))) :=
  (injectiveFibrations_const_iff_kanComplex (terminalOpOfInitial isInitialBot) _).2
    (SSet.SmoothSanity.kanComplex_discrete S)

/-- `Δ[1]` is not a Kan complex: its edge cannot be reversed. -/
theorem not_kanComplex_stdSimplex_one : ¬ SSet.KanComplex (Δ[1] : SSet.{u}) := by
  intro hK
  obtain ⟨e, he₁, he₀⟩ := SSet.EdgeRel.symm (Y := (Δ[1] : SSet.{u}))
    ⟨𝟙 _, Category.comp_id _, Category.comp_id _⟩
  have h1 := congrArg SSet.yonedaEquiv he₁
  have h0 := congrArg SSet.yonedaEquiv he₀
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp] at h1 h0
  have a1 := congrArg (fun s : (Δ[1] : SSet.{u}) _⦋0⦌ => s 0) h1
  have a0 := congrArg (fun s : (Δ[1] : SSet.{u}) _⦋0⦌ => s 0) h0
  change (SSet.yonedaEquiv e : Δ[1] _⦋1⦌) 0 = 1 at a1
  change (SSet.yonedaEquiv e : Δ[1] _⦋1⦌) 1 = 0 at a0
  have hm : (SSet.yonedaEquiv e : Δ[1] _⦋1⦌) 0 ≤ (SSet.yonedaEquiv e : Δ[1] _⦋1⦌) 1 :=
    (SSet.stdSimplex.objEquiv (SSet.yonedaEquiv e)).toOrderHom.monotone (by decide)
  rw [a1, a0] at hm
  exact absurd hm (by decide)

/-- Over any category with an object, the constant diagram at `Δ[1]`, which is not a Kan
complex, is not injectively fibrant. -/
theorem not_injectiveFibrations_const_stdSimplex_one (J : Type v) [Category.{w} J] [Nonempty J] :
    ¬ injectiveFibrations J (terminal.from ((Functor.const J).obj (Δ[1] : SSet.{u}))) := fun h =>
  not_kanComplex_stdSimplex_one
    (kanComplex_of_injectiveFibrations_const (Classical.arbitrary J) _ h)

/-- The direction of the arrow matters. Over the arrow category, the diagram `K ⟶ Δ[0]` from a
Kan complex to the point is injectively fibrant (a map from a diagram `B` into it is a map
`B 0 ⟶ K`, which extends along a monomorphism that is a weak equivalence), although the diagram
`Δ[0] ⟶ K` of a vertex need not be (`kanComplex_and_not_injectiveFibrations_vertexDiagram`). -/
theorem injectiveFibrations_mk₁_toPoint (K : SSet.{u}) [SSet.KanComplex K] :
    injectiveFibrations (Fin 2) (terminal.from
      (ComposableArrows.mk₁ (SSet.stdSimplex.isTerminalObj₀.from K))) := by
  intro A B i hi
  have : Mono (i.app 0) := hi.1 0
  refine ⟨fun {f g} _ => ?_⟩
  obtain ⟨h, H⟩ := (hi.2 0 K inferInstance).1 (f.app 0)
  obtain ⟨l₀, hl₀⟩ := exists_extension_of_homotopy (i.app 0) H
  let l : B ⟶ ComposableArrows.mk₁ (SSet.stdSimplex.isTerminalObj₀.from K) :=
    ComposableArrows.homMk₁ l₀ (SSet.stdSimplex.isTerminalObj₀.from _)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact ⟨⟨⟨l, ComposableArrows.hom_ext₁ hl₀ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _),
    terminal.hom_ext _ _⟩⟩⟩

end CategoryTheory.SimplicialPresheaf.FibrationSanity

namespace CategoryTheory.SimplicialPresheaf.DescentSanity

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

universe u

/-- A simplicial set without vertices has no simplex in any degree. -/
theorem isEmpty_of_isEmpty_vertices (A : SSet.{u}) [h : IsEmpty (A _⦋0⦌)]
    (n : SimplexCategoryᵒᵖ) : IsEmpty (A.obj n) :=
  ⟨fun a => h.elim (A.map (SimplexCategory.const ⦋0⦌ n.unop 0).op a)⟩

/-- A simplicial set without simplices maps to the empty simplicial set. -/
def toEmptySSet {A : SSet.{u}} (hA : ∀ n, IsEmpty (A.obj n)) : A ⟶ SSet.emptySSet where
  app n := ↾fun x => (hA n).elim x
  naturality _ _ _ := by ext x; exact (hA _).elim x

/-- A simplicial set that maps to the empty simplicial set has no simplex. -/
theorem isEmpty_of_hom_emptySSet {B : SSet.{u}} (k : B ⟶ SSet.emptySSet)
    (n : SimplexCategoryᵒᵖ) : IsEmpty (B.obj n) :=
  ⟨fun b => PEmpty.elim (k.app n b)⟩

/-- A map to a simplicial set without simplices is an isomorphism. -/
theorem isIso_of_isEmpty {A B : SSet.{u}} (f : A ⟶ B) (hB : ∀ n, IsEmpty (B.obj n)) :
    IsIso f :=
  ⟨{ app := fun n => ↾fun b => (hB n).elim b
     naturality := fun _ _ _ => by ext b; exact (hB _).elim b },
    by ext n a; exact (hB n).elim (f.app n a), by ext n b; exact (hB n).elim b⟩

variable {C : Type u} [SmallCategory C]

/-- The enriched hom of two diagrams of simplicial sets has no `n`-simplex when some
`A j` has an `n`-simplex and `X j` has none. -/
theorem isEmpty_enrichedHom {J : Type u} [SmallCategory J] {A X : J ⥤ SSet.{u}} {j : J}
    {n : SimplexCategoryᵒᵖ} (a : (A.obj j).obj n) (hX : IsEmpty ((X.obj j).obj n)) :
    IsEmpty ((Enriched.FunctorCategory.enrichedHom SSet.{u} A X).obj n) :=
  ⟨fun x => hX.elim
    ((((Enriched.FunctorCategory.enrichedHomπ SSet.{u} A X j).app n x).app n (𝟙 _)) a)⟩

/-- A simplicial presheaf is an ∞-sheaf as soon as every covering family has a member over whose
source the presheaf has no vertex: every replacement `R` is then empty over that source, so both
`Map(Y_V, R)` and `Map(c_S, R)` are empty. The covering families are arbitrary. -/
theorem isInfinitySheaf_of_isEmpty (K : Precoverage C) (X : Cᵒᵖ ⥤ SSet.{u})
    (h : ∀ (V : C), ∀ S ∈ K.coverings V,
      ∃ (W : C) (f : W ⟶ V), S f ∧ IsEmpty ((X.obj (op W)) _⦋0⦌)) :
    IsInfinitySheaf K X := by
  intro R j hj _ V S hS
  obtain ⟨W, f, hf, hW⟩ := h V S hS
  obtain ⟨k, -⟩ := (hj (op W) _ SSet.kanComplex_emptySSet).1
    (toEmptySSet fun n => isEmpty_of_isEmpty_vertices _ n)
  have := isIso_of_isEmpty (mappingSpacePrecomp
    (Presheaf.cechNerveAugmentation fun i : S.uncurry => i.1.2) R) fun n =>
      isEmpty_enrichedHom (j := op W) (n := n)
        (((WidePullback.lift (arrows := fun _ : Fin (n.unop.len + 1) =>
          (Presheaf.cechNerveArrow fun i : S.uncurry => i.1.2).hom) (yoneda.map f)
          (fun _ => Sigma.ι (fun i : S.uncurry => yoneda.obj i.1.1) ⟨⟨W, f⟩, hf⟩)
          (fun _ => by
            simp only [Presheaf.cechNerveArrow, Arrow.mk_right, Arrow.mk_left, Arrow.mk_hom,
              colimit.ι_desc, Cofan.mk_pt, Cofan.mk_ι_app])).app (op W)) (𝟙 W))
        (isEmpty_of_hom_emptySSet k n)
  exact SSet.weakEquivalences_of_isIso _

/-- The empty simplicial presheaf is an ∞-sheaf exactly when no covering family is empty. -/
theorem isInfinitySheaf_empty_iff (K : Precoverage C) :
    IsInfinitySheaf K (SimplicialPresheaf.empty C) ↔
      ∀ (V : C), ∀ S ∈ K.coverings V, ∃ (W : C) (f : W ⟶ V), S f := by
  refine ⟨fun h V S hS => ?_, fun h => isInfinitySheaf_of_isEmpty K _ fun V S hS => ?_⟩
  · by_contra hne
    exact SimplicialPresheaf.not_isInfinitySheaf_empty K hS (fun W f hf => hne ⟨W, f, hf⟩) h
  · obtain ⟨W, f, hf⟩ := h V S hS
    exact ⟨W, f, hf, ⟨fun x => PEmpty.elim x⟩⟩

/-- The subterminal simplicial presheaf of a class `P` of objects that contains the
source of every arrow into one of its members: exactly one simplex in every degree over the
objects of `P`, none over the others. -/
def subterminal (P : C → Prop) (hP : ∀ ⦃W W' : C⦄, (W' ⟶ W) → P W → P W') : Cᵒᵖ ⥤ SSet.{u} where
  obj W := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} (PLift (P W.unop)))
  map g := (Functor.const SimplexCategoryᵒᵖ).map (↾fun x => ⟨⟨hP g.unop x.down.down⟩⟩)

variable {P : C → Prop} (hP : ∀ ⦃W W' : C⦄, (W' ⟶ W) → P W → P W')

/-- A subterminal simplicial presheaf is injectively fibrant: a trivial cofibration
`A ⟶ B` has a simplex in its target over an object only if it has one in its source. -/
theorem injectiveFibrations_subterminal :
    injectiveFibrations Cᵒᵖ (terminal.from (subterminal P hP)) := by
  intro A B i hi
  refine ⟨fun {f g} sq => ⟨⟨{ l := ?_, fac_left := ?_, fac_right := ?_ }⟩⟩⟩
  · have hB : ∀ c n, (B.obj c).obj n → P c.unop := fun c n b => by
      by_contra hc
      obtain ⟨k, -⟩ := (hi.2 c _ SSet.kanComplex_emptySSet).1
        (toEmptySSet fun m => ⟨fun a => hc ((f.app c).app m a).down.down⟩)
      exact (isEmpty_of_hom_emptySSet k n).elim b
    exact { app := fun c => { app := fun n => ↾fun b => ⟨⟨hB c n b⟩⟩
                              naturality := fun _ _ _ => rfl }
            naturality := fun _ _ _ => rfl }
  · rfl
  · exact terminal.hom_ext _ _

/-- The Čech nerve of a family whose members have their sources in `P` maps to the
subterminal presheaf of `P`. -/
def cechNerveToSubterminal {I : Type u} {U : I → C} {V : C} (f : ∀ i, U i ⟶ V)
    (h : ∀ i, P (U i)) : Presheaf.cechNerve f ⟶ subterminal P hP :=
  have hx : ∀ c m, ((Presheaf.cechNerve f).obj c).obj m → P c.unop := fun c m x => by
    let φ : (Presheaf.cechNerveArrow f).cechNerve.obj m ⟶ (subterminal P hP).flip.obj m :=
      WidePullback.π _ 0 ≫ Limits.Sigma.desc fun i =>
        ({ app := fun W => ↾fun g => ⟨⟨hP g (h i)⟩⟩
           naturality := fun _ _ _ => rfl } : yoneda.obj (U i) ⟶ (subterminal P hP).flip.obj m)
    exact ((φ.app c) x).down.down
  { app := fun c => { app := fun m => ↾fun x => ⟨⟨hx c m x⟩⟩
                      naturality := fun _ _ _ => rfl }
    naturality := fun _ _ _ => rfl }

/-- A subterminal simplicial presheaf that has a section over the source of every member of a
covering family of `V`, but none over `V`, is not an ∞-sheaf: the sections over the members do
not glue. It is its own fibrant replacement; `Map(Y_V, -)` of it is empty and `Map(c_S, -)` of
it has a vertex. -/
theorem not_isInfinitySheaf_subterminal (K : Precoverage C) {V : C} {S : Presieve V}
    (hS : S ∈ K.coverings V) (hV : ¬ P V) (hmem : ∀ ⦃W : C⦄ (f : W ⟶ V), S f → P W) :
    ¬ IsInfinitySheaf K (subterminal P hP) := by
  intro h
  have hw := h _ (𝟙 _) (SimplicialPresheaf.injectiveWeakEquivalences_id _)
    (injectiveFibrations_subterminal hP) V S hS
  obtain ⟨k, -⟩ := (hw _ SSet.kanComplex_emptySSet).1 (toEmptySSet fun n =>
    isEmpty_enrichedHom (j := op V) (n := n) (𝟙 V) ⟨fun x => hV x.down.down⟩)
  exact (isEmpty_of_hom_emptySSet k (op ⦋0⦌)).elim
    (MappingSanity.mappingSpaceVertexEquiv _ _
      (cechNerveToSubterminal hP (fun i : S.uncurry => i.1.2) fun i => hmem _ i.2))

/-- For a subterminal simplicial presheaf without sections over the covered objects, descent is
decided family by family: it is an ∞-sheaf exactly when every covering family has a member over
whose source it has no section. -/
theorem isInfinitySheaf_subterminal_iff (K : Precoverage C)
    (hK : ∀ (V : C), ∀ S ∈ K.coverings V, ¬ P V) :
    IsInfinitySheaf K (subterminal P hP) ↔
      ∀ (V : C), ∀ S ∈ K.coverings V, ∃ (W : C) (f : W ⟶ V), S f ∧ ¬ P W := by
  refine ⟨fun h V S hS => ?_, fun h => isInfinitySheaf_of_isEmpty K _ fun V S hS => ?_⟩
  · by_contra hne
    refine not_isInfinitySheaf_subterminal hP K hS (hK V S hS) (fun W f hf => ?_) h
    by_contra hW
    exact hne ⟨W, f, hf, hW⟩
  · obtain ⟨W, f, hf, hW⟩ := h V S hS
    exact ⟨W, f, hf, ⟨fun x => hW x.down.down⟩⟩

/-- On the subsets of a three-point set, the precoverage whose only covering family is
the cover of the whole set by `{0, 1}` and `{1, 2}` (`Presheaf.CechSanity.twoCover`). -/
def twoCoverPrecoverage : Precoverage (Set (Fin 3)) where
  coverings V := {S | ∃ h : Set.univ = V,
    S = Presieve.ofArrows _ fun i => Presheaf.CechSanity.twoCover i ≫ eqToHom h}

/-- Representable presheaves on a two-member cover. For the cover of a three-point set by
`{0, 1}` and `{1, 2}`, the representable presheaf of every proper subset `A`, as a discrete
simplicial presheaf, is an ∞-sheaf: one of the two members is not contained in `A`, so there is
no family of sections over the members to glue, and none over the whole set. -/
theorem isInfinitySheaf_twoCover_discreteYoneda (A : Set (Fin 3)) (hA : A ≠ Set.univ) :
    IsInfinitySheaf twoCoverPrecoverage (MappingSanity.discreteYoneda A) := by
  refine isInfinitySheaf_of_isEmpty _ _ ?_
  rintro V S ⟨rfl, rfl⟩
  have hi : ∃ i, ¬ Presheaf.CechSanity.pair i ≤ A := by
    by_contra hne
    have hle : ∀ i, Presheaf.CechSanity.pair i ≤ A := fun i => not_not.1 fun h => hne ⟨i, h⟩
    refine hA (Set.eq_univ_of_forall fun x => ?_)
    fin_cases x
    · exact hle 0 (by simp [Presheaf.CechSanity.pair])
    · exact hle 0 (by simp [Presheaf.CechSanity.pair])
    · exact hle 1 (by simp [Presheaf.CechSanity.pair])
  obtain ⟨i, hi⟩ := hi
  exact ⟨_, _, Presieve.ofArrows.mk i,
    ⟨fun f => hi (leOfHom (show Presheaf.CechSanity.pair i ⟶ A from f))⟩⟩

/-- The same cover, the other way. The subpresheaf of the terminal presheaf generated by the
cover, with one section over the subsets of `{0, 1}` and over the subsets of `{1, 2}` and none
elsewhere, is not an ∞-sheaf: its sections over the two members agree on `{1}` and do not glue
to a section over the whole set. -/
theorem not_isInfinitySheaf_twoCover_subterminal :
    ¬ IsInfinitySheaf twoCoverPrecoverage
      (subterminal (fun W : Set (Fin 3) => ∃ i, W ≤ Presheaf.CechSanity.pair i)
        fun _ _ g ⟨i, h⟩ => ⟨i, (leOfHom g).trans h⟩) := by
  refine not_isInfinitySheaf_subterminal _ twoCoverPrecoverage (V := Set.univ) ⟨rfl, rfl⟩ ?_ ?_
  · rintro ⟨i, hi⟩
    fin_cases i
    · simpa [Presheaf.CechSanity.pair] using hi (Set.mem_univ 2)
    · simpa [Presheaf.CechSanity.pair] using hi (Set.mem_univ 0)
  · rintro W f ⟨i⟩
    exact ⟨i, le_rfl⟩

/-- On the subsets of a two-point space, the precoverage whose only covering family is
the cover of the whole space by its two points. -/
def twoPointCover : Precoverage (Set Bool) where
  coverings V := {S | V = Set.univ ∧ ∀ ⦃W : Set Bool⦄ (f : W ⟶ V), S f ↔ W = {true} ∨ W = {false}}

/-- A two-member cover, both ways. Over the subsets of a two-point space, covered by its two
points: the presheaf with one section over the subsets of the point `true` and none elsewhere
(the representable presheaf of that point) is an ∞-sheaf; the presheaf with one section over
every proper subset and none over the whole space is not, its sections over the two points do
not glue. -/
theorem isInfinitySheaf_twoPointCover_subterminal :
    IsInfinitySheaf twoPointCover
        (subterminal (fun W : Set Bool => W ≤ {true}) fun _ _ g h => (leOfHom g).trans h) ∧
      ¬ IsInfinitySheaf twoPointCover
        (subterminal (fun W : Set Bool => W ≠ Set.univ)
          fun _ _ g h h' => h (Set.univ_subset_iff.1 (h'.symm.le.trans (leOfHom g)))) := by
  have huniv : ¬ (Set.univ : Set Bool) ≤ {true} := fun h => by simpa using h (Set.mem_univ false)
  constructor
  · refine (isInfinitySheaf_subterminal_iff _ twoPointCover ?_).2 ?_
    · rintro V S ⟨rfl, -⟩
      exact huniv
    · rintro V S ⟨rfl, hS⟩
      exact ⟨{false}, homOfLE (Set.subset_univ _), (hS _).2 (Or.inr rfl), fun h => by
        simpa using h (Set.mem_singleton false)⟩
  · intro h
    have hK : ∀ (V : Set Bool), ∀ S ∈ twoPointCover.coverings V, ¬ V ≠ Set.univ := by
      rintro V S ⟨rfl, -⟩
      exact fun h => h rfl
    obtain ⟨W, f, hf, hW⟩ := (isInfinitySheaf_subterminal_iff _ twoPointCover hK).1 h Set.univ
      (fun W _ => W = {true} ∨ W = {false}) ⟨rfl, fun _ _ => Iff.rfl⟩
    rcases hf with rfl | rfl
    · exact hW fun h => by simpa using congrArg (fun s : Set Bool => false ∈ s) h
    · exact hW fun h => by simpa using congrArg (fun s : Set Bool => true ∈ s) h

end CategoryTheory.SimplicialPresheaf.DescentSanity

noncomputable section

namespace CategoryTheory.SimplicialPresheaf.DerivedSanity

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

universe u

open SSet in
/-- A map `f` with a section `r` and a homotopy from `f ≫ r` to the identity induces a
bijection on homotopy classes of maps into any simplicial set `Z`: every map out of the source
is homotopic to one that factors through `f`, and maps out of the target that become homotopic
after `f` are homotopic. -/
theorem exists_homotopy_of_section {X Y : SSet.{u}} (f : X ⟶ Y) (r : Y ⟶ X)
    (hrf : r ≫ f = 𝟙 Y) (H : SSet.Homotopy (f ≫ r) (𝟙 X)) (Z : SSet.{u}) :
    (∀ g : X ⟶ Z, ∃ h : Y ⟶ Z, Nonempty (SSet.Homotopy (f ≫ h) g)) ∧
      ∀ h h' : Y ⟶ Z, Nonempty (SSet.Homotopy (f ≫ h) (f ≫ h')) →
        Nonempty (SSet.Homotopy h h') := by
  refine ⟨fun a => ⟨r ≫ a, ⟨?_⟩⟩, fun h h' ⟨H'⟩ => ⟨?_⟩⟩
  · exact SSet.SmoothSanity.homotopyCongr (Category.assoc _ _ _) (Category.id_comp a)
      (SSet.SmoothSanity.homotopyPostcomp H a)
  · exact SSet.SmoothSanity.homotopyCongr (by rw [reassoc_of% hrf]) (by rw [reassoc_of% hrf])
      (SSet.SmoothSanity.homotopyPrecomp r H')

open SSet in
/-- `(x, s) ↦ i ⊔ (x ⊓ s)` on `Δ[1] × Δ[1]`, the nerve of a monotone map
`[1] × [1] ⟶ [1]`. -/
def supMinMap (i : Fin 2) : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app _ := ↾fun z => stdSimplex.objMk (OrderHom.const _ i ⊔
    ((stdSimplex.objEquiv z.1).toOrderHom ⊓ (stdSimplex.objEquiv z.2).toOrderHom))

/-- With `i` the least element of `S`, the map `(a, b) ↦ i ⊔ (a ⊓ b)` keeps `S`. -/
theorem min'_sup_inf_mem {S : Finset (Fin 2)} (hS : S.Nonempty) {a : Fin 2} (ha : a ∈ S)
    (b : Fin 2) : S.min' hS ⊔ (a ⊓ b) ∈ S := by
  have hle := S.min'_le a ha
  by_cases hb : b = 0
  · subst hb
    rw [inf_of_le_right (Fin.zero_le a), sup_of_le_left (Fin.zero_le _)]
    exact S.min'_mem hS
  · have hb1 : a ≤ b := by omega
    rw [inf_of_le_left hb1, sup_of_le_right hle]
    exact ha

open SSet in
/-- The least vertex of a nonempty face of `Δ[1]`. -/
def faceVertex (S : Finset (Fin 2)) (hS : S.Nonempty) : (stdSimplex.face S : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm (S.min' hS),
    (stdSimplex.obj₀Equiv_symm_mem_face_iff S _).2 (S.min'_mem hS)⟩

open SSet in
/-- A nonempty face of `Δ[1]` contracts onto its least vertex. -/
def faceContraction (S : Finset (Fin 2)) (hS : S.Nonempty) :
    SSet.Homotopy (SSet.const (faceVertex S hS) :
      (stdSimplex.face S : SSet.{u}) ⟶ (stdSimplex.face S : SSet.{u})) (𝟙 _) where
  h := Subcomplex.lift ((stdSimplex.face S).ι ▷ Δ[1] ≫ supMinMap (S.min' hS)) (by
    rintro ⟨n⟩ _ ⟨z, rfl⟩
    induction n using SimplexCategory.rec with | _ n => ?_
    rw [stdSimplex.mem_face_iff]
    intro k
    exact min'_sup_inf_mem hS ((stdSimplex.mem_face_iff S _).1 z.1.2 k) _)
  h₀ := by
    ext n x
    obtain ⟨n⟩ := n
    induction n using SimplexCategory.rec with | _ n => ?_
    refine Subtype.ext ?_
    ext k
    exact sup_of_le_left (inf_le_right.trans (Fin.zero_le _))
  h₁ := by
    ext n x
    obtain ⟨n⟩ := n
    induction n using SimplexCategory.rec with | _ n => ?_
    refine Subtype.ext ?_
    ext k : 1
    have hk := S.min'_le _ ((stdSimplex.mem_face_iff S _).1 x.2 k)
    exact (congrArg (S.min' hS ⊔ ·) (inf_of_le_left (Fin.le_last _))).trans (sup_of_le_right hk)
  rel := by
    ext n ⟨⟨x, hx⟩, _⟩
    simp only [Subfunctor.bot_obj, Set.bot_eq_empty, Set.mem_empty_iff_false] at hx

open SSet Classical in
/-- The ordered Čech nerve of two members `U 0`, `U 1` of a preorder. Over `W` it is the
face of `Δ[1]` spanned by the indices of the members above `W`: the edge `Δ[1]` over a common
lower bound of the two members, the vertex `i` over a lower bound of `U i` alone, and empty over
the rest. -/
def orderedNerve {L : Type u} [Preorder L] (U : Fin 2 → L) : Lᵒᵖ ⥤ SSet.{u} where
  obj W := (stdSimplex.face (Finset.univ.filter fun i => W.unop ≤ U i) : SSet.{u})
  map f := Subcomplex.homOfLE ((stdSimplex.face_le_face_iff _ _).2
    (Finset.monotone_filter_right _ fun _ _ hi => (leOfHom f.unop).trans hi))
  map_id _ := rfl
  map_comp _ _ := rfl

open SSet Classical in
/-- The index of the `k`-th vertex of a simplex of the ordered Čech nerve. -/
def vertexIndex {L : Type u} [Preorder L] (U : Fin 2 → L) {W : L} {n : SimplexCategoryᵒᵖ}
    (x : (stdSimplex.face (Finset.univ.filter fun i => W ≤ U i) : SSet.{u}).obj n)
    (k : Fin (n.unop.len + 1)) : Fin 2 :=
  (stdSimplex.objEquiv x.1).toOrderHom k

open SSet Classical in
/-- The vertices of a simplex of the ordered Čech nerve over `W` index members
above `W`. -/
theorem le_vertexIndex {L : Type u} [Preorder L] (U : Fin 2 → L) {W : L}
    {n : SimplexCategoryᵒᵖ}
    (x : (stdSimplex.face (Finset.univ.filter fun i => W ≤ U i) : SSet.{u}).obj n)
    (k : Fin (n.unop.len + 1)) : W ≤ U (vertexIndex U x k) :=
  (Finset.mem_filter.1 (x.2 (Finset.mem_image_of_mem _ (Finset.mem_univ k)))).2

open SSet Classical in
/-- The map from the ordered Čech nerve of two members to the subterminal presheaf of
the objects below one of them, the sieve that the two members generate. -/
def orderedNerveToSubterminal {L : Type u} [Preorder L] (U : Fin 2 → L) :
    orderedNerve U ⟶ DescentSanity.subterminal (fun W : L => ∃ i, W ≤ U i)
      fun _ _ g ⟨i, hi⟩ => ⟨i, (leOfHom g).trans hi⟩ where
  app _ :=
    { app := fun _ => ↾fun x => ⟨⟨⟨vertexIndex U x 0, le_vertexIndex U x 0⟩⟩⟩
      naturality := fun _ _ _ => rfl }
  naturality := fun _ _ _ => rfl

open SSet Classical in
/-- The ordered Čech nerve of a two-member covering family of `V`, neither member being above
`V`, is not an ∞-sheaf. Its map to the sieve that the members generate is an objectwise weak
equivalence, a nonempty face of `Δ[1]` being contractible, so that the sieve is a fibrant
replacement of it: into the sieve, `Map(c_S, -)` has a vertex and `Map(Y_V, -)` has none. -/
theorem not_isInfinitySheaf_orderedNerve {L : Type u} [Preorder L] (K : Precoverage L)
    (U : Fin 2 → L) {V : L} (f : ∀ i, U i ⟶ V) (hS : Presieve.ofArrows U f ∈ K.coverings V)
    (hV : ∀ i, ¬ V ≤ U i) : ¬ IsInfinitySheaf K (orderedNerve U) := fun h =>
  DescentSanity.not_isInfinitySheaf_subterminal _ K hS (fun ⟨i, hi⟩ => hV i hi)
    (fun W g hg => by
      obtain ⟨i⟩ := hg
      exact ⟨i, le_rfl⟩)
    (SimplicialPresheaf.isInfinitySheaf_of_injectiveWeakEquivalences K
      (orderedNerveToSubterminal U) (fun W => by
        by_cases hT : (Finset.univ.filter fun i => W.unop ≤ U i).Nonempty
        · exact fun Z _ => exists_homotopy_of_section _ (SSet.const (faceVertex _ hT))
            (by ext n x; exact Subsingleton.elim (α := ULift (PLift _)) _ _)
            (faceContraction _ hT) Z
        · have := DescentSanity.isIso_of_isEmpty ((orderedNerveToSubterminal U).app W)
            fun n => ⟨fun y => hT (by
              obtain ⟨i, hi⟩ := y.down.down
              exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩)⟩
          exact SSet.weakEquivalences_of_isIso _) h)

/-- The two points of the two-point space, as members of its cover. -/
def twoPoints : Fin 2 → Set Bool := ![{true}, {false}]

/-- The fibrant replacement counts. Over the subsets of a two-point space, covered by its two
points, the ordered Čech nerve of the cover is the edge `Δ[1]` over the empty subset, one end of
it over each point, and empty over the whole space. It is not an ∞-sheaf: its fibrant
replacement has a section over every proper subset, and these do not glue. -/
theorem not_isInfinitySheaf_twoPointCover_orderedNerve :
    ¬ IsInfinitySheaf DescentSanity.twoPointCover (orderedNerve twoPoints) := by
  have hle : ∀ i, twoPoints i ≤ Set.univ := fun i => Set.subset_univ _
  refine not_isInfinitySheaf_orderedNerve _ twoPoints (fun i => homOfLE (hle i))
    ⟨rfl, fun W g => ⟨fun hg => ?_, fun hW => ?_⟩⟩ fun i hi => ?_
  · obtain ⟨i⟩ := hg
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rcases hW with rfl | rfl
    · rw [Subsingleton.elim g (homOfLE (hle 0))]
      exact Presieve.ofArrows.mk (0 : Fin 2)
    · rw [Subsingleton.elim g (homOfLE (hle 1))]
      exact Presieve.ofArrows.mk (1 : Fin 2)
  · fin_cases i
    · simpa [twoPoints] using hi (Set.mem_univ false)
    · simpa [twoPoints] using hi (Set.mem_univ true)

end CategoryTheory.SimplicialPresheaf.DerivedSanity

namespace FurtherNotions.CechNonempty.Sanity

open CategoryTheory Limits Opposite Presheaf SimplicialPresheaf

universe u

variable {C : Type u} [SmallCategory C] {P : C → Prop} (hP : ∀ {X Y : C}, (X ⟶ Y) → P Y → P X)

include hP in
/-- Let `P` be the class of the empty objects. The summands of the empty members of a family have
points over empty objects only: over every other object the source of `cechNerveArrow` is the
coproduct over the nonempty members. -/
theorem exists_nonempty_member {I : Type u} {U : I → C} {V : C} (f : ∀ i, U i ⟶ V) {W : C}
    (hW : ¬ P W) (x : (cechNerveArrow f).left.obj (op W)) :
    ∃ i, ¬ P (U i) ∧ x ∈ Set.range ((Sigma.ι (fun i => yoneda.obj (U i)) i).app (op W)) := by
  obtain ⟨⟨i, g⟩, hg⟩ := (cechNerve.sigma_ι_app_bijective (fun i => yoneda.obj (U i)) (op W)).2 x
  exact ⟨i, fun h => hW (hP g h), g, hg⟩

/-- No cartesian space is empty, so for a family of cartesian spaces the nerve of the nonempty
intersections is the whole Čech nerve. -/
theorem isIso_nonemptyInclusion_cartesian {I : Type} {U : I → CartesianSpace} {V : CartesianSpace}
    (f : ∀ i, U i ⟶ V) :
    IsIso (nonemptyInclusion (fun X : CartesianSpace => IsEmpty X.carrier) f) :=
  have : ∀ W, IsIso ((nonemptyInclusion (fun X : CartesianSpace => IsEmpty X.carrier) f).app W) :=
    fun W => isIso_nonemptyInclusion_app (W := W.unop) _ f fun h =>
      h.elim (W.unop.diffeomorphic.some.symm 0)
  NatIso.isIso_of_isIso_app _

include hP in
/-- Agreement with the Čech nerve that leaves out the empty intersections. On a site whose empty
objects are covered by the empty family, both nerves have the same ∞-sheaves. -/
theorem isInfinitySheaf_iff_hasNonemptyDescent (K : Precoverage C)
    (hK : ∀ E, P E → (⊥ : Presieve E) ∈ K.coverings E) (X : Cᵒᵖ ⥤ SSet.{u}) :
    IsInfinitySheaf K X ↔ HasNonemptyDescent P K X :=
  isInfinitySheaf_iff hP K hK X

/-- The site of families of `d`-dimensional manifolds is of this kind: a family is empty when its
total space has no points, and the empty family covers it. -/
theorem isInfinitySheaf_families_iff (S : Manifold.StructuredSite) (d : ℕ)
    (X : (S.FEmb d)ᵒᵖ ⥤ SSet.{0}) :
    IsInfinitySheaf (Manifold.StructuredSite.FEmb.precoverage S d) X ↔
      HasNonemptyDescent (fun E => IsEmpty (S.reduction.obj E.total))
        (Manifold.StructuredSite.FEmb.precoverage S d) X :=
  isInfinitySheaf_iff (fun φ h => ⟨fun x => h.elim (S.reduction.map φ.total x)⟩)
    (Manifold.StructuredSite.FEmb.precoverage S d)
    (fun _ h => ⟨fun _ _ h' => h'.elim, fun x => h.elim x⟩) X

end FurtherNotions.CechNonempty.Sanity

end
