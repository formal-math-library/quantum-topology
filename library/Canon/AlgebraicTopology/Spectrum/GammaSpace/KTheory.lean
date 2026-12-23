import Canon.AlgebraicTopology.Spectrum.GammaSpace
import Canon.AlgebraicTopology.Spectrum.Orthogonal.LabelledConfiguration
import Canon.AlgebraicTopology.LoopSpace.GroupCompletion
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.CategoryTheory.Groupoid
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Trace

open CategoryTheory TypeCat Module
open scoped InnerProductSpace

noncomputable section

universe u

namespace GammaSpace

open FinBasedSet

/-- `X` is very special: it is special and the monoid `π₀ X(1₊)` is a group, i.e. every `x` has a
`z ∈ X(2₊)` with `p₁ z ~ x` and `∇ z ~ 0` (in the same path component as the basepoint).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 18.2 (part).
See more: Schwede, Symmetric spectra, Definition 7.15.
Catalogue: ht-def-very-special-space. -/
def IsVerySpecial (X : GammaSpace.{u}) : Prop :=
  X.IsSpecial ∧ ∀ x : X.obj.obj (plus 1), ∃ z : X.obj.obj (plus 2),
    Joined (X.obj.map (ObjectProperty.homMk
      ⟨fun o => o.bind fun i => if i = 0 then some 0 else none, rfl⟩ : plus 2 ⟶ plus 1) z) x ∧
    Joined (X.obj.map (ObjectProperty.homMk ⟨Option.map fun _ => 0, rfl⟩ : plus 2 ⟶ plus 1) z)
      (X.obj.map (ObjectProperty.homMk ⟨fun _ => none, rfl⟩ : plus 0 ⟶ plus 1)
        X.property.some.default)

end GammaSpace

/-- The Picard category `P_f` of `f : B → A`: objects are elements of `A`. This structure is only
the object carrier: the printed morphism sets `P_f(a, a')` and their composition are
`PicardCategory.instGroupoid`, and `⊕` is `PicardCategory.tensor`. With unit `⟨0⟩`, `⊕` is
strictly associative, strictly unital and strictly commutative (the identity symmetry is natural),
and `⟨-a⟩` is a strict inverse of `a`. Not declared here: a Mathlib monoidal or symmetric
monoidal structure on `P_f`.
See more: Schwede, Symmetric spectra, Exercise E.I.51, opening definition.
Catalogue: ht-con-picard-category. -/
structure PicardCategory {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : B →+ A) where
  /-- The element of `A` underlying an object. -/
  as : A

namespace PicardCategory

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : B →+ A)

/-- `P_f(a, a') = {b ∈ B | a + f(b) = a'}`, composition by addition in `B`; inverse `-b`.
See more: Schwede, Symmetric spectra, Exercise E.I.51, opening definition.
Catalogue: ht-con-picard-category. -/
instance instGroupoid : Groupoid (PicardCategory f) where
  Hom a a' := {b : B // a.as + f b = a'.as}
  id a := ⟨0, by rw [map_zero, add_zero]⟩
  comp g h := ⟨g.1 + h.1, by rw [map_add, ← add_assoc, g.2, h.2]⟩
  id_comp _ := Subtype.ext (zero_add _)
  comp_id _ := Subtype.ext (add_zero _)
  assoc _ _ _ := Subtype.ext (add_assoc _ _ _)
  inv g := ⟨-g.1, by
    obtain ⟨b, hb⟩ := g; show _ + f (-b) = _; rw [map_neg, ← hb, add_neg_cancel_right]⟩
  inv_comp g := Subtype.ext (neg_add_cancel _)
  comp_inv g := Subtype.ext (add_neg_cancel _)

/-- The sum functor `⊕ : P_f × P_f → P_f`, addition in `A` on objects and in `B` on morphisms.
See more: Schwede, Symmetric spectra, Exercise E.I.51, opening definition.
Catalogue: ht-con-picard-category. -/
def tensor : PicardCategory f × PicardCategory f ⥤ PicardCategory f where
  obj p := ⟨p.1.as + p.2.as⟩
  map g := ⟨g.1.1 + g.2.1, by rw [map_add, add_add_add_comm, g.1.2, g.2.2]⟩
  map_id _ := Subtype.ext (add_zero _)
  map_comp _ _ := Subtype.ext (add_add_add_comm _ _ _ _)

end PicardCategory

namespace GammaSpace

open FinBasedSet

/-- `ℂ^∞`, the finitely supported sequences: the span of the standard basis of `ℓ²(ℕ, ℂ)`.
See more: Schwede, Symmetric spectra, Example 7.24, construction of the Γ-space F.
Catalogue: ht-con-connective-complex-k-theory-as-a-space. -/
def complexInfinity : Submodule ℂ (lp (fun _ : ℕ => ℂ) 2) :=
  Submodule.span ℂ (Set.range fun i => lp.single 2 i (1 : ℂ))

/-- The `i`-th standard basis vector `eᵢ ∈ ℂ^∞`.
See more: Schwede, Symmetric spectra, §7.4, unnumbered construction (prose, continuing Example
7.24 into page 163).
Catalogue: ht-con-shift-construction-f-1-f-2-for-the-k-theory-space. -/
def unitVector (i : ℕ) : complexInfinity := ⟨lp.single 2 i 1, Submodule.subset_span ⟨i, rfl⟩⟩

/-- The shift `sh(x₁, x₂, …) = (0, x₁, x₂, …)` of `ℂ^∞`, `eᵢ ↦ eᵢ₊₁`, a linear isometry (it sends
the orthonormal basis `(eᵢ)` to the orthonormal family `(eᵢ₊₁)`).
See more: Schwede, Symmetric spectra, §7.4, unnumbered construction (prose, continuing Example
7.24 into page 163).
Catalogue: ht-con-shift-construction-f-1-f-2-for-the-k-theory-space. -/
def complexInfinityShift : complexInfinity →ₗᵢ[ℂ] complexInfinity :=
  have hu : Orthonormal ℂ unitVector := orthonormal_iff_ite.2 fun i j => by
    rw [Submodule.coe_inner]
    show inner ℂ (lp.single (E := fun _ : ℕ => ℂ) 2 i 1)
      (lp.single (E := fun _ : ℕ => ℂ) 2 j 1) = _
    rw [lp.inner_single_left, lp.single_apply, Pi.single_apply]
    split_ifs <;> simp only [inner_zero_right, inner_self_eq_norm_sq_to_K, norm_one,
      RCLike.ofReal_one, one_pow]
  have hv : Orthonormal ℂ fun i : ℕ => lp.single 2 i (1 : ℂ) := hu.comp_linearIsometry
    complexInfinity.subtypeₗᵢ
  have hb : Orthonormal ℂ (Basis.span hv.linearIndependent) := orthonormal_iff_ite.2 fun i j => by
    rw [Basis.span_apply, Basis.span_apply]
    exact orthonormal_iff_ite.1 hu i j
  ((Basis.span hv.linearIndependent).constr ℂ fun i => unitVector (i + 1)).isometryOfOrthonormal
    hb (by
      convert hu.comp (· + 1) (add_left_injective 1) using 1
      exact funext fun i => ((Basis.span hv.linearIndependent).constr_basis ℂ _ i))

variable (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U]

/-- A point of `F_U(A)`: Canon's configuration `OrthogonalConfiguration U A ∗` of
finite-dimensional pairwise orthogonal subspaces `(Vₐ)` of `U`, `V_∗ = 0`, with its topology.
See more: Schwede, Symmetric spectra, Example 7.24, construction of the Γ-space F.
Catalogue: ht-con-connective-complex-k-theory-as-a-space. -/
abbrev SubspaceTuple (A : FinBasedSet) : Type := OrthogonalConfiguration U A.obj.X A.obj.point

/-- The Γ-space `A ↦ F_U(A)` of orthogonal subspace tuples in `U`, `α ↦ OrthogonalConfiguration.map`
(`F(α)(V)_b = ⊕_{α(a) = b} Vₐ` for `b ≠ ∗`); `F = F_{ℂ^∞}` is `kTheory`, and statements about
the source's `F` use `kTheory`. The source prints only ⸤[topology]⸥ for the topology of `F(A)`:
the topology used here, `OrthogonalConfiguration.instTopologicalSpace` (the colimit over
finite-dimensional `W ≤ U` of the topology induced by the orthogonal projections onto the labels),
is the library's choice. On tuples inside a fixed finite-dimensional `W` it is the topology induced
by the label projections, and `F_U(1₊)` is the disjoint union of its clopen pieces of dimension
`n`. Not claimed: that these pieces are a Grassmannian `Gr(n, U)` declared on its own (none is).
See more: Schwede, Symmetric spectra, Example 7.24, construction of the Γ-space F.
Catalogue: ht-con-connective-complex-k-theory-as-a-space. -/
def orthogonalSubspaces : GammaSpace.{0} :=
  ⟨{ obj A := TopCat.of (SubspaceTuple U A)
     map {A B} α := TopCat.ofHom ⟨OrthogonalConfiguration.map α.hom.toFun, by
      classical
      have : Finite A.obj.X := A.property
      have : Fintype A.obj.X := Fintype.ofFinite _
      refine continuous_iSup_dom.2 fun W => continuous_coinduced_dom.2 ?_
      have := W.2
      let _ : TopologicalSpace {E : SubspaceTuple U A // ∀ a, E.space a ≤ W.1} :=
        .induced (fun E a => E.1.projection a) inferInstance
      let _ : TopologicalSpace {E : SubspaceTuple U B // ∀ b, E.space b ≤ W.1} :=
        .induced (fun E b => E.1.projection b) inferInstance
      have hc : Continuous fun E : {E : SubspaceTuple U A // ∀ a, E.space a ≤ W.1} =>
          fun a => E.1.projection a := continuous_induced_dom
      have hval : Continuous
          (Subtype.val : {E : SubspaceTuple U B // ∀ b, E.space b ≤ W.1} → SubspaceTuple U B) :=
        continuous_iSup_rng (i := W) continuous_coinduced_rng
      have hW (E : SubspaceTuple U A) (hE : ∀ a, E.space a ≤ W.1) (b : B.obj.X) :
          (E.map α.hom.toFun : SubspaceTuple U B).space b ≤ W.1 := by
        dsimp only [OrthogonalConfiguration.map]
        split_ifs
        exacts [bot_le, iSup_le fun a => hE a.1]
      have hP (E : SubspaceTuple U A) (b : B.obj.X) :
          (E.map α.hom.toFun : SubspaceTuple U B).projection b = if b = B.obj.point then 0
            else ∑ a ∈ Finset.univ.filter (α.hom.toFun · = b), E.projection a := by
        have := E.finiteDimensional_iSup
        have : ∀ a, FiniteDimensional ℂ (E.space a) := fun a =>
          Submodule.finiteDimensional_of_le (le_iSup E.space a)
        have : ∀ b, FiniteDimensional ℂ ↥(⨆ a : {a // α.hom.toFun a = b}, E.space a) := fun b =>
          Submodule.finiteDimensional_of_le (iSup_le fun a => le_iSup E.space a.1)
        refine ContinuousLinearMap.ext fun x => ?_
        dsimp only [OrthogonalConfiguration.projection, OrthogonalConfiguration.map]
        split_ifs with hb
        · exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem _)
            fun w hw => by rw [(Submodule.mem_bot ℂ).1 hw, inner_zero_right]
        · rw [_root_.sum_apply]
          refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
            (Submodule.sum_mem _ fun a ha => le_iSup (fun a : {a // α.hom.toFun a = b} =>
              E.space a) ⟨a, (Finset.mem_filter.1 ha).2⟩
                ((E.space a).starProjection_apply_mem x)) fun w hw => ?_
          refine Submodule.iSup_induction (fun a : {a // α.hom.toFun a = b} => E.space a)
            (motive := fun w => inner ℂ (x - ∑ a ∈ Finset.univ.filter (α.hom.toFun · = b),
              (E.space a).starProjection x) w = 0) hw (fun a' w hw => ?_) (inner_zero_right _)
            fun w w' hw hw' => by rw [inner_add_right, hw, hw', add_zero]
          rw [inner_sub_left, sum_inner, Finset.sum_eq_single_of_mem a'.1
              (Finset.mem_filter.2 ⟨Finset.mem_univ _, a'.2⟩) fun a _ hne =>
                (E.pairwise_isOrtho hne).inner_eq ((E.space a).starProjection_apply_mem x) hw,
              ← inner_sub_left]
          exact (E.space a'.1).starProjection_inner_eq_zero x w hw
      refine hval.comp (f := fun (E : {E : SubspaceTuple U A // ∀ a, E.space a ≤ W.1}) =>
        ⟨E.1.map α.hom.toFun, hW E.1 E.2⟩)
        (continuous_induced_rng.2 (continuous_pi fun b => ?_))
      simp only [Function.comp_def, hP]
      split_ifs
      · exact continuous_const
      · exact continuous_finsetSum _ fun a _ => (continuous_apply a).comp hc⟩
     map_id A := ConcreteCategory.hom_ext _ _ fun (V : SubspaceTuple U A) => by
      classical
      refine OrthogonalConfiguration.ext (funext fun (b : A.obj.X) => ?_)
      show (if b = A.obj.point then ⊥ else ⨆ a : {a // a = b}, V.space a) = V.space b
      split_ifs with hb
      · rw [hb, V.space_basepoint]
      · exact le_antisymm (iSup_le fun a => (congrArg V.space a.2).le)
          (le_iSup_of_le ⟨b, rfl⟩ le_rfl)
     map_comp {A B C} α β := ConcreteCategory.hom_ext _ _ fun (V : SubspaceTuple U A) => by
      classical
      refine OrthogonalConfiguration.ext (funext fun (c : C.obj.X) => ?_)
      show (if c = C.obj.point then ⊥ else
            ⨆ a : {a // β.hom.toFun (α.hom.toFun a) = c}, V.space a) =
          if c = C.obj.point then ⊥ else ⨆ b : {b // β.hom.toFun b = c},
          if b.1 = B.obj.point then ⊥ else ⨆ a : {a // α.hom.toFun a = b.1}, V.space a
      split_ifs with hc
      · rfl
      refine le_antisymm (iSup_le fun a => le_iSup_of_le ⟨α.hom.toFun a, a.2⟩ ?_)
        (iSup_le fun b => ?_)
      · have hb : α.hom.toFun a.1 ≠ B.obj.point := fun h =>
          hc (a.2.symm.trans ((congrArg β.hom.toFun h).trans β.hom.map_point))
        exact (le_iSup_of_le (f := fun a' : {a' // α.hom.toFun a' = α.hom.toFun a.1} =>
          V.space a'.1) ⟨a.1, rfl⟩ le_rfl).trans_eq (if_neg hb).symm
      · split_ifs
        · exact bot_le
        · exact iSup_le fun a => le_iSup_of_le (ι := {a // β.hom.toFun (α.hom.toFun a) = c})
            ⟨a.1, by rw [a.2, b.2]⟩ le_rfl },
    ⟨⟨⟨(OrthogonalConfiguration.empty : SubspaceTuple U (plus 0))⟩,
      fun (V : SubspaceTuple U (plus 0)) => OrthogonalConfiguration.ext (funext fun a => by
        cases a with
        | none => exact V.space_basepoint
        | some i => exact i.elim0)⟩⟩⟩

/-- The Γ-space `F` of connective complex K-theory: `F(A)` is the space of `A`-indexed tuples of
finite-dimensional pairwise orthogonal subspaces of `ℂ^∞`.
See more: Schwede, Symmetric spectra, Example 7.24, construction of the Γ-space F.
Catalogue: ht-con-connective-complex-k-theory-as-a-space. -/
abbrev kTheory : GammaSpace.{0} := orthogonalSubspaces complexInfinity

/-- `ψ : F(1₊) → F(2₊)`, `ψ(V) = (W₀, sh V)` with `W₀ = ℂ e₀`, a continuous map (on the piece of
tuples in `W` the projection onto `sh V` is `sh ∘ proj V ∘ sh⁻¹ ∘ proj (sh W)`).
See more: Schwede, Symmetric spectra, §7.4, unnumbered construction (prose, continuing Example
7.24 into page 163).
Catalogue: ht-con-shift-construction-f-1-f-2-for-the-k-theory-space. -/
def kTheoryShift : kTheory.obj.obj (plus 1) ⟶ kTheory.obj.obj (plus 2) :=
  have hW₀ : FiniteDimensional ℂ (Submodule.span ℂ {unitVector 0}) :=
    FiniteDimensional.span_singleton ℂ _
  have hsh (K : Submodule ℂ complexInfinity) :
      Submodule.span ℂ {unitVector 0} ⟂ K.map complexInfinityShift.toLinearMap :=
    Submodule.IsOrtho.mono le_rfl ((LinearMap.map_le_range).trans (Basis.constr_range _ _).le)
      (Submodule.isOrtho_span.2 fun u hu v hv => by
        obtain ⟨i, rfl⟩ := hv
        rw [Set.mem_singleton_iff.1 hu, Submodule.coe_inner]
        show inner ℂ (lp.single (E := fun _ : ℕ => ℂ) 2 0 1)
          (lp.single (E := fun _ : ℕ => ℂ) 2 (i + 1) 1) = 0
        rw [lp.inner_single_left, lp.single_apply, Pi.single_apply, if_neg (by omega),
          inner_zero_right])
  let ψ := fun (V : SubspaceTuple complexInfinity (plus 1)) =>
      ({ space o := o.elim ⊥ fun i => if i = 0 then Submodule.span ℂ {unitVector 0}
            else (V.space (some 0)).map complexInfinityShift.toLinearMap
         space_basepoint := rfl
         pairwise_isOrtho a b hab := by
           rcases a with _ | a <;> rcases b with _ | b
           · exact absurd rfl hab
           · exact Submodule.isOrtho_bot_left
           · exact Submodule.isOrtho_bot_right
           · fin_cases a <;> fin_cases b
             · exact absurd rfl hab
             · exact hsh _
             · exact (hsh _).symm
             · exact absurd rfl hab
         finiteDimensional_iSup := by
           have := V.finiteDimensional_iSup
           have : FiniteDimensional ℂ (V.space (some 0)) :=
             Submodule.finiteDimensional_of_le (le_iSup V.space (some 0))
           refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {unitVector 0} ⊔
             (V.space (some 0)).map complexInfinityShift.toLinearMap) (iSup_le fun o => ?_)
           rcases o with _ | i
           · exact bot_le
           · dsimp only [Option.elim]; split_ifs; exacts [le_sup_left, le_sup_right] } :
        SubspaceTuple complexInfinity (plus 2))
  TopCat.ofHom
  { toFun := ψ
    continuous_toFun := by
      refine continuous_iSup_dom.2 fun W => continuous_coinduced_dom.2 ?_
      have := W.2
      have : CompleteSpace W.1 := FiniteDimensional.complete ℂ _
      let sh := complexInfinityShift.toLinearMap
      let W' := W.1.map sh
      have : CompleteSpace W' := FiniteDimensional.complete ℂ _
      let W₂ : {W : Submodule ℂ complexInfinity // FiniteDimensional ℂ W} :=
        ⟨Submodule.span ℂ {unitVector 0} ⊔ W', inferInstance⟩
      let _ : TopologicalSpace
          {E : SubspaceTuple complexInfinity (plus 1) // ∀ a, E.space a ≤ W.1} :=
        .induced (fun E a => E.1.projection a) inferInstance
      let _ : TopologicalSpace
          {E : SubspaceTuple complexInfinity (plus 2) // ∀ b, E.space b ≤ W₂.1} :=
        .induced (fun E b => E.1.projection b) inferInstance
      have hc : Continuous fun E : {E : SubspaceTuple complexInfinity (plus 1) //
          ∀ a, E.space a ≤ W.1} => fun a => E.1.projection a := continuous_induced_dom
      have hval : Continuous (Subtype.val : {E : SubspaceTuple complexInfinity (plus 2) //
          ∀ b, E.space b ≤ W₂.1} → SubspaceTuple complexInfinity (plus 2)) :=
        continuous_iSup_rng (i := W₂) continuous_coinduced_rng
      let e := Submodule.equivMapOfInjective sh complexInfinityShift.injective W.1
      let g : complexInfinity →L[ℂ] complexInfinity := W.1.subtypeL ∘L
        LinearMap.toContinuousLinearMap e.symm.toLinearMap ∘L W'.orthogonalProjectionOnto
      have hg (y) : complexInfinityShift (g y) = W'.starProjection y :=
        congrArg Subtype.val (e.apply_symm_apply (W'.orthogonalProjectionOnto y))
      have hproj (K : Submodule ℂ complexInfinity) [FiniteDimensional ℂ K] (hK : K ≤ W.1) :
          haveI : CompleteSpace (K.map sh) := FiniteDimensional.complete ℂ _
          haveI : CompleteSpace K := FiniteDimensional.complete ℂ _
          (K.map sh).starProjection =
            complexInfinityShift.toContinuousLinearMap ∘L K.starProjection ∘L g := by
        have : CompleteSpace (K.map sh) := FiniteDimensional.complete ℂ _
        have : CompleteSpace K := FiniteDimensional.complete ℂ _
        refine ContinuousLinearMap.ext fun y => ?_
        rw [← Submodule.starProjection_comp_starProjection_of_le (Submodule.map_mono hK),
          ContinuousLinearMap.comp_apply, ← hg]
        exact (complexInfinityShift.map_starProjection K (g y)).symm
      refine hval.comp (f := fun (E : {E : SubspaceTuple complexInfinity (plus 1) //
          ∀ a, E.space a ≤ W.1}) => (⟨ψ E.1, fun b => ?_⟩ :
            {E : SubspaceTuple complexInfinity (plus 2) // ∀ b, E.space b ≤ W₂.1}))
        (continuous_induced_rng.2 (continuous_pi fun b => ?_))
      · rcases b with _ | i
        · exact bot_le
        · dsimp only [ψ, Option.elim]
          split_ifs
          · exact le_sup_left
          · exact le_sup_of_le_right (Submodule.map_mono (E.2 (some 0)))
      · rcases b with _ | i
        · exact (continuous_const : Continuous fun (_ : {E : SubspaceTuple complexInfinity
            (plus 1) // ∀ a, E.space a ≤ W.1}) => (ψ OrthogonalConfiguration.empty).projection none)
        · fin_cases i
          · exact (continuous_const : Continuous fun (_ : {E : SubspaceTuple complexInfinity
              (plus 1) // ∀ a, E.space a ≤ W.1}) =>
                (ψ OrthogonalConfiguration.empty).projection (some 0))
          · refine ((continuous_const (y := complexInfinityShift.toContinuousLinearMap)).clm_comp
              (((continuous_apply (some 0)).comp hc).clm_comp
                (continuous_const (y := g)))).congr fun E => ?_
            have := E.1.finiteDimensional_iSup
            have : FiniteDimensional ℂ (E.1.space (some 0)) :=
              Submodule.finiteDimensional_of_le (le_iSup E.1.space (some 0))
            exact (hproj _ (E.2 (some 0))).symm }

/-- The discrete Γ-space `HZ`, `A ↦ ℤ[A]/ℤ[∗]` (`ReducedFreeAbelianGroup`), `α ↦ α_*`.
See more: Schwede, Symmetric spectra, Example 7.24, the dimension morphism dim : F → HZ.
Catalogue: ht-con-dimension-morphism-of-spaces-dim-f-hz. -/
def intEilenbergMacLane : GammaSpace.{0} :=
  ⟨{ obj A := TopCat.discrete.obj (ReducedFreeAbelianGroup A.obj.point)
     map {A B} α := TopCat.discrete.map (↾fun x => QuotientAddGroup.map
      (AddSubgroup.zmultiples (Finsupp.single A.obj.point (1 : ℤ)))
      (AddSubgroup.zmultiples (Finsupp.single B.obj.point (1 : ℤ)))
      (Finsupp.mapDomain.addMonoidHom α.hom.toFun) (AddSubgroup.zmultiples_le.2
        (AddSubgroup.mem_comap.2 (by rw [Finsupp.mapDomain.addMonoidHom_apply,
          Finsupp.mapDomain_single, α.hom.map_point]; exact AddSubgroup.mem_zmultiples _))) x)
     map_id A := ConcreteCategory.hom_ext _ _ fun (x : ReducedFreeAbelianGroup A.obj.point) => by
      obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective x
      exact congrArg QuotientAddGroup.mk Finsupp.mapDomain_id
     map_comp {A B C} α β := ConcreteCategory.hom_ext _ _
      fun (x : ReducedFreeAbelianGroup A.obj.point) => by
      obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective x
      exact congrArg QuotientAddGroup.mk (Finsupp.mapDomain_comp (f := α.hom.toFun)) },
    ⟨⟨⟨(0 : ReducedFreeAbelianGroup (none : Option (Fin 0)))⟩,
      fun (x : ReducedFreeAbelianGroup (none : Option (Fin 0))) => by
        obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective x
        exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples_iff.2
          ⟨f none, Finsupp.ext fun o => by
            cases o with
            | none => simp only [Finsupp.smul_single, Int.zsmul_eq_mul, mul_one,
                Finsupp.single_eq_same]
            | some i => exact i.elim0⟩)⟩⟩⟩

/-- `dim : F_U → HZ`, `(Vₐ) ↦ Σₐ (dim Vₐ)·a`; `kTheoryDim` is the case `U = ℂ^∞`.
See more: Schwede, Symmetric spectra, Example 7.24, the dimension morphism dim : F → HZ.
Catalogue: ht-con-dimension-morphism-of-spaces-dim-f-hz. -/
def dimension : orthogonalSubspaces U ⟶ intEilenbergMacLane :=
  ObjectProperty.homMk
  { app A := haveI : Finite A.obj.X := A.property
      TopCat.ofHom (Y := TopCat.discrete.obj (ReducedFreeAbelianGroup A.obj.point))
        (ContinuousMap.comp (⟨fun n : A.obj.X → ℕ =>
        (QuotientAddGroup.mk (Finsupp.equivFunOnFinite.symm fun a => (n a : ℤ)) :
          ReducedFreeAbelianGroup A.obj.point), continuous_of_discreteTopology⟩ :
        C(A.obj.X → ℕ, TopCat.discrete.obj (ReducedFreeAbelianGroup A.obj.point)))
      ⟨fun (V : SubspaceTuple U A) a => finrank ℂ (V.space a), continuous_pi fun a => by
        refine continuous_iSup_dom.2 fun W => continuous_coinduced_dom.2 ?_
        have := W.2
        have : CompleteSpace W.1 := FiniteDimensional.complete ℂ _
        let _ : TopologicalSpace {V : SubspaceTuple U A // ∀ a, V.space a ≤ W.1} :=
          .induced (fun E a => E.1.projection a) inferInstance
        have hc : Continuous fun V : {V : SubspaceTuple U A // ∀ a, V.space a ≤ W.1} =>
            fun a => V.1.projection a := continuous_induced_dom
        let tr : (U →L[ℂ] U) → ℂ := fun P =>
          LinearMap.trace ℂ W.1 (W.1.orthogonalProjectionOnto ∘L P ∘L W.1.subtypeL).toLinearMap
        have htr : Continuous tr :=
          (((LinearMap.trace ℂ W.1).comp
            (ContinuousLinearMap.coeLM ℂ)).continuous_of_finiteDimensional).comp
            (continuous_const.clm_comp (continuous_id.clm_comp continuous_const))
        have heq (V : {V : SubspaceTuple U A // ∀ a, V.space a ≤ W.1}) :
            ((finrank ℂ (V.1.space a) : ℕ) : ℝ) = (tr (V.1.projection a)).re := by
          have := V.1.finiteDimensional_iSup
          have : FiniteDimensional ℂ (V.1.space a) :=
            Submodule.finiteDimensional_of_le (le_iSup V.1.space a)
          have : CompleteSpace (V.1.space a) := FiniteDimensional.complete ℂ _
          have hK := V.2 a
          have hproj : LinearMap.IsProj ((V.1.space a).comap W.1.subtype)
              (W.1.orthogonalProjectionOnto ∘L V.1.projection a ∘L W.1.subtypeL).toLinearMap :=
            { map_mem := fun x => by
                show (W.1.starProjection ((V.1.space a).starProjection x) : U) ∈ V.1.space a
                rw [Submodule.starProjection_eq_self_iff.2
                  (hK ((V.1.space a).starProjection_apply_mem x))]
                exact (V.1.space a).starProjection_apply_mem x
              map_id := fun x hx => Subtype.ext (by
                show W.1.starProjection ((V.1.space a).starProjection x) = x
                rw [Submodule.starProjection_eq_self_iff.2 (show (x : U) ∈ V.1.space a from hx),
                  Submodule.starProjection_eq_self_iff.2 x.2]) }
          show _ = (LinearMap.trace ℂ W.1 _).re
          rw [hproj.trace, (Submodule.comapSubtypeEquivOfLe hK).finrank_eq, Complex.natCast_re]
        refine Nat.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.2 ?_
        simp only [Function.comp_def, heq]
        exact Complex.continuous_re.comp (htr.comp ((continuous_apply a).comp hc))⟩)
    naturality A B α := ConcreteCategory.hom_ext _ _ fun (V : SubspaceTuple U A) => by
      classical
      have : Finite A.obj.X := A.property
      have : Finite B.obj.X := B.property
      have : Fintype A.obj.X := Fintype.ofFinite _
      have := V.finiteDimensional_iSup
      have : ∀ a, FiniteDimensional ℂ (V.space a) := fun a =>
        Submodule.finiteDimensional_of_le (le_iSup V.space a)
      have hq : ∀ x y : B.obj.X →₀ ℤ, (∀ b, b ≠ B.obj.point → x b = y b) →
          (QuotientAddGroup.mk x : ReducedFreeAbelianGroup B.obj.point) = QuotientAddGroup.mk y :=
        fun x y h => QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2
          ⟨(-x + y) B.obj.point, Finsupp.ext fun b => by
            by_cases hb : b = B.obj.point
            · subst hb
              simp only [Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply, Pi.neg_apply,
                Finsupp.smul_single, Int.zsmul_eq_mul, mul_one, Finsupp.single_add,
                Finsupp.single_neg, Finsupp.single_eq_same]
            · simp only [Finsupp.coe_add, Finsupp.coe_neg, Pi.add_apply, Pi.neg_apply,
                Finsupp.smul_single, Int.zsmul_eq_mul, mul_one, Finsupp.single_add,
                Finsupp.single_neg, ne_eq, Ne.symm hb, not_false_eq_true,
                Finsupp.single_eq_of_ne', neg_zero, add_zero, h b hb, neg_add_cancel]⟩)
      have add : ∀ s : Finset A.obj.X,
          (finrank ℂ ↥(⨆ a ∈ s, V.space a) : ℤ) = ∑ a ∈ s, (finrank ℂ (V.space a) : ℤ) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty, Int.natCast_eq_zero, Submodule.finrank_eq_zero,
            Finset.notMem_empty, not_false_eq_true, iSup_neg, iSup_bot]
        | @insert a s ha ih =>
          have hd : V.space a ⊓ ⨆ x ∈ s, V.space x = ⊥ := disjoint_iff.1
            (Submodule.IsOrtho.disjoint (Submodule.isOrtho_iSup_right.2 fun x =>
              Submodule.isOrtho_iSup_right.2 fun hx => V.pairwise_isOrtho fun h => ha (h ▸ hx)))
          have h := Submodule.finrank_sup_add_finrank_inf_eq (V.space a) (⨆ x ∈ s, V.space x)
          rw [hd, finrank_bot, add_zero] at h
          rw [Finset.iSup_insert, Finset.sum_insert ha, ← ih, h, Nat.cast_add]
      show (QuotientAddGroup.mk (Finsupp.equivFunOnFinite.symm fun b =>
          (finrank ℂ ((V.map α.hom.toFun : SubspaceTuple U B).space b) : ℤ)) :
            ReducedFreeAbelianGroup B.obj.point) =
        QuotientAddGroup.mk (Finsupp.mapDomain α.hom.toFun
          (Finsupp.equivFunOnFinite.symm fun a => (finrank ℂ (V.space a) : ℤ)))
      refine hq _ _ fun b hb => ?_
      have hs : (V.map α.hom.toFun : SubspaceTuple U B).space b =
          ⨆ a ∈ Finset.univ.filter (α.hom.toFun · = b), V.space a := by
        simp only [OrthogonalConfiguration.map, if_neg hb, iSup_subtype, Finset.mem_filter,
          Finset.mem_univ, true_and]
      simp only [Finsupp.coe_equivFunOnFinite_symm]
      rw [hs, add, Finset.sum_filter,
        Finsupp.equivFunOnFinite_symm_eq_sum, Finsupp.mapDomain_finsetSum, Finsupp.finsetSum_apply]
      exact Finset.sum_congr rfl fun a _ => by
        rw [Finsupp.mapDomain_single, Finsupp.single_apply] }

/-- The dimension morphism `dim : F → HZ` of the K-theory Γ-space.
See more: Schwede, Symmetric spectra, Example 7.24, the dimension morphism dim : F → HZ.
Catalogue: ht-con-dimension-morphism-of-spaces-dim-f-hz. -/
abbrev kTheoryDim : kTheory ⟶ intEilenbergMacLane := dimension _

end GammaSpace
