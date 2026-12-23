import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations.Sanity
import Canon.InfinityCat.AltSlice.Sanity
import Canon.InfinityFoundations.HomotopyEquivalence.Sanity
import Canon.InfinityFoundations.LocalObject
import Canon.Lemmas.FoundationalLemmas.PrL.Components
import Canon.Lemmas.InfinityCat.CatTransfer.WeakEquivalence
import Canon.Lemmas.InfinityCat.CocontinuousFunctors
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.LocalObjects.Precomposition
import Canon.Lemmas.InfinityCat.LocalObjects.UniversalProperty
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.InfinityCat.NerveFibre
import Canon.Lemmas.FurtherNotions.InfinityFoundations.InvertingComposites
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Tests for local objects

In the nerve of a preorder the space of maps into `z` is a point or empty, so `z` is local for
an edge `a ≤ b` exactly when `a ≤ z` implies `b ≤ z`: for the edge `1 ≤ 2` of `0 < 1 < 2` the
objects `0` and `2` are local and `1` is not.  In the nerve of a category an object is local for an
edge exactly when composition with it is a bijection on the morphisms into the object: every object
is local for an isomorphism; an abelian group is local for multiplication by `p` on `ℤ` exactly when
it is uniquely divisible by `p`; in the monoid of self-maps of `ℕ`, composition with the successor
is onto but not one to one, so the object is not local.  In a quasicategory locality is lifting
against all boundaries of simplices, so it sees every homotopy group of the mapping spaces, and
every object is local for an invertible edge.  With a loop in the maps from `1` to `2` and none in
those from `0` to `2`, composition with the edge from `0` to `1` is bijective on components and `2`
is not local.

The functors that preserve colimits and invert a set of edges are a full subcategory, and a functor
lies in it exactly when it does both.  For a small set of edges of a presentable infinity-category
they are, up to equivalence, the composites of a left adjoint of the inclusion of the local objects
with the functors that preserve colimits.  An isomorphism that is no identity counts as inverted;
the successor among the self-maps of `ℕ`, which has an inverse on one side only, does not; and a
functor that preserves only the finite colimits is not one of them.
-/

namespace InfinityCat.LocalObjectSanity

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

section Preorder

variable {P : Type u} [Preorder P]

/-- The source of an edge of the nerve of a preorder. -/
def src (s : (nerve P) _⦋1⦌) : P := nerveEquiv ((nerve P).δ 1 s)

/-- The target of an edge of the nerve of a preorder. -/
def tgt (s : (nerve P) _⦋1⦌) : P := nerveEquiv ((nerve P).δ 0 s)

/-- Both ends of an edge lie under `z` when all its vertices do. -/
theorem forall_vertices_edge_iff (s : (nerve P) _⦋1⦌) (z : P) :
    (∀ k : (Δ[1] : SSet.{u}) _⦋0⦌, nerveEquiv ((SSet.yonedaEquiv.symm s).app _ k) ≤ z) ↔
      src s ≤ z ∧ tgt s ≤ z := by
  have h₀ := SSet.Edge.yonedaEquiv_symm_app_zero (SSet.Edge.mk' s)
  have h₁ := SSet.Edge.yonedaEquiv_symm_app_one (SSet.Edge.mk' s)
  constructor
  · intro h
    exact ⟨(congrArg nerveEquiv h₀).ge.trans (h _), (congrArg nerveEquiv h₁).ge.trans (h _)⟩
  · rintro ⟨hs, ht⟩ k
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective k
    fin_cases i
    · exact (congrArg nerveEquiv h₀).le.trans hs
    · exact (congrArg nerveEquiv h₁).le.trans ht

/-- Composition with `s` starts at the maps out of the source of `s`. -/
theorem δ_one_comp {C : SSet.{u}} (s : C _⦋1⦌) :
    SSet.stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm s = (SSet.const (C.δ 1 s) : Δ[0] ⟶ C) := by
  rw [SSet.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]

/-- In the nerve of a preorder the maps out of `b` into `z` are there when both ends of the edge
lie under `z`, those out of `a` when the source does. -/
theorem nonempty_precomposition_fibres (s : (nerve P) _⦋1⦌) (z : P) :
    (Nonempty ((pullback (altSlice.forget (SSet.yonedaEquiv.symm s))
        (SSet.const (nerveEquiv.symm z) : Δ[0] ⟶ nerve P)) _⦋0⦌) ↔ src s ≤ z ∧ tgt s ≤ z) ∧
      (Nonempty ((pullback (altSlice.forget (SSet.stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm s))
        (SSet.const (nerveEquiv.symm z) : Δ[0] ⟶ nerve P)) _⦋0⦌) ↔ src s ≤ z) := by
  constructor
  · refine (altSlice.nonempty_fibre_iff (SSet.yonedaEquiv.symm s) _).trans ?_
    exact (AltSliceSanity.altSlice_nerve_vertex_iff (SSet.yonedaEquiv.symm s) z).trans
      (forall_vertices_edge_iff s z)
  · rw [δ_one_comp]
    refine (altSlice.nonempty_fibre_iff (SSet.const ((nerve P).δ 1 s) : Δ[0] ⟶ nerve P) _).trans ?_
    refine (AltSliceSanity.altSlice_nerve_vertex_iff
      (SSet.const ((nerve P).δ 1 s) : Δ[0] ⟶ nerve P) z).trans ?_
    constructor
    · intro h
      exact (congrArg nerveEquiv (SSet.InitialVertex.const_app_zero _
        (SSet.stdSimplex.obj₀Equiv.symm 0))).ge.trans (h _)
    · intro h k
      exact (congrArg nerveEquiv (SSet.InitialVertex.const_app_zero _ k)).le.trans h

/-- Composition with `s` is, in the nerve of a preorder, a homotopy equivalence on maps into `z`
exactly when a map from the source of `s` to `z` gives one from its target. -/
theorem precompositionMap_nerve_iff (s : (nerve P) _⦋1⦌) (z : P) :
    InfinityFoundations.IsHomotopyEquivalence
        (precompositionMap s (nerveEquiv.symm z : (nerve P) _⦋0⦌)) ↔
      (src s ≤ z → tgt s ≤ z) := by
  have : ∀ n, Subsingleton ((pullback (altSlice.forget (SSet.yonedaEquiv.symm s))
      (SSet.const (nerveEquiv.symm z) : Δ[0] ⟶ nerve P)).obj n) :=
    fun n => altSlice.subsingleton_fibre _ _ n
  have : ∀ n, Subsingleton ((pullback (altSlice.forget
      (SSet.stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm s))
      (SSet.const (nerveEquiv.symm z) : Δ[0] ⟶ nerve P)).obj n) :=
    fun n => altSlice.subsingleton_fibre _ _ n
  refine (isHomotopyEquivalence_iff_of_subsingleton (precompositionMap s _)).trans ?_
  exact (imp_congr (nonempty_precomposition_fibres s z).2
    (nonempty_precomposition_fibres s z).1).trans
    ⟨fun h ha => (h ha).2, fun h ha => ⟨ha, h ha⟩⟩

/-- Composition with a degenerate edge of the nerve of a preorder is always an equivalence. -/
theorem precompositionMap_degenerate (a : (nerve P) _⦋0⦌) (z : P) :
    InfinityFoundations.IsHomotopyEquivalence
      (precompositionMap ((nerve P).σ 0 a) (nerveEquiv.symm z : (nerve P) _⦋0⦌)) := by
  refine (precompositionMap_nerve_iff _ z).2 fun h => ?_
  exact (congrArg nerveEquiv ((ConcreteCategory.congr_hom
    ((nerve P).δ_comp_σ_self (i := 0)) a).trans
    (ConcreteCategory.congr_hom ((nerve P).δ_comp_σ_succ (i := 0)) a).symm)).le.trans h

/-- Characterisation: in the nerve of a preorder `z` is local for a set of edges exactly when,
for each edge `a ≤ b` in the set, `a ≤ z` implies `b ≤ z`. -/
theorem isLocalObject_nerve_iff (S : Set ((nerve P) _⦋1⦌)) (z : P) :
    IsLocalObject S (nerveEquiv.symm z) ↔ ∀ s ∈ S, src s ≤ z → tgt s ≤ z :=
  forall_congr' fun s => forall_congr' fun _ => precompositionMap_nerve_iff s z

/-- With nothing to invert every object is local. -/
theorem isLocalObject_empty {C : SSet.{u}} (Z : C _⦋0⦌) : IsLocalObject (∅ : Set (C _⦋1⦌)) Z :=
  fun _ h => h.elim

/-- The local subcategory is full on the local objects. -/
theorem mem_localSubcategory_iff {C : SSet.{u}} (S : Set (C _⦋1⦌)) (Z : C _⦋0⦌) :
    Z ∈ (localSubcategory S).obj (op ⦋0⦌) ↔ IsLocalObject S Z :=
  vertex_mem_fullSubcomplex_iff Z

/-- A simplex lies in the local subcategory exactly when all its vertices are local. -/
theorem mem_localSubcategory_simplex_iff {C : SSet.{u}} (S : Set (C _⦋1⦌))
    {n : SimplexCategoryᵒᵖ} (x : C.obj n) :
    x ∈ (localSubcategory S).obj n ↔
      ∀ v : ⦋0⦌ ⟶ n.unop, IsLocalObject S (C.map v.op x) :=
  mem_fullSubcomplex_iff x

end Preorder

section Category

variable {D : Type (max u w)} [Category.{w} D]

/-- In the nerve of a category, composition with an edge is injective on the morphisms into a
local object. -/
theorem injective_comp_of_isLocalObject (s : (nerve D) _⦋1⦌) (z : D)
    (h : IsLocalObject {s} (nerveEquiv.symm z)) :
    Function.Injective fun g : s.obj 1 ⟶ z => s.hom ≫ g := by
  intro g g' hg
  obtain ⟨x, hx⟩ := altSlice.exists_vertex_fibre_edge s g
  obtain ⟨x', hx'⟩ := altSlice.exists_vertex_fibre_edge s g'
  have e : x = x' := by
    refine injective_app_zero_of_isHomotopyEquivalence (altSlice.δ_one_eq_δ_zero_of_fibre _ _)
      (h s rfl) ?_
    refine altSlice.fibre_ext (altSlice.vertex_ext ?_ fun k => ?_)
    · have hv : ∀ w, (altSlice.forget (SSet.stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm s)).app _
          ((pullback.fst (altSlice.forget (SSet.stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm s))
            (SSet.const (nerveEquiv.symm z) : Δ[0] ⟶ nerve D)).app (op ⦋0⦌) w) =
          nerveEquiv.symm z := fun w =>
        (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition.trans
          (SSet.comp_const _ _)) (op ⦋0⦌)) w).trans (const_app_zero _ w)
      exact (hv _).trans (hv _).symm
    · have hp : ∀ x, (pullback.fst _ _ : _ ⟶ altSlice _).app _
          ((precompositionMap s (nerveEquiv.symm z)).app _ x) =
          (altSlice.precompOf (SSet.stdSimplex.δ 1) rfl).app _
            ((pullback.fst _ _ : _ ⟶ altSlice (SSet.yonedaEquiv.symm s)).app (op ⦋0⦌) x) :=
        fun x => ConcreteCategory.congr_hom (NatTrans.congr_app
          (pullback.lift_fst _ _ _ : precompositionMap s (nerveEquiv.symm z) ≫ pullback.fst _ _ =
            pullback.fst _ _ ≫ altSlice.precompOf (SSet.stdSimplex.δ 1) rfl) _) x
      rw [hp, hp, altSlice.legEdge_precompOf, altSlice.legEdge_precompOf, hx, hx']
      have hk : (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{max u w}) ⟶ Δ[1]).app _ k =
          SSet.stdSimplex.obj₀Equiv.symm 0 := by
        rw [SSet.stdSimplex.δ_one_eq_const, const_app_zero]
      rw [hk]
      exact congrArg ComposableArrows.mk₁ hg
  have h₁ := congrArg (fun x => altSlice.legEdge ((pullback.fst _ _ : _ ⟶ altSlice _).app _ x)
    (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))) e
  have h₂ : s.map (𝟙 _) ≫ g = s.map (𝟙 _) ≫ g' :=
    mk₁_injective ((hx _).symm.trans (h₁.trans (hx' _)))
  rwa [s.map_id, Category.id_comp, Category.id_comp] at h₂

/-- The fibres of the slices in the nerve of a category are discrete, so a map out of one into
another that is bijective on vertices is a homotopy equivalence, and conversely. -/
theorem isHomotopyEquivalence_iff_bijective_zero {K L : SSet.{max u w}} {p : K ⟶ nerve D}
    {q : L ⟶ nerve D} {Z : (nerve D) _⦋0⦌}
    (f : pullback (altSlice.forget p) (SSet.const Z : Δ[0] ⟶ nerve D) ⟶
      pullback (altSlice.forget q) (SSet.const Z : Δ[0] ⟶ nerve D)) :
    InfinityFoundations.IsHomotopyEquivalence f ↔ Function.Bijective (f.app (op ⦋0⦌)) := by
  constructor
  · intro hf
    refine ⟨injective_app_zero_of_isHomotopyEquivalence
      (altSlice.δ_one_eq_δ_zero_of_fibre _ _) hf, fun b => ?_⟩
    obtain ⟨g, -, ⟨H⟩⟩ := hf
    refine ⟨g.app _ b, ?_⟩
    have h₀ : (g ≫ f).app _ b = (SSet.ι₀ ≫ H.h).app _ b := by rw [SSet.Homotopy.h₀]
    have h₁ : (𝟙 (pullback (altSlice.forget q) (SSet.const Z : Δ[0] ⟶ nerve D)) :
        _ ⟶ pullback (altSlice.forget q) (SSet.const Z : Δ[0] ⟶ nerve D)).app _ b =
      (SSet.ι₁ ≫ H.h).app _ b := by rw [SSet.Homotopy.h₁]
    exact h₀.trans ((homotopyEdge H.h b).src_eq.symm.trans
      ((altSlice.δ_one_eq_δ_zero_of_fibre _ _ _).trans ((homotopyEdge H.h b).tgt_eq.trans h₁.symm)))
  · intro hf
    have key : ∀ {M : SSet.{max u w}} (r : M ⟶ nerve D) (n : SimplexCategoryᵒᵖ)
        (x y : (pullback (altSlice.forget r) (SSet.const Z : Δ[0] ⟶ nerve D)).obj n),
        (pullback (altSlice.forget r) (SSet.const Z : Δ[0] ⟶ nerve D)).map
            (SimplexCategory.const ⦋0⦌ n.unop 0).op x =
          (pullback (altSlice.forget r) (SSet.const Z : Δ[0] ⟶ nerve D)).map
            (SimplexCategory.const ⦋0⦌ n.unop 0).op y → x = y := by
      intro M r n x y hxy
      obtain ⟨n⟩ := n
      induction n using SimplexCategory.rec with | _ n => ?_
      let π : pullback (altSlice.forget r) (SSet.const Z : Δ[0] ⟶ nerve D) ⟶ altSlice r :=
        pullback.fst _ _
      refine altSlice.fibre_ext
        ((altSlice.isDiscreteLeftFibration_proj_nerve r).eq_of_app_eq ?_ ?_)
      · have hz := fun z => ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
          (f := altSlice.forget r) (g := (SSet.const Z : Δ[0] ⟶ nerve D))) (op ⦋n⦌)) z
        refine (hz x).trans (Eq.trans ?_ (hz y).symm)
        rw [NatTrans.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
        exact congrArg _ (SSet.yonedaEquiv.symm.injective
          (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
      · exact (NatTrans.naturality_apply π _ x).symm.trans
          ((congrArg (π.app _) hxy).trans (NatTrans.naturality_apply π _ y))
    have : IsIso f := by
      have : ∀ n, IsIso (f.app n) := fun n => by
        rw [isIso_iff_bijective]
        refine ⟨fun x y h => key _ n x y (hf.1 ?_), fun b => ?_⟩
        · rw [NatTrans.naturality_apply, NatTrans.naturality_apply, h]
        · obtain ⟨a, ha⟩ := hf.2
            ((pullback (altSlice.forget q) (SSet.const Z : Δ[0] ⟶ nerve D)).map
              (SimplexCategory.const ⦋0⦌ n.unop 0).op b)
          refine ⟨(pullback (altSlice.forget p) (SSet.const Z : Δ[0] ⟶ nerve D)).map
            (SimplexCategory.const n.unop ⦋0⦌ 0).op a, key _ n _ _ ?_⟩
          rw [← NatTrans.naturality_apply, ← Functor.map_comp_apply, ← op_comp,
            show SimplexCategory.const ⦋0⦌ n.unop 0 ≫ SimplexCategory.const n.unop ⦋0⦌ 0 = 𝟙 _ from
              Subsingleton.elim _ _, op_id]
          exact (congrArg (f.app _)
            (ConcreteCategory.congr_hom
            ((pullback (altSlice.forget p) (SSet.const Z : Δ[0] ⟶ nerve D)).map_id (op ⦋0⦌))
            a)).trans ha
      exact NatIso.isIso_of_isIso_app f
    exact InfinityFoundations.HomotopyEquivalenceSanity.of_iso (asIso f)

/-- In the nerve of a category the object `z` is local for an edge `a ⟶ b` exactly when
composition with it is a bijection from the morphisms `b ⟶ z` to the morphisms `a ⟶ z`. -/
theorem isLocalObject_singleton_nerve_iff (s : (nerve D) _⦋1⦌) (z : D) :
    IsLocalObject {s} (nerveEquiv.symm z) ↔
      Function.Bijective fun g : s.obj 1 ⟶ z => s.hom ≫ g := by
  let k₀ : (Δ[0] : SSet.{max u w}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  have hapex : ∀ {M : SSet.{max u w}} (r : M ⟶ nerve D)
      (x : (pullback (altSlice.forget r) (SSet.const (nerveEquiv.symm z) : Δ[0] ⟶ nerve D)) _⦋0⦌),
      (altSlice.forget r).app _ ((pullback.fst (altSlice.forget r)
        (SSet.const (nerveEquiv.symm z) : Δ[0] ⟶ nerve D)).app (op ⦋0⦌) x) = nerveEquiv.symm z :=
    fun r x => (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition.trans
      (SSet.comp_const _ _)) (op ⦋0⦌)) x).trans (const_app_zero _ x)
  have hδ : ∀ k : (Δ[0] : SSet.{max u w}) _⦋0⦌,
      (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{max u w}) ⟶ Δ[1]).app _ k =
        SSet.stdSimplex.obj₀Equiv.symm 0 := fun k => by
    rw [SSet.stdSimplex.δ_one_eq_const, const_app_zero]
  have hf : ∀ x k, altSlice.legEdge ((pullback.fst _ _ : _ ⟶ altSlice _).app _
        ((precompositionMap s (nerveEquiv.symm z)).app _ x)) k =
      altSlice.legEdge ((pullback.fst _ _ : _ ⟶ altSlice (SSet.yonedaEquiv.symm s)).app (op ⦋0⦌) x)
        (SSet.stdSimplex.obj₀Equiv.symm 0) := fun x k => by
    have hp : (pullback.fst _ _ : _ ⟶ altSlice _).app _
          ((precompositionMap s (nerveEquiv.symm z)).app _ x) =
        (altSlice.precompOf (SSet.stdSimplex.δ 1) rfl).app _
          ((pullback.fst _ _ : _ ⟶ altSlice (SSet.yonedaEquiv.symm s)).app (op ⦋0⦌) x) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.lift_fst _ _ _ : precompositionMap s (nerveEquiv.symm z) ≫ pullback.fst _ _ =
          pullback.fst _ _ ≫ altSlice.precompOf (SSet.stdSimplex.δ 1) rfl) _) x
    rw [hp, altSlice.legEdge_precompOf, hδ]
  -- a vertex over the edge is a morphism out of its target
  have hx : ∀ x : (pullback (altSlice.forget (SSet.yonedaEquiv.symm s))
        (SSet.const (nerveEquiv.symm z) : Δ[0] ⟶ nerve D)) _⦋0⦌,
      ∃ g : s.obj 1 ⟶ z, altSlice.legEdge ((pullback.fst _ _ : _ ⟶ altSlice _).app _ x)
          (SSet.stdSimplex.obj₀Equiv.symm 0) = ComposableArrows.mk₁ (s.hom ≫ g) ∧
        altSlice.legEdge ((pullback.fst _ _ : _ ⟶ altSlice _).app _ x)
          (SSet.stdSimplex.obj₀Equiv.symm 1) = ComposableArrows.mk₁ g := fun x => by
    obtain ⟨a, α, ha, hα⟩ := altSlice.exists_legs ((pullback.fst _ _ : _ ⟶ altSlice _).app _ x)
    obtain rfl : a = z :=
      nerveEquiv.symm.injective (ha.symm.trans (hapex _ x))
    have h := altSlice.legs_comp _ ha hα
      (SSet.Edge.mk (x₀ := SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))
        (x₁ := SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))
        (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{max u w})))
        (SSet.stdSimplex.obj₀Equiv.injective (by simp only [Equiv.apply_symm_apply]; rfl))
        (SSet.stdSimplex.obj₀Equiv.injective (by simp only [Equiv.apply_symm_apply]; rfl)))
    refine ⟨α (SSet.stdSimplex.obj₀Equiv.symm 1), (hα _).trans (congrArg ComposableArrows.mk₁ ?_),
      hα _⟩
    refine h.symm.trans (congrArg (fun f => f ≫ α (SSet.stdSimplex.obj₀Equiv.symm 1)) ?_)
    exact mk₁_injective ((mk₁_homEquiv_map _ _).trans
      ((Equiv.apply_symm_apply SSet.yonedaEquiv s).trans (ComposableArrows.mk₁_hom s).symm))
  -- a vertex over the source is a morphism out of it
  have hy : ∀ y : (pullback (altSlice.forget (SSet.stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm s))
        (SSet.const (nerveEquiv.symm z) : Δ[0] ⟶ nerve D)) _⦋0⦌,
      ∃ h : s.obj 0 ⟶ z, altSlice.legEdge ((pullback.fst _ _ : _ ⟶ altSlice _).app _ y) k₀ =
        ComposableArrows.mk₁ h := fun y => by
    obtain ⟨a, α, ha, hα⟩ := altSlice.exists_legs ((pullback.fst _ _ : _ ⟶ altSlice _).app _ y)
    obtain rfl : a = z :=
      nerveEquiv.symm.injective (ha.symm.trans (hapex _ y))
    exact ⟨α k₀, hα k₀⟩
  refine ⟨fun h => ⟨injective_comp_of_isLocalObject s z h, fun φ => ?_⟩, fun h t ht => ?_⟩
  · obtain ⟨y, hy'⟩ := altSlice.exists_vertex_fibre
      (p := SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm s) z
      (fun k => eqToHom (congrArg (fun v => nerveEquiv ((SSet.yonedaEquiv.symm s).app _ v))
        (hδ k)) ≫ φ)
      (fun {k k'} e => by
        obtain rfl : k = k' :=
          SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
        rw [show e = SSet.Edge.id k from SSet.Edge.ext (SSet.yonedaEquiv.symm.injective
          (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)), SSet.Edge.map_id]
        exact (congrArg (· ≫ _) (nerve.homEquiv_id _)).trans (Category.id_comp _))
    obtain ⟨x, hx'⟩ := ((isHomotopyEquivalence_iff_bijective_zero _).1 (h s rfl)).2 y
    obtain ⟨g, hg, -⟩ := hx x
    refine ⟨g, mk₁_injective (hg.symm.trans ((hf x k₀).symm.trans ?_))⟩
    rw [hx', hy']
    exact congrArg ComposableArrows.mk₁ (Category.id_comp φ)
  · obtain rfl : t = s := ht
    refine (isHomotopyEquivalence_iff_bijective_zero _).2 ⟨fun x x' hxx => ?_, fun y => ?_⟩
    · refine altSlice.fibre_ext (altSlice.vertex_ext ((hapex _ x).trans (hapex _ x').symm)
        fun k => ?_)
      obtain ⟨g, hg, hg₁⟩ := hx x
      obtain ⟨g', hg', hg₁'⟩ := hx x'
      have hgg : g = g' := h.1 (mk₁_injective (hg.symm.trans (((hf x k₀).symm.trans
        (congrArg (fun w => altSlice.legEdge ((pullback.fst _ _ : _ ⟶ altSlice _).app _ w) k₀)
          hxx)).trans ((hf x' k₀).trans hg'))))
      obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective k
      fin_cases i
      · exact hg.trans ((congrArg (fun g => ComposableArrows.mk₁ (t.hom ≫ g)) hgg).trans hg'.symm)
      · exact hg₁.trans ((congrArg ComposableArrows.mk₁ hgg).trans hg₁'.symm)
    · obtain ⟨φ, hφ⟩ := hy y
      obtain ⟨g, hg⟩ := h.2 φ
      obtain ⟨x, hx'⟩ := altSlice.exists_vertex_fibre_edge t g
      refine ⟨x, altSlice.fibre_ext
        (altSlice.vertex_ext ((hapex _ _).trans (hapex _ y).symm) fun k => ?_)⟩
      rw [hf, hx', show k = k₀ from SSet.stdSimplex.obj₀Equiv.injective
        (Subsingleton.elim (α := Fin 1) _ _), hφ]
      exact congrArg ComposableArrows.mk₁ hg

/-- Example: every object is local for an isomorphism. -/
theorem isLocalObject_singleton_of_isIso (s : (nerve D) _⦋1⦌) [IsIso s.hom] (z : D) :
    IsLocalObject {s} (nerveEquiv.symm z) :=
  (isLocalObject_singleton_nerve_iff s z).2
    ⟨fun _ _ h => (cancel_epi s.hom).1 h, fun φ => ⟨inv s.hom ≫ φ, IsIso.hom_inv_id_assoc _ φ⟩⟩

end Category

/-- Example of localisation: among the abelian groups the local objects for multiplication by an
integer `p` on `ℤ` are the groups in which multiplication by `p` is a bijection, the uniquely
`p`-divisible ones when `p` is a prime. -/
theorem isLocalObject_multiplication_iff (p : ℤ) (M : AddCommGrpCat.{0}) :
    IsLocalObject
        {(nerve.edgeMk (AddCommGrpCat.ofHom (p • AddMonoidHom.id ℤ) :
          AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ)).edge}
        (nerveEquiv.symm M) ↔
      Function.Bijective fun m : M => p • m := by
  refine (isLocalObject_singleton_nerve_iff.{0, 1} _ M).trans ?_
  let e : (AddCommGrpCat.of ℤ ⟶ M) ≃ M :=
    { toFun := fun g => g.hom 1
      invFun := fun m => AddCommGrpCat.ofHom (zmultiplesHom M m)
      left_inv := fun g => AddCommGrpCat.hom_ext (AddMonoidHom.ext_int (one_zsmul _))
      right_inv := fun m => one_zsmul m }
  have key : (fun m : M => p • m) = e ∘
      (fun g : AddCommGrpCat.of ℤ ⟶ M => AddCommGrpCat.ofHom (p • AddMonoidHom.id ℤ) ≫ g) ∘
        e.symm := funext fun m => by
    change p • m = zmultiplesHom M m ((p • AddMonoidHom.id ℤ) 1)
    simp
  rw [key, e.bijective.of_comp_iff', Function.Bijective.of_comp_iff _ e.symm.bijective]
  rfl

/-- Non-example: in the monoid of self-maps of `ℕ`, composition with the successor is onto and
not one to one, so the object is not local. -/
theorem not_isLocalObject_succ :
    ¬ IsLocalObject
      {(nerve.edgeMk (x := SingleObj.star (Function.End ℕ)) (y := SingleObj.star _)
        (Nat.succ : Function.End ℕ)).edge}
      (nerveEquiv.symm (SingleObj.star (Function.End ℕ))) := fun h => by
  have := injective_comp_of_isLocalObject _ _ h (a₁ := (id : Function.End ℕ))
    (a₂ := (fun n => max n 1 : Function.End ℕ)) (funext fun n =>
      (max_eq_left (Nat.succ_le_succ n.zero_le)).symm)
  exact absurd (congrFun this 0) (by decide)

/-- The edge `1 ≤ 2` of the chain `0 < 1 < 2`. -/
def chainEdge : (nerve (Fin 3)) _⦋1⦌ :=
  (nerve.edgeMk (homOfLE (by decide : (1 : Fin 3) ≤ 2))).edge

/-- Example and non-example: for the edge `1 ≤ 2` of `0 < 1 < 2` the objects `0` and `2` are local
and `1` is not; the local subcategory has exactly the first two. -/
theorem isLocalObject_chain :
    IsLocalObject {chainEdge} (nerveEquiv.symm (0 : Fin 3)) ∧
      ¬ IsLocalObject {chainEdge} (nerveEquiv.symm (1 : Fin 3)) ∧
      nerveEquiv.symm (2 : Fin 3) ∈ (localSubcategory {chainEdge}).obj (op ⦋0⦌) := by
  have hs : src chainEdge = 1 ∧ tgt chainEdge = 2 := ⟨rfl, rfl⟩
  have key : ∀ z : Fin 3, IsLocalObject {chainEdge} (nerveEquiv.symm z) ↔
      ((1 : Fin 3) ≤ z → (2 : Fin 3) ≤ z) := fun z => by
    refine (isLocalObject_nerve_iff _ z).trans ?_
    simp only [Set.mem_singleton_iff, forall_eq, hs.1, hs.2]
  refine ⟨(key 0).2 (by decide), fun h => absurd ((key 1).1 h) (by decide), ?_⟩
  exact (mem_localSubcategory_iff (C := nerve (Fin 3)) {chainEdge} _).2 ((key 2).2 (by decide))

/-- The local subcategory is full: the edge `0 ≤ 2` between two local objects lies in it, although
neither end generates it, and the edge `0 ≤ 1` to an object that is not local does not. -/
theorem localSubcategory_chain_edges :
    (nerve.edgeMk (homOfLE (by decide : (0 : Fin 3) ≤ 2))).edge ∈
        (localSubcategory {chainEdge}).obj (op ⦋1⦌) ∧
      (nerve.edgeMk (homOfLE (by decide : (0 : Fin 3) ≤ 1))).edge ∉
        (localSubcategory {chainEdge}).obj (op ⦋1⦌) := by
  obtain ⟨h0, h1, h2⟩ := isLocalObject_chain
  have h2' := (mem_localSubcategory_iff (C := nerve (Fin 3)) {chainEdge} _).1 h2
  refine ⟨(mem_localSubcategory_simplex_iff _ _).2 fun v => ?_, fun h => h1 ?_⟩
  · obtain ⟨i, rfl⟩ := SimplexCategory.exists_eq_const_of_zero v
    fin_cases i
    · exact (congrArg (IsLocalObject {chainEdge})
        (nerveEquiv.injective (show (0 : Fin 3) = 0 from rfl))).mpr h0
    · exact (congrArg (IsLocalObject {chainEdge})
        (nerveEquiv.injective (show (2 : Fin 3) = 2 from rfl))).mpr h2'
  · exact (congrArg (IsLocalObject {chainEdge}) (nerveEquiv.injective
      (show (1 : Fin 3) = 1 from rfl))).mp
        ((mem_localSubcategory_simplex_iff _ _).1 h (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))

section Quasicategory

open HomotopicalAlgebra

variable {C : SSet.{u}} [SSet.Quasicategory C]

/-- In a quasicategory an object is local exactly when composition with each edge lifts against
all boundaries of simplices: it is a bijection in every degree of homotopy. -/
theorem isLocalObject_iff_hasLiftingProperty_boundary (S : Set (C _⦋1⦌)) (z : C _⦋0⦌) :
    IsLocalObject S z ↔ ∀ s ∈ S, ∀ n : ℕ,
      HasLiftingProperty (SSet.boundary n : (SSet.stdSimplex.obj ⦋n⦌ : SSet.{u}).Subcomplex).ι
        (precompositionMap s z) := by
  refine forall₂_congr fun s _ => ?_
  have e : precompositionMap s z = sliceOver.restrict (SSet.const z : Δ[0] ⟶ C)
      (SSet.stdSimplex.δ 1) (q := SSet.yonedaEquiv.symm s) rfl := by
    apply pullback.hom_ext <;> simp [precompositionMap, sliceOver.restrict]
  rw [e]
  exact isHomotopyEquivalence_restrict_iff _ _ _

/-- In a quasicategory every object is local for an invertible edge: composition with it is
bijective on the homotopy classes of maps of every simplicial set into the mapping spaces. -/
theorem isLocalObject_singleton_of_isInvertibleEdge {a b : C _⦋0⦌} (f : SSet.Edge a b)
    (hf : IsInvertibleEdge f) (z : C _⦋0⦌) : IsLocalObject {f.edge} z := by
  rw [isLocalObject_iff_isOrth]
  rintro s (rfl : s = f.edge)
  refine (isOrth_iff_bijective_constCls f z).2 fun M => ?_
  obtain ⟨g, l, ⟨hg⟩, ⟨hl⟩⟩ := hf
  have h₁ : constCls M f ≫ constCls M g = 𝟙 _ := (constCls_comp hg).trans (constCls_id M a)
  have h₂ : constCls M l ≫ constCls M f = 𝟙 _ := (constCls_comp hl).trans (constCls_id M b)
  refine ⟨fun m m' h => ?_, fun w => ⟨constCls M g ≫ w, ?_⟩⟩
  · simpa only [← Category.assoc, h₂, Category.id_comp] using congrArg (constCls M l ≫ ·) h
  · change constCls M f ≫ constCls M g ≫ w = w
    rw [← Category.assoc, h₁, Category.id_comp]

end Quasicategory

noncomputable section Loop

/-- Two of the labels are `1` and some label is `2`. -/
abbrev IsMasked {n : ℕ} (σ : Fin (n + 1) → Fin 3) (i j : Fin (n + 1)) : Prop :=
  σ i = 1 ∧ σ j = 1 ∧ ∃ k, σ k = 2

/-- A chain of labels with a cocycle on the pairs of masked vertices. -/
def LoopSimplex (n : ℕ) : Type :=
  { p : (Fin (n + 1) →o Fin 3) × (Fin (n + 1) → Fin (n + 1) → ZMod 2) //
    (∀ i j, ¬ IsMasked p.1 i j → p.2 i j = 0) ∧
    ∀ i j k, p.1 i = 1 → p.1 j = 1 → p.1 k = 1 → p.2 i k = p.2 i j + p.2 j k }

/-- Restriction along a map of linearly ordered sets. -/
def LoopSimplex.restrict {n m : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (p : LoopSimplex n) :
    LoopSimplex m :=
  ⟨⟨p.1.1.comp f, fun i j => if ∃ k, p.1.1 (f k) = 2 then p.1.2 (f i) (f j) else 0⟩, by
    obtain ⟨⟨σ, c⟩, h, h'⟩ := p
    refine ⟨fun i j hij => ?_, fun i j k hi hj hk => ?_⟩
    · dsimp only at *
      split_ifs with hz
      · exact h _ _ fun hp => hij ⟨hp.1, hp.2.1, hz⟩
      · rfl
    · dsimp only at *
      split_ifs
      · exact h' _ _ _ hi hj hk
      · simp⟩

/-- Three objects `0, 1, 2` with one map from `0` to each of the others and a space with one
vertex and a loop as maps from `1` to `2`: a simplex is a chain of objects with a cocycle on the
pairs of its vertices over `1`, which vanishes when none lies over `2`. -/
def loopCategory : SSet.{0} where
  obj n := LoopSimplex n.unop.len
  map φ := ↾LoopSimplex.restrict φ.unop.toOrderHom
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    refine Subtype.ext (Prod.ext rfl (funext fun i => funext fun j => ?_))
    change (if ∃ k, p.1.1 k = 2 then p.1.2 i j else 0) = p.1.2 i j
    split_ifs with hz
    · rfl
    · exact (p.2.1 i j fun hp => hz hp.2.2).symm
  map_comp φ ψ := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    refine Subtype.ext (Prod.ext rfl (funext fun i => funext fun j => ?_))
    change (if ∃ k, p.1.1 (φ.unop.toOrderHom (ψ.unop.toOrderHom k)) = 2 then
        p.1.2 (φ.unop.toOrderHom (ψ.unop.toOrderHom i)) (φ.unop.toOrderHom (ψ.unop.toOrderHom j))
      else 0) =
      if ∃ k, p.1.1 (φ.unop.toOrderHom (ψ.unop.toOrderHom k)) = 2 then
        (if ∃ k, p.1.1 (φ.unop.toOrderHom k) = 2 then
          p.1.2 (φ.unop.toOrderHom (ψ.unop.toOrderHom i))
            (φ.unop.toOrderHom (ψ.unop.toOrderHom j)) else 0) else 0
    split_ifs with h₁ h₂
    · rfl
    · exact absurd ⟨_, h₁.choose_spec⟩ h₂
    · rfl

/-- The objects of the vertices of a simplex. -/
def labels {n : SimplexCategoryᵒᵖ} (q : loopCategory.obj n) : Fin (n.unop.len + 1) →o Fin 3 :=
  Subtype.val (show LoopSimplex n.unop.len from q) |>.1

/-- The cocycle of a simplex. -/
def cocycle {n : SimplexCategoryᵒᵖ} (q : loopCategory.obj n) :
    Fin (n.unop.len + 1) → Fin (n.unop.len + 1) → ZMod 2 :=
  Subtype.val (show LoopSimplex n.unop.len from q) |>.2

/-- Simplices agree when labels and cocycles do. -/
theorem loopSimplex_ext {n : SimplexCategoryᵒᵖ} {p q : loopCategory.obj n}
    (h : labels p = labels q) (h' : cocycle p = cocycle q) : p = q :=
  Subtype.ext (Prod.ext h h')

/-- The cocycle vanishes on pairs that are not masked. -/
theorem cocycle_of_not {n : SimplexCategoryᵒᵖ} (q : loopCategory.obj n) {i j : Fin (n.unop.len + 1)}
    (h : ¬ IsMasked (labels q) i j) : cocycle q i j = 0 :=
  (show LoopSimplex n.unop.len from q).2.1 i j h

/-- The cocycle condition. -/
theorem cocycle_add {n : SimplexCategoryᵒᵖ} (q : loopCategory.obj n) {i j k : Fin (n.unop.len + 1)}
    (hi : labels q i = 1) (hj : labels q j = 1) (hk : labels q k = 1) :
    cocycle q i k = cocycle q i j + cocycle q j k :=
  (show LoopSimplex n.unop.len from q).2.2 i j k hi hj hk

/-- The edge from `0` to `1`. -/
def loopEdge : loopCategory _⦋1⦌ :=
  show LoopSimplex 1 from ⟨⟨⟨![0, 1], fun i j h => by fin_cases i <;> fin_cases j <;> simp_all⟩, 0⟩,
    fun _ _ _ => rfl, fun _ _ _ _ _ _ => (add_zero 0).symm⟩

/-- The object `2`. -/
def loopTop : loopCategory _⦋0⦌ :=
  show LoopSimplex 0 from ⟨⟨⟨fun _ => 2, fun _ _ _ => le_rfl⟩, 0⟩, fun _ _ _ => rfl,
    fun _ _ _ _ _ _ => (add_zero 0).symm⟩

variable {K : SSet.{0}}

/-- A map into `loopCategory` carries faces to restrictions. -/
theorem cocycle_map (G : K ⟶ loopCategory) {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) (t : K _⦋m⦌)
    (hz : ∃ k, (labels (G.app _ t)) (f.toOrderHom k) = 2) (i j : Fin (n + 1)) :
    (cocycle (G.app _ (K.map f.op t))) i j = (cocycle (G.app _ t))
      (f.toOrderHom i) (f.toOrderHom j) := by
  rw [NatTrans.naturality_apply]
  exact if_pos hz

/-- A map into `loopCategory` restricts labels. -/
theorem labels_app_map (G : K ⟶ loopCategory) {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌) (t : K _⦋m⦌)
    (i : Fin (n + 1)) :
    labels (G.app _ (K.map f.op t)) i = labels (G.app _ t) (f.toOrderHom i) := by
  rw [NatTrans.naturality_apply]
  rfl

/-- The label of a vertex. -/
theorem label_map (G : K ⟶ loopCategory) {n : SimplexCategoryᵒᵖ} (t : K.obj n)
    (i : Fin (n.unop.len + 1)) :
    (labels (G.app _ t)) i =
      (labels (G.app _ (K.map (SimplexCategory.const ⦋0⦌ n.unop i).op t))) 0 := by
  rw [NatTrans.naturality_apply]
  rfl

variable {L : SSet.{0}} {p : L ⟶ loopCategory}

/-- The cylinder of a simplex of a fibre. -/
abbrev cyl {n : SimplexCategoryᵒᵖ}
    (x : (pullback (altSlice.forget p) (SSet.const loopTop : Δ[0] ⟶ loopCategory)).obj n) :
    (L ⊗ SSet.stdSimplex.obj n.unop) ⊗ Δ[1] ⟶ loopCategory :=
  ((pullback.fst (altSlice.forget p) (SSet.const loopTop : Δ[0] ⟶ loopCategory)).app n x).1.1

/-- A cylinder ends at `2`. -/
theorem cyl_one {n : SimplexCategoryᵒᵖ}
    (x : (pullback (altSlice.forget p) (SSet.const loopTop : Δ[0] ⟶ loopCategory)).obj n) :
    SSet.ι₁ ≫ cyl x = SSet.const loopTop := by
  rw [((pullback.fst (altSlice.forget p) (SSet.const loopTop : Δ[0] ⟶ loopCategory)).app n x).2.2]
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := altSlice.forget p) (g := (SSet.const loopTop : Δ[0] ⟶ loopCategory))) n) x
  have h' : SSet.yonedaEquiv
      ((pullback.fst (altSlice.forget p) (SSet.const loopTop : Δ[0] ⟶ loopCategory)).app n x).1.2 =
        SSet.yonedaEquiv (SSet.const loopTop) := h.trans (by rfl)
  rw [SSet.yonedaEquiv.injective h', SSet.comp_const]

/-- A cylinder starts at the diagram. -/
theorem cyl_zero {n : SimplexCategoryᵒᵖ}
    (x : (pullback (altSlice.forget p) (SSet.const loopTop : Δ[0] ⟶ loopCategory)).obj n) :
    SSet.ι₀ ≫ cyl x = fst _ _ ≫ p :=
  ((pullback.fst (altSlice.forget p) (SSet.const loopTop : Δ[0] ⟶ loopCategory)).app n x).2.1

/-- A simplex of a fibre is its cylinder. -/
theorem ext_of_cyl {n : SimplexCategoryᵒᵖ}
    {x y : (pullback (altSlice.forget p) (SSet.const loopTop : Δ[0] ⟶ loopCategory)).obj n}
    (h : cyl x = cyl y) : x = y := by
  refine altSlice.fibre_ext (Subtype.ext (Prod.ext h ?_))
  have hh : ∀ x : (pullback (altSlice.forget p) (SSet.const loopTop : Δ[0] ⟶ loopCategory)).obj n,
      SSet.yonedaEquiv
      ((pullback.fst (altSlice.forget p) (SSet.const loopTop : Δ[0] ⟶ loopCategory)).app n x).1.2 =
        SSet.yonedaEquiv (SSet.const loopTop) := fun x =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := altSlice.forget p) (g := (SSet.const loopTop : Δ[0] ⟶ loopCategory))) n) x).trans
      (by rfl)
  exact SSet.yonedaEquiv.injective ((hh x).trans (hh y).symm)

/-- The label of a vertex of a cylinder: `2` at the end `1`, that of `p` at the end `0`. -/
theorem label_cyl {n : SimplexCategoryᵒᵖ}
    (x : (pullback (altSlice.forget p) (SSet.const loopTop : Δ[0] ⟶ loopCategory)).obj n)
    {m : SimplexCategoryᵒᵖ} (t : ((L ⊗ SSet.stdSimplex.obj n.unop) ⊗ Δ[1]).obj m)
    (i : Fin (m.unop.len + 1)) :
    (labels ((cyl x).app _ t)) i =
      if SSet.stdSimplex.asOrderHom t.2 i = 1 then 2 else (labels (p.app m t.1.1)) i := by
  rw [label_map, label_map p]
  obtain ⟨⟨a, b⟩, e⟩ := t
  let v := SimplexCategory.const ⦋0⦌ m.unop i
  have he : SSet.stdSimplex.asOrderHom ((Δ[1] : SSet.{0}).map v.op e) 0 =
      SSet.stdSimplex.asOrderHom e i := rfl
  split_ifs with h
  · have : ((Δ[1] : SSet.{0}).map v.op e) = SSet.stdSimplex.obj₀Equiv.symm 1 :=
      SSet.stdSimplex.obj₀Equiv.injective ((he.trans h).trans (Equiv.apply_symm_apply _ _).symm)
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (cyl_one x) (op ⦋0⦌))
      ((L.map v.op a, (SSet.stdSimplex.obj n.unop).map v.op b) :
        (L ⊗ SSet.stdSimplex.obj n.unop) _⦋0⦌)
    change labels ((cyl x).app _ ((L.map v.op a, _), (Δ[1] : SSet.{0}).map v.op e)) 0 = 2
    rw [this]
    exact (congrArg (fun q => labels q 0) h₁).trans rfl
  · have : ((Δ[1] : SSet.{0}).map v.op e) = SSet.stdSimplex.obj₀Equiv.symm 0 :=
      SSet.stdSimplex.obj₀Equiv.injective ((he.trans
        ((Fin.forall_fin_two (p := fun q => q ≠ 1 → q = 0)).2
        ⟨fun _ => rfl, fun h => absurd rfl h⟩ _ h)).trans
        (Equiv.apply_symm_apply _ _).symm)
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (cyl_zero x) (op ⦋0⦌))
      ((L.map v.op a, (SSet.stdSimplex.obj n.unop).map v.op b) :
        (L ⊗ SSet.stdSimplex.obj n.unop) _⦋0⦌)
    change labels ((cyl x).app _ ((L.map v.op a, _), (Δ[1] : SSet.{0}).map v.op e)) 0 = _
    rw [this]
    exact (congrArg (fun q => labels q 0) h₁).trans rfl

/-- The maps from `0` to `2` form a point. -/
theorem subsingleton_fibre_source (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((pullback (altSlice.forget (SSet.stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm loopEdge))
      (SSet.const loopTop : Δ[0] ⟶ loopCategory)).obj n) := by
  refine ⟨fun x y => ext_of_cyl (SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun t => ?_)⟩
  have h0 : ((SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) ≫
      SSet.yonedaEquiv.symm loopEdge) = SSet.const (loopCategory.δ 1 loopEdge) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    rfl
  have hl : ∀ x, ∀ i, (labels ((cyl x).app m t)) i =
      if SSet.stdSimplex.asOrderHom t.2 i = 1 then (2 : Fin 3) else 0 := fun x i => by
    refine (label_cyl x t i).trans ?_
    rw [show (SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm loopEdge).app m t.1.1 = _ from
      congrArg (fun φ => φ.app m t.1.1) h0]
    rfl
  refine loopSimplex_ext (OrderHom.ext _ _ (funext fun i => (hl x i).trans (hl y i).symm))
    (funext fun i => funext fun j => ?_)
  have hc : ∀ x, (cocycle ((cyl x).app m t)) i j = 0 := fun x => cocycle_of_not _ fun hp => by
    have := hp.1
    rw [hl] at this
    split_ifs at this <;> exact absurd this (by decide)
  rw [hc, hc]

/-- The pairs of equal vertices carry nothing. -/
theorem cocycle_self (G : K ⟶ loopCategory) {n : ℕ} (t : K _⦋n⦌) {i : Fin (n + 1)} :
    (cocycle (G.app _ t)) i i = 0 := by
  by_cases hp : IsMasked (labels (G.app _ t)) i i
  · simpa using cocycle_add (G.app _ t) hp.1 hp.1 hp.1
  · exact cocycle_of_not _ hp

/-- The maps from `1` to `2`, as a fibre of the slice under the edge. -/
abbrev LoopFibre : SSet.{0} :=
  pullback (altSlice.forget (SSet.yonedaEquiv.symm loopEdge))
    (SSet.const loopTop : Δ[0] ⟶ loopCategory)

/-- The simplex of `(Δ[1] ⊗ Δ[n]) ⊗ Δ[1]` with given coordinates. -/
def chain {n m : ℕ} (s : Fin (m + 1) →o Fin 2) (a : Fin (m + 1) →o Fin (n + 1))
    (e : Fin (m + 1) →o Fin 2) : (((Δ[1] : SSet.{0}) ⊗ Δ[n]) ⊗ Δ[1]) _⦋m⦌ :=
  ((SSet.stdSimplex.objMk s, SSet.stdSimplex.objMk a), SSet.stdSimplex.objMk e)

/-- Restriction of a simplex given by coordinates. -/
theorem chain_map {n m k : ℕ} (s : Fin (m + 1) →o Fin 2) (a : Fin (m + 1) →o Fin (n + 1))
    (e : Fin (m + 1) →o Fin 2) (f : ⦋k⦌ ⟶ ⦋m⦌) :
    (((Δ[1] : SSet.{0}) ⊗ Δ[n]) ⊗ Δ[1]).map f.op (chain s a e) =
      chain (s.comp f.toOrderHom) (a.comp f.toOrderHom) (e.comp f.toOrderHom) :=
  rfl

/-- Equal coordinates give equal simplices. -/
theorem chain_congr {n m : ℕ} {s s' : Fin (m + 1) →o Fin 2} {a a' : Fin (m + 1) →o Fin (n + 1)}
    {e e' : Fin (m + 1) →o Fin 2} (hs : ∀ i, s i = s' i) (ha : ∀ i, a i = a' i)
    (he : ∀ i, e i = e' i) : chain s a e = chain s' a' e' := by
  obtain rfl := OrderHom.ext _ _ (funext hs)
  obtain rfl := OrderHom.ext _ _ (funext ha)
  obtain rfl := OrderHom.ext _ _ (funext he)
  rfl

/-- The constant map `1`. -/
abbrev constOne (m : ℕ) : Fin (m + 1) →o Fin 2 := ⟨fun _ => 1, fun _ _ _ => le_rfl⟩

/-- The triangle `(1, i, 0), (1, j, 0), (1, k, 1)`. -/
def tri {n : ℕ} (a : Fin 3 →o Fin (n + 1)) : (((Δ[1] : SSet.{0}) ⊗ Δ[n]) ⊗ Δ[1]) _⦋2⦌ :=
  chain (constOne 2) a ⟨![0, 0, 1], by decide⟩

/-- The loop that a simplex of dimension one goes round. -/
def winding (x : LoopFibre _⦋1⦌) : ZMod 2 :=
  (cocycle ((cyl x).app _ (tri (n := 1) ⟨![0, 1, 1], by decide⟩))) 0 1

/-- The winding of a face. -/
theorem winding_map {n : ℕ} (f : ⦋1⦌ ⟶ ⦋n⦌) (x : LoopFibre _⦋n⦌) :
    winding (LoopFibre.map f.op x) =
      cocycle ((cyl x).app _ (tri (n := n) (f.toOrderHom.comp ⟨![0, 1, 1], by decide⟩))) 0 1 := by
  unfold winding cyl
  rw [NatTrans.naturality_apply]
  rfl

/-- Vertices at the end `1` lie over `2`. -/
theorem labels_chain_top {n : ℕ} (x : LoopFibre _⦋n⦌) {m : ℕ} (s : Fin (m + 1) →o Fin 2)
    (a : Fin (m + 1) →o Fin (n + 1)) (e : Fin (m + 1) →o Fin 2) (k : Fin (m + 1)) (hk : e k = 1) :
    (labels ((cyl x).app _ (chain s a e))) k = 2 := by
  rw [label_cyl]
  exact if_pos hk

/-- Vertices at the end `0` over the target of the edge lie over `1`. -/
theorem labels_chain_one {n : ℕ} (x : LoopFibre _⦋n⦌) {m : ℕ}
    (a : Fin (m + 1) →o Fin (n + 1)) (e : Fin (m + 1) →o Fin 2) (k : Fin (m + 1)) (hk : e k = 0) :
    (labels ((cyl x).app _ (chain (constOne m) a e))) k = 1 := by
  rw [label_cyl]
  exact (if_neg (fun h => absurd (hk.symm.trans h) (by decide))).trans rfl

/-- Loops add along the triangles. -/
theorem winding_add (x : LoopFibre _⦋2⦌) :
    winding (LoopFibre.δ 1 x) = winding (LoopFibre.δ 2 x) + winding (LoopFibre.δ 0 x) := by
  let e : Fin 4 →o Fin 2 := ⟨![0, 0, 0, 1], by decide⟩
  let e' : Fin 4 →o Fin 2 := ⟨![0, 0, 1, 1], by decide⟩
  let a : Fin 4 →o Fin 3 := ⟨![0, 1, 2, 2], by decide⟩
  let a' : Fin 4 →o Fin 3 := ⟨![0, 1, 1, 2], by decide⟩
  have hc := cocycle_add ((cyl x).app _ (chain (constOne 3) a e)) (i := 0) (j := 1) (k := 2)
    (labels_chain_one x a e 0 rfl) (labels_chain_one x a e 1 rfl) (labels_chain_one x a e 2 rfl)
  have hf : ∀ (b : Fin 4 →o Fin 3) (d : Fin 4 →o Fin 2) (f : ⦋2⦌ ⟶ ⦋3⦌),
      d (f.toOrderHom 2) = 1 → cocycle ((cyl x).app _
        (chain ((constOne 3).comp f.toOrderHom) (b.comp f.toOrderHom) (d.comp f.toOrderHom))) 0 1 =
      (cocycle ((cyl x).app _ (chain (constOne 3) b d))) (f.toOrderHom 0) (f.toOrderHom 1) :=
    fun b d f hd => by
      rw [← chain_map]
      exact cocycle_map (cyl x) f _ ⟨2, labels_chain_top x _ _ _ _ hd⟩ _ _
  have h1 := hf a e (SimplexCategory.δ 1) rfl
  have h0 := hf a e (SimplexCategory.δ 0) rfl
  have h2 := hf a e (SimplexCategory.δ 2) rfl
  have h2' := hf a' e' (SimplexCategory.δ 2) rfl
  have h3' := hf a' e' (SimplexCategory.δ 3) rfl
  have hm : winding (LoopFibre.δ 2 x) = (cocycle ((cyl x).app _ (chain (constOne 3) a e))) 0 1 := by
    refine ((winding_map (SimplexCategory.δ 2) x).trans (Eq.trans ?_ h3')).trans
      (h2'.symm.trans (Eq.trans ?_ h2))
    · refine congrArg (fun t => cocycle ((cyl _).app _ t) 0 1) (chain_congr ?_ ?_ ?_) <;> decide
    · refine congrArg (fun t => cocycle ((cyl _).app _ t) 0 1) (chain_congr ?_ ?_ ?_) <;> decide
  rw [hm]
  refine ((winding_map (SimplexCategory.δ 1) x).trans (Eq.trans ?_ h1)).trans (hc.trans ?_)
  · refine congrArg (fun t => cocycle ((cyl _).app _ t) 0 1) (chain_congr ?_ ?_ ?_) <;> decide
  · congr 1
    refine (Eq.trans ?_ ((winding_map (SimplexCategory.δ 0) x).trans (Eq.trans ?_ h0)).symm)
    · rfl
    · refine congrArg (fun t => cocycle ((cyl _).app _ t) 0 1) (chain_congr ?_ ?_ ?_) <;> decide

/-- A degenerate simplex of dimension one goes round no loop. -/
theorem winding_degenerate (v : LoopFibre _⦋0⦌) : winding (LoopFibre.σ 0 v) = 0 := by
  refine (winding_map (SimplexCategory.σ 0) v).trans ?_
  let a : Fin 2 →o Fin 1 := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  let e : Fin 2 →o Fin 2 := ⟨id, monotone_id⟩
  refine (Eq.trans ?_ ((cocycle_map (cyl v) (SimplexCategory.σ 0) (chain (constOne 1) a e)
    ⟨2, labels_chain_top v _ _ _ _ rfl⟩ 0 1).trans (cocycle_self (cyl v) _ (i := 0))))
  rw [chain_map]
  refine congrArg (fun t => cocycle ((cyl _).app _ t) 0 1) (chain_congr ?_ ?_ ?_) <;> decide

/-- The maps from `1` to `2` have one vertex. -/
theorem subsingleton_fibre_vertices : Subsingleton (LoopFibre _⦋0⦌) := by
  refine ⟨fun x y => ext_of_cyl (SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun t => ?_)⟩
  obtain ⟨⟨s, b⟩, e⟩ := t
  obtain ⟨m⟩ := m
  induction m using SimplexCategory.rec with | _ m => ?_
  have hl : ∀ i, (labels ((cyl x).app _ ((s, b), e))) i =
      (labels ((cyl y).app _ ((s, b), e))) i := fun i =>
    (label_cyl x ((s, b), e) i).trans (label_cyl y ((s, b), e) i).symm
  refine loopSimplex_ext (OrderHom.ext _ _ (funext hl)) (funext fun i => funext fun j => ?_)
  suffices ∀ (z : LoopFibre _⦋0⦌) (i j : Fin (m + 1)),
      (cocycle ((cyl z).app _ ((s, b), e))) i j = 0 by
    rw [this, this]
  intro z i j
  by_contra hne
  obtain ⟨hi, hj, k, hk⟩ := not_imp_comm.1 (cocycle_of_not ((cyl z).app _ ((s, b), e))) hne
  wlog hij : i ≤ j generalizing i j
  · refine this j i (fun h => hne ?_) hj hi (le_of_not_ge hij)
    have := cocycle_add ((cyl z).app _ ((s, b), e)) hi hj hi
    have h0 : (0 : ZMod 2) = cocycle ((cyl z).app _ ((s, b), e)) i j + 0 :=
      (cocycle_self (cyl z) _).symm.trans (this.trans (congrArg (_ + ·) h))
    exact (h0.trans (add_zero _)).symm
  have hjk : j ≤ k := le_of_not_ge fun h => by
    have := (labels ((cyl z).app _ ((s, b), e))).monotone h
    rw [hj, hk] at this
    exact absurd this (by decide)
  let f : ⦋2⦌ ⟶ ⦋m⦌ := SimplexCategory.mkHom ⟨![i, j, k],
    Fin.monotone_iff_le_succ.2 (Fin.forall_fin_two.2 ⟨hij, hjk⟩)⟩
  have he : ∀ l, (labels ((cyl z).app _ ((s, b), e))) l = 1 →
      SSet.stdSimplex.asOrderHom e l = 0 ∧ SSet.stdSimplex.asOrderHom s l = 1 := fun l hl => by
    replace hl := (label_cyl z ((s, b), e) l).symm.trans hl
    split_ifs at hl with h
    · exact absurd hl (by decide)
    · refine ⟨(Fin.forall_fin_two (p := fun q => q ≠ 1 → q = 0)).2
        ⟨fun _ => rfl, fun h => absurd rfl h⟩ _ h, ?_⟩
      have key : ∀ q : Fin 2, (![0, 1] : Fin 2 → Fin 3) q = 1 → q = 1 := by decide
      exact key _ hl
  let t := (((Δ[1] : SSet.{0}) ⊗ Δ[0]) ⊗ Δ[1]).map f.op ((s, b), e)
  have ht : t = (((Δ[1] : SSet.{0}) ⊗ Δ[0]) ⊗ Δ[1]).map (SimplexCategory.σ 0).op
      ((((Δ[1] : SSet.{0}) ⊗ Δ[0]) ⊗ Δ[1]).map (SimplexCategory.δ 0).op t) := by
    refine Prod.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun u => ?_)
      (SSet.stdSimplex.ext _ _ fun u => Subsingleton.elim (α := Fin 1) _ _))
      (SSet.stdSimplex.ext _ _ fun u => ?_) <;> fin_cases u <;> try rfl
    · exact ((he i hi).2).trans (he j hj).2.symm
    · exact ((he i hi).1).trans (he j hj).1.symm
  have h₁ : (cocycle ((cyl z).app _ t)) 0 1 = (cocycle ((cyl z).app _ ((s, b), e))) i j :=
    cocycle_map (cyl z) f _ ⟨2, hk⟩ 0 1
  refine hne (h₁.symm.trans ?_)
  rw [ht, cocycle_map (cyl z)]
  · exact cocycle_self (cyl z) _
  · refine ⟨2, ?_⟩
    rw [NatTrans.naturality_apply]
    exact (labels_app_map (cyl z) f ((s, b), e) 2).trans hk

/-- The labels of the loop. -/
def loopLabel (m : ℕ) (s e : Fin (m + 1) →o Fin 2) : Fin (m + 1) →o Fin 3 :=
  ⟨fun i => (![![0, 2], ![1, 2]] : Fin 2 → Fin 2 → Fin 3) (s i) (e i), fun i j h => by
    have key : ∀ a a' b b' : Fin 2, a ≤ a' → b ≤ b' →
      (![![0, 2], ![1, 2]] : Fin 2 → Fin 2 → Fin 3) a b ≤ ![![0, 2], ![1, 2]] a' b' := by decide
    exact key _ _ _ _ (s.monotone h) (e.monotone h)⟩

/-- The cylinder of the loop. -/
def loopCylinder : (((Δ[1] : SSet.{0}) ⊗ Δ[1]) ⊗ Δ[1]) ⟶ loopCategory where
  app m := ↾fun t => show LoopSimplex m.unop.len from ⟨⟨loopLabel m.unop.len
      (SSet.stdSimplex.asOrderHom t.1.1)
      (SSet.stdSimplex.asOrderHom t.2), fun i j =>
      if IsMasked (loopLabel m.unop.len (SSet.stdSimplex.asOrderHom t.1.1)
        (SSet.stdSimplex.asOrderHom t.2)) i j then
        ((SSet.stdSimplex.asOrderHom t.1.2 i).val : ZMod 2) +
          ((SSet.stdSimplex.asOrderHom t.1.2 j).val : ZMod 2) else 0⟩,
    fun i j h => if_neg h, fun i j k hi hj hk => by
      dsimp only at *
      by_cases hz : ∃ l, loopLabel m.unop.len (SSet.stdSimplex.asOrderHom t.1.1)
          (SSet.stdSimplex.asOrderHom t.2) l = 2
      · rw [if_pos ⟨hi, hk, hz⟩, if_pos ⟨hi, hj, hz⟩, if_pos ⟨hj, hk, hz⟩]
        generalize ((SSet.stdSimplex.asOrderHom t.1.2 i).val : ZMod 2) = a
        generalize ((SSet.stdSimplex.asOrderHom t.1.2 j).val : ZMod 2) = b
        generalize ((SSet.stdSimplex.asOrderHom t.1.2 k).val : ZMod 2) = d
        revert a b d
        decide
      · rw [if_neg fun h => hz h.2.2, if_neg fun h => hz h.2.2, if_neg fun h => hz h.2.2,
          add_zero]⟩
  naturality m m' φ := by
    ext ⟨⟨s, a⟩, e⟩
    refine Subtype.ext (Prod.ext rfl (funext fun i => funext fun j => ?_))
    change (if _ then _ else _) = if _ then (if _ then _ else _) else _
    split_ifs with h₁ h₂ h₃ <;> try rfl
    · exact absurd ⟨h₁.1, h₁.2.1, _, h₁.2.2.choose_spec⟩ h₃
    · exact absurd h₁.2.2 h₂
    all_goals
      rename_i h
      exact absurd ⟨h.1, h.2.1, by assumption⟩ h₁

/-- Simplices without masked pairs agree when their labels do. -/
theorem eq_of_not_isMasked {m : SimplexCategoryᵒᵖ} {p q : loopCategory.obj m}
    (h : labels p = labels q) (hp : ∀ i j, ¬ IsMasked (labels p) i j) : p = q := by
  refine loopSimplex_ext h (funext fun i => funext fun j => ?_)
  rw [cocycle_of_not p (hp i j), cocycle_of_not q (h ▸ hp i j)]

/-- The loop. -/
theorem exists_winding : ∃ x : LoopFibre _⦋1⦌, winding x = 1 := by
  have h₀ : SSet.ι₀ ≫ loopCylinder = fst _ _ ≫ SSet.yonedaEquiv.symm loopEdge := by
    ext m ⟨s, a⟩
    refine eq_of_not_isMasked (OrderHom.ext _ _ (funext fun i => ?_)) fun i j hp => ?_
    · change (![![0, 2], ![1, 2]] : Fin 2 → Fin 2 → Fin 3) (SSet.stdSimplex.asOrderHom s i) 0 =
        (![0, 1] : Fin 2 → Fin 3) (SSet.stdSimplex.asOrderHom s i)
      generalize SSet.stdSimplex.asOrderHom s i = q
      fin_cases q <;> rfl
    · obtain ⟨-, -, k, hk⟩ := hp
      change (![![0, 2], ![1, 2]] : Fin 2 → Fin 2 → Fin 3)
        (SSet.stdSimplex.asOrderHom s k) 0 = 2 at hk
      generalize SSet.stdSimplex.asOrderHom s k = q at hk
      revert hk
      fin_cases q <;> decide
  have h₁ : SSet.ι₁ ≫ loopCylinder = snd _ _ ≫ SSet.const loopTop := by
    ext m ⟨s, a⟩
    refine eq_of_not_isMasked (OrderHom.ext _ _ (funext fun i => ?_)) fun i j hp => ?_
    · change (![![0, 2], ![1, 2]] : Fin 2 → Fin 2 → Fin 3) (SSet.stdSimplex.asOrderHom s i) 1 = 2
      generalize SSet.stdSimplex.asOrderHom s i = q
      fin_cases q <;> rfl
    · have hi := hp.1
      change (![![0, 2], ![1, 2]] : Fin 2 → Fin 2 → Fin 3)
        (SSet.stdSimplex.asOrderHom s i) 1 = 1 at hi
      generalize SSet.stdSimplex.asOrderHom s i = q at hi
      revert hi
      fin_cases q <;> decide
  let y : (altSlice (SSet.yonedaEquiv.symm loopEdge)) _⦋1⦌ :=
    ⟨⟨loopCylinder, SSet.const loopTop⟩, h₀, h₁⟩
  have hy : SSet.yonedaEquiv.symm y ≫ altSlice.forget (SSet.yonedaEquiv.symm loopEdge) =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫
        (SSet.const loopTop : Δ[0] ⟶ loopCategory) := by
    rw [SSet.comp_const]
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  refine ⟨SSet.yonedaEquiv (pullback.lift _ _ hy), ?_⟩
  have hx : cyl (SSet.yonedaEquiv (pullback.lift _ _ hy)) = loopCylinder := by
    unfold cyl
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  rw [winding, hx]
  decide

/-- Higher homotopy matters: composition with the edge from `0` to `1` is a bijection on the
vertices of the mapping spaces into `2`, hence on their components, and `2` is not local for it. -/
theorem not_isLocalObject_loop :
    Function.Bijective ((precompositionMap loopEdge loopTop).app (op ⦋0⦌)) ∧
      ¬ IsLocalObject {loopEdge} loopTop := by
  obtain ⟨ℓ, hℓ⟩ := exists_winding
  refine ⟨⟨fun x y _ => @Subsingleton.elim _ subsingleton_fibre_vertices x y,
    fun y => ⟨LoopFibre.δ 0 ℓ, @Subsingleton.elim _ (subsingleton_fibre_source _) _ _⟩⟩,
    fun h => ?_⟩
  obtain ⟨g, ⟨H⟩, -⟩ := h loopEdge rfl
  let f := precompositionMap loopEdge loopTop
  let at' : LoopFibre _⦋2⦌ → (Fin 3 →o Fin 2) → LoopFibre _⦋2⦌ := fun x e =>
    H.h.app _ (x, SSet.stdSimplex.objMk e)
  let at₁ : LoopFibre _⦋1⦌ → (Fin 2 →o Fin 2) → LoopFibre _⦋1⦌ := fun x e =>
    H.h.app _ (x, SSet.stdSimplex.objMk e)
  have hnat : ∀ x e (i : Fin 3), LoopFibre.δ i (at' x e) =
      at₁ (LoopFibre.δ i x) (e.comp (SimplexCategory.δ i).toOrderHom) := fun x e i =>
    (NatTrans.naturality_apply H.h (SimplexCategory.δ i).op _).symm
  let A := at' (LoopFibre.σ 1 ℓ) ⟨![0, 0, 1], by decide⟩
  let B := at' (LoopFibre.σ 0 ℓ) ⟨![0, 1, 1], by decide⟩
  have hA := winding_add A
  have hB := winding_add B
  have hv : LoopFibre.δ 1 ℓ = LoopFibre.δ 0 ℓ :=
    @Subsingleton.elim _ subsingleton_fibre_vertices _ _
  have e₀ : winding (at₁ ℓ ⟨fun _ => 0, fun _ _ _ => le_rfl⟩) = 0 := by
    have h' : at₁ ℓ ⟨fun _ => 0, fun _ _ _ => le_rfl⟩ = (f ≫ g).app _ ℓ := by
      rw [← SSet.Homotopy.h₀ H]
      rfl
    rw [h', NatTrans.comp_app, ConcreteCategory.comp_apply,
      @Subsingleton.elim _ (subsingleton_fibre_source _) (f.app _ ℓ)
        ((pullback (altSlice.forget (SSet.stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm loopEdge))
          (SSet.const loopTop : Δ[0] ⟶ loopCategory)).σ 0 (f.app _ (LoopFibre.δ 0 ℓ)))]
    erw [NatTrans.naturality_apply f, NatTrans.naturality_apply g]
    exact winding_degenerate _
  have e₁ : winding (at₁ ℓ ⟨fun _ => 1, fun _ _ _ => le_rfl⟩) = 1 := by
    have h' : at₁ ℓ ⟨fun _ => 1, fun _ _ _ => le_rfl⟩ = ℓ := by
      have := ConcreteCategory.congr_hom (NatTrans.congr_app H.h₁ (op ⦋1⦌)) ℓ
      exact this
    rw [h', hℓ]
  have d2A : LoopFibre.δ 2 A = at₁ ℓ ⟨fun _ => 0, fun _ _ _ => le_rfl⟩ := by
    rw [hnat]
    congr 1
    · exact ConcreteCategory.congr_hom (LoopFibre.δ_comp_σ_succ (i := 1)) ℓ
    · ext i; fin_cases i <;> rfl
  have d1A : LoopFibre.δ 1 A = at₁ ℓ ⟨id, monotone_id⟩ := by
    rw [hnat]
    congr 1
    · exact ConcreteCategory.congr_hom (LoopFibre.δ_comp_σ_self (i := 1)) ℓ
    · ext i; fin_cases i <;> rfl
  have d0A : LoopFibre.δ 0 A = at₁ (LoopFibre.σ 0 (LoopFibre.δ 0 ℓ)) ⟨id, monotone_id⟩ := by
    rw [hnat]
    congr 1
    · exact ConcreteCategory.congr_hom (LoopFibre.δ_comp_σ_of_le (i := 0) (j := 0) le_rfl) ℓ
    · ext i; fin_cases i <;> rfl
  have d1B : LoopFibre.δ 1 B = at₁ ℓ ⟨id, monotone_id⟩ := by
    rw [hnat]
    congr 1
    · exact ConcreteCategory.congr_hom (LoopFibre.δ_comp_σ_succ (i := 0)) ℓ
    · ext i; fin_cases i <;> rfl
  have d0B : LoopFibre.δ 0 B = at₁ ℓ ⟨fun _ => 1, fun _ _ _ => le_rfl⟩ := by
    rw [hnat]
    congr 1
    · exact ConcreteCategory.congr_hom (LoopFibre.δ_comp_σ_self (i := 0)) ℓ
    · ext i; fin_cases i <;> rfl
  have d2B : LoopFibre.δ 2 B = at₁ (LoopFibre.σ 0 (LoopFibre.δ 1 ℓ)) ⟨id, monotone_id⟩ := by
    rw [hnat]
    congr 1
    · exact ConcreteCategory.congr_hom (LoopFibre.δ_comp_σ_of_gt (i := 1) (j := 0) (by decide)) ℓ
    · ext i; fin_cases i <;> rfl
  rw [d1A, d2A, d0A, e₀] at hA
  rw [d1B, d2B, d0B, e₁, hv, hA, zero_add] at hB
  generalize winding (at₁ (LoopFibre.σ 0 (LoopFibre.δ 0 ℓ)) ⟨id, monotone_id⟩) = q at hB
  revert hB
  revert q
  decide

end Loop

/-- The edge `0 ≤ 1` of `0 < 1`, and the identity functor, as a vertex of the functors. -/
def intervalEdge : (nerve (Fin 2)) _⦋1⦌ :=
  (nerve.edgeMk (homOfLE (by decide : (0 : Fin 2) ≤ 1))).edge

/-- Membership among the colimit preserving functors that invert `S`: both conditions. -/
theorem mem_cocontinuousInvertingFunctors_iff {C E : SSet.{u}} (S : Set (C _⦋1⦌))
    (G : C ⟶ E) :
    homVertexEquiv C E G ∈ (cocontinuousInvertingFunctors.{w} S E).obj _ ↔
      SSet.PreservesSmallColimits.{w} G ∧
        ∀ e ∈ S, IsInvertibleEdge (SSet.Edge.mk' (G.app _ e)) :=
  FurtherNotions.InvertingComposites.mem_cocontinuousInvertingFunctors_iff S G

/-- An edge of the nerve of a partial order is invertible only if its ends are equal. -/
theorem eq_of_isInvertibleEdge {P : Type u} [PartialOrder P] {x y : (nerve P) _⦋0⦌}
    (e : SSet.Edge x y) (h : IsInvertibleEdge e) : nerveEquiv x = nerveEquiv y := by
  obtain ⟨g, -, -, -⟩ := h
  exact le_antisymm (leOfHom (nerve.homEquiv e)) (leOfHom (nerve.homEquiv g))

/-- Examples in `0 < 1`: the identity preserves colimits, so it is among the functors inverting
nothing and not among those inverting `0 ≤ 1`; the constant functor at `0` inverts the edge and
preserves colimits; the one at `1` inverts it and loses the empty colimit. -/
theorem cocontinuousInvertingFunctors_interval :
    homVertexEquiv (nerve (Fin 2)) (nerve (Fin 2)) (𝟙 _) ∈
        (cocontinuousInvertingFunctors.{0} ∅ (nerve (Fin 2))).obj _ ∧
      homVertexEquiv (nerve (Fin 2)) (nerve (Fin 2)) (𝟙 _) ∉
        (cocontinuousInvertingFunctors.{0} {intervalEdge} (nerve (Fin 2))).obj _ ∧
      homVertexEquiv (nerve (Fin 2)) (nerve (Fin 2)) (SSet.const (nerveEquiv.symm 0)) ∈
        (cocontinuousInvertingFunctors.{0} {intervalEdge} (nerve (Fin 2))).obj _ ∧
      homVertexEquiv (nerve (Fin 2)) (nerve (Fin 2)) (SSet.const (nerveEquiv.symm 1)) ∉
        (cocontinuousInvertingFunctors.{0} {intervalEdge} (nerve (Fin 2))).obj _ := by
  have hc : ∀ i : Fin 2, IsInvertibleEdge (SSet.Edge.mk'
      ((SSet.const (nerveEquiv.symm i) : nerve (Fin 2) ⟶ nerve (Fin 2)).app _ intervalEdge)) :=
    fun i => (isInvertibleEdge_iff_isIso_homEquiv _).2 ⟨⟨homOfLE (le_of_eq rfl),
      Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  simp only [mem_cocontinuousInvertingFunctors_iff, Set.mem_singleton_iff, forall_eq,
    Set.mem_empty_iff_false, false_imp_iff, implies_true, and_true]
  refine ⟨SSet.FoundationsSanity.preservesSmallColimits_id _, fun h => ?_, ⟨?_, hc 0⟩, fun h => ?_⟩
  · exact absurd (eq_of_isInvertibleEdge _ h.2) (show (0 : Fin 2) ≠ 1 by decide)
  · refine (SSet.FoundationsSanity.preservesSmallColimits_nerve_iff _).2 fun t a _ _ => ?_
    refine ⟨?_, fun b _ => (congrArg nerveEquiv (SSet.InitialVertex.const_app_zero _ _)).le.trans
      (Fin.zero_le b)⟩
    rintro _ ⟨x, -, rfl⟩
    exact (congrArg nerveEquiv ((SSet.InitialVertex.const_app_zero _ _).trans
      (SSet.InitialVertex.const_app_zero _ _).symm)).le
  · have hl := (SSet.FoundationsSanity.preservesSmallColimits_nerve_iff _).1 h.1 ∅ 0 inferInstance
      (isLUB_empty_iff.2 fun b => Fin.zero_le b)
    rw [Set.image_empty, isLUB_empty_iff] at hl
    exact absurd ((congrArg nerveEquiv (SSet.InitialVertex.const_app_zero _ _)).ge.trans (hl 0))
      (show ¬ ((1 : Fin 2) ≤ 0) by decide)

/-- The identity of `0 < 1` does not count as inverting its edge. -/
theorem id_not_mem_interval :
    homVertexEquiv (nerve (Fin 2)) (nerve (Fin 2)) (𝟙 _) ∉
      (cocontinuousInvertingFunctors.{0} {intervalEdge} (nerve (Fin 2))).obj _ :=
  cocontinuousInvertingFunctors_interval.2.1

/-- A simplex of functors lies among them exactly when its vertices do: they form a full
subcategory. -/
theorem mem_cocontinuousInvertingFunctors_simplex_iff {C E : SSet.{u}} (S : Set (C _⦋1⦌))
    {n : SimplexCategoryᵒᵖ} (x : ((ihom C).obj E).obj n) :
    x ∈ (cocontinuousInvertingFunctors.{w} S E).obj n ↔ ∀ v : ⦋0⦌ ⟶ n.unop,
      ((ihom C).obj E).map v.op x ∈ (cocontinuousInvertingFunctors.{w} S E).obj (op ⦋0⦌) := by
  constructor
  · exact fun h v => (cocontinuousInvertingFunctors.{w} S E).map v.op h
  · intro h
    exact ⟨(mem_fullSubcomplex_iff _).2 fun v => (vertex_mem_fullSubcomplex_iff _).1 (h v).1,
      (mem_fullSubcomplex_iff _).2 fun v => (vertex_mem_fullSubcomplex_iff _).1 (h v).2⟩

/-- The identity lies among them exactly when the edges to be inverted are invertible already. -/
theorem id_mem_cocontinuousInvertingFunctors_iff {C : SSet.{u}} (S : Set (C _⦋1⦌)) :
    homVertexEquiv C C (𝟙 C) ∈ (cocontinuousInvertingFunctors.{w} S C).obj _ ↔
      ∀ e ∈ S, IsInvertibleEdge (SSet.Edge.mk' e) :=
  (mem_cocontinuousInvertingFunctors_iff S (𝟙 C)).trans
    (and_iff_right (SSet.FoundationsSanity.preservesSmallColimits_id C))

/-- The element of order two of the group with two elements, as an edge of its nerve. -/
def flipEdge : (nerve (SingleObj (Multiplicative (ZMod 2)))) _⦋1⦌ :=
  (nerve.edgeMk (x := SingleObj.star (Multiplicative (ZMod 2))) (y := SingleObj.star _)
    (Multiplicative.ofAdd (1 : ZMod 2))).edge

/-- Example: an isomorphism counts as inverted although it is no identity: the identity functor of
the group with two elements inverts the element of order two. -/
theorem id_mem_flip :
    homVertexEquiv (nerve (SingleObj (Multiplicative (ZMod 2)))) _ (𝟙 _) ∈
      (cocontinuousInvertingFunctors.{0} {flipEdge}
        (nerve (SingleObj (Multiplicative (ZMod 2))))).obj _ := by
  refine (id_mem_cocontinuousInvertingFunctors_iff _).2 ?_
  rintro _ rfl
  exact (isInvertibleEdge_iff_isIso_homEquiv _).2 inferInstance

/-- The successor, as an edge of the nerve of the monoid of self-maps of `ℕ`. -/
def succEdge : (nerve (SingleObj (Function.End ℕ))) _⦋1⦌ :=
  (nerve.edgeMk (x := SingleObj.star (Function.End ℕ)) (y := SingleObj.star _)
    (Nat.succ : Function.End ℕ)).edge

/-- Non-example: an inverse on one side is not enough.  The predecessor undoes the successor, which
is not onto, so the identity functor of the self-maps of `ℕ` does not invert it. -/
theorem id_notMem_succ :
    homVertexEquiv (nerve (SingleObj (Function.End ℕ))) _ (𝟙 _) ∉
      (cocontinuousInvertingFunctors.{0} {succEdge}
        (nerve (SingleObj (Function.End ℕ)))).obj _ := by
  intro h
  obtain ⟨g, -, h₁⟩ := (isInvertibleEdge_iff_isIso_homEquiv _).1
    ((id_mem_cocontinuousInvertingFunctors_iff _).1 h _ rfl)
  exact Nat.succ_ne_zero _ (congrFun h₁ 0)

/-- Non-example: the functor `x ↦ (x = ⊤)` from `ℕ∞` to the truth values preserves all finite
colimits and not the colimit of the natural numbers, so it is not among them even when there is
nothing to invert. -/
theorem eq_top_notMem :
    homVertexEquiv (nerve ℕ∞) (nerve Prop)
        (nerveMap SSet.FoundationsSanity.monotone_enat_eq_top.functor) ∉
      (cocontinuousInvertingFunctors.{0} ∅ (nerve Prop)).obj _ := fun h =>
  SSet.FoundationsSanity.not_preservesSmallColimits_enat_eq_top
    ((mem_cocontinuousInvertingFunctors_iff _ _).1 h).1

/-- Example: the transformation from the constant functor `0` of `Δ[1]` to the identity is one of
them, as both ends preserve colimits. -/
theorem exists_edge_mem :
    ∃ t : SSet.Edge (homVertexEquiv Δ[1] Δ[1] (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)))
        (homVertexEquiv (Δ[1] : SSet.{0}) Δ[1] (𝟙 _)),
      t.edge ∈ (cocontinuousInvertingFunctors.{0} ∅ (Δ[1] : SSet.{0})).obj (op ⦋1⦌) := by
  have h₀ : SSet.PreservesSmallColimits.{0}
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{0}) ⟶ Δ[1]) :=
    (SSet.FoundationsSanity.preservesSmallColimits_stdSimplex_iff _).2
      (SSet.InitialVertex.const_app_zero _ _)
  obtain ⟨t⟩ := CatTransfer.nonempty_edge_of_homotopy
    ({ h := SSet.FoundationsSanity.minMap
       h₀ := SSet.FoundationsSanity.ι₀_minMap
       h₁ := SSet.FoundationsSanity.ι₁_minMap
       rel := by
         ext n ⟨⟨_, hx⟩, -⟩
         exact hx.elim } : SSet.Homotopy
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{0})))
  refine ⟨t, (mem_cocontinuousInvertingFunctors_simplex_iff _ _).2 fun v => ?_⟩
  obtain ⟨i, rfl⟩ := SimplexCategory.exists_eq_const_of_zero v
  fin_cases i
  · change ((ihom (Δ[1] : SSet.{0})).obj Δ[1]).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op t.edge ∈ _
    rw [← SimplexCategory.δ_one_eq_const]
    refine Eq.subst (motive := fun x => x ∈ (cocontinuousInvertingFunctors.{0} ∅ Δ[1]).obj _)
      t.src_eq.symm ?_
    exact (mem_cocontinuousInvertingFunctors_iff _ _).2 ⟨h₀, fun _ h => h.elim⟩
  · change ((ihom (Δ[1] : SSet.{0})).obj Δ[1]).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op t.edge ∈ _
    rw [← SimplexCategory.δ_zero_eq_const]
    refine Eq.subst (motive := fun x => x ∈ (cocontinuousInvertingFunctors.{0} ∅ Δ[1]).obj _)
      t.tgt_eq.symm ?_
    exact (id_mem_cocontinuousInvertingFunctors_iff _).2 fun _ h => h.elim

/-- The easy half of the universal property of the localisation: a left adjoint of the inclusion of
the local objects, followed by a functor that preserves small colimits, preserves them and
inverts `S`. -/
theorem reflector_comp_mem {C E : SSet.{u}} [C.Quasicategory] {S : Set (C _⦋1⦌)}
    {L : C ⟶ (localSubcategory S : SSet.{u})} (hL : IsLeftAdjoint L (localSubcategory S).ι)
    {F : (localSubcategory S : SSet.{u}) ⟶ E} (hF : SSet.PreservesSmallColimits.{w} F) :
    homVertexEquiv C E (L ≫ F) ∈ (cocontinuousInvertingFunctors.{w} S E).obj _ :=
  FurtherNotions.InvertingComposites.comp_mem_cocontinuousInvertingFunctors hL hF

/-- The universal property of the localisation, on objects: for a small set `S` of morphisms of a
presentable infinity-category, a functor lies among them exactly when it is, up to a natural
equivalence, a left adjoint of the inclusion of the local objects followed by a functor that
preserves small colimits. -/
theorem mem_iff_exists_reflector_comp [UnivLE.{w, u}] {C E : SSet.{u}} [C.Quasicategory]
    [E.Quasicategory] (hC : IsPresentable.{w} C) {S : Set (C _⦋1⦌)} [Small.{w} S]
    {L : C ⟶ (localSubcategory S : SSet.{u})} (hL : IsLeftAdjoint L (localSubcategory S).ι)
    (G : C ⟶ E) :
    homVertexEquiv C E G ∈ (cocontinuousInvertingFunctors.{w} S E).obj _ ↔
      ∃ F : (localSubcategory S : SSet.{u}) ⟶ E, SSet.PreservesSmallColimits.{w} F ∧
        AreNaturallyEquivalent (L ≫ F) G := by
  constructor
  · intro hG
    obtain ⟨κ, hκ, hκS⟩ := hC.exists_cardinal_compactEnds S
    obtain ⟨h, h₁, h₂, Q, -, hQ⟩ := exists_isEquivalence_restriction_localSubcategory (E := E) hκ
      hC.1 (hasSmallFillers_of_locallySmall hC.2.1) hκS hL
    let x : (cocontinuousInvertingFunctors.{w} S E : SSet.{u}) _⦋0⦌ := ⟨_, hG⟩
    refine ⟨(homVertexEquiv _ E).symm (Q.app _ x).1, (mem_cocontinuousFunctors_iff _).1
      (Q.app _ x).2, areNaturallyEquivalent_iff_nonempty_iso.2 ?_⟩
    refine Eq.subst (motive := fun v => ((ihom C).obj E).VertexIso v (homVertexEquiv C E G))
      (congrArg (((MonoidalClosed.pre L).app E).app _)
        ((homVertexEquiv _ E).apply_symm_apply (Q.app _ x).1).symm) ?_
    exact SSet.nonempty_hoIso_map (cocontinuousInvertingFunctors.{w} S E).ι
      (vertexIso_app_of_areNaturallyEquivalent hQ x)
  · rintro ⟨F, hF, hFG⟩
    have h := (mem_cocontinuousInvertingFunctors_iff S _).1 (reflector_comp_mem hL hF)
    refine (mem_cocontinuousInvertingFunctors_iff S _).2
      ⟨(FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent hFG).1 h.1,
        fun e he => ?_⟩
    have := (isInvertibleEdge_map_iff_of_areNaturallyEquivalent hFG (SSet.Edge.mk' e)).1
      (isInvertibleEdge_of_edge_eq (f := SSet.Edge.mk' _) rfl (h.2 e he))
    exact isInvertibleEdge_of_edge_eq (f := (SSet.Edge.mk' e).map G) rfl this

end InfinityCat.LocalObjectSanity
