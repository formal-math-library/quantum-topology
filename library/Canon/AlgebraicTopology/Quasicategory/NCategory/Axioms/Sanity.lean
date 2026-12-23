import Canon.AlgebraicTopology.Quasicategory.NCategory.Axioms
import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations.Sanity
import Canon.InfinityCat.PresentableCategory.Sanity
import Canon.Lemmas.Quasicategory.CellsOne
import Canon.Lemmas.Quasicategory.CellsTwo
import Canon.Lemmas.Quasicategory.ChainComma
import Canon.Lemmas.Quasicategory.DensityNerve
import Canon.Lemmas.Quasicategory.ProductColimit
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Tests for the axioms of a theory of `(∞, n)`-categories

A map `f : D' ⟶ D` strongly generates `D` when every object `d` is the colimit of the objects
`f x` with an arrow `f x → d`.  In a finite chain `Δ[n]` this says that every vertex `d` is the
supremum of the vertices `f x ≤ d`: the identity strongly generates, the greatest vertex of `Δ[1]`
strongly generates `Δ[1]` (the vertex `0` is the colimit of the empty diagram), and the least
vertex does not.

In the nerve of a lattice the product with `x` is `x ⊓ ·`: it preserves colimits in a frame, in
particular in a chain, and fails to in the lattice of subspaces of the plane over the field with
two elements.

For `n = 1` the fundamental equations are the four classical ones, and their apexes are the
empty category, `[2]`, the square and the point; for `n = 0` there is none. For `n = 0` the nerve
of the truth values satisfies the first three axioms, as does the point, which is not universal;
for `n = 1` the point does not satisfy them, as nothing maps from the point to the empty category.
For `n = 2` the vertical composite of two `2`-cells is the tip of a gluing equation.
-/

namespace SSet

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

namespace StronglyGeneratesSanity

/-- Characterisation on chains: a map `f` into `Δ[n]` strongly generates exactly when every vertex
`d` is the supremum of the vertices `f x ≤ d`. -/
theorem stronglyGenerates_stdSimplex_iff {n : ℕ} {D' : SSet.{u}} (f : D' ⟶ Δ[n]) :
    StronglyGenerates f ↔ ∀ d : (Δ[n] : SSet.{u}) _⦋0⦌,
      IsLUB {y | y ≤ stdSimplex.obj₀Equiv d ∧
        ∃ x : D' _⦋0⦌, stdSimplex.obj₀Equiv (f.app _ x) = y} (stdSimplex.obj₀Equiv d) :=
  forall_congr' fun d ↦ ChainComma.exists_cocone_comma_iff f d

/-- Example: a map onto the vertices of a chain strongly generates it. -/
theorem stronglyGenerates_of_surjective {n : ℕ} {D' : SSet.{u}} (f : D' ⟶ Δ[n])
    (hf : Function.Surjective (f.app (op ⦋0⦌))) : StronglyGenerates f :=
  (stronglyGenerates_stdSimplex_iff f).2 fun d ↦ ⟨fun _ hy ↦ hy.1, fun _ hb ↦ by
    obtain ⟨x, hx⟩ := hf d
    exact hb ⟨le_rfl, x, congrArg stdSimplex.obj₀Equiv hx⟩⟩

/-- Example: the identity of a chain strongly generates it (`Lan_id id = id`). -/
theorem stronglyGenerates_id (n : ℕ) : StronglyGenerates (𝟙 (Δ[n] : SSet.{u})) :=
  stronglyGenerates_of_surjective _ fun d ↦ ⟨d, rfl⟩

/-- Example: the greatest vertex strongly generates `Δ[1]`, although it is not onto the
vertices: the vertex `0` is the colimit of the empty diagram. -/
theorem stronglyGenerates_vertex_one :
    StronglyGenerates (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  refine (stronglyGenerates_stdSimplex_iff _).2 fun d ↦ ⟨fun _ hy ↦ hy.1, fun b hb ↦ ?_⟩
  by_cases hd : stdSimplex.obj₀Equiv d = 0
  · rw [hd]
    exact Fin.zero_le b
  · have h1 : stdSimplex.obj₀Equiv d = 1 := Fin.eq_one_of_ne_zero _ hd
    exact hb ⟨le_rfl, stdSimplex.obj₀Equiv.symm 0, by
      rw [InitialVertex.const_app_zero, Equiv.apply_symm_apply, h1]⟩

/-- Non-example: the least vertex does not strongly generate `Δ[1]`: the vertex `1` is not a
colimit of copies of the vertex `0`. -/
theorem not_stronglyGenerates_vertex_zero :
    ¬ StronglyGenerates (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
  fun h ↦ by
    have h1 := ((stronglyGenerates_stdSimplex_iff _).1 h (stdSimplex.obj₀Equiv.symm 1)).2
      (show (0 : Fin 2) ∈ upperBounds _ from fun y hy ↦ by
        obtain ⟨-, x, rfl⟩ := hy
        rw [InitialVertex.const_app_zero, Equiv.apply_symm_apply])
    rw [Equiv.apply_symm_apply] at h1
    exact absurd h1 (by decide)

open MonoidalClosed InitialVertex NerveLimit in
/-- Characterisation in posets: a map `f` into the nerve of a preorder strongly generates it
exactly when every element `d` is a least upper bound of the elements `f x ≤ d`. -/
theorem stronglyGenerates_nerve_iff {P : Type u} [Preorder P] {D' : SSet.{u}}
    (f : D' ⟶ nerve P) :
    StronglyGenerates f ↔
      ∀ d : P, IsLUB {y | y ≤ d ∧ ∃ x : D' _⦋0⦌, nerveEquiv (f.app _ x) = y} d := by
  have range : ∀ d : (nerve P) _⦋0⦌,
      (Set.range fun k : (comma f (yonedaEquiv.symm d)) _⦋0⦌ ↦ nerveEquiv
        (((comma.toProd f (yonedaEquiv.symm d) ≫ fst D' Δ[0]) ≫ f).app _ k)) =
        {y | y ≤ nerveEquiv d ∧ ∃ x : D' _⦋0⦌, nerveEquiv (f.app _ x) = y} := by
    intro d
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨?_, _, rfl⟩
      have h := CommaNerve.le_of_comma_vertex f (yonedaEquiv.symm d) k
      rwa [InitialVertex.yonedaEquiv_symm_app] at h
    · rintro ⟨hy, x, rfl⟩
      obtain ⟨k, hk⟩ := CommaNerve.exists_comma_vertex f (yonedaEquiv.symm d)
        (x, stdSimplex.obj₀Equiv.symm 0) (by rwa [InitialVertex.yonedaEquiv_symm_app])
      exact ⟨k, congrArg (fun z ↦ nerveEquiv (f.app (op ⦋0⦌) z.1)) hk⟩
  have legs : ∀ (d : (nerve P) _⦋0⦌)
      (c : (coconeSpace ((comma.toProd f (yonedaEquiv.symm d) ≫ fst D' Δ[0]) ≫ f)) _⦋0⦌),
      coconeApex c = d →
        coconeLegs c =
          yonedaEquiv (curry (fst _ Δ[0] ≫ comma.toArrow f (yonedaEquiv.symm d))) := by
    intro d c hc
    refine yonedaEquiv.symm.injective ((vertexSeparated_nerve P).hom_ext_ihom_ihom fun a k t ↦ ?_)
    dsimp only [ev₂]; erw [InitialVertex.yonedaEquiv_symm_app, InitialVertex.yonedaEquiv_symm_app]
    refine Eq.trans ?_ (congrArg (fun z ↦ ((ihom.ev Δ[1]).app (nerve P)).app (op ⦋0⦌) (a, z))
      (ev_diagramVertex (comma.toArrow f (yonedaEquiv.symm d)) k)).symm
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
    fin_cases i
    · exact (ChainColimit.ev₂_legs_zero _ c k).trans
        (CommaNerve.ev_toArrow_zero f (yonedaEquiv.symm d) k).symm
    · exact ((ChainColimit.ev₂_legs_one _ c k).trans hc).trans
        ((CommaNerve.ev_toArrow_one f (yonedaEquiv.symm d) k).trans
          (InitialVertex.yonedaEquiv_symm_app d _)).symm
  constructor
  · intro h d
    obtain ⟨c, h₁, -, h₃⟩ := h (nerveEquiv.symm d)
    have h₄ := (NerveLimit.isColimitCocone_iff_isLUB _ c).1 h₃
    erw [range] at h₄
    rwa [h₁, Equiv.apply_symm_apply] at h₄
  · intro h d
    obtain ⟨c, hc⟩ := (NerveLimit.exists_coconeApex_eq_iff
      ((comma.toProd f (yonedaEquiv.symm d) ≫ fst D' Δ[0]) ≫ f) d).2 fun k ↦ by
        have h' := CommaNerve.le_of_comma_vertex f (yonedaEquiv.symm d) k
        rwa [InitialVertex.yonedaEquiv_symm_app] at h'
    refine ⟨c, hc, legs d c hc, (NerveLimit.isColimitCocone_iff_isLUB _ c).2 ?_⟩
    erw [range]
    rw [hc]
    exact h (nerveEquiv d)

universe v

/-- Agreement with Mathlib: the nerve of a functor `G` of categories strongly generates exactly
when `G` is dense, that is, when for every object `d` the morphisms `G c ⟶ d` themselves make `d`
the colimit of the `G c`.  The categories need not be thin, so the legs matter. -/
theorem stronglyGenerates_nerveMap_iff {C D : Type (max u v)} [Category.{v} C] [Category.{v} D]
    (G : C ⥤ D) : StronglyGenerates (nerveMap G) ↔ G.IsDense := by
  have key : ∀ (d : D) (q : (Δ[0] : SSet.{max u v}) ⟶ nerve D),
      q = DensityNerve.point d →
      ((∃ c : (coconeSpace ((comma.toProd (nerveMap G) q ≫ fst _ _) ≫ nerveMap G)) _⦋0⦌,
        coconeApex c = nerveEquiv.symm d ∧
          coconeLegs c = yonedaEquiv (MonoidalClosed.curry
            (fst _ Δ[0] ≫ comma.toArrow (nerveMap G) q)) ∧
          IsColimitCocone c) ↔ G.isDenseAt d) := by
    rintro d q rfl
    exact DensityNerve.exists_canonical_isColimitCocone_iff G d
  constructor
  · exact fun h => ⟨fun d => (key d _ (yonedaEquiv_symm_zero _)).1 (h (nerveEquiv.symm d))⟩
  · intro h d
    obtain ⟨d, rfl⟩ := nerveEquiv.symm.surjective d
    exact (key d _ (yonedaEquiv_symm_zero _)).2 (h.isDenseAt d)

/-- Example with a target that is not a poset: the identity of the nerve of any category, for
instance the category of types, strongly generates it. -/
theorem stronglyGenerates_nerveMap_id (D : Type (max u v)) [Category.{v} D] :
    StronglyGenerates (nerveMap (𝟭 D)) := by
  refine (stronglyGenerates_nerveMap_iff.{u, v} _).2 ⟨fun d => ?_⟩
  refine (DensityNerve.isDenseAt_iff _ d).2 ⟨IsColimit.ofExistsUnique fun s =>
    ⟨s.ι.app (CostructuredArrow.mk (S := 𝟭 D) (𝟙 d)), fun o => ?_, fun f hf => ?_⟩⟩
  · exact s.w (CostructuredArrow.homMk o.hom (Category.comp_id _) :
      o ⟶ CostructuredArrow.mk (S := 𝟭 D) (𝟙 d))
  · exact (Category.id_comp _).symm.trans (hf (CostructuredArrow.mk (S := 𝟭 D) (𝟙 d)))

/-- Non-example where only the legs fail: the point does not strongly generate the category with
one object whose arrows form the group of order two, although every object is its image: the two
arrows out of the point do not make the object a coproduct of two copies of itself. -/
theorem not_stronglyGenerates_nerveMap_point :
    ¬ StronglyGenerates (nerveMap ((Functor.const (Discrete PUnit.{1})).obj
      (SingleObj.star (Multiplicative (ZMod 2))))) := fun h => by
  let G := (Functor.const (Discrete PUnit.{1})).obj (SingleObj.star (Multiplicative (ZMod 2)))
  obtain ⟨hc⟩ := (DensityNerve.isDenseAt_iff.{0, 0} G _).1
    (((stronglyGenerates_nerveMap_iff.{0, 0} G).1 h).isDenseAt (SingleObj.star _))
  let s : Cocone (CostructuredArrow.proj G (SingleObj.star _) ⋙ G) :=
    { pt := SingleObj.star _
      ι :=
        { app := fun _ => (1 : Multiplicative (ZMod 2))
          naturality := fun _ _ _ => rfl } }
  let f : Multiplicative (ZMod 2) := hc.desc s
  have h₀ : f * 1 = 1 :=
    hc.fac s (CostructuredArrow.mk (Y := ⟨PUnit.unit⟩) (1 : Multiplicative (ZMod 2)))
  have h₁ : f * Multiplicative.ofAdd 1 = 1 :=
    hc.fac s (CostructuredArrow.mk (Y := ⟨PUnit.unit⟩) (Multiplicative.ofAdd (1 : ZMod 2)))
  rw [mul_one] at h₀
  rw [h₀, one_mul] at h₁
  exact absurd h₁ (by decide)

end StronglyGeneratesSanity

namespace InternalHomsSanity

/-- Example: in a frame the product with any element preserves colimits. -/
theorem productPreservesColimits_frame {P : Type u} [Order.Frame P] (x : P) :
    ProductPreservesColimits.{u} (nerve P) (nerveEquiv.symm x) :=
  (productPreservesColimits_nerve_iff x).2 fun s a hs ↦ by
    rw [← hs.sSup_eq, inf_sSup_eq]
    exact isLUB_biSup

/-- Example: on the nerve of `0 < 1` the product with `1` preserves colimits. -/
theorem productPreservesColimits_bool :
    ProductPreservesColimits.{0} (nerve Bool) (nerveEquiv.symm true) :=
  productPreservesColimits_frame true

/-- Example: a small frame has internal homs over the cells, for any functor from the category
of cells to it. -/
theorem hasInternalHomsOverCells_frame {P : Type (u + 1)} [Order.Frame P] [Small.{u} P] {n : ℕ}
    (f : nerve (CellCategory.{u} n) ⟶ nerve P) :
    HasInternalHomsOverCells (nerve P) f :=
  (hasInternalHomsOverCells_nerve_iff f).2 fun k x s b hs ↦ by
    refine ⟨?_, fun z hz ↦ ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact inf_le_inf_left _ (hs.1 hy)
    · have hb : (b : P) ≤ sSup (Subtype.val '' s) :=
        show b ≤ (⟨sSup (Subtype.val '' s), sSup_le fun y ↦ by
          rintro ⟨y, -, rfl⟩; exact y.2⟩ : Set.Iic (nerveEquiv
            (f.app (op ⦋0⦌) (ComposableArrows.mk₀ (CellCategory.cell k))))) from
          hs.2 fun y hy ↦ le_sSup (α := P) ⟨y, hy, rfl⟩
      refine show (x : P) ⊓ b ≤ z from (inf_le_inf_left _ hb).trans ?_
      rw [inf_sSup_eq]
      refine iSup₂_le fun y hy ↦ ?_
      obtain ⟨y, hy, rfl⟩ := hy
      exact hz ⟨y, hy, rfl⟩

/-- The subspaces of the plane over the field with two elements, in the universe of the nerves
of the categories of cells. -/
abbrev Plane : Type 1 := Submodule (ZMod 2) (ULift.{1} (ZMod 2 × ZMod 2))

instance : Finite Plane :=
  Finite.of_injective ((↑) : Plane → Set (ULift.{1} (ZMod 2 × ZMod 2))) SetLike.coe_injective

/-- The line through `v`. -/
abbrev line (v : ZMod 2 × ZMod 2) : Plane := Submodule.span (ZMod 2) {ULift.up v}

/-- The meet of the diagonal with the join of the two axes is the diagonal, while its meet with
either axis is zero. -/
theorem not_isLUB_inf_plane :
    ¬ IsLUB ((line (1, 1) ⊓ ·) '' {line (1, 0), line (0, 1)}) (line (1, 1) ⊓ ⊤) := fun h ↦ by
  have hd : ∀ v : ZMod 2 × ZMod 2, v = (1, 0) ∨ v = (0, 1) → line (1, 1) ⊓ line v = ⊥ := by
    intro v hv
    rw [eq_bot_iff]
    intro z hz
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz.1
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hz.2
    rw [Submodule.mem_bot]
    clear hz
    revert hb
    revert a b
    rcases hv with rfl | rfl <;> decide
  have hbot : line (1, 1) ⊓ ⊤ ≤ ⊥ := h.2 (by
    rintro _ ⟨w, rfl | rfl, rfl⟩
    exacts [(hd _ (.inl rfl)).le, (hd _ (.inr rfl)).le])
  have h1 := hbot ⟨Submodule.mem_span_singleton_self _, trivial⟩
  rw [Submodule.mem_bot] at h1
  exact absurd h1 (by decide)

/-- The two axes span the plane. -/
theorem isLUB_axes : IsLUB ({line (1, 0), line (0, 1)} : Set Plane) ⊤ := by
  refine ⟨fun _ _ ↦ le_top, fun W hW v _ ↦ ?_⟩
  have h0 := hW (Set.mem_insert _ _) (Submodule.mem_span_singleton_self (ULift.up ((1, 0) : ZMod 2 × ZMod 2)))
  have h1 := hW (Set.mem_insert_of_mem _ rfl)
    (Submodule.mem_span_singleton_self (ULift.up ((0, 1) : ZMod 2 × ZMod 2)))
  have e : ∀ w : ULift.{1} (ZMod 2 × ZMod 2),
      w = w.down.1 • ULift.up (1, 0) + w.down.2 • ULift.up (0, 1) := by decide
  rw [e v]
  exact W.add_mem (W.smul_mem _ h0) (W.smul_mem _ h1)

/-- Non-example: in the lattice of subspaces of the plane the product with the diagonal exists
and does not preserve the join of the two axes. -/
theorem not_productPreservesColimits_plane :
    ¬ ProductPreservesColimits.{0} (nerve Plane) (nerveEquiv.symm (line (1, 1))) := fun h ↦
  not_isLUB_inf_plane ((productPreservesColimits_nerve_iff _).1 h _ _ isLUB_axes)

/-- The functor from the category of cells to the plane that is constant
with the value `a`. -/
noncomputable abbrev constCells {n : ℕ} (a : Plane) :
    nerve (CellCategory.{0} n) ⟶ nerve Plane :=
  const (nerveEquiv.symm a)

/-- The image of a cell under a constant functor. -/
theorem constCells_cell {n : ℕ} (a : Plane) (k : Fin (n + 1)) :
    nerveEquiv ((constCells a).app (op ⦋0⦌) (ComposableArrows.mk₀ (CellCategory.cell k))) = a :=
  (congrArg nerveEquiv (InitialVertex.const_app_zero (X := nerve (CellCategory.{0} n)) _ _)).trans
    (Equiv.apply_symm_apply _ a)

/-- Non-example: for the functor that sends every cell to the whole plane there are no internal
homs over the cells, although the product with the image of a cell preserves colimits: the slices
over the cells are needed, with all their objects. -/
theorem not_hasInternalHomsOverCells_plane :
    ¬ HasInternalHomsOverCells (nerve Plane) (constCells (n := 1) ⊤) := fun h ↦ by
  have h₁ := (hasInternalHomsOverCells_nerve_iff _).1 h 0
  rw [constCells_cell] at h₁
  have h₂ := h₁ ⟨line (1, 1), le_top (α := Plane)⟩
    {⟨line (1, 0), le_top (α := Plane)⟩, ⟨line (0, 1), le_top (α := Plane)⟩}
    ⟨⊤, le_top (α := Plane)⟩
    ⟨fun w _ ↦ w.2, fun W hW ↦ isLUB_axes.2 fun w hw ↦ by
      rcases hw with rfl | rfl
      exacts [hW (Set.mem_insert _ _), hW (Set.mem_insert_of_mem _ rfl)]⟩
  refine not_isLUB_inf_plane ⟨?_, fun W hW ↦ ?_⟩
  · rintro _ ⟨w, -, rfl⟩
    exact inf_le_inf_left _ le_top
  · refine h₂.2 (show (⟨W, le_top (α := Plane)⟩ : Set.Iic (⊤ : Plane)) ∈ upperBounds _ from ?_)
    rintro _ ⟨w, hw, rfl⟩
    exact hW ⟨(w : Plane), by rcases hw with rfl | rfl <;> simp, rfl⟩

/-- Non-example for `n = 0`: the only cell, the point, counts among the cells, and not every
functor from the category of cells has internal homs over it, as the plane shows. -/
theorem not_forall_hasInternalHomsOverCells_zero :
    ¬ ∀ (X : SSet.{1}) (f : nerve (CellCategory.{0} 0) ⟶ X), HasInternalHomsOverCells X f := fun h ↦ by
  have h₁ := (hasInternalHomsOverCells_nerve_iff _).1 (h (nerve Plane) (constCells (n := 0) ⊤)) 0
  rw [constCells_cell] at h₁
  have h₂ := h₁ ⟨line (1, 1), le_top (α := Plane)⟩
    {⟨line (1, 0), le_top (α := Plane)⟩, ⟨line (0, 1), le_top (α := Plane)⟩}
    ⟨⊤, le_top (α := Plane)⟩
    ⟨fun w _ ↦ w.2, fun W hW ↦ isLUB_axes.2 fun w hw ↦ by
      rcases hw with rfl | rfl
      exacts [hW (Set.mem_insert _ _), hW (Set.mem_insert_of_mem _ rfl)]⟩
  refine not_isLUB_inf_plane ⟨?_, fun W hW ↦ ?_⟩
  · rintro _ ⟨w, -, rfl⟩
    exact inf_le_inf_left _ le_top
  · refine h₂.2 (show (⟨W, le_top (α := Plane)⟩ : Set.Iic (⊤ : Plane)) ∈ upperBounds _ from ?_)
    rintro _ ⟨w, hw, rfl⟩
    exact hW ⟨(w : Plane), by rcases hw with rfl | rfl <;> simp, rfl⟩

/-- For the functor that sends every cell to zero the same lattice has internal homs over the
cells: the property depends on the slices over the images of the cells alone. -/
theorem hasInternalHomsOverCells_plane_bot :
    HasInternalHomsOverCells (nerve Plane) (constCells (n := 1) ⊥) :=
  (hasInternalHomsOverCells_nerve_iff _).2 fun k x s b hs ↦ by
    have : Subsingleton (Set.Iic (nerveEquiv
        ((constCells ⊥).app (op ⦋0⦌) (ComposableArrows.mk₀ (CellCategory.cell k))))) :=
      ⟨fun y z ↦ Subtype.ext ((eq_bot_iff.2 (y.2.trans (constCells_cell ⊥ k).le)).trans
        (eq_bot_iff.2 (z.2.trans (constCells_cell ⊥ k).le)).symm)⟩
    exact ⟨fun _ _ ↦ (Subsingleton.elim _ _).le, fun _ _ ↦ (Subsingleton.elim _ _).le⟩

end InternalHomsSanity

namespace FundamentalEquationSanity

open CategoryTheory.CellCategory CategoryTheory.CellsOne

/-- The apex of the equation of a cocone is the tip of the cocone. -/
theorem coconeApex_equationOf {n : ℕ} {J : Type} [SmallCategory J]
    (F : J ⥤ CellCategory.{u} n) (c : Cocone F) :
    coconeApex (equationOf F c).cocone = nerveEquiv.symm c.pt :=
  by
  show (pullback.lift _ _ _ ≫ pullback.snd _ _ : (Δ[0] : SSet.{u + 1}) ⟶ _).app (op ⦋0⦌) _ = _
  erw [pullback.lift_snd]
  exact InitialVertex.const_app_zero _ _

/-- For `n = 0` there is no fundamental equation. -/
theorem not_isFundamentalEquation_zero (e : ColimitEquation.{u} 0) :
    ¬ IsFundamentalEquation 0 e := by
  intro h
  cases h with
  | empty hi hij hj hZ => omega
  | boundary hij hj hjl hl hZ hW ha₁ ha₂ hb₁ hb₂ w => omega
  | gluing hij hil hT => omega
  | fibreProduct hij hil hP hA hB has₁ has₂ hbs₁ hbs₂ hbt₁ hbt₂ hat₁ hat₂ hM => omega
  | completeness k => exact k.elim0

/-- For `n = 1`, first equation: the empty category is the colimit of nothing. -/
theorem isFundamentalEquation_empty :
    IsFundamentalEquation.{0} 1 (equationOf (Functor.empty _) (asEmptyCocone none')) :=
  .empty (i := 0) (j := 1) rfl (by decide) rfl (isPullback_empty _)

/-- For `n = 1`, second equation: `[2]` is two arrows glued end to end. -/
theorem isFundamentalEquation_spine :
    IsFundamentalEquation.{0} 1
      (equationOf (span (face (n := 1) (i := 0) (k := 1) (by decide) 1) (face (by decide) 0))
        (PushoutCocone.mk _ _ (isPushout_spine (by decide) (by decide)).w)) :=
  .gluing (i := 0) (j := 1) (l := 1) (by decide) (by decide) (isPushout_spine _ _)

/-- For `n = 1`, third equation: the square is two triangles glued along the diagonal. -/
theorem isFundamentalEquation_square :
    IsFundamentalEquation.{0} 1 (equationOf (span (arrow (hP := isCellular_tri) 0 2 (by decide))
      (arrow (hP := isCellular_tri) 0 2 (by decide)))
        (PushoutCocone.mk lowerTri upperTri isPullback_diagonal.w)) :=
  .fibreProduct (i := 0) (j := 1) (l := 1) (by decide) (by decide) (isPullback_square (by decide))
    (isPushout_spine (by decide) (by decide)) (isPushout_spine (by decide) (by decide))
    (hom_ext_top rfl) (hom_ext_top rfl) (hom_ext_top rfl) (hom_ext_top rfl) (hom_ext_top rfl)
    (hom_ext_top rfl) (hom_ext_top rfl) (hom_ext_top rfl) isPullback_diagonal

/-- The two edges of `[3]` in the completeness equation. -/
noncomputable abbrev edges : Fin 2 → (cell.{0} (0 : Fin 1).succ ⟶ tet) :=
  ![arrow 0 2 (by decide), arrow 1 3 (by decide)]

/-- For `n = 1`, fourth equation: collapsing the edges `{0, 2}` and `{1, 3}` of `[3]` gives the
point. -/
theorem isFundamentalEquation_completeness :
    IsFundamentalEquation.{0} 1 (equationOf (completenessIndex edges).multispan
      (completenessCocone edges (ObjectProperty.homMk (toPoint _) : tet ⟶ cell (0 : Fin 1).castSucc)
        fun _ ↦ hom_ext_point' _ _)) :=
  .completeness 0 (a := arrow (hP := isCellular_tri) 0 1 (by decide))
    (b := arrow 1 2 (by decide)) (m := arrow 0 2 (by decide))
    (isPushout_spine _ (by decide)) (isPushout_long _) (posetStr_comp _ _ _ _ _).symm
    (hom_ext_top rfl) (posetStr_comp _ _ _ _ _).symm (fun _ _ ↦ hom_ext_point' _ _) _

/-- For `n = 1` the tip of a fundamental equation is the empty category, `[2]`, the square or
the point. -/
theorem apex_of_isFundamentalEquation_one {e : ColimitEquation.{0} 1}
    (h : IsFundamentalEquation 1 e) :
    ∃ Z : CellCategory.{0} 1, coconeApex e.cocone = nerveEquiv.symm Z ∧
      (Nonempty (Z ≅ none') ∨ Nonempty (Z ≅ tri) ∨ Nonempty (Z ≅ square) ∨
        Nonempty (Z ≅ cell (0 : Fin 2))) := by
  have h₀₁ : ∀ {i j : Fin 2}, i < j → i = 0 ∧ j = 1 := by decide
  cases h with
  | empty hi hij hj hZ =>
    obtain ⟨rfl, rfl⟩ := h₀₁ hij
    exact ⟨_, coconeApex_equationOf _ _, .inl ⟨hZ.isoIsPullback _ _ (isPullback_empty _)⟩⟩
  | boundary hij hj hjl hl hZ hW ha₁ ha₂ hb₁ hb₂ w => omega
  | gluing hij hil hT =>
    obtain ⟨rfl, rfl⟩ := h₀₁ hij
    obtain ⟨-, rfl⟩ := h₀₁ hil
    exact ⟨_, coconeApex_equationOf _ _,
      .inr (.inl ⟨hT.isoIsPushout _ _ (isPushout_spine _ _)⟩)⟩
  | fibreProduct hij hil hP hA hB has₁ has₂ hbs₁ hbs₂ hbt₁ hbt₂ hat₁ hat₂ hM =>
    obtain ⟨rfl, rfl⟩ := h₀₁ hij
    obtain ⟨-, rfl⟩ := h₀₁ hil
    exact ⟨_, coconeApex_equationOf _ _,
      .inr (.inr (.inl ⟨hP.isoIsPullback _ _ (isPullback_square _)⟩))⟩
  | completeness k hT₂ hT hm he₀ he₁ hr h =>
    refine ⟨_, coconeApex_equationOf _ _, .inr (.inr (.inr ⟨eqToIso ?_⟩))⟩
    obtain rfl : k = 0 := Subsingleton.elim _ _
    rfl

/-- For `n = 1` the third axiom makes the four classical cocones colimits. -/
theorem mapsToColimit_of_satisfiesBSPAxiomsA1A3_one {C : SSet.{1}}
    {f : nerve (CellCategory.{0} 1) ⟶ C} (h : SatisfiesBSPAxiomsA1A3 1 C f) :
    MapsToColimit f (equationOf (Functor.empty _) (asEmptyCocone none')).cocone ∧
      MapsToColimit f (equationOf (span (face (n := 1) (i := 0) (k := 1) (by decide) 1)
        (face (by decide) 0))
        (PushoutCocone.mk _ _ (isPushout_spine (by decide) (by decide)).w)).cocone ∧
      MapsToColimit f (equationOf (span (arrow (hP := isCellular_tri) 0 2 (by decide))
        (arrow (hP := isCellular_tri) 0 2 (by decide)))
        (PushoutCocone.mk lowerTri upperTri isPullback_diagonal.w)).cocone ∧
      MapsToColimit f (equationOf (completenessIndex edges).multispan
        (completenessCocone edges (ObjectProperty.homMk (toPoint _) : tet ⟶ cell (0 : Fin
          1).castSucc)
          fun _ ↦ hom_ext_point' _ _)).cocone :=
  ⟨h.colimitEquations _ isFundamentalEquation_empty,
    h.colimitEquations _ isFundamentalEquation_spine,
    h.colimitEquations _ isFundamentalEquation_square,
    h.colimitEquations _ isFundamentalEquation_completeness⟩

/-- The `2`-category of a set of points, without other cells. -/
def pointsCat (α : Type) : GauntNCat.{0} 2 :=
  ⟨⟨α,
    { src := fun _ a ↦ a
      tgt := fun _ a ↦ a
      comp := fun _ a _ ↦ a
      src_of_le := fun _ _ _ ↦ rfl
      tgt_of_le := fun _ _ _ ↦ rfl
      bdry_low := fun _ _ _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩
      bdry_high := fun _ _ _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩
      bdry_comp := fun _ _ _ h ↦ ⟨rfl, h⟩
      bdry_comp_high := fun _ _ _ _ _ _ ↦ ⟨rfl, rfl⟩
      id_comp := fun _ _ ↦ rfl
      comp_id := fun _ _ ↦ rfl
      assoc := fun _ _ _ _ _ _ ↦ rfl
      interchange := fun _ _ _ _ _ _ _ _ _ _ ↦ rfl }⟩, fun _ _ _ _ _ _ _ _ ↦ rfl⟩

/-- The map of two points to the ends of the arrow `C_1`. -/
def ends : pointsCat (Fin 2) ⟶ globe.{0} 2 1 :=
  ObjectProperty.homMk
    { toFun := fun x ↦ ⟨⟨x.val, by
        show x.val < 2 * 1 + 1
        have : x.val < 2 := x.2
        omega⟩⟩
      map_src := fun j x ↦ by
        have : x.val < 2 := x.2
        refine ULift.ext _ _ (Fin.ext ?_)
        simp only [globe, globeStr, pointsCat]
        split_ifs <;> omega
      map_tgt := fun j x ↦ by
        have : x.val < 2 := x.2
        refine ULift.ext _ _ (Fin.ext ?_)
        simp only [globe, globeStr, pointsCat]
        split_ifs <;> omega
      map_comp := fun j x y h ↦ by
        obtain rfl : x = y := h
        simp [globe, globeStr, pointsCat] }

/-- Functors into `C_1` agreeing on the number of each cell are equal. -/
theorem hom_ext_globe {X : GauntNCat.{0} 2} {k : Fin 3} {f g : X ⟶ globe 2 k}
    (h : ∀ x, (f.hom.toFun x).down.val = (g.hom.toFun x).down.val) : f = g :=
  CellsOne.hom_ext fun x ↦ ULift.ext _ _ (Fin.ext (h x))

/-- The face at the target sends the top cell of `C_1` to the target of the top cell of `C_2`, the
face at the source to its source; collapsing `C_2` to `C_1` keeps the ends. -/
theorem face_collapse_values (h : (1 : Fin 3) < 2) :
    ((face.{0} (n := 2) h 1).hom.hom.toFun (top 1)).down.val = 3 ∧
      ((face.{0} (n := 2) h 0).hom.hom.toFun (top 1)).down.val = 2 ∧
      ((collapse.{0} (n := 2) h.le).hom.hom.toFun ⟨⟨1, by decide⟩⟩).down.val = 1 ∧
      ((collapse.{0} (n := 2) h.le).hom.hom.toFun (top 2)).down.val = 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The two ends are fixed by both faces of `C_1` in `C_2`. -/
theorem ends_face (x : (pointsCat (Fin 2)).obj.carrier) :
    ((ends ≫ (face.{0} (n := 2) (show (1 : Fin 3) < 2 by decide) 0).hom).hom.toFun x).down.val =
      ((ends ≫ (face.{0} (n := 2) (show (1 : Fin 3) < 2 by decide) 1).hom).hom.toFun x).down.val :=
  (show ∀ y : Fin 2,
    ((ends ≫ (face.{0} (n := 2) (show (1 : Fin 3) < 2 by decide) 0).hom).hom.toFun y).down.val =
      ((ends ≫ (face.{0} (n := 2) (show (1 : Fin 3) < 2 by decide) 1).hom).hom.toFun y).down.val
    from Fin.forall_fin_two.2 ⟨rfl, rfl⟩) x

/-- No two cells of `C_0` have the same image under the two faces into `C_1`. -/
theorem isPullback_boundary_zero (h : (0 : Fin 3) < 1) :
    IsPullback (ObjectProperty.homMk ⟨fun a ↦ a.elim, fun _ a ↦ a.elim, fun _ a ↦ a.elim,
        fun _ a ↦ a.elim⟩ : pointsCat Empty ⟶ globe.{0} 2 0)
      (ObjectProperty.homMk ⟨fun a ↦ a.elim, fun _ a ↦ a.elim, fun _ a ↦ a.elim,
        fun _ a ↦ a.elim⟩) (face.{0} (n := 2) h 0).hom (face.{0} (n := 2) h 1).hom := by
  have empty : ∀ s : PullbackCone (face.{0} (n := 2) h 0).hom (face.{0} (n := 2) h 1).hom,
      IsEmpty s.pt.obj.carrier := fun s => ⟨fun z => by
    have h' := congrArg (fun φ : s.pt ⟶ globe 2 1 => (φ.hom.toFun z).down.val) s.condition
    change ((face h 0).hom.hom.toFun (s.fst.hom.toFun z)).down.val =
      ((face h 1).hom.hom.toFun (s.snd.hom.toFun z)).down.val at h'
    rw [show s.fst.hom.toFun z = ⟨0⟩ from ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _),
      show s.snd.hom.toFun z = ⟨0⟩ from ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)] at h'
    exact Nat.zero_ne_one h'⟩
  have : IsEmpty (pointsCat Empty).obj.carrier := show IsEmpty Empty from inferInstance
  refine ⟨⟨hom_ext_isEmpty _ _⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => ?_)
    (fun s => ?_) (fun s => ?_) (fun s m _ _ => ?_)⟩⟩
  · exact ObjectProperty.homMk ⟨fun z => (empty s).elim z, fun _ z => (empty s).elim z,
      fun _ z => (empty s).elim z, fun _ z => (empty s).elim z⟩
  all_goals
    have := empty s
    exact hom_ext_isEmpty _ _

/-- The two faces of `C_1` in `C_2` meet in the two ends. -/
theorem isPullback_boundary_one (h : (1 : Fin 3) < 2) :
    IsPullback ends ends (face.{0} (n := 2) h 0).hom (face.{0} (n := 2) h 1).hom := by
  have key : ∀ s : PullbackCone (face.{0} (n := 2) h 0).hom (face.{0} (n := 2) h 1).hom, ∀ z,
      (s.fst.hom.toFun z).down.val < 2 ∧
        (s.fst.hom.toFun z).down.val = (s.snd.hom.toFun z).down.val := fun s z ↦ by
    have h' := congrArg (fun φ : s.pt ⟶ globe 2 2 => (φ.hom.toFun z).down.val) s.condition
    change ((face h 0).hom.hom.toFun (s.fst.hom.toFun z)).down.val =
      ((face h 1).hom.hom.toFun (s.snd.hom.toFun z)).down.val at h'
    simp only [face] at h'
    dsimp at h'
    split_ifs at h' <;> omega
  refine ⟨⟨hom_ext_globe ends_face⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => ?_)
    (fun s => ?_) (fun s => ?_) (fun s m h₁ _ => ?_)⟩⟩
  · refine ObjectProperty.homMk
      { toFun := fun z ↦ ⟨(s.fst.hom.toFun z).down.val, (key s z).1⟩
        map_src := fun j z ↦ ?_, map_tgt := fun j z ↦ ?_, map_comp := fun j z w hzw ↦ ?_ }
    · have e := congrArg (fun c ↦ c.down.val) (s.fst.hom.map_src j z)
      have := (key s z).1
      refine Fin.ext ?_
      simp [globe, globeStr, pointsCat] at e ⊢
      split_ifs at e <;> omega
    · have e := congrArg (fun c ↦ c.down.val) (s.fst.hom.map_tgt j z)
      have := (key s z).1
      refine Fin.ext ?_
      simp [globe, globeStr, pointsCat] at e ⊢
      split_ifs at e <;> omega
    · have e := congrArg (fun c ↦ c.down.val) (s.fst.hom.map_comp j z w hzw)
      have e' := congrArg (fun c ↦ c.down.val) ((s.fst.hom.map_tgt j z).symm.trans
        ((congrArg s.fst.hom.toFun hzw).trans (s.fst.hom.map_src j w)))
      have := (key s z).1
      have := (key s w).1
      refine Fin.ext ?_
      simp [globe, globeStr, pointsCat] at e e' ⊢
      (try split_ifs at e e') <;> omega
  · exact hom_ext_globe fun z ↦ rfl
  · exact hom_ext_globe fun z ↦ (key s z).2
  · exact CellsOne.hom_ext fun z ↦ Fin.ext
      (congrArg (fun φ : s.pt ⟶ globe 2 1 ↦ (φ.hom.toFun z).down.val) h₁)

/-- For `n = 2`, the boundary of `C_1` is made of two points: two copies of `C_0` meeting in
nothing. -/
theorem exists_isFundamentalEquation_boundary :
    ∃ (W : CellCategory.{0} 2) (e : ColimitEquation.{0} 2), IsFundamentalEquation 2 e ∧
      coconeApex e.cocone = nerveEquiv.symm W ∧ W.obj = pointsCat (Fin 2) := by
  let Z : CellCategory.{0} 2 := ⟨pointsCat Empty,
    .of_isPullback 1 (isPullback_boundary_zero (by decide)) (.cell 0) (.cell 0)⟩
  let W : CellCategory.{0} 2 := ⟨pointsCat (Fin 2),
    .of_isPullback 2 (isPullback_boundary_one (by decide)) (.cell 1) (.cell 1)⟩
  let point : Fin 2 → (cell.{0} (0 : Fin 3) ⟶ W) := fun x ↦ ObjectProperty.homMk
    (ObjectProperty.homMk ⟨fun _ ↦ x, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩)
  have : IsEmpty Z.obj.obj.carrier := show IsEmpty Empty from inferInstance
  have ext : ∀ {f g : cell.{0} (0 : Fin 3) ⟶ cell (1 : Fin 3)},
      (f.hom.hom.toFun (top 0)).down.val = (g.hom.hom.toFun (top 0)).down.val → f = g := by
    intro f g he
    refine ObjectProperty.hom_ext _ (hom_ext_globe fun x ↦ ?_)
    rw [show x = top (n := 2) 0 from ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)]
    exact he
  refine ⟨W, _, .boundary (i := 0) (j := 1) (l := 2) (by decide) rfl (by decide) rfl (Z := Z)
    (W := W) (IsPullback.of_map (ObjectProperty.ι _)
      (ObjectProperty.hom_ext _ (hom_ext_isEmpty _ _)) (isPullback_boundary_zero (by decide)))
    (IsPullback.of_map (ObjectProperty.ι _)
      (ObjectProperty.hom_ext _ (hom_ext_globe ends_face))
      (isPullback_boundary_one (by decide)))
    (a := point 0) (b := point 1) (ext rfl) (ext rfl) (ext rfl) (ext rfl)
    (ObjectProperty.hom_ext _ (hom_ext_isEmpty _ _)), coconeApex_equationOf _ _, rfl⟩

/-- For `n = 2`, two `2`-cells glued along an arrow compose vertically: the suspension of
`[2]`, which has three arrows between its two objects, is the tip of a gluing equation. -/
theorem exists_isFundamentalEquation_gluing_two :
    ∃ e : ColimitEquation.{0} 2, IsFundamentalEquation 2 e ∧
      coconeApex e.cocone = nerveEquiv.symm CellsTwo.vert :=
  ⟨_, .gluing (i := 1) (j := 2) (l := 2) (by decide) (by decide) (CellsTwo.isPushout_vert _),
    coconeApex_equationOf _ _⟩

/-- For `n = 1` one equation has the empty diagram. -/
theorem exists_isFundamentalEquation_isEmpty :
    ∃ e : ColimitEquation.{0} 1, IsFundamentalEquation 1 e ∧ IsEmpty (e.K _⦋0⦌) :=
  ⟨_, isFundamentalEquation_empty,
    ⟨fun x ↦ ((AsSmall.down (C := Discrete PEmpty.{1})).obj
      ((show ComposableArrows (AsSmall.{1} (Discrete PEmpty.{1})) 0 from x).obj 0)).as.elim⟩⟩

/-- For `n = 1` one equation, completeness, has a diagram with more vertices than a span. -/
theorem exists_isFundamentalEquation_four_vertices :
    ∃ e : ColimitEquation.{0} 1, IsFundamentalEquation 1 e ∧
      ∃ v : Fin 4 → e.K _⦋0⦌, Function.Injective v := by
  let w : Fin 4 → WalkingMultispan completenessShape :=
    ![.left (0 : Fin 2), .left (1 : Fin 2), .right none, .right (some (0 : Fin 2))]
  let g : WalkingMultispan completenessShape → Fin 4 := fun x ↦ match x with
    | .left i => ![0, 1] i
    | .right none => 2
    | .right (some _) => 3
  have hw : Function.Injective w :=
    Function.LeftInverse.injective (g := g) fun k ↦ by fin_cases k <;> rfl
  refine ⟨_, isFundamentalEquation_completeness,
    fun k ↦ nerveEquiv.symm ((AsSmall.up (C := WalkingMultispan completenessShape)).obj (w k)),
    fun a b h ↦ hw ?_⟩
  exact congrArg (fun x : ComposableArrows (AsSmall.{1} (WalkingMultispan completenessShape)) 0 ↦
    ULift.down (x.obj 0)) h

/-- For `n = 1` one tip has exactly three objects: `[2]`, two arrows glued end to end. -/
theorem exists_isFundamentalEquation_three_objects :
    ∃ (Z : CellCategory.{0} 1) (e : ColimitEquation.{0} 1), IsFundamentalEquation 1 e ∧
      coconeApex e.cocone = nerveEquiv.symm Z ∧
        Nonempty ((cell.{0} (0 : Fin 2) ⟶ Z) ≃ Fin 3) := by
  have h0 : ∀ φ : cell.{0} (0 : Fin 2) ⟶ tri, ∃ i : Fin 3,
      φ.hom.hom.toFun (top 0) = mkCell i i le_rfl := fun φ ↦
    ⟨(φ.hom.hom.toFun (top 0)).1.1, φ.hom.hom.map_src 0 (top 0)⟩
  refine ⟨tri, _, isFundamentalEquation_spine, coconeApex_equationOf _ _, ⟨{
    toFun := fun φ ↦ (φ.hom.hom.toFun (top 0)).1.1
    invFun := fun i ↦ face (show (0 : Fin 2) < 1 by decide) 0 ≫ arrow i i le_rfl
    left_inv := fun φ ↦ by
      obtain ⟨i, hi⟩ := h0 φ
      refine hom_ext_top ?_
      show mkCell (φ.hom.hom.toFun (top 0)).1.1 (φ.hom.hom.toFun (top 0)).1.1 le_rfl = _
      have e := congrArg (fun c : PCell (Fin 3) ↦ c.1.1) hi
      exact Eq.trans (b := mkCell i i le_rfl) (Subtype.ext (Prod.ext e e)) hi.symm
    right_inv := fun i ↦ rfl }⟩⟩

/-- The diagrams of the fundamental equations are not families of objects: the spine of `[2]` has
arrows between distinct vertices of its shape, from the common point to the two edges. -/
theorem exists_isFundamentalEquation_shape_arrow :
    ∃ e : ColimitEquation.{0} 1, IsFundamentalEquation 1 e ∧
      ∃ a b : e.K _⦋0⦌, a ≠ b ∧ Nonempty (SSet.Edge a b) :=
  ⟨_, isFundamentalEquation_spine,
    nerveEquiv.symm ((AsSmall.up (C := WalkingSpan)).obj WalkingSpan.zero),
    nerveEquiv.symm ((AsSmall.up (C := WalkingSpan)).obj WalkingSpan.left),
    (fun h ↦ nomatch show WalkingSpan.zero = WalkingSpan.left from
      congrArg (fun x : ComposableArrows (AsSmall.{1} WalkingSpan) 0 ↦ ULift.down (x.obj 0)) h),
    ⟨nerve.edgeMk (C := AsSmall.{1} WalkingSpan) ((AsSmall.up (C := WalkingSpan)).map WalkingSpan.Hom.fst)⟩⟩

end FundamentalEquationSanity

namespace AxiomsSanity

open MonoidalClosed FundamentalEquationSanity StronglyGeneratesSanity InternalHomsSanity

/-- For `n = 0` every cellular object has exactly one cell. -/
theorem subsingleton_nonempty_of_isCellular {X : GauntNCat.{u} 0} (h : IsCellular 0 X) :
    Subsingleton X.obj.carrier ∧ Nonempty X.obj.carrier := by
  induction h with
  | cell k =>
    obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨show Subsingleton (ULift (Fin 1)) from inferInstance, ⟨⟨0⟩⟩⟩
  | @of_retract X Y r _ ih =>
    obtain ⟨hs, ⟨y⟩⟩ := ih
    have hr : ∀ x, r.r.hom.toFun (r.i.hom.toFun x) = x := fun x ↦
      congrArg (fun φ : X ⟶ X ↦ φ.hom.toFun x) r.retract
    exact ⟨⟨fun a b ↦ by rw [← hr a, ← hr b, Subsingleton.elim (r.i.hom.toFun a)]⟩,
      ⟨r.r.hom.toFun y⟩⟩
  | @of_isPullback X Y P k f g p₁ p₂ hP _ _ ihX ihY =>
    obtain ⟨hX, ⟨x⟩⟩ := ihX
    obtain ⟨hY, ⟨y⟩⟩ := ihY
    let pick : ∀ (Z : GauntNCat.{u} 0), Z.obj.carrier → (globe.{u} 0 0 ⟶ Z) := fun Z z ↦
      ObjectProperty.homMk ⟨fun _ ↦ z, fun j _ ↦ (Z.obj.str.src_of_le j z j.zero_le).symm,
        fun j _ ↦ (Z.obj.str.tgt_of_le j z j.zero_le).symm,
        fun j _ _ _ ↦ by
          have h := Z.obj.str.id_comp j z
          rw [Z.obj.str.src_of_le j z j.zero_le] at h
          exact h.symm⟩
    obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) _ _
    have : Subsingleton (globe.{u} 0 0).obj.carrier :=
      show Subsingleton (ULift (Fin 1)) from inferInstance
    have ext : ∀ {Z : GauntNCat.{u} 0}, Subsingleton Z.obj.carrier →
        ∀ φ ψ : globe.{u} 0 0 ⟶ Z, φ = ψ := by
      intro Z _ φ ψ
      obtain ⟨⟨F, _, _, _⟩⟩ := φ
      obtain ⟨⟨G, _, _, _⟩⟩ := ψ
      have e : F = G := Subsingleton.elim _ _
      subst e
      rfl
    refine ⟨⟨fun a b ↦ ?_⟩, ⟨(hP.lift (pick X x) (pick Y y) (ext this _ _)).hom.toFun ⟨0⟩⟩⟩
    exact congrArg (fun φ : globe.{u} 0 0 ⟶ P ↦ φ.hom.toFun ⟨0⟩)
      (hP.hom_ext (k := pick P a) (l := pick P b) (ext hX _ _) (ext hY _ _))

/-- For `n = 0` there is exactly one map between two cells. -/
theorem unique_hom_zero (X Y : CellCategory.{u} 0) :
    Nonempty (X ⟶ Y) ∧ Subsingleton (X ⟶ Y) := by
  obtain ⟨hY, ⟨y⟩⟩ := subsingleton_nonempty_of_isCellular Y.property
  refine ⟨⟨ObjectProperty.homMk (ObjectProperty.homMk ⟨fun _ ↦ y, fun _ _ ↦ Subsingleton.elim _ _,
    fun _ _ ↦ Subsingleton.elim _ _, fun _ _ _ _ ↦ Subsingleton.elim _ _⟩)⟩, ⟨fun φ ψ ↦ ?_⟩⟩
  obtain ⟨⟨⟨F, _, _, _⟩⟩⟩ := φ
  obtain ⟨⟨⟨G, _, _, _⟩⟩⟩ := ψ
  have e : F = G := Subsingleton.elim _ _
  subst e
  rfl

/-- For `n = 0` maps into the category of cells are determined by their vertices. -/
theorem vertexSeparated_nerve_zero :
    NerveLimit.VertexSeparated (nerve (CellCategory.{u} 0)) := by
  have : Quiver.IsThin (CellCategory.{u} 0) := fun X Y ↦ (unique_hom_zero X Y).2
  intro A F G h
  ext ⟨⟨m⟩⟩ : 3
  funext σ
  refine ComposableArrows.ext (F := F.app _ σ) (G := G.app _ σ) (fun i ↦ ?_)
    (fun _ _ ↦ Subsingleton.elim _ _)
  have e := congrArg (fun τ : ComposableArrows (CellCategory.{u} 0) 0 ↦ τ.obj 0)
    (h (A.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op σ))
  simp only [NatTrans.naturality_apply] at e
  exact e

section

variable {α : Type 1} [Subsingleton α]

/-- The embedding of the cells for `n = 0` at the greatest element. -/
noncomputable abbrev topMap (α : Type 1) : nerve (CellCategory.{0} 0) ⟶ nerve (Set α) :=
  const (nerveEquiv.symm ⊤)

/-- In the nerve of the subsets of a set with at most one element every object is compact. -/
theorem isCardinalCompact_nerve_set (x : Set α) :
    IsCardinalCompact.{0} Cardinal.aleph0 (X := nerve (Set α)) (nerveEquiv.symm x) := by
  rcases Set.eq_empty_or_nonempty x with rfl | hx
  · exact FoundationsSanity.isCardinalCompact_nerve_bot _
  refine (FoundationsSanity.isCardinalCompact_nerve_iff x le_rfl).2
    fun K _ p c _ hcol hle ↦ ?_
  by_contra hno
  simp only [not_exists] at hno
  have hl := (NerveLimit.isColimitCocone_iff_isLUB p c).1 hcol
  have hb : nerveEquiv (coconeApex c) ≤ (∅ : Set α) := hl.2 (by
    rintro _ ⟨k, rfl⟩
    intro z hz
    exact (hno k fun w _ ↦ (Subsingleton.elim z w) ▸ hz).elim)
  obtain ⟨z, hz⟩ := hx
  exact hb (hle hz)

/-- The nerve of the subsets of a set with at most one element is presentable. -/
theorem isPresentable_nerve_set : IsPresentable.{0} (nerve (Set α)) :=
  (FoundationsSanity.isPresentable_nerve_iff (Set α)).2 ⟨fun S _ ↦ ⟨sSup S, isLUB_sSup S⟩,
    Cardinal.aleph0, Set.univ, Cardinal.isRegular_aleph0, inferInstance,
    fun x _ ↦ isCardinalCompact_nerve_set x, fun x ↦ ⟨{x}, Set.subset_univ _, isLUB_singleton⟩⟩

/-- Example: for `n = 0` the subsets of a set with at most one element, with the cell at the
greatest one, satisfy the first three axioms: these are the truth values and the point. -/
theorem satisfiesBSPAxiomsA1A3_nerve_set :
    SatisfiesBSPAxiomsA1A3.{0} 0 (nerve (Set α)) (topMap α) where
  presentable := isPresentable_nerve_set
  fullyFaithful := fun x y ↦ by
    obtain ⟨E⟩ := (unique_hom_zero (nerveEquiv x) (nerveEquiv y)).1
    have hC := isTerminalHomSpaceNerveOfLE (le_refl (⊤ : (Set α)))
    have hD := isTerminalHomSpaceOfVertexSeparated (fun F G h ↦ vertexSeparated_nerve_zero F G h)
      _ ((Edge.yonedaEquiv_symm_app_zero (nerve.edgeMk E)).trans (Equiv.symm_apply_apply _ _))
      ((Edge.yonedaEquiv_symm_app_one (nerve.edgeMk E)).trans (Equiv.symm_apply_apply _ _))
    have hC' : IsTerminal ((nerve (Set α)).homSpace ((topMap α).app _ x) ((topMap α).app _ y)) := by
      erw [InitialVertex.const_app_zero]
      exact hC
    refine ⟨hD.from _, ⟨?_⟩, ⟨?_⟩⟩
    · rw [hD.hom_ext (Quasicategory.mapHomSpace (topMap α) x y ≫ hD.from _) (𝟙 _)]
      exact RelativeMorphism.Homotopy.refl _
    · rw [hC'.hom_ext (hD.from _ ≫ Quasicategory.mapHomSpace (topMap α) x y) (𝟙 _)]
      exact RelativeMorphism.Homotopy.refl _
  stronglyGenerates := (stronglyGenerates_nerve_iff _).2 fun d ↦ ⟨fun _ hy ↦ hy.1, fun b hb z hz ↦
    hb ⟨fun w _ ↦ Subsingleton.elim z w ▸ hz, nerveEquiv.symm (CellCategory.cell 0),
      (congrArg nerveEquiv (InitialVertex.const_app_zero _ _)).trans (Equiv.apply_symm_apply _ _)⟩
      (Set.mem_univ z)⟩
  internalHoms :=
    haveI : Finite (Set α) := inferInstance
    hasInternalHomsOverCells_frame (topMap α)
  colimitEquations e he := (not_isFundamentalEquation_zero e he).elim

end

/-- Non-example: for `n = 0` the cell at the least truth value is fully faithfully embedded and
has internal homs over it, and does not strongly generate: the greatest truth value is not the
supremum of the least one. -/
theorem not_satisfiesBSPAxiomsA1A3_bot :
    (IsPresentable.{0} (nerve (Set PUnit.{2})) ∧
      (∀ hC : Quasicategory (nerve (Set PUnit.{2})), @Quasicategory.IsFullyFaithful _ _ _ hC
        (const (nerveEquiv.symm ⊥) : nerve (CellCategory.{0} 0) ⟶ nerve (Set PUnit.{2}))) ∧
      HasInternalHomsOverCells (nerve (Set PUnit.{2}))
        (const (nerveEquiv.symm ⊥) : nerve (CellCategory.{0} 0) ⟶ nerve (Set PUnit.{2}))) ∧
    ¬ SatisfiesBSPAxiomsA1A3.{0} 0 (nerve (Set PUnit.{2})) (const (nerveEquiv.symm ⊥)) := by
  refine ⟨⟨isPresentable_nerve_set, fun _ x y ↦ ?_, ?_⟩, fun h ↦ ?_⟩
  · obtain ⟨E⟩ := (unique_hom_zero (nerveEquiv x) (nerveEquiv y)).1
    have hC := isTerminalHomSpaceNerveOfLE (le_refl (⊥ : Set PUnit.{2}))
    have hD := isTerminalHomSpaceOfVertexSeparated (fun F G h ↦ vertexSeparated_nerve_zero F G h)
      _ ((Edge.yonedaEquiv_symm_app_zero (nerve.edgeMk E)).trans (Equiv.symm_apply_apply _ _))
      ((Edge.yonedaEquiv_symm_app_one (nerve.edgeMk E)).trans (Equiv.symm_apply_apply _ _))
    let f : nerve (CellCategory.{0} 0) ⟶ nerve (Set PUnit.{2}) := const (nerveEquiv.symm ⊥)
    have hC' : IsTerminal ((nerve (Set PUnit.{2})).homSpace (f.app _ x) (f.app _ y)) := by
      erw [InitialVertex.const_app_zero]
      exact hC
    refine ⟨hD.from _, ⟨?_⟩, ⟨?_⟩⟩
    · rw [hD.hom_ext (Quasicategory.mapHomSpace f x y ≫ hD.from _) (𝟙 _)]
      exact RelativeMorphism.Homotopy.refl _
    · rw [hC'.hom_ext (hD.from _ ≫ Quasicategory.mapHomSpace f x y) (𝟙 _)]
      exact RelativeMorphism.Homotopy.refl _
  · have : Finite (Set PUnit.{2}) := inferInstance
    exact hasInternalHomsOverCells_frame _
  · have hlub := (stronglyGenerates_nerve_iff _).1 h.stronglyGenerates (⊤ : Set PUnit.{2})
    have hle : (⊤ : Set PUnit.{2}) ≤ ⊥ := hlub.2 (by
      rintro y ⟨-, k, rfl⟩
      exact ((congrArg nerveEquiv (InitialVertex.const_app_zero _ k)).trans
        (Equiv.apply_symm_apply _ _)).le)
    exact hle (Set.mem_univ PUnit.unit)

/-- A map constant at an element fails the equation that makes an object initial unless that
element is the least one. -/
theorem not_mapsToColimit_empty {n : ℕ} {P : Type 1} [Preorder P] (a b : P) (hab : ¬ a ≤ b)
    (Z : CellCategory.{0} n) :
    ¬ MapsToColimit (const (nerveEquiv.symm a) : nerve (CellCategory.{0} n) ⟶ nerve P)
      (equationOf (Functor.empty _) (asEmptyCocone Z)).cocone := by
  rintro ⟨c, hc, -, hcol⟩
  refine hab (((congrArg nerveEquiv (hc.trans (InitialVertex.const_app_zero _ _))).trans
    (Equiv.apply_symm_apply _ _)).symm.le.trans
      (((NerveLimit.isColimitCocone_iff_isLUB _ c).1 hcol).2 ?_))
  rintro _ ⟨k, rfl⟩
  exact ((AsSmall.down (C := Discrete PEmpty.{1})).obj
    ((show ComposableArrows (AsSmall.{1} (Discrete PEmpty.{1})) 0 from k).obj 0)).as.elim

/-- Non-example: for `n = 1` the point, presentable as it is, does not satisfy the first three
axioms under any map: no map goes from `C_0` to the empty category. -/
theorem not_satisfiesBSPAxiomsA1A3_point_one :
    IsPresentable.{0} (nerve (Set PEmpty.{2})) ∧
      ∀ f : nerve (CellCategory.{0} 1) ⟶ nerve (Set PEmpty.{2}),
        ¬ SatisfiesBSPAxiomsA1A3 1 (nerve (Set PEmpty.{2})) f := by
  refine ⟨isPresentable_nerve_set, fun f h ↦ ?_⟩
  obtain ⟨x, hx⟩ : ∃ x : (nerve (CellCategory.{0} 1)) _⦋0⦌,
      x = nerveEquiv.symm (CellCategory.cell (0 : Fin 2)) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : (nerve (CellCategory.{0} 1)) _⦋0⦌,
      y = nerveEquiv.symm CellsOne.none' := ⟨_, rfl⟩
  obtain ⟨g, -, -⟩ := h.fullyFaithful x y
  obtain ⟨v⟩ : Nonempty ((Δ[0] : SSet.{1}) ⟶
      (nerve (Set PEmpty.{2})).homSpace (f.app _ x) (f.app _ y)) := by
    obtain ⟨a, ha⟩ := nerveEquiv.symm.surjective (f.app _ x)
    obtain ⟨b, hb⟩ := nerveEquiv.symm.surjective (f.app _ y)
    rw [← ha, ← hb]
    exact ⟨(isTerminalHomSpaceNerveOfLE (Subsingleton.elim a b).le).from _⟩
  subst hx hy
  obtain ⟨e⟩ := nonempty_edge_of_homSpace _ _ _ (v ≫ g)
  have φ : CellCategory.cell.{0} (0 : Fin 2) ⟶ CellsOne.none' := nerve.homEquiv e
  exact isEmptyElim (φ.hom.hom.toFun (CellCategory.top 0))

open Truncated in
/-- A 2-cell between maps into the nerve of a preorder is a pointwise inequality. -/
theorem le_of_twoCell {P : Type u} [Preorder P] {A : QCat.{u}} {hP : Quasicategory (nerve P)}
    {F G : A ⟶ (⟨nerve P, hP⟩ : QCat.{u})}
    (α : @Quiver.Hom _ (Bicategory.homCategory (B := QCat.{u}) _ _).toQuiver F G)
    (k : A.obj _⦋0⦌) :
    nerveEquiv (F.hom.app _ k) ≤ nerveEquiv (G.hom.app _ k) := by
  have hev : ∀ H : A ⟶ (⟨nerve P, hP⟩ : QCat.{u}),
      nerveEquiv ((evalAt (nerve P) k).app _ (diagramVertex H.hom)) =
        nerveEquiv (H.hom.app _ k) := fun H ↦
    congrArg nerveEquiv ((NerveLimit.evalAt_app k _).trans (InitialVertex.ev_diagramVertex H.hom k))
  let W : MorphismProperty ((truncation 2).obj ((ihom A.obj).obj (nerve P))).HomotopyCategory :=
    fun a b _ ↦ nerveEquiv ((evalAt (nerve P) k).app (op ⦋0⦌) a.as.as) ≤
      nerveEquiv ((evalAt (nerve P) k).app (op ⦋0⦌) b.as.as)
  have : W.ContainsIdentities := ⟨fun _ ↦ le_refl _⟩
  have : W.IsStableUnderComposition := ⟨fun _ _ h₁ h₂ ↦ h₁.trans h₂⟩
  have : W.IsMultiplicative := {}
  have hW := HomotopyCategory.morphismProperty_eq_top (W := W) fun e ↦
    NerveLimit.edge_le ((SSet.Edge.ofTruncated e).map (evalAt (nerve P) k))
  have h : W (CatEnrichedOrdinary.Hom.base α) := by rw [hW]; trivial
  exact ((hev F).symm.le.trans h).trans (hev G).le

/-- Non-example: for `n = 0` the point satisfies the first three axioms and is not universal:
a left adjoint from it to the truth values would send the cell both to the greatest and under
the least one. -/
theorem not_satisfiesBSPAxioms_point :
    SatisfiesBSPAxiomsA1A3.{0} 0 (nerve (Set PEmpty.{2})) (topMap PEmpty) ∧
      ¬ SatisfiesBSPAxioms.{0} 0 (nerve (Set PEmpty.{2})) (topMap PEmpty) := by
  refine ⟨satisfiesBSPAxiomsA1A3_nerve_set, fun h ↦ ?_⟩
  obtain ⟨hD, L, ⟨⟨R, adj, -⟩, ⟨e⟩⟩, -⟩ := h.universal _ (topMap PUnit)
    satisfiesBSPAxiomsA1A3_nerve_set
  let c : (nerve (CellCategory.{0} 0)) _⦋0⦌ := nerveEquiv.symm (CellCategory.cell 0)
  let d : (nerve (Set PUnit.{2})) _⦋0⦌ := nerveEquiv.symm ⊥
  have h₁ : (⊤ : Set PUnit.{2}) ≤ nerveEquiv (L.hom.app _ ((topMap PEmpty).app _ c)) := by
    have := le_of_twoCell (@Iso.inv _ (Bicategory.homCategory (B := QCat.{1}) _ _) _ _ e) c
    exact (congrArg nerveEquiv (InitialVertex.const_app_zero _ c)).symm.le.trans this
  have h₂ : nerveEquiv (L.hom.app _ (R.hom.app _ d)) ≤ (⊥ : Set PUnit.{2}) :=
    (le_of_twoCell adj.counit d).trans (Equiv.apply_symm_apply _ _).le
  have heq : (topMap PEmpty).app _ c = R.hom.app _ d :=
    nerveEquiv.injective (Subsingleton.elim (α := Set PEmpty.{2}) _ _)
  rw [heq] at h₁
  exact (h₁.trans h₂) (Set.mem_univ PUnit.unit)

/-- A composite of reflective adjunctions is reflective. -/
theorem isIso_comp_counit {B : Type*} [Bicategory B] {a b c : B} {f₁ : a ⟶ b} {g₁ : b ⟶ a}
    {f₂ : b ⟶ c} {g₂ : c ⟶ b} (adj₁ : Bicategory.Adjunction f₁ g₁)
    (adj₂ : Bicategory.Adjunction f₂ g₂) [IsIso adj₁.counit] [IsIso adj₂.counit] :
    IsIso (adj₁.comp adj₂).counit := by
  simp only [Bicategory.Adjunction.comp_counit, Bicategory.Adjunction.compCounit,
    bicategoricalComp]
  infer_instance

/-- The identity adjunction is reflective. -/
theorem isIso_id_counit {B : Type*} [Bicategory B] (a : B) :
    IsIso (Bicategory.Adjunction.id a).counit :=
  inferInstanceAs (IsIso (Bicategory.rightUnitor (𝟙 a)).hom)

/-- Unicity: two theories satisfying the four axioms are equivalent, by left adjoints that carry
each embedding of the cells to the other. The composite either way and the identity are both
left adjoints with fully faithful right adjoints that preserve the embedding, so the uniqueness
clause makes them isomorphic. -/
theorem exists_equivalence_of_satisfiesBSPAxioms {n : ℕ} {C D : SSet.{u + 1}}
    {f : nerve (CellCategory.{u} n) ⟶ C} {g : nerve (CellCategory.{u} n) ⟶ D}
    (hf : SatisfiesBSPAxioms n C f) (hg : SatisfiesBSPAxioms n D g) :
    ∃ (L : (⟨C, hf.presentable.1⟩ : QCat.{u + 1}) ⟶ ⟨D, hg.presentable.1⟩)
      (M : (⟨D, hg.presentable.1⟩ : QCat.{u + 1}) ⟶ ⟨C, hf.presentable.1⟩),
      Nonempty (@Iso (_ ⟶ (⟨D, hg.presentable.1⟩ : QCat.{u + 1}))
          (Bicategory.homCategory (B := QCat.{u + 1}) _ _)
          ((ObjectProperty.homMk f : (⟨nerve (CellCategory.{u} n), inferInstance⟩ : QCat) ⟶
            ⟨C, hf.presentable.1⟩) ≫ L) (ObjectProperty.homMk g)) ∧
        Nonempty (@Iso _ (Bicategory.homCategory (B := QCat.{u + 1}) _ _)
          (L ≫ M) (𝟙 (⟨C, hf.presentable.1⟩ : QCat.{u + 1}))) ∧
        Nonempty (@Iso _ (Bicategory.homCategory (B := QCat.{u + 1}) _ _)
          (M ≫ L) (𝟙 (⟨D, hg.presentable.1⟩ : QCat.{u + 1}))) := by
  obtain ⟨_, L, ⟨⟨R, adj, hadj⟩, ⟨e⟩⟩, -⟩ := hf.universal D g hg.toSatisfiesBSPAxiomsA1A3
  obtain ⟨_, M, ⟨⟨S, adj', hadj'⟩, ⟨e'⟩⟩, -⟩ := hg.universal C f hf.toSatisfiesBSPAxiomsA1A3
  obtain ⟨_, L₀, -, uniqC⟩ := hf.universal C f hf.toSatisfiesBSPAxiomsA1A3
  obtain ⟨_, M₀, -, uniqD⟩ := hg.universal D g hg.toSatisfiesBSPAxiomsA1A3
  let _ (a b : QCat.{u + 1}) : Category (a ⟶ b) := Bicategory.homCategory a b
  have : IsIso adj.counit := hadj
  have : IsIso adj'.counit := hadj'
  refine ⟨L, M, ⟨e⟩, ?_, ?_⟩
  · obtain ⟨i⟩ := uniqC (L ≫ M) ⟨S ≫ R, adj.comp adj',
        isIso_comp_counit adj adj'⟩
      ⟨(Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso e M ≪≫ e'⟩
    obtain ⟨j⟩ := uniqC (𝟙 _) ⟨𝟙 _, .id _, isIso_id_counit _⟩ ⟨Bicategory.rightUnitor _⟩
    exact ⟨i.symm ≪≫ j⟩
  · obtain ⟨i⟩ := uniqD (M ≫ L) ⟨R ≫ S, adj'.comp adj,
        isIso_comp_counit adj' adj⟩
      ⟨(Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso e' L ≪≫ e⟩
    obtain ⟨j⟩ := uniqD (𝟙 _) ⟨𝟙 _, .id _, isIso_id_counit _⟩ ⟨Bicategory.rightUnitor _⟩
    exact ⟨i.symm ≪≫ j⟩

end AxiomsSanity

end SSet
