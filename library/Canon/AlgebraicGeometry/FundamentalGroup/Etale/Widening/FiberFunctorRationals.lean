import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Instances.RatLemmas
import Canon.AlgebraicGeometry.FundamentalGroup.Etale

open CategoryTheory

noncomputable section

namespace RationalsFiberFunctor

/-- The projection `X × {0, 1} → X` is a covering map for every space `X : Type`: the whole of `X`
is
evenly covered, with two sheets.
Original citation: Poonen, Rational Points on Varieties, §3.5.9.1.
See more: Lenstra, Galois theory for schemes, Introduction; 3.7; Nicolaescu, Lectures on the Geometry
of Manifolds, Example 6.2.2.

Catalogue: nt-con-fiber-functor. -/
theorem isCoveringMap_fst_fin_two (X : Type) [TopologicalSpace X] :
    IsCoveringMap (Prod.fst : X × Fin 2 → X) := fun _ =>
  IsEvenlyCovered.to_isEvenlyCovered_preimage
    ⟨inferInstance, Set.univ, trivial, isOpen_univ, isOpen_univ,
      { toFun e := (⟨e.1.1, trivial⟩, e.1.2)
        invFun p := ⟨(p.1.1, p.2), trivial⟩
        left_inv _ := rfl
        right_inv _ := rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }, fun _ => rfl⟩

/-- The trivial double cover `X × {0, 1} → X` of a space `X`, as an object of `Covers_X`.
Original citation: Poonen, Rational Points on Varieties, §3.5.9.1.
See more: Lenstra, Galois theory for schemes, Introduction; 3.7; Nicolaescu, Lectures on the Geometry
of Manifolds, Example 6.2.2.

Catalogue: nt-con-fiber-functor. -/
def trivialDouble (X : Type) [TopologicalSpace X] : (TopCat.of X).Cover :=
  ⟨Over.mk (TopCat.ofHom ⟨(Prod.fst : X × Fin 2 → X), continuous_fst⟩),
    isCoveringMap_fst_fin_two X⟩

/-- The swap `(x, i) ↦ (x, 1 - i)` of the two sheets of the trivial double cover, a morphism of
covers over `X`.
Original citation: Poonen, Rational Points on Varieties, §3.5.9.1.
See more: Lenstra, Galois theory for schemes, Introduction; 3.7; Nicolaescu, Lectures on the Geometry
of Manifolds, Example 6.2.2.

Catalogue: nt-con-fiber-functor. -/
def swap (X : Type) [TopologicalSpace X] : trivialDouble X ⟶ trivialDouble X :=
  ObjectProperty.homMk (Over.homMk
    (TopCat.ofHom ⟨fun p : X × Fin 2 => (p.1, Fin.rev p.2),
      continuous_fst.prodMk
        ((continuous_of_discreteTopology (f := (Fin.rev : Fin 2 → Fin 2))).comp continuous_snd)⟩)
    (by ext; rfl))

/-- The fibre functor `F_x` takes the value of cardinality `2` at the trivial double cover of any
space `X : Type`, at any point `x`.
Original citation: Poonen, Rational Points on Varieties, §3.5.9.1.
See more: Lenstra, Galois theory for schemes, Introduction; 3.7; Nicolaescu, Lectures on the Geometry
of Manifolds, Example 6.2.2.
Catalogue: nt-con-fiber-functor. -/
theorem card_fiber_trivialDouble (X : Type) [TopologicalSpace X] (x : X) :
    Nat.card ((TopCat.Cover.fiberFunctor (X := TopCat.of X) x).obj (trivialDouble X)) = 2 := by
  let e : (TopCat.Cover.fiberFunctor (X := TopCat.of X) x).obj (trivialDouble X) ≃ Fin 2 :=
    { toFun p := p.1.2
      invFun i := ⟨(x, i), rfl⟩
      left_inv p := Subtype.ext (Prod.ext (p.2 : p.1.1 = x).symm rfl)
      right_inv _ := rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The rationals are not path connected: `ℚ` is totally disconnected and has two distinct points,
`0` and `1`. This
negates the first of the hypotheses usually put on `X`.
Original citation: Poonen, Rational Points on Varieties, §3.5.9.1.
See more: Stacks Project, Tag 04MC; Friedl, Algebraic topology I-VI.
Catalogue: nt-con-fiber-functor. -/
theorem not_pathConnectedSpace_rat : ¬ PathConnectedSpace ℚ := fun _ =>
  zero_ne_one (α := ℚ) (isPreconnected_univ.subsingleton (Set.mem_univ 0) (Set.mem_univ 1))

/-- The rationals are not locally path connected: the path component of `0` in `ℚ` is `{0}`,
which is not open. This negates the second of the hypotheses usually put on `X`.
Original citation: Poonen, Rational Points on Varieties, §3.5.9.1.
See more: Stacks Project, Tag 04MC; Friedl, Algebraic topology I-VI.
Catalogue: nt-con-fiber-functor. -/
theorem not_locallyPathConnectedSpace_rat : ¬ LocallyPathConnectedSpace ℚ := by
  intro _
  have hs : pathComponent (0 : ℚ) = {0} :=
    Set.Subset.antisymm
      ((pathComponent_subset_component 0).trans (connectedComponent_eq_singleton 0).le)
      (Set.singleton_subset_iff.mpr (mem_pathComponent_self 0))
  have ho : IsOpen ({0} : Set ℚ) := hs ▸ IsOpen.pathComponent 0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho 0 rfl
  obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
  have hq : q ∈ Metric.ball (0 : ℚ) ε := by
    rw [Metric.mem_ball, Rat.dist_eq, Rat.cast_zero, sub_zero, abs_of_pos hq0]
    exact hqε
  have h0 : q = 0 := hball hq
  rw [h0, Rat.cast_zero] at hq0
  exact lt_irrefl _ hq0

/-- The fibre functor `F_0` over the rationals takes the value of cardinality `2` at the trivial
double cover `ℚ × {0, 1} → ℚ`, though `ℚ` is neither path connected nor locally path connected.
Original citation: Poonen, Rational Points on Varieties, §3.5.9.1.
See more: Stacks Project, Tag 04MC; Friedl, Algebraic topology I-VI.
Catalogue: nt-con-fiber-functor. -/
theorem card_fiber_rat :
    Nat.card ((TopCat.Cover.fiberFunctor (X := TopCat.of ℚ) 0).obj (trivialDouble ℚ)) = 2 :=
  card_fiber_trivialDouble ℚ 0

/-- The fibre functor `F_0` over the rationals sends the swap of the two sheets to a map of the
fibre that is not the identity: it moves `(0, 0)` to `(0, 1)`.
Original citation: Poonen, Rational Points on Varieties, §3.5.9.1.
See more: Stacks Project, Tag 04MC; Friedl, Algebraic topology I-VI.
Catalogue: nt-con-fiber-functor. -/
theorem fiberFunctor_map_swap_rat_ne_id :
    (TopCat.Cover.fiberFunctor (X := TopCat.of ℚ) 0).map (swap ℚ) ≠ 𝟙 _ := by
  intro h
  let y : (TopCat.Cover.fiberFunctor (X := TopCat.of ℚ) 0).obj (trivialDouble ℚ) :=
    ⟨((0 : ℚ), (0 : Fin 2)), rfl⟩
  let y' : (TopCat.Cover.fiberFunctor (X := TopCat.of ℚ) 0).obj (trivialDouble ℚ) :=
    ⟨((0 : ℚ), (1 : Fin 2)), rfl⟩
  have hy : (TopCat.Cover.fiberFunctor (X := TopCat.of ℚ) 0).map (swap ℚ) y = y' :=
    Subtype.ext rfl
  have h1 := congrArg (fun g => g y) h
  simp only [types_id_apply] at h1
  rw [hy] at h1
  have h2 : (1 : Fin 2) = 0 := congrArg (fun p => p.1.2) h1
  exact absurd h2 (by decide)

/-- The same value over `ℝ`, which is path connected and locally path connected: the standard case.
(Local simple connectedness, the usual third hypothesis, has no Mathlib class; `ℝ` is convex.)
Original citation: Poonen, Rational Points on Varieties, §3.5.9.1.
See more: Stacks Project, Tag 04MC; Friedl, Algebraic topology I-VI.
Catalogue: nt-con-fiber-functor. -/
theorem card_fiber_real :
    PathConnectedSpace ℝ ∧ LocallyPathConnectedSpace ℝ ∧
      Nat.card ((TopCat.Cover.fiberFunctor (X := TopCat.of ℝ) 0).obj (trivialDouble ℝ)) = 2 :=
  ⟨inferInstance, inferInstance, card_fiber_trivialDouble ℝ 0⟩

end RationalsFiberFunctor
