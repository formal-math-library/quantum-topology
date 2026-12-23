/-
The framed skein of series in `z`, completed.
-/
import Canon.Geometry.SkeinCount.SeriesSpace
import Canon.Homfly.FramedSkein
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.RingTheory.LaurentSeries

/-!
# The completed framed skein

The values of skein-valued curve counts are series `∑_{n ≥ n₀} z^n x_n` with each `x_n` a
combination of framed links, modulo the closure of the skein relations.  There is one variable `z`,
and a framing variable `a_j` for each component of the three-manifold.

## Main definitions

* `SkeinsOnBranes.relationClosure`: the closure of the relations.
* `SkeinsOnBranes.CompletedSkein`: the quotient, with the class `SkeinsOnBranes.CompletedSkein.mk`
  of a series.
* `SkeinsOnBranes.CompletedSkein.windingPart`: the part of one winding number, for `S¹ × ℂ`.
-/

open Skein
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ F HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

namespace SeriesSpace

/-- The series as Laurent series in `z` with combinations of links as coefficients. -/
def toHahnModule : SeriesSpace IM M ≃+
    HahnModule ℤ (FramingRing M) (OrientedLinkClass IM M →₀ FramingRing M) where
  toFun f := HahnModule.of (FramingRing M) (HahnSeries.ofSuppBddBelow f.coeff
    (f.2.elim fun n₀ h => ⟨n₀, fun n hn => not_lt.1 fun h' => hn (h n h')⟩))
  invFun x := show seriesSubgroup IM M from
    ⟨((HahnModule.of (FramingRing M)).symm x).coeff,
      ((HahnModule.of (FramingRing M)).symm x).order,
      fun _ hn => HahnSeries.coeff_eq_zero_of_lt_order hn⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The scalars `ℤ[a_j^±]((z))` act on series by multiplication of series in `z`. -/
instance : Module (LaurentSeries (FramingRing M)) (SeriesSpace IM M) :=
  toHahnModule.module _

/-- The series that is one framed link. -/
def link (c : OrientedLinkClass IM M) : SeriesSpace IM M :=
  toHahnModule.symm (HahnModule.of _ (HahnSeries.single 0 (Finsupp.single c 1)))

end SeriesSpace

/-- The power `a_j^k` of the framing variable of the component of the point `m`. -/
def framingPower (m : M) (k : ℤ) : LaurentSeries (FramingRing M) :=
  HahnSeries.single 0 (.single (.single (m : ConnectedComponents M) k) 1)

variable [IsManifold IM ∞ M]

/-- The framed HOMFLYPT relations: `L₊ - L₋ = z L₀` for the skein triples, `L' = a_j L` for a
positive twist in the framing of a circle of `L` in the `j`-th component of `M`, and
`z (L ⊔ O) = (a_j - a_j⁻¹) L` for a trivial circle `O` in a ball of that component which misses
`L`. -/
def relators (o : Manifold.Orientation IM M) : Set (SeriesSpace IM M) :=
  {x | ∃ (n m : ℕ) (bp bm : Fin n → ℝ × ℝ → M) (bz : Fin m → ℝ × ℝ → M)
      (hp : IsBandFamily IM bp) (hm : IsBandFamily IM bm) (hz : IsBandFamily IM bz),
      Homfly.IsFramedSkeinTriple o bp bm bz ∧
      x = .link (.mk bp hp) - .link (.mk bm hm) -
        (HahnSeries.single 1 1 : LaurentSeries (FramingRing M)) • .link (.mk bz hz)} ∪
    {x | ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (k : Fin n) (c : ℝ × ℝ → M) (hb : IsBandFamily IM b)
      (hc : IsBandFamily IM (Function.update b k c)), IsFramingTwistAt o b k c ∧
      x = .link (.mk _ hc) - framingPower (b k 0) 1 • .link (.mk b hb)} ∪
    {x | ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (φ : EuclideanSpace ℝ (Fin 3) → M)
      (hb : IsBandFamily IM b) (hb' : IsBandFamily IM (Fin.append b (Homfly.circleBand φ))),
      IsOrientedBall o φ ∧ Disjoint (φ '' standardBall) (bandSet b) ∧
      x = (HahnSeries.single 1 1 : LaurentSeries (FramingRing M)) • .link (.mk _ hb') -
        (framingPower (φ 0) 1 - framingPower (φ 0) (-1)) • .link (.mk b hb)}

/-- The `z`-adic closure of the submodule that the relations span: the series which agree in every
degree below `N`, for each `N`, with an element of it. -/
def relationClosure (o : Manifold.Orientation IM M) :
    Submodule (LaurentSeries (FramingRing M)) (SeriesSpace IM M) where
  carrier := {f | ∀ N : ℤ, ∃ x ∈ Submodule.span (LaurentSeries (FramingRing M)) (relators o),
    ∀ n < N, x.coeff n = f.coeff n}
  zero_mem' _ := ⟨0, Submodule.zero_mem _, fun _ _ => rfl⟩
  add_mem' hf hg N :=
    let ⟨x, hx, hx'⟩ := hf N
    let ⟨y, hy, hy'⟩ := hg N
    ⟨x + y, Submodule.add_mem _ hx hy, fun n hn => congrArg₂ (· + ·) (hx' n hn) (hy' n hn)⟩
  smul_mem' r f hf N := by
    obtain ⟨x, hx, hx'⟩ := hf (N - r.order)
    refine ⟨r • x, Submodule.smul_mem _ _ hx, fun n hn => sub_eq_zero.1 ?_⟩
    change SeriesSpace.coeff (r • x - r • f) n = 0
    rw [← smul_sub]
    refine (HahnModule.coeff_smul r (SeriesSpace.toHahnModule (x - f)) n).trans
      (Finset.sum_eq_zero fun ij hij => ?_)
    obtain ⟨hi, -, h⟩ := (Finset.mem_vaddAntidiagonal _ _).1 hij
    have h1 := HahnSeries.order_le_of_coeff_ne_zero hi
    have h2 : ij.1 + ij.2 = n := h
    exact (congrArg _ (sub_eq_zero.2 (hx' ij.2 (by omega)))).trans (smul_zero _)

/-- The **completed framed skein** of an oriented three-manifold `M`: the formal sums
`∑_{n ≥ n₀} z^n x_n`, with each `x_n` a combination over `ℤ[a_j^±]` of framed oriented links, modulo
the `z`-adic closure of the relations `L₊ - L₋ = z L₀`, `L' = a_j L` for a positive twist in the
`j`-th component of `M`, and `z (L ⊔ O) = (a_j - a_j⁻¹) L` for a split unknot `O` there.  There is
one variable `z`, and one variable `a_j` for each component of `M`.

It is the `z`-adic completion of the framed skein of `M`, that is of the tensor product over
`ℤ[z^±]` of the skeins of the components over `ℤ[a^±, z^±]`
(`SkeinsOnBranes.exists_limit_tensorSkein`).  If the components are finitely many solid tori, as for
the conormal of a link, the framed skein maps injectively to it
(`SkeinsOnBranes.exists_injective_tensorSkein`).

See more: ekholm-shende-skeins-branes p.40
See more: ekholm-shende-skeins-branes p.14
See more: ekholm-shende-skeins-branes p.6
Convention: integer coefficients, as for integral schemes; completed in z, so that z-adically convergent sums of relations vanish. -/
def CompletedSkein (o : Manifold.Orientation IM M) : Type _ :=
  SeriesSpace IM M ⧸ relationClosure o
deriving AddCommGroup, Module (LaurentSeries (FramingRing M))

/-- The class of a series in the completed skein. Two series have one class exactly if below each
degree they differ by a combination of the relations: `SkeinsOnBranes.CompletedSkein.mk_eq_mk_iff`.

See more: ekholm-shende-skeins-branes p.40 -/
def CompletedSkein.mk (o : Manifold.Orientation IM M) : SeriesSpace IM M →+ CompletedSkein o :=
  (Submodule.mkQ (relationClosure o)).toAddMonoidHom

/-- The series has winding number `k`: it is a series of links in `S¹ × ℂ` each of which has a
representative whose centre lines have angles that, lifted to the real line, grow by turns adding
up to `k`. The winding number of one link is the sum of the degrees of its components:
`SkeinsOnBranes.hasWinding_link_iff`. -/
def SeriesSpace.HasWinding (f : SeriesSpace ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)) (k : ℤ) : Prop :=
  ∀ m : ℤ, ∀ c ∈ (f.coeff m).support,
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → Circle × ℂ) (hb : IsBandFamily ((𝓡 1).prod 𝓘(ℝ, ℂ)) b)
      (g : Fin n → ℝ → ℝ),
      OrientedLinkClass.mk b hb = c ∧
        (∀ i, Continuous (g i) ∧ ∀ θ, Circle.exp (g i θ) = (b i (θ, 0)).1) ∧
        ∑ i, (g i 1 - g i 0) = 2 * Real.pi * k

/-- The part of **winding number `k`** of the completed skein of the solid torus `S¹ × ℂ`: the
classes of the series of links which run `k` times around the circle, all components together.  The
parts are independent (`SkeinsOnBranes.iSupIndep_windingPart`).

See more: standard textbooks
Convention: winding is counted in the first factor, with the circle's standard direction. -/
def CompletedSkein.windingPart (o : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ))
    (k : ℤ) : AddSubgroup (CompletedSkein o) where
  carrier := {x | ∃ f, CompletedSkein.mk o f = x ∧ f.HasWinding k}
  zero_mem' := ⟨0, map_zero _, fun _ _ hc => absurd hc (Finset.notMem_empty _)⟩
  add_mem' := by
    classical
    rintro _ _ ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    exact ⟨f + g, map_add _ _ _, fun m c hc =>
      (Finset.mem_union.1 (Finsupp.support_add hc)).elim (hf m c) (hg m c)⟩
  neg_mem' := by
    rintro _ ⟨f, rfl, hf⟩
    exact ⟨-f, map_neg _ _, fun m c hc => hf m c (by rwa [← Finsupp.support_neg])⟩

end SkeinsOnBranes
