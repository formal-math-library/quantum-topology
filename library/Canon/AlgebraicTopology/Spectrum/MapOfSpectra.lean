import Canon.AlgebraicTopology.Spectrum.Basic

/-!
# Maps of coordinate-free spectra

A spectrum `E` indexed on the finite-dimensional subspaces `V` of a real inner product space `U`
has based spaces `E V` and, for `V ≤ W`, structure homeomorphisms
`σ : E V → Ω^{W - V} (E W)`, where `W - V` is the orthogonal complement of `V` in `W`
(`CoordinateFree.Spectrum`, with `σ` given by `CoordinateFree.Prespectrum.adjointStructureMap`).
A map of spectra is a family of based maps of the spaces `E V` that commutes with the structure
homeomorphisms.

## Main definitions

* `CoordinateFree.Spectrum.Map E E'`: the maps of spectra from `E` to `E'`.
* `CoordinateFree.Spectrum.Map.id`, `CoordinateFree.Spectrum.Map.comp`: the identity map and the
  levelwise composite.
-/

universe u v

open CategoryTheory OnePoint

namespace CoordinateFree.Spectrum

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}

/-- A **map of spectra** `f : E → E'` between spectra indexed on the indexing spaces `V` of `U`:
a based map `f_V : E V → E' V` for each indexing space `V` such that, for all `V ≤ W`,
`σ' ∘ f_V = Ω^{W - V} (f_W) ∘ σ` as maps from `E V` to `Ω^{W - V} (E' W)`, where `σ` and `σ'` are
the structure homeomorphisms of `E` and `E'` and `Ω^{W - V} (f_W)` is composition of a loop
`S^{W - V} → E W` with `f_W`.

Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.23.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §1; Cohen,
Bundles, Homotopy, and Manifolds, Definition 10.6
Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.22.
See more: Elmendorf, Kriz, Mandell, May, Modern foundations for stable homotopy theory, §1; Cohen,
Bundles, Homotopy, and Manifolds, Definition 10.6 -/
@[ext]
structure Map (E E' : Spectrum.{u, v} A) where
  /-- The map `f_V : E V → E' V` for each indexing space `V`. -/
  toFun : ∀ V : A, C(E.obj.space V, E'.obj.space V)
  /-- Each `f_V` preserves the base point. -/
  map_base : ∀ V : A, toFun V (E.obj.base V) = E'.obj.base V
  /-- The maps commute with the structure homeomorphisms: for `x` in `E V`, the loop `σ' (f_V x)`
  in `E' W` is the loop `σ x` in `E W` followed by `f_W`. -/
  comm : ∀ (V W : A) (h : V.1 ≤ W.1) (x : E.obj.space V),
    (E'.obj.adjointStructureMap V W h (toFun V x)).1 =
      (toFun W).comp (E.obj.adjointStructureMap V W h x).1

namespace Map

/-- The identity map of a spectrum: the identity of each space `E V`. -/
def id (E : Spectrum.{u, v} A) : Map E E where
  toFun _ := ContinuousMap.id _
  map_base _ := rfl
  comm := by intros; rfl

/-- The composite of two maps of spectra, taken levelwise: `(g ∘ f)_V = g_V ∘ f_V`. -/
def comp {E E' E'' : Spectrum.{u, v} A} (g : Map E' E'') (f : Map E E') : Map E E'' where
  toFun V := (g.toFun V).comp (f.toFun V)
  map_base V := by rw [ContinuousMap.comp_apply, f.map_base, g.map_base]
  comm := by
    intros
    simp only [ContinuousMap.comp_apply, g.comm, f.comm, ContinuousMap.comp_assoc]

end Map

end CoordinateFree.Spectrum
