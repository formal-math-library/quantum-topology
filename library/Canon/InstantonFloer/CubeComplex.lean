/-
The cube complex of a cube of resolutions in singular instanton homology: the filtered complex
whose spectral sequence is the spectral sequence of the cube.
-/
import Canon.InstantonFloer.CubeFamily
import Canon.InstantonFloer.ResolutionCube
import Canon.Lemmas.FurtherProofs.SingularCube.FamilyOrientation

/-!
# The cube complex of a cube of resolutions

Kronheimer and Mrowka's spectral sequence of a cube of resolutions is the spectral sequence of a
filtered complex, the cube complex.  Its group is the sum `C = ⊕ C_v` of the instanton chain
groups of the links `K_v` over the vertices `v` of the cube `{0, 1}^N`.  Its differential is a
sum of maps `f_vu : C_v → C_u`, one for each pair of vertices `v ≥ u`:

* `f_vv = (-1)^{∑ v_i} d_v`, the differential of the instanton complex of `K_v` with a sign;
* for an edge of the cube, where `v` is `u` with the coordinate `i` raised from `0` to `1`,
  `f_vu = (-1)^{δ̃(v, u)} m_vu`, where `m_vu` is the chain map of the cobordism `S_vu` with its
  I-orientation, which counts the isolated solutions on the cobordism, and
  `δ̃(v, u) = ∑_{k ≥ i} v_k`;
* for `v ≥ u` that differ in more coordinates, `f_vu = (-1)^{s(v, u)} m̆_vu`, where `m̆_vu` counts
  the isolated points of a parametrised moduli space over the metrics on `S_vu` that translate
  the pieces in the balls of the crossings against each other, up to simultaneous translation,
  for orientations of these spaces of metrics that are composed along the faces.

The complex is filtered by the sum of the coordinates of the vertices, which the differential
does not raise.  The first page of its spectral sequence is the sum of the groups `I♯(K_v)`,
the first differential is `∑ (-1)^{δ̃(v, u)} I♯(S_vu)`, and the homology of the complex is the
group `I♯(K)` of the link of the diagram.

## Main definitions

* `SingularInstanton.cubeExponent`: the exponent `s` of the signs.
* `SingularInstanton.IsMetricOrientation ε`: orientations of the spaces of metrics `G_vu` that
  satisfy Lemma 6.2 and are given on the edges by formula (41).
* `SingularInstanton.IsCubeComplexOf D m d F`: a filtered group with an endomorphism is the
  pair `(C, F)` built from a cube of chain groups with given differentials at the vertices and
  given maps for all pairs of vertices `v > u`.
* `SingularInstanton.ResolutionCubeData.IsCubeComplex X d F`: a filtered group with an
  endomorphism is the cube complex of the cube of resolutions `X` for some admissible choices.
-/

open scoped Manifold Quaternion

noncomputable section

namespace SingularInstanton

/-! ### The signs -/

variable {N : ℕ}

/-- The exponent `s(v, u) = ½ |v - u|₁ (|v - u|₁ - 1) + ∑ vᵢ` that turns the counts `m̆_vu` into
the components `f_vu` of the differential of the cube. -/
def cubeExponent (v u : Fin N → Fin 2) : ℕ :=
  (differing v u).card * ((differing v u).card - 1) / 2 + ∑ k, (v k : ℕ)

/-- `ε v u` is, for every pair of vertices `v > u`, the orientation of the space `G_vu = ℝ^I` of
metrics, `I` the support of `v - u`, as a sign relative to the coordinates in increasing order.
The orientations are those of Kronheimer and Mrowka: on an edge, where `v` is `u` with the
coordinate `i` raised to `1`, the sign is `(-1)^{δ(v, u)}` with `δ(v, u) = ∑_{l < i} v_l`, and for
`w > v > u` the identification `G_wu ≅ G_wv × G_vu` preserves the orientations: the sign of `G_wu`
is the product of those of the factors and of `-1` for each coordinate of `G_vu` that precedes
one of `G_wv`.

See more: kronheimer-mrowka-unknot-detector p.82
See more: kronheimer-mrowka-unknot-detector p.91
Convention: an orientation of `ℝ^I` is given by its sign relative to the standard basis in increasing order of the coordinates; the source's explicit choice (41) is fixed on the edges; values at pairs with `v > u` false are not used. -/
def IsMetricOrientation (ε : (Fin N → Fin 2) → (Fin N → Fin 2) → ℤ) : Prop :=
  (∀ (u : Fin N → Fin 2) (i : Fin N), u i = 0 →
    ε (Function.update u i 1) u =
      (-1) ^ (∑ l ∈ Finset.Iio i, (Function.update u i 1 l : ℕ))) ∧
    ∀ w v u : Fin N → Fin 2, v < w → u < v →
      ε w u = ε w v * ε v u *
        (-1) ^ (∑ i ∈ differing w v, ((Finset.Iio i).filter fun j => j ∈ differing v u).card)

/-! ### Complexes on a cube of chain groups -/

/-- The filtered group `(C, d, F)` with the endomorphism `d` is the one that is built from a cube
of chain groups and maps between them.  The chain group of the vertex `v` of the cube
`{0, 1}^N` is `M v`, with the differential `D v`; and for every pair of vertices `v > u` the
homomorphism `m v u` of the chain groups is the map of the pair, `m̆_vu`, with the orientations of
the moduli spaces and of the parameters applied.

The conditions are: there is an isomorphism `e` from `C` onto the sum of the chain groups of
all the vertices such that

* the step `F q` of the filtration is the sum of the chain groups of the vertices `v` with
  `∑ v_k ≤ -q`;
* the part of `d` from the vertex `v` to the vertex `u` is zero unless `u ≤ v`, so that `d` is
  a sum of maps `f_vu` over the pairs `v ≥ u`;
* `f_vv` is `(-1)^{∑ v_k}` times the differential of the vertex `v`;
* for `v > u` the part `f_vu` is `(-1)^{s(v, u)} m v u`; here `s` is `cubeExponent`.

So the data determine all the parts of `d`.  That `d ∘ d = 0` is not part of this: it holds
exactly when the composites of the parts between any two vertices add up to zero, a property
of the data.

See more: kronheimer-mrowka-unknot-detector p.90
See more: kronheimer-mrowka-unknot-detector p.89
See more: kronheimer-mrowka-unknot-detector p.91
Convention: for given groups, differentials and maps `m̆` of the pairs, whichever orientations they were counted with; decreasing filtration, given up to isomorphism. -/
def IsCubeComplexOf {M : (Fin N → Fin 2) → Type} [∀ v, AddCommGroup (M v)]
    (D : ∀ v, M v →+ M v) (m : ∀ v u : Fin N → Fin 2, u < v → M v →+ M u)
    {C : Type} [AddCommGroup C] (d : C →ₗ[ℤ] C) (F : ℤ → Submodule ℤ C) : Prop :=
  ∃ e : C ≃+ DirectSum (Fin N → Fin 2) M,
    (∀ (q : ℤ) (x : C), x ∈ F q ↔ ∀ v : Fin N → Fin 2, -q < ∑ k, ((v k : ℕ) : ℤ) → e x v = 0) ∧
    (∀ (v u : Fin N → Fin 2) (c : M v), ¬u ≤ v → e (d (e.symm (DirectSum.of M v c))) u = 0) ∧
    (∀ (v : Fin N → Fin 2) (c : M v),
      e (d (e.symm (DirectSum.of M v c))) v = (-1 : ℤ) ^ (∑ k, (v k : ℕ)) • D v c) ∧
    ∀ (v u : Fin N → Fin 2) (h : u < v) (c : M v),
      e (d (e.symm (DirectSum.of M v c))) u =
        (-1 : ℤ) ^ cubeExponent v u • m v u h c

/-- The value chosen for a pair of vertices: `a` when they span an edge of the cube and `b` when
they differ in more coordinates. -/
def edgeCase {α : Type*} (v u : Fin N → Fin 2) (a b : α) : α :=
  if (differing v u).card = 1 then a else b

/-- The functions `χ` by which the pieces are moved: smooth functions on the sphere, not negative
and with sum at most one, such that `χ i` is `1` on the ball `B i`. -/
def IsPieceFunctions (B : Fin N → Set ℍ[ℝ]) (χ : Fin N → ℍ[ℝ] → ℝ) : Prop :=
  (∀ i, SmoothOn (χ i) (Metric.sphere 0 1)) ∧ (∀ x, (∀ i, 0 ≤ χ i x) ∧ ∑ i, χ i x ≤ 1) ∧
    ∀ i, ∀ x ∈ B i, χ i x = 1

/-! ### The cube complex of a cube of resolutions -/

namespace ResolutionCubeData

variable {P : Diagram.PD} {o : P.Orientation} (X : ResolutionCubeData P o)

/-- The filtered differential group `(C, d, F)` is a cube complex of the cube of resolutions `X`
of a diagram with `N` crossings: the complex `(C, F)` of Kronheimer and Mrowka on the whole cube
of unreduced instanton chain groups, with its filtration.  The cube-of-resolutions spectral
sequence of the diagram is the spectral sequence of this filtered group (`FilteredComplex.page`).

The conditions are: there is an isomorphism from `C` onto the sum `⊕ C_v`, over the vertices `v`
of the cube `{0, 1}^N`, of the chain groups `C_v` of the instanton complexes of the links
`K_v♯` formed with the data of `X`, such that

* `F q` is the sum of the groups `C_v` over the vertices with `∑ v_i ≤ -q`: the filtration of
  the cube by the coordinate sum;
* `d` is a sum of maps `f_vu : C_v → C_u` over the pairs of vertices `v ≥ u`, so that it
  preserves the filtration;
* `f_vv = (-1)^{∑ v_i} d_v`, where `d_v` is the differential of the instanton complex of `K_v♯`,
  which counts the trajectories of index one;
* for every edge of the cube, where `v` is `u` with a coordinate `i` changed from `0` to `1`,
  `f_vu = (-1)^{δ̃(v, u)} m_vu` with `δ̃(v, u) = ∑_{k ≥ i} v_k`, where `m_vu` is the chain map of
  the cobordism `S_vu` with its I-orientation (`SingularInstanton.cobordismChainMap`), with the
  signs of the almost complex structure and the orientations of the base points of `X`;
* for `v > u` that differ in a set `I` of two or more coordinates,
  `f_vu = (-1)^{s(v, u)} m̆_vu`, where `s(v, u) = ½ |v - u|₁ (|v - u|₁ - 1) + ∑ v_i` and `m̆_vu`
  (`SingularInstanton.TranslationFamily.chainMap`) counts the isolated points of the
  parametrised moduli space of solutions over the space of metrics `G_vu = ℝ^I`
  (`SingularInstanton.IsFamilyStructure`), in which the pieces of the cobordism in the balls of the
  crossings in `I` are translated by independent times, modulo simultaneous translation.  The moduli
  space is oriented fibre first and its quotient with the translations first; `G_vu` is oriented by
  `ε v u`, for orientations `ε` as in `SingularInstanton.IsMetricOrientation`.  The perturbations
  `f` over all these families are compatible where the metrics break, and the moduli spaces are
  regular up to dimension one (`SingularInstanton.IsFamilyPerturbation`); functions `χ i` as in
  `SingularInstanton.IsPieceFunctions` carry the bundle data of the cobordism along with the pieces.
  Some choice of `ε`, `f` and `χ` gives all these maps.  The equation `d ∘ d = 0` is not required:
  it is Proposition 6.7 about these maps.

On an edge `Ğ_vu` is a point with the sign `(-1)^δ` and `s + δ ≡ δ̃`, so the descriptions agree.

See more: kronheimer-mrowka-unknot-detector p.90
See more: kronheimer-mrowka-unknot-detector p.91
See more: kronheimer-mrowka-unknot-detector p.110
Convention: perturbations over the families of metrics are chosen, not fixed, and regular up to dimension one; the spectral sequence is given by its filtered complex, up to isomorphism; decreasing filtration, step `q` the vertices with `∑ v_i ≤ -q`; `Ğ_vu` is presented by the translations of sum zero. -/
def IsCubeComplex {C : Type} [AddCommGroup C] (d : C →ₗ[ℤ] C) (F : ℤ → Submodule ℤ C) :
    Prop :=
  let V := fun s => (X.ball s).arcLink.complement
  let g := fun s => (X.aux s).metric
  let B := fun i => crossingBalls X.chart {i}
  let S := fun v u (h : u < v) => hopfSurface (X.surface v u h.le).carrier (X.ball u)
  let K := fun v u (h : u < v) => X.cobordism v u h.le
  (∀ v u (h : u < v), IsFamilyStructure v u B (S v u h) (K v u h).metric) ∧
  ∃ ε f χ, IsMetricOrientation ε ∧ IsPieceFunctions B χ ∧ IsFamilyPerturbation X.aux K B χ 1 f ∧
    IsCubeComplexOf (fun v => floerDifferential (X.aux v) (X.field v))
      (fun v u h => ε v u • edgeCase v u
        (cobordismChainMap (K v u h) (X.complex v u h.le) (X.hasNoClosedComponent v u h.le)
          (X.isRegular v u h.le) ⟨X.base v, X.base_isFraming v⟩ ⟨X.base u, X.base_isFraming u⟩)
        (TranslationFamily.chainMap (differing v u) (differing_nonempty h)
          (movedSlice B (differing v u) (S v u h) (K v u h).sheet)
          (movedGram B (differing v u) (K v u h).metric) (staticPerturbation V g v u (f v u))
          (carriedConnection χ (K v u h).model)
          (movedGram B (differing v u) (X.complex v u h.le).toFun) χ (X.base v) (X.base u))) d F

end ResolutionCubeData

end SingularInstanton
