import Canon.AlgebraicTopology.Spectrum.Equivariant.CofiberSequence.LoopInclusion
import Canon.AlgebraicTopology.Spectrum.Equivariant.CofiberSequence.Widening.CheckOrthogonalFiberComparison
import Canon.AlgebraicTopology.Spectrum.Equivariant.HomotopyFiberLoops
import Canon.AlgebraicTopology.Spectrum.Equivariant.StrictFiber.Sanity
import Canon.AlgebraicTopology.Spectrum.Equivariant.StrongLevelFibration.Sanity
import Canon.Lemmas.OrthogonalSpectrum.Const

/-!
# Tests for `OrthogonalGSpectrum.homotopyFiberWithMaps`

The triple `homotopyFiberWithMaps f` consists of the homotopy fiber `F(f)` and the morphisms
`i : ΩY ⟶ F(f)` and `p : F(f) ⟶ X`; below `incl f` and `proj f` are its two morphisms, and `p` is
`OrthogonalGSpectrum.homotopyFiberProj f`.

## The homotopy fiber and the projection

* `range_val_fiber`, `fiber_structure`: the levels of `F(f)` are the spaces of the pairs of a
  path from the base point and a point at whose image it ends, and the group, the orthogonal
  groups and the structure maps act on the path pointwise and on the point as in `X`.
* `proj_eq_homotopyFiberProj`, `homotopyFiberProj_apply`: the morphism `p` of the triple is
  `homotopyFiberProj f`, which sends a pair to its point.
* `homotopyFiberProj_path`, `existsUnique_homotopyFiberProj_eq`: a point of `F(f)` is a path from
  the base point to the image of its projection, and the points of `F(f)` over a point `x` are
  the paths from the base point to the image of `x`, each once.
* `homotopyFiberProj_act`, `exists_homotopy_homotopyFiberProj`: `p` commutes with the actions,
  and the composite of `p` with `f` is null-homotopic at each level.

## The morphism from the loop spectrum

* `incl_apply`, `range_path_incl`: the morphism `i` sends a loop to the pair of itself and the
  base point, and the loops are the paths which start and end at the base point.
* `incl_pointwise`: the group, the orthogonal groups and the structure maps act on loops
  pointwise.
* `range_incl`, `incl_comp_proj`, `existsUnique_comp_incl_eq`, `exists_homeomorph_strictFiber_proj`:
  the loop spectrum is the strict fiber of the projection `p` from the homotopy fiber to `X`.
* `isEmbedding_incl`: `i` is a topological embedding at each level.

## Examples

* `incl_sphere`, `not_injective_homotopyFiberProj_sphere`: for the identity of the sphere
  spectrum `i` is not surjective and not constant at the level `1`, and `p` is not injective
  there.
* `bijective_incl_of_subsingleton`: when `X` is a point, `i` is a bijection.
* `bijective_homotopyFiberProj_of_subsingleton`: when `Y` is a point, `p` is a bijection.
* `incl_boolSpectrum`: a spectrum with discrete levels has a trivial loop spectrum.
* `incl_realLine`, `homotopyFiberProj_realLine`, `fiber_realLine`: computed values in the
  spectrum with the real line at each level, for the loop `t ↦ t² (1 - t)` and for the path
  `t ↦ t` from `0` to `1`; the path `t ↦ 1 - t`, which ends at the base point and does not start
  there, is in no point of the homotopy fiber.

## Other forms

* `existsUnique_circle_loop`, `homotopyFiberIncl_eq_incl`: the loops parametrised by the interval
  are the based maps from the circle `ℝ ∪ {∞}` composed with the quotient map from the interval,
  and `i` is the morphism `OrthogonalGSpectrum.homotopyFiberIncl` defined on a cotensor with the
  circle.
* `exists_homeomorph_homotopyFiber_forget`: under a forgetful functor to the `G`-prespectra
  indexed on a `G`-universe, the homotopy fiber `CoordinateFree.GPrespectrum.homotopyFiber` with
  its projection to the point and its morphism `CoordinateFree.GPrespectrum.homotopyFiber.incl`
  from a loop pairing is, level by level, `F(f)` with `p` and `i`.
-/

namespace OrthogonalGSpectrum.HomotopyFiberLoopsSanity

open CategoryTheory OnePoint unitInterval

variable {G : Type} [Group G] [TopologicalSpace G]

/-- The morphism `i` of `homotopyFiberWithMaps f`, from the loop spectrum of `Y` to the homotopy
fiber of `f`. -/
def incl {X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y) :
    loopSpectrum Y ⟶ homotopyFiberSpectrum f :=
  (homotopyFiberWithMaps f).2.1

/-- The morphism `p` of `homotopyFiberWithMaps f`, from the homotopy fiber of `f` to `X`. -/
def proj {X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y) : homotopyFiberSpectrum f ⟶ X :=
  (homotopyFiberWithMaps f).2.2

section General

variable {X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y)

/-- **The levels of the homotopy fiber.** The level `n` of the first component of
`homotopyFiberWithMaps f` is the space of the pairs of a path `l` in the level of `Y` and a
point `x` of the level of `X` such that `l` starts at the base point and ends at the image of
`x`, with the topology of a subspace of the product of the path space and the level of `X`. -/
theorem range_val_fiber (n : ℕ) :
    Set.range (fun q : (homotopyFiberWithMaps f).1.obj.V.X n =>
        ((q.1.1, q.1.2) : C(I, Y.obj.V.X n) × X.obj.V.X n)) =
      {q | q.1 0 = Y.obj.V.base n ∧ q.1 1 = f.hom.hom.f n q.2} ∧
    Topology.IsEmbedding (fun q : (homotopyFiberWithMaps f).1.obj.V.X n =>
        ((q.1.1, q.1.2) : C(I, Y.obj.V.X n) × X.obj.V.X n)) :=
  ⟨Subtype.range_coe_subtype, Topology.IsEmbedding.subtypeVal⟩

/-- **The structure of the homotopy fiber.** The base point of the homotopy fiber is the pair of
the constant path and the base point of `X`; the orthogonal group, the group `G` and the
structure maps act on the path pointwise, the interval carrying the trivial action, and on the
point as they do in `X`. -/
theorem fiber_structure (n : ℕ) (q : (homotopyFiberWithMaps f).1.obj.V.X n) (t : I) :
    (((homotopyFiberWithMaps f).1.obj.V.base n).1.1 t = Y.obj.V.base n ∧
      ((homotopyFiberWithMaps f).1.obj.V.base n).1.2 = X.obj.V.base n) ∧
    (∀ A, ((homotopyFiberWithMaps f).1.obj.V.act n A q).1.1 t = Y.obj.V.act n A (q.1.1 t) ∧
      ((homotopyFiberWithMaps f).1.obj.V.act n A q).1.2 = X.obj.V.act n A q.1.2) ∧
    (∀ g : G, ((((homotopyFiberWithMaps f).1.obj.ρ g).f n q).1.1 t = (Y.obj.ρ g).f n (q.1.1 t)) ∧
      (((homotopyFiberWithMaps f).1.obj.ρ g).f n q).1.2 = (X.obj.ρ g).f n q.1.2) ∧
    ∀ m k (h : n + m = k) v,
      ((homotopyFiberWithMaps f).1.obj.V.σ n m k h q v).1.1 t = Y.obj.V.σ n m k h (q.1.1 t) v ∧
        ((homotopyFiberWithMaps f).1.obj.V.σ n m k h q v).1.2 = X.obj.V.σ n m k h q.1.2 v :=
  ⟨⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun _ _ _ _ => ⟨rfl, rfl⟩⟩

/-- **The components of the triple.** The homotopy fiber of `homotopyFiberWithMaps f` is
`OrthogonalGSpectrum.homotopyFiberSpectrum f`, and its morphism `p` is
`OrthogonalGSpectrum.homotopyFiberProj f`. -/
theorem proj_eq_homotopyFiberProj :
    (homotopyFiberWithMaps f).1 = homotopyFiberSpectrum f ∧ proj f = homotopyFiberProj f :=
  ⟨rfl, rfl⟩

/-- **The values of `p`.** At each level the morphism from the homotopy fiber of `f : X ⟶ Y` to
`X` sends a pair of a path and a point to the point. -/
theorem homotopyFiberProj_apply (n : ℕ) (q : (homotopyFiberSpectrum f).obj.V.X n) :
    (homotopyFiberProj f).hom.hom.f n q = q.1.2 :=
  rfl

/-- A point of `F(f)(ℝⁿ)` is a path in `Y(ℝⁿ)` from the base point to the image under `f` of its
projection. -/
theorem homotopyFiberProj_path (n : ℕ) (p : (homotopyFiberSpectrum f).obj.V.X n) :
    p.1.1 0 = Y.obj.V.base n ∧
      p.1.1 1 = f.hom.hom.f n ((homotopyFiberProj f).hom.hom.f n p) :=
  p.2

/-- The fiber product description: the points of `F(f)(ℝⁿ)` over `x` are exactly the paths in
`Y(ℝⁿ)` from the base point to `f(x)`, each once. -/
theorem existsUnique_homotopyFiberProj_eq {X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y) (n : ℕ)
    (l : C(I, Y.obj.V.X n)) (x : X.obj.V.X n) (h0 : l 0 = Y.obj.V.base n)
    (h1 : l 1 = f.hom.hom.f n x) :
    ∃! p : (homotopyFiberSpectrum f).obj.V.X n,
      p.1.1 = l ∧ (homotopyFiberProj f).hom.hom.f n p = x :=
  ⟨⟨(l, x), h0, h1⟩, ⟨rfl, rfl⟩, fun _ hp => Subtype.ext (Prod.ext hp.1 hp.2)⟩

/-- The projection is `G`-equivariant and `O(n)`-equivariant, and both groups move the path
pointwise: the interval carries the trivial action. -/
theorem homotopyFiberProj_act (n : ℕ) (g : G)
    (A : Matrix.orthogonalGroup (Fin n) ℝ) (p : (homotopyFiberSpectrum f).obj.V.X n) (t : I) :
    (homotopyFiberProj f).hom.hom.f n (((homotopyFiberSpectrum f).obj.ρ g).f n p) =
        (X.obj.ρ g).f n ((homotopyFiberProj f).hom.hom.f n p) ∧
      (((homotopyFiberSpectrum f).obj.ρ g).f n p).1.1 t = (Y.obj.ρ g).f n (p.1.1 t) ∧
      (homotopyFiberProj f).hom.hom.f n ((homotopyFiberSpectrum f).obj.V.act n A p) =
        X.obj.V.act n A ((homotopyFiberProj f).hom.hom.f n p) ∧
      ((homotopyFiberSpectrum f).obj.V.act n A p).1.1 t = Y.obj.V.act n A (p.1.1 t) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The composite `F(f) → X → Y` is null-homotopic at every level: the path coordinate is a
homotopy from the constant map at the base point to `f ∘ p`. -/
theorem exists_homotopy_homotopyFiberProj (n : ℕ) :
    ∃ N : C((homotopyFiberSpectrum f).obj.V.X n × I, Y.obj.V.X n),
      (∀ p, N (p, 0) = Y.obj.V.base n) ∧
        ∀ p, N (p, 1) = f.hom.hom.f n ((homotopyFiberProj f).hom.hom.f n p) :=
  ⟨⟨fun q => q.1.1.1 q.2, continuous_eval.comp
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)⟩,
    fun p => p.2.1, fun p => p.2.2⟩

/-- **A point as target.** If the levels of `Y` are points, the morphism `p` from the homotopy
fiber of `f : X ⟶ Y` to `X` is a bijection at each level. -/
theorem bijective_homotopyFiberProj_of_subsingleton (h : ∀ n, Subsingleton (Y.obj.V.X n))
    (n : ℕ) : Function.Bijective ((homotopyFiberProj f).hom.hom.f n) :=
  ⟨fun _ _ hq => Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => (h n).elim _ _) hq),
    fun x => ⟨⟨(.const I (Y.obj.V.base n), x), rfl, (h n).elim _ _⟩, rfl⟩⟩

/-- **The values of `i`.** At each level the morphism from the loop spectrum of `Y` to the
homotopy fiber of `f : X ⟶ Y` sends a loop to the pair of this loop and the base point of
`X`. -/
theorem incl_apply (n : ℕ) (ω : (loopSpectrum Y).obj.V.X n) :
    ((incl f).hom.hom.f n ω).1.1 = ω.1 ∧
      ((incl f).hom.hom.f n ω).1.2 = X.obj.V.base n :=
  ⟨rfl, rfl⟩

/-- **The loops.** The paths of the points in the image of `i` are the paths in the level of `Y`
which start and end at the base point. -/
theorem range_path_incl (n : ℕ) :
    Set.range (fun ω => ((incl f).hom.hom.f n ω).1.1) =
      {p | p 0 = Y.obj.V.base n ∧ p 1 = Y.obj.V.base n} :=
  Subtype.range_coe_subtype

/-- **The structure of the loop spectrum.** The base point of the loop spectrum is the constant
loop, and the orthogonal group, the group `G` and the structure maps act on a loop pointwise. -/
theorem incl_pointwise (n : ℕ) (ω : (loopSpectrum Y).obj.V.X n) (t : I) :
    ((incl f).hom.hom.f n ((loopSpectrum Y).obj.V.base n)).1.1 t =
      Y.obj.V.base n ∧
    (∀ A, ((incl f).hom.hom.f n ((loopSpectrum Y).obj.V.act n A ω)).1.1 t =
      Y.obj.V.act n A (((incl f).hom.hom.f n ω).1.1 t)) ∧
    (∀ g : G, ((incl f).hom.hom.f n (((loopSpectrum Y).obj.ρ g).f n ω)).1.1 t =
      (Y.obj.ρ g).f n (((incl f).hom.hom.f n ω).1.1 t)) ∧
    ∀ m k (h : n + m = k) v,
      ((incl f).hom.hom.f k ((loopSpectrum Y).obj.V.σ n m k h ω v)).1.1 t =
        Y.obj.V.σ n m k h (((incl f).hom.hom.f n ω).1.1 t) v :=
  ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩

/-- **The image of `i`.** At each level the morphism `i` is injective, and its image is the
fiber over the base point of the projection `p` from the homotopy fiber to `X`. -/
theorem range_incl (n : ℕ) :
    Function.Injective ((incl f).hom.hom.f n) ∧
      Set.range ((incl f).hom.hom.f n) =
        {q | (proj f).hom.hom.f n q = X.obj.V.base n} := by
  refine ⟨fun ω ω' h => Subtype.ext (congrArg
    (fun q : (homotopyFiberSpectrum f).obj.V.X n => q.1.1) h), Set.ext fun q => ⟨?_, fun hq => ?_⟩⟩
  · rintro ⟨ω, rfl⟩
    rfl
  · have hq' : q.1.2 = X.obj.V.base n := hq
    exact ⟨⟨q.1.1, q.2.1, q.2.2.trans ((congrArg (f.hom.hom.f n) hq').trans
      (f.hom.hom.f_base n))⟩, Subtype.ext (Prod.ext rfl hq'.symm)⟩

/-- **The composite of `i` with the projection `p`** is the trivial morphism. -/
theorem incl_comp_proj :
    incl f ≫ proj f = trivialHom (loopSpectrum Y) X :=
  hom_ext_levels fun _ _ => rfl

/-- **The universal property.** The loop spectrum with the morphism `i` is the fiber of the
projection `p`: a morphism `g` of orthogonal `G`-spectra into the homotopy fiber of `f` whose
composite with `p` is trivial factors through `i`, by a unique morphism of orthogonal
`G`-spectra. -/
theorem existsUnique_comp_incl_eq {Z : OrthogonalGSpectrum.{0} G}
    (g : Z ⟶ homotopyFiberSpectrum f) (hg : g ≫ proj f = trivialHom Z X) :
    ∃! h : Z ⟶ loopSpectrum Y, h ≫ incl f = g := by
  have hz : ∀ n (z : Z.obj.V.X n), (g.hom.hom.f n z).1.2 = X.obj.V.base n :=
    fun n z => congrArg (fun φ : Z ⟶ X => φ.hom.hom.f n z) hg
  refine ⟨ObjectProperty.homMk
    { hom := ⟨fun n z => ⟨(g.hom.hom.f n z).1.1, (g.hom.hom.f n z).2.1,
          (g.hom.hom.f n z).2.2.trans ((congrArg (f.hom.hom.f n) (hz n z)).trans
            (f.hom.hom.f_base n))⟩,
        fun n => ((continuous_fst.comp continuous_subtype_val).comp
          (g.hom.hom.continuous_f n)).subtype_mk _,
        fun n => Subtype.ext (congrArg (fun q : (homotopyFiberSpectrum f).obj.V.X n => q.1.1)
          (g.hom.hom.f_base n)),
        fun n A z => Subtype.ext (congrArg (fun q : (homotopyFiberSpectrum f).obj.V.X n => q.1.1)
          (g.hom.hom.f_act n A z)),
        fun n m k h z v => Subtype.ext (congrArg
          (fun q : (homotopyFiberSpectrum f).obj.V.X k => q.1.1) (g.hom.hom.f_σ n m k h z v))⟩
      comm := fun k => hom_ext_of_f_eq (funext fun n => funext fun z => Subtype.ext
        (congrArg (fun ψ : Z.obj.V ⟶ (homotopyFiberSpectrum f).obj.V => (ψ.f n z).1.1)
          (g.hom.comm k))) },
    hom_ext_levels fun n z => Subtype.ext (Prod.ext rfl (hz n z).symm),
    fun h' hh' => hom_ext_levels fun n z => Subtype.ext ?_⟩
  exact congrArg (fun φ : Z ⟶ homotopyFiberSpectrum f => (φ.hom.hom.f n z).1.1) hh'

/-- **A topological embedding.** At each level the morphism `i` is a topological embedding. -/
theorem isEmbedding_incl (n : ℕ) :
    Topology.IsEmbedding ((incl f).hom.hom.f n) := by
  have h1 : Topology.IsEmbedding
      ((fun q : (homotopyFiberSpectrum f).obj.V.X n => q.1.1) ∘
        (incl f).hom.hom.f n) :=
    Topology.IsEmbedding.subtypeVal
  exact Topology.IsEmbedding.of_comp ((incl f).hom.hom.continuous_f n)
    (continuous_fst.comp continuous_subtype_val) h1

/-- **The strict fiber of the projection.** At each level the strict fiber of the projection
`p` from the homotopy fiber of `f` to `X` is homeomorphic to the level of the loop spectrum of
`Y`, and the homeomorphism carries the inclusion of the strict fiber to `i`. -/
theorem exists_homeomorph_strictFiber_proj (n : ℕ) :
    ∃ e : (strictFiber (proj f)).obj.V.X n ≃ₜ (loopSpectrum Y).obj.V.X n,
      ∀ q, (incl f).hom.hom.f n (e q) = q.1 := by
  refine ⟨{ toFun := fun q => ⟨q.1.1.1, q.1.2.1, q.1.2.2.trans
              ((congrArg (f.hom.hom.f n) q.2).trans (f.hom.hom.f_base n))⟩
            invFun := fun ω => ⟨(incl f).hom.hom.f n ω, rfl⟩
            left_inv := fun q => Subtype.ext (Subtype.ext (Prod.ext rfl q.2.symm))
            right_inv := fun ω => rfl
            continuous_toFun := by
              have h1 : Continuous fun q : (strictFiber (proj f)).obj.V.X n =>
                  q.1 := continuous_subtype_val
              have h2 : Continuous fun q : (homotopyFiberSpectrum f).obj.V.X n => q.1.1 :=
                continuous_fst.comp continuous_subtype_val
              exact (h2.comp h1).subtype_mk _
            continuous_invFun :=
              ((incl f).hom.hom.continuous_f n).subtype_mk _ },
    fun q => Subtype.ext (Prod.ext rfl q.2.symm)⟩

/-- **A point as source.** If the levels of `X` are points, the morphism `i` from the loop
spectrum of `Y` to the homotopy fiber of `f : X ⟶ Y` is a bijection at each level. -/
theorem bijective_incl_of_subsingleton (h : ∀ n, Subsingleton (X.obj.V.X n))
    (n : ℕ) : Function.Bijective ((incl f).hom.hom.f n) := by
  refine ⟨(range_incl f n).1, fun q => ?_⟩
  have hq : q ∈ Set.range ((incl f).hom.hom.f n) := by
    rw [(range_incl f n).2]
    exact (h n).elim _ _
  exact hq

end General

section Examples

variable (G)

/-- The sphere spectrum with the trivial action of `G`. -/
def sphere : OrthogonalGSpectrum.{0} G :=
  (OrthogonalSpectrum.trivialAction G).obj WirthmullerSanity.sphereSpectrum

/-- **The sphere spectrum.** For the identity of the sphere spectrum with the trivial action of
`G`, the morphism `i` is not surjective at the level `1`, where the homotopy fiber contains a
path of the circle from the base point to another point; and it is not constant, the circle
having a loop which is not constant. -/
theorem incl_sphere :
    ¬Function.Surjective ((incl (𝟙 (sphere G))).hom.hom.f 1) ∧
      ∃ ω ω' : (loopSpectrum (sphere G)).obj.V.X 1,
        (incl (𝟙 (sphere G))).hom.hom.f 1 ω ≠
          (incl (𝟙 (sphere G))).hom.hom.f 1 ω' := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨ω, hω⟩ := h ⟨(⟨StrongLevelFibrationExample.pathFromInfty,
      StrongLevelFibrationExample.continuous_pathFromInfty⟩,
      StrongLevelFibrationExample.pathFromInfty 1), if_pos rfl, rfl⟩
    have h1 := congrArg (fun q : (homotopyFiberSpectrum (𝟙 (sphere G))).obj.V.X 1 => q.1.2) hω
    have h2 : StrongLevelFibrationExample.pathFromInfty 1 =
        ((fun _ => ((1 : I) : ℝ)⁻¹ : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)) :=
      if_neg (by norm_num)
    exact OnePoint.coe_ne_infty _ (h2.symm.trans h1.symm)
  · obtain ⟨p, h0, h1, t, ht⟩ := StrictFiberSanity.exists_loop_sphereSpectrum_one
    refine ⟨⟨p, h0, h1⟩, (loopSpectrum (sphere G)).obj.V.base 1, fun e => ht ?_⟩
    exact congrArg (fun q : (homotopyFiberSpectrum (𝟙 (sphere G))).obj.V.X 1 => q.1.1 t) e

/-- **The sphere spectrum, the projection.** For the identity of the sphere spectrum with the
trivial action of `G`, the morphism `p` is not injective at the level `1`: a loop of the circle
which is not constant and the constant loop give two points of the homotopy fiber over the base
point. -/
theorem not_injective_homotopyFiberProj_sphere :
    ¬Function.Injective ((homotopyFiberProj (𝟙 (sphere G))).hom.hom.f 1) := fun hinj => by
  obtain ⟨ω, ω', hne⟩ := (incl_sphere G).2
  exact hne (hinj rfl)

/-- **Discrete levels.** The loop spectrum of the spectrum all of whose levels are the two-point
space is trivial: the morphism `i` sends every loop to the base point of the homotopy fiber, a
path in the two-point space being constant. -/
theorem incl_boolSpectrum (n : ℕ)
    (ω : (loopSpectrum (StrictFiberSanity.boolSpectrum G)).obj.V.X n) :
    (incl (𝟙 (StrictFiberSanity.boolSpectrum G))).hom.hom.f n ω =
      (homotopyFiberSpectrum (𝟙 (StrictFiberSanity.boolSpectrum G))).obj.V.base n := by
  have hc : ∀ (p : C(I, Bool)) (t : I), p t = p 0 := fun p t =>
    PreconnectedSpace.constant inferInstance p.continuous
  exact Subtype.ext (Prod.ext (ContinuousMap.ext fun t => (hc ω.1 t).trans ω.2.1) rfl)

/-- The orthogonal `G`-spectrum all of whose levels are the real line based at `0`, with the
trivial actions of `G` and of the orthogonal groups. -/
def realLine : OrthogonalGSpectrum.{0} G :=
  (OrthogonalSpectrum.trivialAction G).obj (OrthogonalSpectrum.const ℝ 0)

/-- **Computed values of `i`.** The loop spectrum of the spectrum with the real line at each
level contains the loop `ω` with `ω t = t² (1 - t)`, and for the identity of that spectrum the
path of `i ω` takes the value `2/27` at the time `1/3` and the value `4/27` at the time `2/3`;
the point of `i ω` is the base point `0`. -/
theorem incl_realLine :
    ∃ ω : (loopSpectrum (realLine G)).obj.V.X 0,
      (∀ t : I, (ω.1 t : ℝ) = ((t : ℝ) ^ 2 * (1 - (t : ℝ)) : ℝ)) ∧
      (((incl (𝟙 (realLine G))).hom.hom.f 0 ω).1.1 ⟨1 / 3, by norm_num, by norm_num⟩ : ℝ) =
        (2 / 27 : ℝ) ∧
      (((incl (𝟙 (realLine G))).hom.hom.f 0 ω).1.1 ⟨2 / 3, by norm_num, by norm_num⟩ : ℝ) =
        (4 / 27 : ℝ) ∧
      (((incl (𝟙 (realLine G))).hom.hom.f 0 ω).1.2 : ℝ) = (0 : ℝ) := by
  let ω₀ : C(I, ℝ) := ⟨fun t => (t : ℝ) ^ 2 * (1 - (t : ℝ)), by fun_prop⟩
  refine ⟨⟨ω₀, ?_, ?_⟩, fun _ => rfl, ?_, ?_, rfl⟩
  · show ((0 : I) : ℝ) ^ 2 * (1 - ((0 : I) : ℝ)) = 0
    simp
  · show ((1 : I) : ℝ) ^ 2 * (1 - ((1 : I) : ℝ)) = 0
    simp
  · show (1 / 3 : ℝ) ^ 2 * (1 - 1 / 3) = 2 / 27
    norm_num
  · show (2 / 3 : ℝ) ^ 2 * (1 - 2 / 3) = 4 / 27
    norm_num

/-- **A computed value of `p`.** The homotopy fiber of the identity of the spectrum with the
real line at each level contains a pair of the path `t ↦ t`, from the base point `0` to `1`, and
the point `1`; the morphism `p` sends it to `1`, which is not the base point. -/
theorem homotopyFiberProj_realLine :
    ∃ q : (homotopyFiberSpectrum (𝟙 (realLine G))).obj.V.X 0,
      (∀ t : I, (q.1.1 t : ℝ) = (t : ℝ)) ∧
      ((homotopyFiberProj (𝟙 (realLine G))).hom.hom.f 0 q : ℝ) = (1 : ℝ) := by
  let l : C(I, ℝ) := ⟨fun t => (t : ℝ), by fun_prop⟩
  refine ⟨⟨(l, (1 : ℝ)), ?_, ?_⟩, fun _ => rfl, rfl⟩
  · show ((0 : I) : ℝ) = 0
    simp
  · show ((1 : I) : ℝ) = 1
    simp

/-- **Paths of the homotopy fiber start at the base point.** In the spectrum with the real line
at each level, the path `t ↦ 1 - t` ends at the base point `0`, the image of the base point
under the identity, and starts at `1`: it is the path of no point of the homotopy fiber of the
identity, and so of no point over the base point. The loops `i ω` are the only points over the
base point. -/
theorem fiber_realLine :
    ¬∃ q : ((homotopyFiberWithMaps (𝟙 (realLine G))).1).obj.V.X 0,
      ∀ t : I, (q.1.1 t : ℝ) = 1 - (t : ℝ) := by
  rintro ⟨q, hq⟩
  have h0 : (q.1.1 0 : ℝ) = (0 : ℝ) := q.2.1
  have h1 : (0 : ℝ) = 1 - ((0 : I) : ℝ) := h0.symm.trans (hq 0)
  rw [Set.Icc.coe_zero] at h1
  norm_num at h1

end Examples

section Circle

open CoordinateFree.GPrespectrum (circleQuot circleQuot_zero circleQuot_one circleQuot_fibre
  circleQuot_surjective)

variable {X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y)

/-- **Loops as maps from the circle.** Let `Ω` be a cotensor of `Y` with the circle `ℝ ∪ {∞}`,
so that its points at a level are the based maps from the circle to the level of `Y`. For every
loop `ω'` of the loop spectrum of `Y`, the path of `i ω'`, parametrised by the interval, is the
composite of the quotient map from the interval to the circle with exactly one point of `Ω`. -/
theorem existsUnique_circle_loop (Ω : Cotensor (circleSphere G) Y) (n : ℕ)
    (ω' : (loopSpectrum Y).obj.V.X n) :
    ∃! ω : Ω.obj.obj.V.X n, ∀ t,
      ((incl f).hom.hom.f n ω').1.1 t = (Ω.e n ω).1 (circleQuot t) := by
  change ∃! ω : Ω.obj.obj.V.X n, ∀ t, ω'.1 t = (Ω.e n ω).1 (circleQuot t)
  have hq : Topology.IsQuotientMap circleQuot :=
    circleQuot.continuous.isProperMap.isClosedMap.isQuotientMap circleQuot.continuous
      circleQuot_surjective
  have hfac : Function.FactorsThrough ω'.1 circleQuot := fun s t hst => by
    rcases circleQuot_fibre hst with rfl | hs
    · rfl
    · have ht : circleQuot t = ∞ := hst ▸ hs
      have key : ∀ u : I, circleQuot u = ∞ → ω'.1 u = Y.obj.V.base n := fun u hu => by
        rcases (CoordinateFree.GPrespectrum.circleQuot_eq_infty_iff u).1 hu with h | h
        · rw [show u = 0 from Subtype.ext h]
          exact ω'.2.1
        · rw [show u = 1 from Subtype.ext h]
          exact ω'.2.2
      exact (key s hs).trans (key t ht).symm
  have hlift : ∀ t, hq.lift ω'.1 hfac (circleQuot t) = ω'.1 t := fun t =>
    DFunLike.congr_fun (hq.lift_comp ω'.1 hfac) t
  refine ⟨(Ω.e n).symm ⟨hq.lift ω'.1 hfac, ?_⟩, fun t => ?_, fun ω hω => ?_⟩
  · exact (congrArg (hq.lift ω'.1 hfac) circleQuot_zero).symm.trans ((hlift 0).trans ω'.2.1)
  · rw [Homeomorph.apply_symm_apply]
    exact (hlift t).symm
  · refine (Ω.e n).injective (Subtype.ext (ContinuousMap.ext fun s => ?_))
    obtain ⟨t, rfl⟩ := circleQuot_surjective s
    rw [Homeomorph.apply_symm_apply]
    exact (hω t).symm.trans (hlift t).symm

/-- **The morphism defined on a cotensor with the circle.** For a cotensor `Ω` of `Y` with the
circle, the morphism `OrthogonalGSpectrum.homotopyFiberIncl f Ω` sends a point `ω` of `Ω`, a
based map from the circle, to the value of `i` at the loop which is the composite of the
quotient map from the interval to the circle with `ω`. -/
theorem homotopyFiberIncl_eq_incl (Ω : Cotensor (circleSphere G) Y) (n : ℕ)
    (ω : Ω.obj.obj.V.X n) :
    ∃ ω' : (loopSpectrum Y).obj.V.X n, (∀ t, ω'.1 t = (Ω.e n ω).1 (circleQuot t)) ∧
      (homotopyFiberIncl f Ω).hom.hom.f n ω = (incl f).hom.hom.f n ω' :=
  ⟨⟨((Ω.e n ω).1 : C(OnePoint ℝ, Y.obj.V.X n)).comp circleQuot,
    (congrArg (Ω.e n ω).1 circleQuot_zero).trans (Ω.e n ω).2,
    (congrArg (Ω.e n ω).1 circleQuot_one).trans (Ω.e n ω).2⟩, fun _ => rfl, rfl⟩

end Circle

section Link

open CoordinateFree CoordinateFree.GPrespectrum

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}

/-- **The coordinate-free homotopy fiber.** Let `f : X ⟶ Y` be a morphism of orthogonal
`G`-spectra and let a forgetful functor to the `G`-prespectra indexed on a `G`-universe be
given. There are homeomorphisms `e V` from the levels of the homotopy fiber
`CoordinateFree.GPrespectrum.homotopyFiber` of the image of `f` to the levels of the homotopy
fiber of `f` which carry the projection of a pair to its point to the projection `p`, and the
morphism `CoordinateFree.GPrespectrum.homotopyFiber.incl` of a loop pairing `Q` to the morphism
`i`: the image of a point `ω` is the value of `i` at the loop `t ↦ Q (ω, q t)`, where `q` is the
quotient map from the interval to the circle. -/
theorem exists_homeomorph_homotopyFiber_forget (F : PrespectrumForget 𝒰)
    {X Y : OrthogonalGSpectrum.{0} G} (f : X ⟶ Y) :
    ∃ e : ∀ V : 𝒰.indexingSet, (homotopyFiber (F.functor.map f)).space V ≃ₜ
        (homotopyFiberSpectrum f).obj.V.X (Module.finrank ℝ V.1),
      (∀ V p, (proj f).hom.hom.f _ (e V p) = F.level X V p.1.2) ∧
      ∀ (V : 𝒰.indexingSet) {L : GPrespectrum.{0, 0, 0} 𝒰}
        (Q : L.Pairing (F.functor.obj Y) (∞ : OnePoint ℝ) fun _ s => s) (ω : L.space V),
        ∃ ω' : (loopSpectrum Y).obj.V.X (Module.finrank ℝ V.1),
          (∀ t, ω'.1 t = F.level Y V (Q.map V (ω, circleQuot t))) ∧
          e V ((homotopyFiber.incl (F.functor.map f) Q).toHom.map V ω) =
            (incl f).hom.hom.f _ ω' := by
  obtain ⟨e, -, -, -, hpath, hproj, -⟩ := OrthogonalComparison.forget_homotopyFiber_levels F f
  refine ⟨e, hproj, fun V L Q ω => ?_⟩
  have hpt : (e V ((homotopyFiber.incl (F.functor.map f) Q).toHom.map V ω)).1.2 =
      X.obj.V.base _ := (hproj V _).trans (F.level_base X V)
  exact ⟨⟨(e V ((homotopyFiber.incl (F.functor.map f) Q).toHom.map V ω)).1.1,
    (e V _).2.1, (e V _).2.2.trans ((congrArg (f.hom.hom.f _) hpt).trans (f.hom.hom.f_base _))⟩,
    fun t => hpath V _ t, Subtype.ext (Prod.ext rfl hpt)⟩

end Link

end OrthogonalGSpectrum.HomotopyFiberLoopsSanity
