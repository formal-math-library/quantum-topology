import Canon.Bordism.Higher.StructurePresheaf
import Canon.Lemmas.Bordism.Higher.MatrixOfEquiv
import Canon.Lemmas.Bordism.Higher.StructurePresheaf
import Canon.Lemmas.Topology.BundleMapInducing
import Canon.Lemmas.Topology.OrthonormalFrameRotate
import Canon.Topology.OrthonormalFrameBundle
import Mathlib.Topology.Homotopy.Equiv

/-!
# Tests for the presheaf of `(X, E)`-structures on trivial families

* A structure on `ℝ^n × U → U` is a map to `X` with a linear isomorphism onto a fibre of `E` at
  every point: the values of its map of total spaces at a point lie over the image of the point,
  they determine the tangent vector, and they fill the fibre.  A map that is constant on the
  tangent vectors at a point is not a structure in positive dimension.  The values of a
  structure depend continuously on the structure.  The isomorphisms have a continuous inverse,
  and a continuous bijective map of bundles without continuous inverse is not a structure.
* An invertible matrix `g` acts by pulling back along the diffeomorphism `g⁻¹` of the family,
  which moves the points of `ℝ^n` as well as the tangent vectors; the action is free.  A map of
  the parameter spaces pulls structures back, compatibly with identities, composites and the
  action.
* The presheaf is homotopy constant: homotopic maps of the parameter spaces have homotopic
  pullbacks, so the pullback along any smooth map of cartesian spaces is a homotopy equivalence
  of the spaces of structures.  Every structure is joined, by a path of structures that is
  compatible with the action, to one that is constant along the fibres `ℝ^n`, which is given by
  a continuous family of frames of `E`.
* For the trivial bundle over a point, a nowhere vanishing function `c` on `ℝ^n × U` gives the
  structure `w ↦ c (v, u) • w`; the action of the matrix `-1` and the pullbacks of these
  structures are computed.
* The value of the presheaf at a cartesian space `U` consists of the families of structures on
  `ℝ^n × U → U`, the simplicial group acts parameter by parameter, and a smooth map acts by
  pullback.  The values depend on `U`: a structure on `ℝ × ℝ → ℝ` has different pullbacks along
  two points of `ℝ`.
* For a bundle with inner products, an orthonormal frame of a fibre gives a structure on every
  trivial family, constant along the family; rotating the frame is acting with the orthogonal
  matrix, and pullbacks preserve these structures.
* Over a vector bundle `E` of rank `n` the structures are exactly the continuous maps of vector
  bundles from the tangent bundle along the fibres to `E` that are isomorphisms on the fibres:
  their inverses are continuous by themselves.  For the trivial bundle `X × ℝ^n` they are the
  pairs of a map to `X` and a framing of the family, a continuous map to the invertible
  matrices, and a matrix `g` sends the framing `c` to `(v, u) ↦ c (g⁻¹ v, u) * g⁻¹`.  The
  fibres over the image of a structure have dimension `n`.
* On the presheaf itself: the constant simplex at the matrix `-1` moves the vertex of the
  structure of a function `c` to that of `(v, u) ↦ -c (-v, u)`; the simplices are continuous
  families of structures; the simplicial group acts freely on the vertices; the frames give
  vertices compatibly with the actions of the orthogonal group; a bundle whose total space is
  indiscrete gives a presheaf without vertices; over a vector bundle of rank `n` the vertices
  are the continuous maps of vector bundles that are isomorphisms on the fibres, which for the
  trivial bundle are the maps with a framing, with the action computed; and the fibres over the
  image of a vertex have dimension `n`.
-/

namespace HigherBord

namespace StructurePresheafSanity

open CategoryTheory Opposite Bundle Simplicial

section General

variable {X : Type} [TopologicalSpace X] {n : ℕ} {E : X → Type} {U V W : Type}
  [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]

/-- The map of total spaces of a structure sends the tangent vector `w` at the point `p` to the
image of `w` under the isomorphism at `p`, in the fibre over the image of `p` in `X`. -/
theorem toContinuousMap_apply (Φ : FamilyStructure n E U) (p : EuclideanSpace ℝ (Fin n) × U)
    (w : EuclideanSpace ℝ (Fin n)) :
    Φ.toContinuousMap (p, w) =
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (Φ.base p) (Φ.triv p w) :=
  rfl

/-- The values of a structure on the tangent vectors at a point lie over the image of the point
under its map to `X`. -/
theorem proj_apply (Φ : FamilyStructure n E U) (p : EuclideanSpace ℝ (Fin n) × U)
    (w : EuclideanSpace ℝ (Fin n)) : (Φ.toContinuousMap (p, w)).proj = Φ.base p :=
  rfl

/-- A structure is injective on the tangent vectors at every point. -/
theorem injective_apply (Φ : FamilyStructure n E U) (p : EuclideanSpace ℝ (Fin n) × U) :
    Function.Injective fun w : EuclideanSpace ℝ (Fin n) => Φ.toContinuousMap (p, w) :=
  fun _ _ h => (Φ.triv p).injective (TotalSpace.mk_injective (Φ.base p) h)

/-- A structure maps the tangent vectors at a point onto a fibre of `E`: every point of the
total space over the image of the point is a value. -/
theorem exists_apply_eq (Φ : FamilyStructure n E U) (p : EuclideanSpace ℝ (Fin n) × U)
    (e : TotalSpace (EuclideanSpace ℝ (Fin n)) E) (he : e.proj = Φ.base p) :
    ∃ w : EuclideanSpace ℝ (Fin n), Φ.toContinuousMap (p, w) = e := by
  obtain ⟨y, v⟩ := e
  subst he
  exact ⟨(Φ.triv p).symm v, congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (Φ.base p))
    ((Φ.triv p).apply_symm_apply v)⟩

/-- The structures are topologised as maps of total spaces: the value of a structure at a
tangent vector depends continuously on the structure, so that the simplices of the presheaf are
continuous families of structures. -/
theorem continuous_toContinuousMap_apply
    (z : (EuclideanSpace ℝ (Fin n) × U) × EuclideanSpace ℝ (Fin n)) :
    Continuous fun Φ : FamilyStructure n E U => Φ.toContinuousMap z :=
  (ContinuousEvalConst.continuous_eval_const z).comp continuous_induced_dom

/-- In positive dimension a structure is not constant on the tangent vectors at any point. -/
theorem not_exists_const {n : ℕ} {E : X → Type} [∀ x, AddCommGroup (E x)]
    [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E)]
    (Φ : FamilyStructure (n + 1) E U) (p : EuclideanSpace ℝ (Fin (n + 1)) × U) :
    ¬ ∃ e, ∀ w : EuclideanSpace ℝ (Fin (n + 1)), Φ.toContinuousMap (p, w) = e := by
  rintro ⟨e, he⟩
  have h := injective_apply Φ p ((he (EuclideanSpace.single 0 1)).trans (he 0).symm)
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v 0) h
  simp at h1

/-- An invertible matrix `g` sends a structure `Φ` to its pullback along the diffeomorphism
`g⁻¹` of the family: `(g • Φ) ((v, u), w) = Φ ((g⁻¹ v, u), g⁻¹ w)`. -/
theorem smul_apply (g : Matrix.GeneralLinearGroup (Fin n) ℝ) (Φ : FamilyStructure n E U)
    (v : EuclideanSpace ℝ (Fin n)) (u : U) (w : EuclideanSpace ℝ (Fin n)) :
    (g • Φ).toContinuousMap ((v, u), w) =
      Φ.toContinuousMap ((generalLinearEquiv g⁻¹ v, u), generalLinearEquiv g⁻¹ w) :=
  rfl

/-- The map to `X` of the structure moved by an invertible matrix `g` is the map to `X` of the
structure composed with the diffeomorphism `g⁻¹` of the family. -/
theorem base_smul (g : Matrix.GeneralLinearGroup (Fin n) ℝ) (Φ : FamilyStructure n E U)
    (v : EuclideanSpace ℝ (Fin n)) (u : U) :
    (g • Φ).base (v, u) = Φ.base (generalLinearEquiv g⁻¹ v, u) :=
  rfl

/-- The general linear group acts freely on the structures: a matrix that fixes a structure on
a family over a nonempty parameter space is the unit matrix. -/
theorem eq_one_of_smul_eq [Nonempty U] (g : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (Φ : FamilyStructure n E U) (h : g • Φ = Φ) : g = 1 := by
  obtain ⟨u⟩ := ‹Nonempty U›
  have h1 : ∀ w : EuclideanSpace ℝ (Fin n), generalLinearEquiv g⁻¹ w = w := fun w => by
    have h2 := congrArg (fun Ψ : FamilyStructure n E U => Ψ.toContinuousMap ((0, u), w)) h
    simp only [smul_apply, map_zero] at h2
    exact injective_apply Φ (0, u) h2
  have h3 : ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Matrix.mulVec_injective (funext fun w => by
      have h4 := congrArg WithLp.ofLp (h1 (WithLp.toLp 2 w))
      rw [generalLinearEquiv_apply] at h4
      rw [Matrix.one_mulVec]
      exact h4)
  exact inv_eq_one.1 (Units.ext h3)

/-- The pullback along `f` of a structure `Φ` is `((v, u), w) ↦ Φ ((v, f u), w)`. -/
theorem restrict_apply (f : C(U, V)) (Φ : FamilyStructure n E V) (v : EuclideanSpace ℝ (Fin n))
    (u : U) (w : EuclideanSpace ℝ (Fin n)) :
    (FamilyStructure.restrict f Φ).toContinuousMap ((v, u), w) =
      Φ.toContinuousMap ((v, f u), w) :=
  rfl

/-- The map to `X` of the pullback of a structure along `f` is `(v, u) ↦ h (v, f u)`, for `h`
the map to `X` of the structure. -/
theorem base_restrict (f : C(U, V)) (Φ : FamilyStructure n E V) (v : EuclideanSpace ℝ (Fin n))
    (u : U) : (FamilyStructure.restrict f Φ).base (v, u) = Φ.base (v, f u) :=
  rfl

/-- The pullback along the identity changes nothing. -/
theorem restrict_id (Φ : FamilyStructure n E U) :
    FamilyStructure.restrict (ContinuousMap.id U) Φ = Φ :=
  rfl

/-- The pullback along a composite is the composite of the pullbacks. -/
theorem restrict_comp (f : C(U, V)) (g : C(V, W)) (Φ : FamilyStructure n E W) :
    FamilyStructure.restrict (g.comp f) Φ =
      FamilyStructure.restrict f (FamilyStructure.restrict g Φ) :=
  rfl

/-- The pullbacks commute with the action of the general linear group. -/
theorem restrict_smul (f : C(U, V)) (g : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (Φ : FamilyStructure n E V) :
    FamilyStructure.restrict f (g • Φ) = g • FamilyStructure.restrict f Φ :=
  rfl

/-- The isomorphisms of a structure have a continuous inverse: if the points `e y` of the fibres
of `E` over the images of points `p y` of the family depend continuously on a parameter `y`, as
points of the total space, then so do the tangent vectors that the structure sends to them. -/
theorem continuous_triv_symm (Φ : FamilyStructure n E U) {Y : Type} [TopologicalSpace Y]
    {p : Y → EuclideanSpace ℝ (Fin n) × U} (hp : Continuous p) (e : ∀ y, E (Φ.base (p y)))
    (he : Continuous fun y => TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (Φ.base (p y)) (e y)) :
    Continuous fun y => (Φ.triv (p y)).symm (e y) := by
  have h : Continuous fun y => (p y, (Φ.triv (p y)).symm (e y)) := by
    refine Φ.2.continuous_iff.2 (hp.prodMk (he.congr fun y => ?_))
    exact congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (Φ.base (p y)))
      ((Φ.triv (p y)).apply_symm_apply (e y)).symm
  exact continuous_snd.comp h

/-- The structure `((v, u), w) ↦ Φ ((t • v, u), w)`, for a real number `t`: the structure `Φ`
taken at the points of the fibres `ℝ^n` of the family multiplied by `t`, the tangent vectors
being kept. -/
def rescale (t : ℝ) (Φ : FamilyStructure n E U) : FamilyStructure n E U :=
  ⟨⟨⟨fun p => Φ.base (t • p.1, p.2), Φ.base.continuous.comp
      ((continuous_fst.const_smul t).prodMk continuous_snd)⟩,
    fun p => Φ.triv (t • p.1, p.2)⟩,
    isInducing_graph_comp (κ := fun p : EuclideanSpace ℝ (Fin n) × U => (t • p.1, p.2)) Φ.2
      ((continuous_fst.const_smul t).prodMk continuous_snd)⟩

/-- The values of a rescaled structure. -/
theorem rescale_apply (t : ℝ) (Φ : FamilyStructure n E U) (v : EuclideanSpace ℝ (Fin n)) (u : U)
    (w : EuclideanSpace ℝ (Fin n)) :
    (rescale t Φ).toContinuousMap ((v, u), w) = Φ.toContinuousMap ((t • v, u), w) :=
  rfl

/-- Rescaling by `1` changes nothing. -/
theorem rescale_one (Φ : FamilyStructure n E U) : rescale 1 Φ = Φ :=
  FamilyStructure.toContinuousMap_injective (ContinuousMap.ext fun z => by
    rw [show z = ((z.1.1, z.1.2), z.2) from rfl, rescale_apply, one_smul])

/-- Rescaling by `0` gives a structure that is constant along the fibres `ℝ^n` of the family:
it is given by the values of the structure at the origins of the fibres, a continuous family of
frames of `E` parametrised by `U`. -/
theorem rescale_zero_apply (Φ : FamilyStructure n E U) (v : EuclideanSpace ℝ (Fin n)) (u : U)
    (w : EuclideanSpace ℝ (Fin n)) :
    (rescale 0 Φ).toContinuousMap ((v, u), w) = Φ.toContinuousMap ((0, u), w) := by
  rw [rescale_apply, zero_smul]

/-- The rescaled structures depend continuously on the factor: every structure is joined by a
path of structures to one that is constant along the fibres of the family. -/
theorem continuous_rescale (Φ : FamilyStructure n E U) :
    Continuous fun t : ℝ => rescale t Φ := by
  refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
  exact Φ.toContinuousMap.continuous.comp
    (((continuous_fst.smul (continuous_fst.comp (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd) :
      Continuous fun q : ℝ × ((EuclideanSpace ℝ (Fin n) × U) × EuclideanSpace ℝ (Fin n)) =>
        ((q.1 • q.2.1.1, q.2.1.2), q.2.2))

/-- Rescaling commutes with the action of the general linear group. -/
theorem smul_rescale (g : Matrix.GeneralLinearGroup (Fin n) ℝ) (t : ℝ)
    (Φ : FamilyStructure n E U) : g • rescale t Φ = rescale t (g • Φ) :=
  FamilyStructure.toContinuousMap_injective (ContinuousMap.ext fun z => by
    rw [show z = ((z.1.1, z.1.2), z.2) from rfl, smul_apply, rescale_apply, rescale_apply,
      smul_apply, map_smul])

/-- A homotopy of maps of the parameter spaces pulls the structures back continuously in the
parameter of the homotopy and the structure together. -/
theorem continuous_restrict_curry [LocallyCompactSpace V] (c : C(unitInterval × U, V)) :
    Continuous fun q : unitInterval × FamilyStructure n E V =>
      FamilyStructure.restrict (c.curry q.1) q.2 := by
  refine continuous_induced_rng.2 ?_
  have hd : Continuous (FamilyStructure.toContinuousMap : FamilyStructure n E V → _) :=
    continuous_induced_dom
  have h0 : Continuous fun t : unitInterval =>
      (⟨fun p => ((p.1.1, c (t, p.1.2)), p.2),
        ((continuous_fst.comp continuous_fst).prodMk (c.continuous.comp
          (continuous_const.prodMk (continuous_snd.comp continuous_fst)))).prodMk
          continuous_snd⟩ :
        C((EuclideanSpace ℝ (Fin n) × U) × EuclideanSpace ℝ (Fin n),
          (EuclideanSpace ℝ (Fin n) × V) × EuclideanSpace ℝ (Fin n))) :=
    ContinuousMap.continuous_of_continuous_uncurry _
      (((continuous_fst.comp (continuous_fst.comp continuous_snd)).prodMk (c.continuous.comp
        (continuous_fst.prodMk (continuous_snd.comp (continuous_fst.comp continuous_snd))))).prodMk
        (continuous_snd.comp continuous_snd))
  exact ContinuousMap.continuous_comp'.comp
    ((h0.comp continuous_fst).prodMk (hd.comp continuous_snd))

/-- Homotopic maps of the parameter spaces have homotopic pullbacks: a homotopy `c` from `f₀`
to `f₁` gives the homotopy `(t, Φ) ↦ ((v, u), w) ↦ Φ ((v, c (t, u)), w)` between the pullbacks
of structures along `f₀` and `f₁`. -/
def restrictHomotopy [LocallyCompactSpace V] (c : C(unitInterval × U, V)) :
    ContinuousMap.Homotopy
      (⟨FamilyStructure.restrict (c.curry 0), FamilyStructure.continuous_restrict _⟩ :
        C(FamilyStructure n E V, FamilyStructure n E U))
      ⟨FamilyStructure.restrict (c.curry 1), FamilyStructure.continuous_restrict _⟩ where
  toFun q := FamilyStructure.restrict (c.curry q.1) q.2
  continuous_toFun := continuous_restrict_curry c
  map_zero_left _ := rfl
  map_one_left _ := rfl

/-- The presheaf of structures is homotopy constant: the pullback of structures along any
smooth map of cartesian spaces is a homotopy equivalence of the spaces of structures.  Its
homotopy inverse is the pullback along a constant map, because cartesian spaces contract to
their points. -/
theorem exists_homotopyEquiv_restrict {S T : CartesianSpace} (f : S ⟶ T) :
    ∃ e : ContinuousMap.HomotopyEquiv (FamilyStructure n E T.carrier)
        (FamilyStructure n E S.carrier),
      ∀ Φ : FamilyStructure n E T.carrier,
        e.toFun Φ = FamilyStructure.restrict ⟨f, f.contMDiff.continuous⟩ Φ := by
  obtain ⟨φ⟩ := S.diffeomorphic
  obtain ⟨cS, hS0, hS1⟩ := exists_contraction S (φ.symm 0)
  obtain ⟨cT, hT0, hT1⟩ := exists_contraction T (f (φ.symm 0))
  refine ⟨⟨⟨FamilyStructure.restrict ⟨f, f.contMDiff.continuous⟩,
      FamilyStructure.continuous_restrict _⟩,
    ⟨FamilyStructure.restrict (ContinuousMap.const T.carrier (φ.symm 0)),
      FamilyStructure.continuous_restrict _⟩, ⟨?_⟩, ⟨?_⟩⟩, fun _ => rfl⟩
  · refine (restrictHomotopy (n := n) (E := E) cT).cast ?_ ?_
    · refine ContinuousMap.ext fun Φ =>
        FamilyStructure.toContinuousMap_injective (ContinuousMap.ext fun z => ?_)
      exact congrArg (fun u => Φ.toContinuousMap ((z.1.1, u), z.2)) (hT0 z.1.2)
    · refine ContinuousMap.ext fun Φ =>
        FamilyStructure.toContinuousMap_injective (ContinuousMap.ext fun z => ?_)
      exact congrArg (fun u => Φ.toContinuousMap ((z.1.1, u), z.2)) (hT1 z.1.2)
  · refine (restrictHomotopy (n := n) (E := E) cS).cast ?_ ?_
    · refine ContinuousMap.ext fun Φ =>
        FamilyStructure.toContinuousMap_injective (ContinuousMap.ext fun z => ?_)
      exact congrArg (fun u => Φ.toContinuousMap ((z.1.1, u), z.2)) (hS0 z.1.2)
    · refine ContinuousMap.ext fun Φ =>
        FamilyStructure.toContinuousMap_injective (ContinuousMap.ext fun z => ?_)
      exact congrArg (fun u => Φ.toContinuousMap ((z.1.1, u), z.2)) (hS1 z.1.2)

/-- The value of the presheaf at a cartesian space `S` is the simplicial set of singular
simplices, on extended simplices, of the space of structures on `ℝ^n × S → S`. -/
theorem structurePresheaf_obj_X (S : CartesianSpace) :
    ((structurePresheaf n E).obj (op S)).X =
      ContinuousMap.yonedaPresheaf HigherCat.extSimplexTop (FamilyStructure n E S.carrier) :=
  rfl

/-- A simplex of the general linear group acts on a simplex of structures parameter by
parameter. -/
theorem structurePresheaf_smul_app (S : CartesianSpace) (l : SimplexCategoryᵒᵖ)
    (γ : C(ExtSimplex l.unop.len, Matrix.GeneralLinearGroup (Fin n) ℝ))
    (σ : C(ExtSimplex l.unop.len, FamilyStructure n E S.carrier)) (s : ExtSimplex l.unop.len) :
    (show C(ExtSimplex l.unop.len, FamilyStructure n E S.carrier) from
      ((structurePresheaf n E).obj (op S)).mod.smul.app l (γ, σ)) s = γ s • σ s :=
  rfl

/-- A smooth map `f : S → T` of cartesian spaces acts on a simplex of structures on
`ℝ^n × T → T` by pulling the structures back along `f`, parameter by parameter. -/
theorem structurePresheaf_map_app {S T : CartesianSpace} (f : S ⟶ T) (l : SimplexCategoryᵒᵖ)
    (σ : C(ExtSimplex l.unop.len, FamilyStructure n E T.carrier)) (s : ExtSimplex l.unop.len)
    (v : EuclideanSpace ℝ (Fin n)) (u : S.carrier) (w : EuclideanSpace ℝ (Fin n)) :
    ((show C(ExtSimplex l.unop.len, FamilyStructure n E S.carrier) from
      ((structurePresheaf n E).map f.op).hom.app l σ) s).toContinuousMap ((v, u), w) =
      (σ s).toContinuousMap ((v, f u), w) :=
  rfl

end General

section Trivial

variable {n : ℕ} {U V : Type} [TopologicalSpace U] [TopologicalSpace V]

/-- The structure on the trivial family `ℝ^n × U → U`, for the trivial bundle with fibre `ℝ^n`
over a point, given by a nowhere vanishing continuous function `c` on `ℝ^n × U`: the tangent
vector `w` at `(v, u)` goes to `c (v, u) • w`. -/
noncomputable def scaled (c : C(EuclideanSpace ℝ (Fin n) × U, ℝ)) (hc : ∀ p, c p ≠ 0) :
    FamilyStructure n (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n))) U :=
  ⟨⟨ContinuousMap.const _ PUnit.unit, fun p => LinearEquiv.smulOfNeZero ℝ _ (c p) (hc p)⟩,
    isInducing_mk_trivial_smul c.continuous hc⟩

/-- The values of the structure of a nowhere vanishing function. -/
theorem scaled_apply (c : C(EuclideanSpace ℝ (Fin n) × U, ℝ)) (hc : ∀ p, c p ≠ 0)
    (p : EuclideanSpace ℝ (Fin n) × U) (w : EuclideanSpace ℝ (Fin n)) :
    (scaled c hc).toContinuousMap (p, w) =
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) PUnit.unit (c p • w) :=
  rfl

/-- The pullback of the structure of a function `c` along `f` is the structure of the function
`(v, u) ↦ c (v, f u)`. -/
theorem restrict_scaled (f : C(V, U)) (c : C(EuclideanSpace ℝ (Fin n) × U, ℝ))
    (hc : ∀ p, c p ≠ 0) :
    FamilyStructure.restrict f (scaled c hc) =
      scaled (c.comp ((ContinuousMap.id _).prodMap f)) (fun _ => hc _) :=
  rfl

/-- The matrix `-1` sends the structure of a function `c` to the structure of the function
`(v, u) ↦ -c (-v, u)`: it moves the points of `ℝ^n` and the tangent vectors. -/
theorem neg_one_smul_scaled (c : C(EuclideanSpace ℝ (Fin n) × U, ℝ)) (hc : ∀ p, c p ≠ 0) :
    (-1 : Matrix.GeneralLinearGroup (Fin n) ℝ) • scaled c hc =
      scaled ⟨fun p => -c (-p.1, p.2),
        (c.continuous.comp ((continuous_neg.comp continuous_fst).prodMk continuous_snd)).neg⟩
        (fun _ => neg_ne_zero.2 (hc _)) := by
  refine FamilyStructure.toContinuousMap_injective (ContinuousMap.ext fun q => ?_)
  refine congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin n))
    (E := Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n))) PUnit.unit) ?_
  change c (generalLinearEquiv (-1 : Matrix.GeneralLinearGroup (Fin n) ℝ)⁻¹ q.1.1, q.1.2) •
      generalLinearEquiv (-1 : Matrix.GeneralLinearGroup (Fin n) ℝ)⁻¹ q.2 =
    (-c (-q.1.1, q.1.2)) • q.2
  rw [generalLinearEquiv_neg_one_inv, generalLinearEquiv_neg_one_inv, smul_neg, neg_smul]

/-- The function `(v, u) ↦ 1 + u²` on `ℝ × ℝ`, which vanishes nowhere. -/
noncomputable def onePlusSq : C(EuclideanSpace ℝ (Fin 1) × (wholeSpace 1).carrier, ℝ) :=
  ⟨fun p => 1 + (p.2.1 (0 : Fin 1)) ^ 2, continuous_const.add
    (((EuclideanSpace.proj (0 : Fin 1)).continuous.comp
      (continuous_subtype_val.comp continuous_snd)).pow 2)⟩

/-- The function `(v, u) ↦ 1 + u²` vanishes nowhere. -/
theorem onePlusSq_ne_zero (p : EuclideanSpace ℝ (Fin 1) × (wholeSpace 1).carrier) :
    onePlusSq p ≠ 0 :=
  ne_of_gt (add_pos_of_pos_of_nonneg one_pos (sq_nonneg (p.2.1 (0 : Fin 1))))

/-- The values of the presheaf depend on the cartesian space: there is a structure on the
family `ℝ × ℝ → ℝ`, a vertex of the value at `ℝ`, whose pullbacks along two points of `ℝ`
differ. -/
theorem exists_map_ne :
    ∃ (x : C(ExtSimplex 0, FamilyStructure 1 (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 1)))
        (wholeSpace 1).carrier))
      (a b : wholeSpace 0 ⟶ wholeSpace 1),
      ((structurePresheaf 1 (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 1)))).map
          a.op).hom.app (op ⦋0⦌) x ≠
        ((structurePresheaf 1 (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 1)))).map
          b.op).hom.app (op ⦋0⦌) x := by
  refine ⟨ContinuousMap.const _ (scaled onePlusSq onePlusSq_ne_zero),
    constMap _ _ ⟨0, trivial⟩, constMap _ _ ⟨EuclideanSpace.single (0 : Fin 1) 1, trivial⟩,
    fun h => ?_⟩
  have h1 := congrArg (fun σ : C(ExtSimplex 0, FamilyStructure 1
      (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 1))) (wholeSpace 0).carrier) =>
    ((σ (ExtSimplex.vertex 0)).toContinuousMap ((0, ⟨0, trivial⟩),
      EuclideanSpace.single (0 : Fin 1) 1)).snd (0 : Fin 1)) h
  change (1 + ((0 : EuclideanSpace ℝ (Fin 1)) 0) ^ 2) •
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 =
    (1 + ((EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) ^ 2) •
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 at h1
  simp at h1

end Trivial

section Coarse

/-- A bijective map of bundles that is continuous but whose inverse is not continuous is not a
structure: when the total space of the trivial line bundle over a point is given the indiscrete
topology, for which every fibrewise isomorphism to it is continuous, it admits no structure on a
family over a nonempty parameter space. -/
theorem isEmpty_familyStructure_indiscrete (U : Type) [TopologicalSpace U] [Nonempty U] :
    IsEmpty (@FamilyStructure PUnit.{1} _ 1 (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 1)))
      U _ _ _ ⊤) := by
  let _ : TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 1)))) := ⊤
  refine ⟨fun Φ => ?_⟩
  obtain ⟨u⟩ := ‹Nonempty U›
  have hS : IsOpen ((fun z : (EuclideanSpace ℝ (Fin 1) × U) × EuclideanSpace ℝ (Fin 1) =>
      z.2 0) ⁻¹' Set.Iio (1 : ℝ)) :=
    isOpen_Iio.preimage ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd)
  obtain ⟨t, ht, hts⟩ := Φ.2.isOpen_iff.1 hS
  have h0 : (((0 : EuclideanSpace ℝ (Fin 1)), u), (0 : EuclideanSpace ℝ (Fin 1))) ∈
      (fun z : (EuclideanSpace ℝ (Fin 1) × U) × EuclideanSpace ℝ (Fin 1) => z.2 0) ⁻¹'
        Set.Iio (1 : ℝ) := by
    change (0 : EuclideanSpace ℝ (Fin 1)) 0 < 1
    simp
  rw [← hts] at h0
  obtain ⟨A, B, -, hB, hA0, hB0, hAB⟩ := isOpen_prod_iff.1 ht _ _ h0
  have hB' : B = Set.univ := by
    rcases (TopologicalSpace.isOpen_top_iff B).1 hB with h | h
    · rw [h] at hB0
      exact hB0.elim
    · exact h
  have h1 : (((0 : EuclideanSpace ℝ (Fin 1)), u), EuclideanSpace.single (0 : Fin 1) (2 : ℝ)) ∈
      (fun z : (EuclideanSpace ℝ (Fin 1) × U) × EuclideanSpace ℝ (Fin 1) => z.2 0) ⁻¹'
        Set.Iio (1 : ℝ) := by
    rw [← hts]
    exact hAB ⟨hA0, hB' ▸ Set.mem_univ _⟩
  change (EuclideanSpace.single (0 : Fin 1) (2 : ℝ)) 0 < 1 at h1
  simp at h1

end Coarse

section Frames

variable {X : Type} [TopologicalSpace X] {n : ℕ} {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] {U V : Type} [TopologicalSpace U]
  [TopologicalSpace V]

/-- The structure on the trivial family `ℝ^n × U → U` given by an orthonormal frame `b` of a
fibre of `E`: the constant map to the base point of the frame with, at every point of the
family, the isometry `w ↦ ∑ i, w i • b i` from `ℝ^n` onto that fibre. -/
noncomputable def ofFrame (b : OrthonormalFrameB n E) : FamilyStructure n E U :=
  ⟨⟨ContinuousMap.const _ b.proj, fun _ => b.basis.repr.symm.toLinearEquiv⟩,
    Topology.IsInducing.id.prodMap
      ((FiberBundle.totalSpaceMk_isInducing (EuclideanSpace ℝ (Fin n)) E b.proj).comp
        b.basis.repr.symm.toHomeomorph.isInducing)⟩

/-- The values of the structure of a frame. -/
theorem ofFrame_apply (b : OrthonormalFrameB n E) (p : EuclideanSpace ℝ (Fin n) × U)
    (w : EuclideanSpace ℝ (Fin n)) :
    (ofFrame b : FamilyStructure n E U).toContinuousMap (p, w) =
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) b.proj (∑ i, w i • b.basis i) :=
  congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) b.proj)
    (OrthonormalBasis.sum_repr_symm _ _).symm

/-- The structure of a rotated frame is the structure of the frame moved by the orthogonal
matrix, regarded as an invertible matrix. -/
theorem ofFrame_smul (g : Matrix.orthogonalGroup (Fin n) ℝ) (b : OrthonormalFrameB n E) :
    (ofFrame (g • b) : FamilyStructure n E U) = orthogonalToGLHom n g • ofFrame b := by
  refine FamilyStructure.toContinuousMap_injective (ContinuousMap.ext fun p => ?_)
  change TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) b.proj
      ((rotateBasis g b.basis).repr.symm p.2) =
    TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) b.proj
      (b.basis.repr.symm (generalLinearEquiv (orthogonalToGLHom n g)⁻¹ p.2))
  refine congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) b.proj) ?_
  rw [← OrthonormalBasis.sum_repr_symm, ← OrthonormalBasis.sum_repr_symm]
  have h := sum_mulVec_smul_rotateBasis g b.basis
    (((g⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).mulVec
      (WithLp.ofLp p.2))
  rw [Matrix.mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one,
    Matrix.one_mulVec] at h
  exact h

/-- The pullback of the structure of a frame is the structure of the frame. -/
theorem restrict_ofFrame (f : C(U, V)) (b : OrthonormalFrameB n E) :
    FamilyStructure.restrict f (ofFrame b : FamilyStructure n E V) = ofFrame b :=
  rfl

end Frames

section VectorBundles

variable {X : Type} [TopologicalSpace X] {n : ℕ} {E : X → Type}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  {U : Type} [TopologicalSpace U]

/-- Over a vector bundle `E` of rank `n`, the structure given by a continuous map of vector
bundles, from the bundle of tangent vectors along the fibres of `ℝ^n × U → U` to `E`, that is
an isomorphism on every fibre: a continuous map `f` to the base with linear isomorphisms `L p`
from `ℝ^n` onto the fibres of `E` over the points `f p` such that `(p, w) ↦ L p w` is a
continuous map to the total space.  The inverse is then continuous by itself. -/
def ofBundleMap (f : C(EuclideanSpace ℝ (Fin n) × U, X))
    (L : ∀ p, EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E (f p))
    (hL : Continuous fun z : (EuclideanSpace ℝ (Fin n) × U) × EuclideanSpace ℝ (Fin n) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (f z.1) (L z.1 z.2)) :
    FamilyStructure n E U :=
  ⟨⟨f, L⟩, Bundle.isInducing_prodMk_totalSpaceMk f.continuous L hL⟩

/-- Over a vector bundle of rank `n` the structures on the trivial family are exactly the
continuous maps of vector bundles, from the tangent bundle along the fibres to `E`, that are
isomorphisms on the fibres: a continuous map `f` to the base with linear isomorphisms `L p`
onto the fibres over the points `f p` belongs to a structure if and only if `(p, w) ↦ L p w`
is a continuous map to the total space of `E`. -/
theorem exists_toContinuousMap_eq_iff (f : C(EuclideanSpace ℝ (Fin n) × U, X))
    (L : ∀ p, EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E (f p)) :
    (∃ Φ : FamilyStructure n E U, ∀ z, Φ.toContinuousMap z =
        TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (f z.1) (L z.1 z.2)) ↔
      Continuous fun z : (EuclideanSpace ℝ (Fin n) × U) × EuclideanSpace ℝ (Fin n) =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (f z.1) (L z.1 z.2) :=
  ⟨fun ⟨Φ, h⟩ => Φ.toContinuousMap.continuous.congr h,
    fun hL => ⟨ofBundleMap f L hL, fun _ => rfl⟩⟩

end VectorBundles

section Framings

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : Type} [TopologicalSpace U]

/-- The diffeomorphism `(v, u) ↦ (g⁻¹ v, u)` of the trivial family `ℝ^n × U → U` given by an
invertible matrix `g`. -/
noncomputable def invFamily (U : Type) [TopologicalSpace U]
    (g : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    C(EuclideanSpace ℝ (Fin n) × U, EuclideanSpace ℝ (Fin n) × U) :=
  ⟨fun p => (generalLinearEquiv g⁻¹ p.1, p.2),
    ((generalLinearEquiv g⁻¹).toLinearMap.continuous_of_finiteDimensional.comp
      continuous_fst).prodMk continuous_snd⟩

/-- The structure on the trivial family `ℝ^n × U → U`, for the trivial bundle `X × ℝ^n` over a
space `X`, given by a continuous map `f` to `X` and a framing of the family, that is a
continuous map `c` from the family to the invertible matrices: the tangent vector `w` at `p`
goes to `c p w` in the fibre over `f p`. -/
noncomputable def ofFraming (f : C(EuclideanSpace ℝ (Fin n) × U, X))
    (c : C(EuclideanSpace ℝ (Fin n) × U, Matrix.GeneralLinearGroup (Fin n) ℝ)) :
    FamilyStructure n (Bundle.Trivial X (EuclideanSpace ℝ (Fin n))) U :=
  ofBundleMap f (fun p => generalLinearEquiv (c p)) <| by
    rw [(Bundle.Trivial.isInducing_toProd X (EuclideanSpace ℝ (Fin n))).continuous_iff]
    exact (f.continuous.comp continuous_fst).prodMk
      ((PiLp.continuous_toLp 2 _).comp
        ((Units.continuous_val.comp (c.continuous.comp continuous_fst)).matrix_mulVec
          ((PiLp.continuous_ofLp 2 _).comp continuous_snd)))

/-- The values of the structure of a map and a framing. -/
theorem ofFraming_apply (f : C(EuclideanSpace ℝ (Fin n) × U, X))
    (c : C(EuclideanSpace ℝ (Fin n) × U, Matrix.GeneralLinearGroup (Fin n) ℝ))
    (p : EuclideanSpace ℝ (Fin n) × U) (w : EuclideanSpace ℝ (Fin n)) :
    (ofFraming f c).toContinuousMap (p, w) =
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (f p) (generalLinearEquiv (c p) w) :=
  rfl

/-- An invertible matrix `g` sends the structure of a map `f` and a framing `c` to the structure
of the map `(v, u) ↦ f (g⁻¹ v, u)` and the framing `(v, u) ↦ c (g⁻¹ v, u) * g⁻¹`: the matrix
moves the points of the family and multiplies the framing on the right by its inverse. -/
theorem smul_ofFraming (g : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (f : C(EuclideanSpace ℝ (Fin n) × U, X))
    (c : C(EuclideanSpace ℝ (Fin n) × U, Matrix.GeneralLinearGroup (Fin n) ℝ)) :
    g • ofFraming f c =
      ofFraming (f.comp (invFamily U g)) ⟨fun p => c (invFamily U g p) * g⁻¹,
        (c.continuous.comp (invFamily U g).continuous).mul continuous_const⟩ := by
  refine FamilyStructure.toContinuousMap_injective (ContinuousMap.ext fun q => ?_)
  exact congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin n))
    (E := Bundle.Trivial X (EuclideanSpace ℝ (Fin n))) (f (generalLinearEquiv g⁻¹ q.1.1, q.1.2)))
    (generalLinearEquiv_mul (c (generalLinearEquiv g⁻¹ q.1.1, q.1.2)) g⁻¹ q.2).symm

/-- The structure of a map and a framing determines the map and the framing. -/
theorem ofFraming_injective {f f' : C(EuclideanSpace ℝ (Fin n) × U, X)}
    {c c' : C(EuclideanSpace ℝ (Fin n) × U, Matrix.GeneralLinearGroup (Fin n) ℝ)}
    (h : ofFraming f c = ofFraming f' c') : f = f' ∧ c = c' := by
  have h1 : ∀ p w, TotalSpace.mk' (EuclideanSpace ℝ (Fin n))
      (E := Bundle.Trivial X (EuclideanSpace ℝ (Fin n))) (f p) (generalLinearEquiv (c p) w) =
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (f' p) (generalLinearEquiv (c' p) w) :=
    fun p w => congrArg (fun Φ : FamilyStructure n (Bundle.Trivial X (EuclideanSpace ℝ (Fin n)))
      U => Φ.toContinuousMap (p, w)) h
  refine ⟨ContinuousMap.ext fun p => congrArg TotalSpace.proj (h1 p 0),
    ContinuousMap.ext fun p => generalLinearEquiv_injective (LinearEquiv.ext fun w => ?_)⟩
  exact congrArg (TotalSpace.trivialSnd X (EuclideanSpace ℝ (Fin n))) (h1 p w)

/-- Every structure for the trivial bundle `X × ℝ^n` is the structure of a map to `X` and a
framing: the framing at `p` is the matrix of the isomorphism at `p`. -/
theorem exists_eq_ofFraming
    (Φ : FamilyStructure n (Bundle.Trivial X (EuclideanSpace ℝ (Fin n))) U) :
    ∃ (f : C(EuclideanSpace ℝ (Fin n) × U, X))
      (c : C(EuclideanSpace ℝ (Fin n) × U, Matrix.GeneralLinearGroup (Fin n) ℝ)),
      Φ = ofFraming f c := by
  have hsnd : Continuous (TotalSpace.trivialSnd X (EuclideanSpace ℝ (Fin n))) :=
    continuous_snd.comp (Bundle.Trivial.isInducing_toProd X (EuclideanSpace ℝ (Fin n))).continuous
  have h1 : ∀ w : EuclideanSpace ℝ (Fin n), Continuous fun p => (Φ.triv p : _ → _) w :=
    fun w => hsnd.comp (Φ.continuous_total.comp (continuous_id.prodMk continuous_const))
  have h2 : ∀ w : EuclideanSpace ℝ (Fin n), Continuous fun p => ((Φ.triv p).symm : _ → _) w :=
    fun w => continuous_triv_symm Φ continuous_id (fun _ => w) (by
      rw [(Bundle.Trivial.isInducing_toProd X (EuclideanSpace ℝ (Fin n))).continuous_iff]
      exact Φ.base.continuous.prodMk continuous_const)
  refine ⟨Φ.base, ⟨fun p => generalLinearOfEquiv (Φ.triv p),
    continuous_generalLinearOfEquiv (ℓ := fun p => Φ.triv p) h1 h2⟩,
    FamilyStructure.toContinuousMap_injective (ContinuousMap.ext fun q => ?_)⟩
  exact congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin n))
    (E := Bundle.Trivial X (EuclideanSpace ℝ (Fin n))) (Φ.base q.1))
    (congrFun (congrArg DFunLike.coe
      (generalLinearEquiv_generalLinearOfEquiv (Φ.triv q.1)).symm) q.2)

end Framings

section Presheaf

/-- The constant simplex at the matrix `-1` sends the vertex of the presheaf given by the
structure of a function `c` on `ℝ^n × S` to the vertex given by the structure of the function
`(v, u) ↦ -c (-v, u)`: the matrix moves the points of `ℝ^n` as well as the tangent vectors. -/
theorem structurePresheaf_neg_one_smul_scaled {n : ℕ} (S : CartesianSpace)
    (c : C(EuclideanSpace ℝ (Fin n) × S.carrier, ℝ)) (hc : ∀ p, c p ≠ 0) :
    ((structurePresheaf n (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n)))).obj
        (op S)).mod.smul.app (op ⦋0⦌)
      ((ContinuousMap.const _ (-1) :
          C(ExtSimplex 0, Matrix.GeneralLinearGroup (Fin n) ℝ)),
        (ContinuousMap.const _ (scaled c hc) : C(ExtSimplex 0, FamilyStructure n
          (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n))) S.carrier))) =
      (ContinuousMap.const _ (scaled ⟨fun p => -c (-p.1, p.2),
        (c.continuous.comp ((continuous_neg.comp continuous_fst).prodMk continuous_snd)).neg⟩
        (fun _ => neg_ne_zero.2 (hc _))) : C(ExtSimplex 0, FamilyStructure n
          (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin n))) S.carrier)) :=
  ContinuousMap.ext fun _ => neg_one_smul_scaled c hc

/-- A simplex of the presheaf is a continuous family of structures: the value of its structures
at a tangent vector depends continuously on the parameter in the extended simplex. -/
theorem structurePresheaf_continuous_apply {X : Type} [TopologicalSpace X] {n : ℕ}
    {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)] (S : CartesianSpace)
    (l : SimplexCategoryᵒᵖ) (σ : ((structurePresheaf n E).obj (op S)).X.obj l)
    (z : (EuclideanSpace ℝ (Fin n) × S.carrier) × EuclideanSpace ℝ (Fin n)) :
    Continuous fun s : ExtSimplex l.unop.len =>
      ((show C(ExtSimplex l.unop.len, FamilyStructure n E S.carrier) from σ)
        s).toContinuousMap z :=
  (continuous_toContinuousMap_apply z).comp
    (show C(ExtSimplex l.unop.len, FamilyStructure n E S.carrier) from σ).continuous

/-- A simplex of the presheaf is a continuous family of structures in both variables: the value
of its structures at a tangent vector depends continuously on the parameter in the extended
simplex and the tangent vector together. -/
theorem structurePresheaf_continuous_uncurry {X : Type} [TopologicalSpace X] {n : ℕ}
    {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)] (S : CartesianSpace)
    (l : SimplexCategoryᵒᵖ) (σ : ((structurePresheaf n E).obj (op S)).X.obj l) :
    Continuous fun q : ExtSimplex l.unop.len ×
        ((EuclideanSpace ℝ (Fin n) × S.carrier) × EuclideanSpace ℝ (Fin n)) =>
      ((show C(ExtSimplex l.unop.len, FamilyStructure n E S.carrier) from σ)
        q.1).toContinuousMap q.2 :=
  (ContinuousEval.continuous_eval (F := C((EuclideanSpace ℝ (Fin n) × S.carrier) ×
      EuclideanSpace ℝ (Fin n), TotalSpace (EuclideanSpace ℝ (Fin n)) E))).comp
    (((continuous_induced_dom (f := FamilyStructure.toContinuousMap)).comp
      ((show C(ExtSimplex l.unop.len, FamilyStructure n E S.carrier) from σ).continuous.comp
        continuous_fst)).prodMk continuous_snd)

/-- The simplicial group acts freely on the vertices of the presheaf: a matrix whose constant
simplex fixes a vertex is the unit matrix. -/
theorem eq_one_of_structurePresheaf_smul_eq {X : Type} [TopologicalSpace X] {n : ℕ}
    {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)] (S : CartesianSpace)
    (g : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (σ : C(ExtSimplex 0, FamilyStructure n E S.carrier))
    (h : ((structurePresheaf n E).obj (op S)).mod.smul.app (op ⦋0⦌)
      ((ContinuousMap.const _ g : C(ExtSimplex 0, Matrix.GeneralLinearGroup (Fin n) ℝ)), σ) =
        σ) : g = 1 := by
  obtain ⟨φ⟩ := S.diffeomorphic
  have : Nonempty S.carrier := ⟨φ.symm 0⟩
  exact eq_one_of_smul_eq g (σ (ExtSimplex.vertex 0))
    (congrArg (fun τ : C(ExtSimplex 0, FamilyStructure n E S.carrier) =>
      τ (ExtSimplex.vertex 0)) h)

/-- A continuous bijective map of bundles whose inverse is not continuous gives no vertex of
the presheaf: when the total space of the trivial line bundle over a point is given the
indiscrete topology, the value of the presheaf of its structures at every cartesian space has
no vertex. -/
theorem isEmpty_structurePresheaf_indiscrete (S : CartesianSpace) :
    IsEmpty (((@structurePresheaf PUnit.{1} _ 1
      (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 1))) _ _ ⊤).obj (op S)).X.obj
        (op ⦋0⦌)) := by
  let _ : TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 1)))) := ⊤
  obtain ⟨φ⟩ := S.diffeomorphic
  have : Nonempty S.carrier := ⟨φ.symm 0⟩
  exact ⟨fun σ => (isEmpty_familyStructure_indiscrete S.carrier).false
    ((show C(ExtSimplex 0, FamilyStructure 1
      (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 1))) S.carrier) from σ)
      (ExtSimplex.vertex 0))⟩

/-- The same with the topology of the total space as a hypothesis: if the topology `t` on the
total space of the trivial line bundle over a point is the indiscrete one, the value at every
cartesian space of the presheaf of its structures, formed with `t`, has no vertex.  With the
topology of the trivial bundle the vertices are the framings, by
`structurePresheaf_existsUnique_ofFraming`. -/
theorem isEmpty_structurePresheaf_of_eq_top (S : CartesianSpace)
    (t : TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 1))))) (ht : t = ⊤) :
    IsEmpty (((@structurePresheaf PUnit.{1} _ 1
      (Bundle.Trivial PUnit.{1} (EuclideanSpace ℝ (Fin 1))) _ _ t).obj (op S)).X.obj
        (op ⦋0⦌)) := by
  subst ht
  exact isEmpty_structurePresheaf_indiscrete S

/-- The orthonormal frames of the fibres of `E` give vertices of the presheaf at every cartesian
space, and rotating a frame is acting with the constant simplex at the orthogonal matrix,
regarded as an invertible matrix: the frames map to the presheaf compatibly with the actions of
the orthogonal group. -/
theorem structurePresheaf_smul_ofFrame {X : Type} [TopologicalSpace X] {n : ℕ} {E : X → Type}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] (S : CartesianSpace)
    (g : Matrix.orthogonalGroup (Fin n) ℝ) (b : OrthonormalFrameB n E) :
    ((structurePresheaf n E).obj (op S)).mod.smul.app (op ⦋0⦌)
      ((ContinuousMap.const _ (orthogonalToGLHom n g) :
          C(ExtSimplex 0, Matrix.GeneralLinearGroup (Fin n) ℝ)),
        (ContinuousMap.const _ (ofFrame b) : C(ExtSimplex 0, FamilyStructure n E S.carrier))) =
      (ContinuousMap.const _ (ofFrame (g • b)) :
        C(ExtSimplex 0, FamilyStructure n E S.carrier)) :=
  ContinuousMap.ext fun _ => (ofFrame_smul g b).symm

/-- Over a vector bundle `E` of rank `n` the vertices of the presheaf at a cartesian space `S`
are the continuous maps of vector bundles, from the bundle of tangent vectors along the fibres
of `ℝ^n × S → S` to `E`, that are isomorphisms on the fibres, which are the maps `f` to the base
with an isomorphism of vector bundles from the tangent bundle along the fibres onto the pullback
of `E` along `f`: a continuous map `f` to the base with linear isomorphisms `L p` from `ℝ^n`
onto the fibres over the points `f p` is given by a vertex if and only if `(p, w) ↦ L p w` is a
continuous map to the total space of `E`. -/
theorem structurePresheaf_exists_vertex_iff {X : Type} [TopologicalSpace X] {n : ℕ}
    {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    (S : CartesianSpace) (f : C(EuclideanSpace ℝ (Fin n) × S.carrier, X))
    (L : ∀ p, EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E (f p)) :
    (∃ σ : ((structurePresheaf n E).obj (op S)).X.obj (op ⦋0⦌), ∀ z,
        ((show C(ExtSimplex 0, FamilyStructure n E S.carrier) from σ)
          (ExtSimplex.vertex 0)).toContinuousMap z =
          TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (f z.1) (L z.1 z.2)) ↔
      Continuous fun z : (EuclideanSpace ℝ (Fin n) × S.carrier) × EuclideanSpace ℝ (Fin n) =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (f z.1) (L z.1 z.2) :=
  ⟨fun ⟨σ, h⟩ => ((show C(ExtSimplex 0, FamilyStructure n E S.carrier) from σ)
      (ExtSimplex.vertex 0)).toContinuousMap.continuous.congr h,
    fun hL => ⟨(ContinuousMap.const _ (ofBundleMap f L hL) :
      C(ExtSimplex 0, FamilyStructure n E S.carrier)), fun _ => rfl⟩⟩

/-- For the trivial bundle `X × ℝ^n` over a space `X` the vertices of the presheaf at a cartesian
space `S` are the pairs of a continuous map from `ℝ^n × S` to `X` and a framing of the family
`ℝ^n × S → S`, that is a continuous map from `ℝ^n × S` to the invertible matrices: every vertex
is the structure of exactly one map and one framing. -/
theorem structurePresheaf_existsUnique_ofFraming {X : Type} [TopologicalSpace X] {n : ℕ}
    (S : CartesianSpace)
    (σ : ((structurePresheaf n (Bundle.Trivial X (EuclideanSpace ℝ (Fin n)))).obj
      (op S)).X.obj (op ⦋0⦌)) :
    ∃! fc : C(EuclideanSpace ℝ (Fin n) × S.carrier, X) ×
        C(EuclideanSpace ℝ (Fin n) × S.carrier, Matrix.GeneralLinearGroup (Fin n) ℝ),
      (show C(ExtSimplex 0, FamilyStructure n (Bundle.Trivial X (EuclideanSpace ℝ (Fin n)))
        S.carrier) from σ) (ExtSimplex.vertex 0) = ofFraming fc.1 fc.2 := by
  obtain ⟨f, c, h⟩ := exists_eq_ofFraming ((show C(ExtSimplex 0, FamilyStructure n
    (Bundle.Trivial X (EuclideanSpace ℝ (Fin n))) S.carrier) from σ) (ExtSimplex.vertex 0))
  refine ⟨(f, c), h, fun fc h' => ?_⟩
  have h2 := ofFraming_injective (h'.symm.trans h)
  exact Prod.ext h2.1 h2.2

/-- The constant simplex at an invertible matrix `g` sends the vertex of the presheaf given by a
map `f` and a framing `c` to the vertex given by the map `(v, u) ↦ f (g⁻¹ v, u)` and the
framing `(v, u) ↦ c (g⁻¹ v, u) * g⁻¹`: the group acts on the framings of the family through the
diffeomorphisms of the family, and not on the tangent vectors alone. -/
theorem structurePresheaf_smul_ofFraming {X : Type} [TopologicalSpace X] {n : ℕ}
    (S : CartesianSpace) (g : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (f : C(EuclideanSpace ℝ (Fin n) × S.carrier, X))
    (c : C(EuclideanSpace ℝ (Fin n) × S.carrier, Matrix.GeneralLinearGroup (Fin n) ℝ)) :
    ((structurePresheaf n (Bundle.Trivial X (EuclideanSpace ℝ (Fin n)))).obj
        (op S)).mod.smul.app (op ⦋0⦌)
      ((ContinuousMap.const _ g : C(ExtSimplex 0, Matrix.GeneralLinearGroup (Fin n) ℝ)),
        (ContinuousMap.const _ (ofFraming f c) : C(ExtSimplex 0, FamilyStructure n
          (Bundle.Trivial X (EuclideanSpace ℝ (Fin n))) S.carrier))) =
      (ContinuousMap.const _ (ofFraming (f.comp (invFamily S.carrier g))
        ⟨fun p => c (invFamily S.carrier g p) * g⁻¹,
          (c.continuous.comp (invFamily S.carrier g).continuous).mul continuous_const⟩) :
        C(ExtSimplex 0, FamilyStructure n
          (Bundle.Trivial X (EuclideanSpace ℝ (Fin n))) S.carrier)) :=
  ContinuousMap.ext fun _ => smul_ofFraming g f c

/-- The fibres of `E` over the points in the image of a vertex of the presheaf have dimension
`n`: the structures only meet fibres of the dimension of the manifolds of the family. -/
theorem structurePresheaf_finrank_fibre {X : Type} [TopologicalSpace X] {n : ℕ}
    {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)] (S : CartesianSpace)
    (σ : ((structurePresheaf n E).obj (op S)).X.obj (op ⦋0⦌))
    (p : EuclideanSpace ℝ (Fin n) × S.carrier) :
    Module.finrank ℝ (E (((show C(ExtSimplex 0, FamilyStructure n E S.carrier) from σ)
      (ExtSimplex.vertex 0)).base p)) = n := by
  rw [← (((show C(ExtSimplex 0, FamilyStructure n E S.carrier) from σ)
    (ExtSimplex.vertex 0)).triv p).finrank_eq, finrank_euclideanSpace_fin]

end Presheaf

end StructurePresheafSanity

end HigherBord
