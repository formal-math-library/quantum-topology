import Canon.CobordismSingularities.Structured.SmoothedFibres
import Canon.HigherCat.SingularAction
import Canon.Lemmas.CobordismSingularities.Structured.SmoothedFibres

/-!
# Smoothed families of fibres along families of frames

A continuous family of orthonormal frames of the bundle of the greatest codimension of a
singularity datum carries a continuous family of fibres, the links at the base points of the
frames.  The product with a smooth family of bordisms is a smooth family only after the family of
fibres is put in place as a smooth family: a smoothing moves, over every parameter, the strata of
the fibre smoothly and injectively among the coordinates left free by the bordism, so that the
moved fibres, read through the frames, form a simplex of closed bordisms of the shorter datum.
Families of frames with smoothings form a simplicial set over the frames, on which the orthogonal
group acts by rotating the frames alone.

## Main definitions

* `CobordismSingularities.IsFibrewiseInjectiveImmersion`: a fibrewise injective immersion of a
  family of manifolds in `ℝ^∞`, as a graph on points and vectors.
* `CobordismSingularities.StructuredSingularityDatum.IsSmoothing`: smoothings along a family of
  frames, the embeddings of the fibres along it as smooth families of manifolds of the shorter
  datum.
* `CobordismSingularities.StructuredSingularityDatum.viewedFibre`: the fibres along a smoothed
  family of frames, viewed through the frames as manifolds of the shorter datum.
* `CobordismSingularities.StructuredSingularityDatum.smoothFrames X`: the simplicial set of
  families of frames with smoothings, with the action of the orthogonal group.
* `CobordismSingularities.StructuredSingularityDatum.singularFrames X`: the singular simplices of
  the space of frames.
* `CobordismSingularities.StructuredSingularityDatum.forgetSmoothing X`: the map to the singular
  simplices of the space of frames.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Bundle HigherBord HigherCat

open scoped ContDiff

namespace CobordismSingularities

variable {n k l l' : ℕ}

/-- `S` is the graph of a fibrewise injective immersion of the family `D` of manifolds, given by
their points and tangent vectors over the parameters, in the sequences that vanish at the indices
in the range of `omitted`: a continuous map over the parameters that is injective on the points and
vectors over each of them and is, near every parameter, a continuous family of smooth maps in
finitely many coordinates with derivative the map of vectors.  Where `D` has the zero vector at
each point it is injective on the points and on the vectors at a point.

See more: standard textbooks
Convention: D is tangent data of compact manifolds (all vectors at each point, zero included) in finitely many coordinates near each parameter: injectivity on (point, vector) with linear differentials is then an embedding. Other D: same formula, a stated default. Target: zero at the indices omitted q. -/
def IsFibrewiseInjectiveImmersion (omitted : ℕ → ℕ) (D : Set (ExtSimplex l × PointVector))
    (S : Set ((ExtSimplex l × PointVector) × PointVector)) : Prop :=
  ∃ σ : ExtSimplex l × PointVector → PointVector,
    S = (fun p => (p, σ p)) '' D ∧ ContinuousOn σ D ∧ Set.InjOn (fun p => (p.1, σ p)) D ∧
    (∀ p ∈ D, ∀ q, (σ p).1 (omitted q) = 0 ∧ (σ p).2 (omitted q) = 0) ∧
    ∀ s₀, ∃ U : Set (ExtSimplex l), IsOpen U ∧ s₀ ∈ U ∧
      ∃ (r r' : ℕ) (Ψ : ExtSimplex l → (Fin r → ℝ) → (Fin r' → ℝ)), IsSmoothFamily U Ψ ∧
        ∀ p ∈ D, p.1 ∈ U → ∃ e u : Fin r → ℝ, p.2 = (extendZero r e, extendZero r u) ∧
          σ p = (extendZero r' (Ψ p.1 e), extendZero r' (fderiv ℝ (Ψ p.1) e u))

/-- A fibrewise injective immersion off the slots that are kept for a multiplied bordism. -/
abbrev IsSmoothingMap (k : ℕ) (D : Set (ExtSimplex l × PointVector))
    (S : Set ((ExtSimplex l × PointVector) × PointVector)) : Prop :=
  IsFibrewiseInjectiveImmersion (bodySlot k) D S

/-- A move stays one along a map of extended simplices. -/
theorem IsSmoothingMap.spatial {D : Set (ExtSimplex l × PointVector)}
    {S : Set ((ExtSimplex l × PointVector) × PointVector)} (h : IsSmoothingMap k D S)
    (f : Fin (l' + 1) → Fin (l + 1)) :
    IsSmoothingMap k {p | (ExtSimplex.map f p.1, p.2) ∈ D}
      {w | ((ExtSimplex.map f w.1.1, w.1.2), w.2) ∈ S} := by
  obtain ⟨σ, hS, hc, hinj, hfree, hsm⟩ := h
  have hf : Continuous fun p : ExtSimplex l' × PointVector => (ExtSimplex.map f p.1, p.2) :=
    ((ExtSimplex.continuous_map f).comp continuous_fst).prodMk continuous_snd
  refine ⟨fun p => σ (ExtSimplex.map f p.1, p.2), ?_, hc.comp hf.continuousOn fun p hp => hp,
    fun p hp q hq he => ?_, fun p hp => hfree _ hp, fun s₀ => ?_⟩
  · subst hS
    ext w
    constructor
    · rintro ⟨p, hp, he⟩
      have h1 : p = (ExtSimplex.map f w.1.1, w.1.2) := (congrArg Prod.fst he :)
      subst h1
      exact ⟨w.1, hp, Prod.ext rfl (congrArg Prod.snd he :)⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, hp, rfl⟩
  · have h1 : p.1 = q.1 := (congrArg Prod.fst he :)
    have h2 := hinj hp hq (Prod.ext (congrArg (ExtSimplex.map f) h1) (congrArg Prod.snd he :))
    exact Prod.ext h1 (congrArg Prod.snd h2 :)
  · obtain ⟨U, hU, hs, r, r', Ψ, hΨ, hr⟩ := hsm (ExtSimplex.map f s₀)
    refine ⟨ExtSimplex.map f ⁻¹' U, hU.preimage (ExtSimplex.continuous_map f), hs, r, r',
      fun s => Ψ (ExtSimplex.map f s), ⟨fun a ha => hΨ.1 _ ha, fun q => ?_⟩,
      fun p hp hpU => hr _ hp hpU⟩
    exact (hΨ.2 q).comp (f := fun p : ExtSimplex l' × (Fin r → ℝ) => (ExtSimplex.map f p.1, p.2))
      (((ExtSimplex.continuous_map f).comp continuous_fst).prodMk continuous_snd).continuousOn
      fun p hp => hp

namespace StructuredSingularityDatum

variable (X : StructuredSingularityDatum n (k + 1))

/-- The parameters with the points and vectors of a stratum of the fibres over the base points of
a family of frames. -/
def smoothingDomain (α : ExtSimplex l → X.TopFrame) (j : Fin (k + 1)) :
    Set (ExtSimplex l × PointVector) :=
  {p | ((α p.1).proj, p.2) ∈ X.toStructuredShape.linkVectors (Fin.last k) j}

/-- The graphs `S` are a smoothing along the family of frames `β`: they embed the fibres at the
base points of the frames in `ℝ^∞` so that, viewed through the frames, these fibres form a smooth
family of manifolds of the shorter datum of the codimension of the frames and one more.  The
fibres form a continuous family only.  A smoothing is a fibrewise injective immersion of this
family, on every stratum a continuous family of smooth injective maps of points and vectors
(`IsSmoothingMap`), whose image, read through the frames, is a simplex of closed bordisms of the
shorter datum and so varies smoothly in the parameter.  The target `ℝ^∞` is the subspace of the
sequences that vanish at the slots of a bordism, so that the fibres can be multiplied with one.

See more: lurie-classification-tft-cobordism-hypothesis p.100
See more: lurie-classification-tft-cobordism-hypothesis p.105
Convention: representatives of E along β in ℝ^∞ off the slots kept for a factor bordism: fibres moved by fibrewise injective immersions onto a smooth family of X'-manifolds in the cell of a looped object: looped cuts (0,1/4),(3/4,1), fibre at time 1/2, radial time (3/4,1), later times (0,1). -/
def IsSmoothing (β : C(ExtSimplex l, X.TopFrame)) (S : SmoothingGraph k l) : Prop :=
  (∀ j, IsSmoothingMap k (X.smoothingDomain β j) (S j)) ∧
    X.below.toStructuredShape.IsTuple (K := fun d => (morphismIndex n k d).len) (m := 1)
      (linkIntervalsOver n k l) (fun j _ => X.smoothedCylinder β S j)
      fun i j _ => X.smoothedWalls β S i j

/-- A smoothing restricts along maps of extended simplices. -/
theorem IsSmoothing.spatial {β : C(ExtSimplex l, X.TopFrame)} {S : SmoothingGraph k l}
    (h : X.IsSmoothing β S) (f : Fin (l' + 1) → Fin (l + 1)) :
    X.IsSmoothing (β.comp ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩) (S.spatial f) :=
  ⟨fun j => (h.1 j).spatial f, isTuple_smoothedCylinder_spatial f h.2⟩

/-- The base points of rotated frames are those of the frames, so rotating keeps a smoothing. -/
theorem IsSmoothing.smul {β : C(ExtSimplex l, X.TopFrame)} {S : SmoothingGraph k l}
    (h : X.IsSmoothing β S)
    (g : C(ExtSimplex l, Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) :
    X.IsSmoothing (extSing.smulSimplex (n := op (SimplexCategory.mk l)) _ _ g β) S :=
  ⟨h.1, isTuple_smoothedCylinder_smul g h.2⟩

/-- The singular simplices, on extended simplices, of the space `X̃` of orthonormal frames of the
bundle `ζ` of the greatest codimension, a simplicial set on which the orthogonal group acts by
rotating the frames at every parameter.

See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: the space X̃ of pairs of a point x and an orthonormal frame of the fibre of ζ at x, read as a simplicial set by its continuous maps from the extended simplices. -/
noncomputable abbrev singularFrames : SSet.{0} :=
  ContinuousMap.yonedaPresheaf extSimplexTop
    (orthonormalFrameBundle (n - (k + 1)) (X.bundle (Fin.last (k + 1))).Fiber).TotalSpace

/-- The `l`-simplices of the smoothed frames: a continuous family of orthonormal frames of the
bundle of the greatest codimension and a smoothing along it. -/
abbrev SmoothFrame (l : ℕ) : Type :=
  {p : C(ExtSimplex l, X.TopFrame) × SmoothingGraph k l // X.IsSmoothing p.1 p.2}

/-- The fibres at the base points of a smoothed family of frames, viewed through the frames as
manifolds of the shorter datum of the codimension of the frames and one more: the simplex of closed
cells of its bordisms whose strata and identifications of walls are those of the fibres, embedded
in `ℝ^∞` by the smoothing and read in `ℝ^(n-k-1)` by the frames.

See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: k is k+1. The fibre over x placed by p's smoothing, an embedding in ℝ^∞ added to x̃ (p.105), in the cell of Bord^X' of a looped object: looped times 1/2, radial time in (3/4,1); ζ_x read as ℝ^(n-k-1) by the frame, radial line first; strata and walls as graphs on vectors, a manifold by IsSmoothing. -/
noncomputable abbrev viewedFibre (p : X.SmoothFrame l) :
    X.below.toStructuredShape.Tuple 1 (fun d => (morphismIndex n k d).len) l :=
  ⟨(linkIntervalsOver n k l, fun j _ => X.smoothedCylinder p.1.1 p.1.2 j,
    fun i j _ => X.smoothedWalls p.1.1 p.1.2 i j), p.2.2⟩

/-- The simplicial set of smoothed families of orthonormal frames of the bundle `ζ` of the
greatest codimension: an `l`-simplex is a simplex of the frames, a continuous family over the
extended simplex, with a smoothing of the family of fibres at its base points.  It replaces the
singular simplices of the space of frames where the fibres are multiplied with smooth families of
bordisms.

See more: lurie-classification-tft-cobordism-hypothesis p.100
See more: lurie-classification-tft-cobordism-hypothesis p.105
Convention: an auxiliary model of X̃: frames with the fibres over them embedded in ℝ^∞ as smooth families, the embedded E; the theorem asserts that forgetting the embeddings is a weak equivalence, the backward leg of its zigzag. -/
noncomputable def smoothFrames : SSet.{0} where
  obj L := X.SmoothFrame L.unop.len
  map θ := ↾fun p => ⟨(p.1.1.comp
    ⟨ExtSimplex.map θ.unop.toOrderHom, ExtSimplex.continuous_map _⟩,
      p.1.2.spatial θ.unop.toOrderHom), IsSmoothing.spatial X p.2 θ.unop.toOrderHom⟩
  map_id L := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    refine Subtype.ext (Prod.ext (ContinuousMap.ext fun s => ?_) p.1.2.spatial_id)
    exact congrArg p.1.1 (ExtSimplex.map_id s)
  map_comp θ τ := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    refine Subtype.ext (Prod.ext (ContinuousMap.ext fun s => ?_) ?_)
    · exact congrArg p.1.1 (ExtSimplex.map_comp τ.unop.toOrderHom θ.unop.toOrderHom s)
    · exact p.1.2.spatial_comp θ.unop.toOrderHom τ.unop.toOrderHom

/-- The orthogonal group acts on the smoothed frames by rotating the frames alone. -/
noncomputable instance smoothFrames.instModObj :
    ModObj (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) X.smoothFrames where
  smul :=
    { app := fun L => ↾fun p =>
        ⟨(extSing.smulSimplex _ _ p.1 p.2.1.1, p.2.1.2), IsSmoothing.smul X p.2.2 p.1⟩
      naturality := fun L L' θ => by
        ext p
        rfl }
  one_smul := by
    ext L p : 4
    exact Subtype.ext (Prod.ext (ContinuousMap.ext fun s => one_smul _ _) rfl)
  mul_smul := by
    ext L p : 4
    exact Subtype.ext (Prod.ext (ContinuousMap.ext fun s => mul_smul _ _ _) rfl)

/-- The forgetful map from the smoothed frames to the singular simplices, on extended simplices,
of the bundle `X̃` of orthonormal frames of the bundle of the greatest codimension.

See more: lurie-classification-tft-cobordism-hypothesis p.100
Convention: a simplex keeps its family of frames and drops the smoothing; it commutes with the rotations. -/
noncomputable def forgetSmoothing : X.smoothFrames ⟶ X.singularFrames where
  app L := ↾fun p => p.1.1
  naturality L L' θ := by
    ext p
    rfl

/-- Forgetting the smoothing commutes with the rotations. -/
theorem isModHom_forgetSmoothing :
    IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) X.forgetSmoothing :=
  ⟨rfl⟩

end StructuredSingularityDatum

end CobordismSingularities
