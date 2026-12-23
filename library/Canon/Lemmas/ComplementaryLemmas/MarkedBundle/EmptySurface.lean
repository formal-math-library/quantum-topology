import Canon.AlgebraicTopology.InstantonFloer.Singular.BundleMap
import Canon.AlgebraicTopology.InstantonFloer.Singular.SurfaceData
import Canon.Lemmas.InstantonFloer.DoubledCharts
import Canon.Lemmas.SymmetryType.OrthogonalGroup
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle

/-!
# Singular bundle data without a surface

Singular bundle data along the empty surface of a 4-manifold are nothing but an `SO(3)`-bundle.
-/

open Set MulOpposite Bundle Manifold InstantonFloer
open scoped ContDiff

noncomputable section

namespace ComplementaryLemmas.EmptySurface

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X]

/-- The empty type as a surface. -/
@[reducible] def chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Empty :=
  ChartedSpace.empty _ _

attribute [local instance] chartedSpace SurfaceBundleData.topE

variable (X) in
/-- The empty surface in a 4-manifold. -/
def incl : C^∞⟮𝓡 2, Empty; 𝓡 4, X⟯ :=
  ⟨Empty.elim, fun x => x.elim⟩

variable (X) in
/-- Its tubular neighbourhood. -/
def tube : quotientNormalBundle.Space (𝓡 4) (incl X)
    (quotientNormalBundle (𝓡 2) (𝓡 4) (incl X)).1 → X :=
  fun p => ((quotientNormalBundle (𝓡 2) (𝓡 4) (incl X)).2 p).elim

theorem isNormalTube : IsNormalTube (incl X) (tube X) := by
  have : IsEmpty (quotientNormalBundle.Space (𝓡 4) (incl X)
      (quotientNormalBundle (𝓡 2) (𝓡 4) (incl X)).1) :=
    ⟨fun p => ((quotientNormalBundle (𝓡 2) (𝓡 4) (incl X)).2 p).elim⟩
  refine ⟨⟨fun x => x.elim, fun x => x.elim⟩, ⟨.of_subsingleton _, fun p => p.1.elim,
    fun p => p.1.elim, fun x => x.elim, fun p => isEmptyElim p⟩, fun x => x.elim⟩

variable [RiemannianBundle (fun x : X => TangentSpace (𝓡 4) x)] (o : TangentOrientation (𝓡 4) X 4)

/-- An `SO(3)`-bundle as singular bundle data along the empty surface. -/
def data (P : SO3Bundle (NonHausdorffDouble (range (incl X))
    (rangeFactorization (incl X) ∘ (id : Empty → Empty)))) :
    SurfaceBundleData o (isNormalTube (X := X)) where
  E := Empty
  cover := id
  isDoubleCover := ⟨fun x => x.elim, fun x => x.elim⟩
  bundle := P
  plane := Bundle.Trivial Empty (EuclideanSpace ℝ (Fin 2))
  orient {x} := x.elim
  rho {x} := x.elim
  norm_rho {x} := x.elim
  rho_rho {x} := x.elim
  reverses_rho {x} := x.elim
  orientation_rho {x} := x.elim
  continuous_rho T _ e := by
    have : IsEmpty T := ⟨fun s => (e s).elim⟩
    intros
    exact continuous_iff_continuousAt.2 fun s => isEmptyElim s
  embed {x} := x.elim
  embed_smul {x} := x.elim
  embed_rho {x} := x.elim
  continuous_embed T _ w := by
    have : IsEmpty T := ⟨fun s => (w s).proj.elim⟩
    intros
    exact continuous_iff_continuousAt.2 fun s => isEmptyElim s

variable (X) in
/-- The 4-manifold as its own doubled space: no point is doubled. -/
abbrev Doubled : Type :=
  NonHausdorffDouble (range (incl X)) (rangeFactorization (incl X) ∘ (id : Empty → Empty))

omit [IsManifold (𝓡 4) ∞ X] [RiemannianBundle fun x : X => TangentSpace (𝓡 4) x] in
/-- The projection to the 4-manifold is continuous. -/
theorem continuous_proj : Continuous (NonHausdorffDouble.proj : Doubled X → X) :=
  NonHausdorffDouble.continuous_proj (continuous_iff_continuousAt.2 fun e => e.elim)
    fun ⟨_, e, _⟩ => e.elim

/-- The point of the doubled space over a point. -/
def point (x : X) : Doubled X :=
  ⟨.inl x, fun _ _ ⟨e, _⟩ => e.elim⟩

omit [IsManifold (𝓡 4) ∞ X] [RiemannianBundle fun x : X => TangentSpace (𝓡 4) x] in
/-- It depends continuously on the point. -/
theorem continuous_point : Continuous (point : X → Doubled X) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨U, V, hU, -, -, rfl⟩
  exact hU

/-- The trivial bundle as singular bundle data along the empty surface. -/
def trivialData : SurfaceBundleData o (isNormalTube (X := X)) :=
  data o (PrincipalBundle.trivial (Doubled X) SO3)

/-- A map `u` to `SO(3)` acts on the trivial bundle, from the other side than `SO(3)`. -/
def mulLeft (u : X → SO3) (q : Doubled X × SO3) : Doubled X × SO3 :=
  (q.1, u q.1.proj * q.2)

/-- Where `u` is continuous, this is a map of bundle data. -/
theorem isBundleDataMap_mulLeft {u : X → SO3} {U : Set X} (hu : ContinuousOn u U)
    (Q Q' : Set (trivialData o).bundle.E) :
    IsBundleDataMap (trivialData o).bundle Q (trivialData o).bundle Q' U id (mulLeft u) := by
  have : IsTopologicalGroup SO3 := Matrix.isTopologicalGroup_specialOrthogonalGroup 3
  refine ⟨?_, fun k q _ => ?_, fun q _ => rfl, fun q q' _ hq h => ?_, fun q _ ⟨e, _⟩ => e.elim⟩
  · change ContinuousOn (mulLeft u) {q | q.1.proj ∈ U}
    exact continuousOn_fst.prodMk ((hu.comp (continuous_proj.comp continuous_fst).continuousOn
      fun q hq => hq).mul continuousOn_snd)
  · exact Prod.ext rfl (mul_assoc _ _ _).symm
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    change (q' : Doubled X × SO3).1 = (q : Doubled X × SO3).1 at h1
    change u (q' : Doubled X × SO3).1.proj * (q' : Doubled X × SO3).2 =
      u (q : Doubled X × SO3).1.proj * (q : Doubled X × SO3).2 at h2
    rw [h1] at h2
    exact Prod.ext h1 (mul_left_cancel h2)

end ComplementaryLemmas.EmptySurface
