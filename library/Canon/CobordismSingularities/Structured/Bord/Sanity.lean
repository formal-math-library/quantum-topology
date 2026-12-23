import Canon.CobordismSingularities.Cone
import Canon.CobordismSingularities.DomainWall
import Canon.CobordismSingularities.Structured.Bord
import Canon.CobordismSingularities.Structured.OfFramed
import Canon.Lemmas.CobordismSingularities.DomainWall
import Canon.Lemmas.CobordismSingularities.IntervalDatum
import Canon.Lemmas.CobordismSingularities.Structured.ConeSpaceTuple
import Canon.Lemmas.CobordismSingularities.Structured.DoubleUnique
import Canon.Lemmas.CobordismSingularities.Structured.LengthZero
import Canon.Lemmas.Topology.OrthonormalFrameTrivial
import Canon.Topology.Models.MobiusBundle
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Tests for spaces of labels with their bundles and for bordisms over them

* Every fibre of a bundle of rank `r` has dimension `r`, the norm is continuous on the total
  space, and near every label there is a continuous orthonormal frame.
* Examples: the trivial bundle over any space, the empty space of labels, and the Möbius bundle
  over a connected space, which has no continuous section of unit vectors although the trivial bundles of positive rank
  have one.

The simplices `StructuredShape.IsTuple` of bordisms over these spaces.

* In length zero they are the tuples of disjoint bordisms with a structure in the bundle.
* Radial coordinates of deeper codimensions are not negative and that of the stratum is zero; a
  wall is an injective map over the stratum, whose point forgets the vectors and moves along a
  link with the vector as velocity.
* Next to every point of a wall there are points of the stratum above with the values of the link,
  and a point of radial coordinate zero comes from a point of the deeper stratum.
* The cone on two points is one, with a wall; an isolated singular point whose link has a point
  and regular points on a hyperplane without singular points are none.
* A point at rest over a line of times is the identification of a wall; with vectors of nonzero
  radial component or vectors not linear or not continuous along the stratum, or a point moved by
  velocities, it is none.
* In length two the cone on an interval is one; with its two ends exchanged in the walls inside
  the link alone it is none, since the walls no longer agree at the corners.

The shapes with tuples are singularity data.

* A fibre read through a frame sits at the time `1/2` of the looped directions; the fibres of a
  datum are tuples of the shorter datum; over a shape whose links form no bundle
  (a label or a point of a link jumps, or a point leaves every finite set of coordinates) there
  is no tuple, not even the empty one; nor is there one over a shape longer than its dimension,
  and a link whose structure forgets vectors gives no datum.
* A member of a tuple is a manifold with singularities: its strata glue to a space in which the
  deeper stratum is closed with open complement, the wall over it is the pullback of the links,
  the collar is a quotient map onto an open neighbourhood of the stratum and an open embedding
  off it, and the doubles of the strata are determined by the strata.
* All strata of a tuple lie in one finite-dimensional space of coordinates.
-/

namespace CobordismSingularities.StructuredBordSanity

open Bundle Simplicial Opposite CategoryTheory HigherBord HigherCat

variable {r : ℕ} (B : StratumBundle r)

/-- Every fibre has dimension the rank. -/
theorem finrank_fiber (x : B.Base) : Module.finrank ℝ (B.Fiber x) = r := by
  have e := (trivializationAt (EuclideanSpace ℝ (Fin r)) B.Fiber x).linearEquivAt ℝ x
    (FiberBundle.mem_baseSet_trivializationAt' x)
  rw [e.finrank_eq, finrank_euclideanSpace_fin]

/-- The inner products vary continuously: the norm is continuous on the total space. -/
theorem continuous_norm_total : Continuous fun z : B.Total => ‖z.2‖ := by
  have h : Continuous fun z : B.Total => inner ℝ z.2 z.2 :=
    Continuous.inner_bundle (F := EuclideanSpace ℝ (Fin r)) (E := B.Fiber)
      (b := fun z : B.Total => z.proj) (v := fun z => z.2) (w := fun z => z.2)
      continuous_id continuous_id
  refine (Real.continuous_sqrt.comp h).congr fun z => ?_
  rw [Function.comp_apply, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- The projection to the space of labels is continuous. -/
theorem continuous_proj_total : Continuous fun z : B.Total => z.proj :=
  FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin r)) B.Fiber

/-- Near every label the bundle has a continuous orthonormal frame. -/
theorem exists_local_frames (x₀ : B.Base) :
    ∃ U : Set B.Base, IsOpen U ∧ x₀ ∈ U ∧
      ∃ s : ∀ x, Fin r → B.Fiber x, (∀ x ∈ U, Orthonormal ℝ (s x)) ∧
        ∀ a, ContinuousOn (fun x => (⟨x, s x a⟩ : B.Total)) U := by
  classical
  obtain ⟨U, hU, hx, b, hb⟩ :=
    OrthonormalFrameB.exists_continuousOn_frames (n := r) (E := B.Fiber) x₀
  exact ⟨U, hU, hx, fun x a => b x a, fun x _ => (b x).orthonormal, hb⟩

/-- The trivial bundle of rank `r` over any space. -/
noncomputable def trivialBundle (X : Type) [TopologicalSpace X] (r : ℕ) : StratumBundle r where
  Base := X
  Fiber := Trivial X (EuclideanSpace ℝ (Fin r))

/-- An empty space of labels is allowed: no stratum of that codimension. -/
theorem exists_isEmpty_base (r : ℕ) : ∃ B : StratumBundle r, IsEmpty B.Base :=
  ⟨trivialBundle Empty r, inferInstanceAs (IsEmpty Empty)⟩

/-- The Möbius bundle over the circle. -/
noncomputable def mobiusBundle : StratumBundle 1 where
  Base := Circle
  Fiber := MobiusLine

/-- A trivial bundle of positive rank has a continuous section of unit vectors. -/
theorem trivialBundle_unit_section (X : Type) [TopologicalSpace X] (r : ℕ) :
    ∃ σ : (trivialBundle X (r + 1)).Base → (trivialBundle X (r + 1)).Total,
      Continuous σ ∧ ∀ x, (σ x).proj = x ∧ ‖(σ x).2‖ = 1 :=
  ⟨fun x => ⟨x, EuclideanSpace.single 0 1⟩,
    OrthonormalFrameB.continuous_trivial_mk X continuous_id _, fun x => ⟨rfl, by
      show ‖(EuclideanSpace.single (0 : Fin (r + 1)) (1 : ℝ))‖ = 1
      simp⟩⟩

/-- **Twisted bundles are allowed.** The Möbius bundle has no continuous section of unit
vectors. -/
theorem mobiusBundle_no_unit_section :
    ¬ ∃ σ : mobiusBundle.Base → mobiusBundle.Total,
      Continuous σ ∧ ∀ z, (σ z).proj = z ∧ ‖(σ z).2‖ = 1 :=
  Mobius.not_exists_continuous_unit_section

/-- **Spaces, not sets, of labels.** A connected space of labels with two different points, as
`BO(r)` has, can carry a twisted bundle: the circle with the Möbius line. -/
theorem exists_connected_twisted :
    ∃ B : StratumBundle 1, PreconnectedSpace B.Base ∧ Nontrivial B.Base ∧
      ¬ ∃ σ : B.Base → B.Total, Continuous σ ∧ ∀ z, (σ z).proj = z ∧ ‖(σ z).2‖ = 1 :=
  ⟨mobiusBundle, inferInstanceAs (PreconnectedSpace Circle), (⟨⟨1, -1, fun h => by
      have h1 := congrArg (fun z : Circle => (z : ℂ).re) h
      norm_num at h1⟩⟩ : Nontrivial Circle), mobiusBundle_no_unit_section⟩

/-! ### The simplices of the bordisms -/

section Tuples

variable {n k l m : ℕ} {X : StructuredShape n k} {K : Fin n → ℕ}
  {I : ∀ d : Fin n, IntSimplex (K d) l} {G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l)}
  {W : ∀ (i : Fin k) (_ : Fin ((i : ℕ) + 1)), Fin m → Set (WallGraph n l)}

/-- In length zero the simplices are the tuples of disjoint bordisms with a structure in the
bundle. -/
theorem isTuple_length_zero (Y : StructuredShape n 0) (G : ∀ j : Fin 1, Fin m → Set (Y.Graph j l))
    (W : ∀ (i : Fin 0) (_ : Fin ((i : ℕ) + 1)), Fin m → Set (WallGraph n l)) :
    Y.IsTuple I G W ↔
      (∃ r : ℕ, ∀ β : Fin m, ∃ τ : StrSimplex (EuclideanSpace ℝ (Fin n)) (Y.bundle 0).Fiber
          r n n K l, τ.I = I ∧ τ.graphInf = G 0 β) ∧
        Pairwise (Function.onFun Disjoint fun β =>
          GraphInf.support (EuclideanSpace ℝ (Fin n)) (Y.bundle 0).Fiber (G 0 β)) :=
  (StructuredShape.isTuple_zero_iff Y I G W).trans (isBundleStratum_zero_iff (j := 0) _ _)

/-- The radial coordinates of the codimensions greater than that of a stratum are not
negative. -/
theorem radial_nonneg (h : X.IsTuple I G W) (j : Fin (k + 1)) (β : Fin m) {z : X.Graph j l}
    (hz : z ∈ G j β) (i : Fin k) (hij : (j : ℕ) < (i : ℕ) + 1) :
    0 ≤ z.1.1.1 (radialCoord k i) := by
  obtain ⟨r, σ, -, hσ⟩ := h.1 j
  obtain ⟨F, -, -, hG⟩ := (hσ β).2.2
  rw [hG] at hz
  obtain ⟨q, rfl⟩ := hz
  show 0 ≤ extendZero r q.1.1.1 (radialCoord k i)
  unfold extendZero
  split
  · exact q.2.2 ⟨_, ‹_›⟩ (by show k - ((i : ℕ) + 1) < k - (j : ℕ); omega)
  · exact le_rfl

/-- A wall is a map over the stratum at radial coordinate zero: one value at every source, the
point independent of the vectors. -/
theorem wall_map (h : X.IsTuple I G W) (i : Fin k) (j : Fin ((i : ℕ) + 1)) (β : Fin m)
    {w w' : WallGraph n l} (hw : w ∈ W i j β) (hw' : w' ∈ W i j β) :
    w.2.1 (radialCoord k i) = 0 ∧
      (stratumCoords k (i + 1)).indicator w.2.1 = w.1.1.1.1 ∧
      (w.1 = w'.1 → w = w') ∧
      (w.1.1.1 = w'.1.1.1 → w.1.2.1 = w'.1.2.1 → w.2.1 = w'.2.1) ∧
      (w.2 = w'.2 → w.1.1.1.2 = w'.1.1.1.2 → w.1.1.2.2 = w'.1.1.2.2 → w = w') := by
  obtain ⟨ι, hW, -, hinj, hproj, hpt, -⟩ := h.2.2.1 i j β
  rw [hW] at hw hw'
  obtain ⟨q, hq, rfl⟩ := hw
  obtain ⟨q', hq', rfl⟩ := hw'
  exact ⟨(hproj q hq).2.2.1, (hproj q hq).1, fun e => Prod.ext e (congrArg ι e),
    fun e1 e2 => hpt q hq q' hq' e1 e2, fun e ht hv => congrArg (fun p => (p, ι p))
      (hinj hq hq' (Prod.ext e (Prod.ext ht hv)))⟩

/-- Over one point of a wall the vector of the wall is additive in the vectors of the stratum and
the link: the identification is linear on tangent vectors. -/
theorem wall_vector_add (h : X.IsTuple I G W) (i : Fin k) (j : Fin ((i : ℕ) + 1)) (β : Fin m)
    {u v w : WallGraph n l} (hu : u ∈ W i j β) (hv : v ∈ W i j β) (hw : w ∈ W i j β)
    (h₁ : u.1.1.1 = w.1.1.1 ∧ u.1.2.1 = w.1.2.1) (h₂ : v.1.1.1 = w.1.1.1 ∧ v.1.2.1 = w.1.2.1)
    (hadd : u.1.1.2 + v.1.1.2 = w.1.1.2 ∧ u.1.2.2 + v.1.2.2 = w.1.2.2) :
    u.2.2 + v.2.2 = w.2.2 := by
  obtain ⟨ι, hW, -, -, -, -, hlin, -⟩ := h.2.2.1 i j β
  rw [hW] at hu hv hw
  obtain ⟨p, hp, rfl⟩ := hu
  obtain ⟨q, hq, rfl⟩ := hv
  obtain ⟨r, hr, rfl⟩ := hw
  obtain ⟨L, hL⟩ := hlin r.1.1 r.2.1
  show (ι p).2 + (ι q).2 = (ι r).2
  rw [hL p hp h₁.1 h₁.2, hL q hq h₂.1 h₂.2, hL r hr rfl rfl, ← map_add, Prod.mk_add_mk,
    hadd.1, hadd.2]

/-- **A germ.** Over every compact set of times and parameters one width serves: below it the
stratum above is the product of the wall with the half-line, exactly. -/
theorem exists_uniform_collar (h : X.IsTuple I G W) (i : Fin k) (j : Fin ((i : ℕ) + 1))
    (β : Fin m) {T : Set ((Fin n → ℝ) × ExtSimplex l)} (hT : IsCompact T)
    (hTI : T ⊆ boxFamily I) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z, z.1.1.2 ∈ T → z.1.1.1 (radialCoord k i) < δ →
      (z ∈ G (j.castLE (Nat.succ_le_succ i.isLt.le)) β ↔
        z ∈ X.coneGraph i j (G i.succ β) (W i j β)) := by
  obtain ⟨ε, hc, hpos, hε⟩ := h.2.2.2.1 i j β
  rcases T.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun z hz => absurd hz (Set.notMem_empty _)⟩
  obtain ⟨q, hq, hmin⟩ := hT.exists_isMinOn hne (hc.mono hTI)
  exact ⟨ε q, hpos q (hTI hq), fun z hz hr => hε z (hr.trans_le (hmin hz))⟩

/-- Over a point and vector of the deeper stratum every point and vector of its link gives points
of the stratum above with every small radial coordinate, zero included: the radial component of
their vector is that of the link and their value the value of the link. -/
theorem exists_near_of_link (h : X.IsTuple I G W) (i : Fin k) (j : Fin ((i : ℕ) + 1)) (β : Fin m)
    {zS : X.Graph i.succ l} (hS : zS ∈ G i.succ β)
    {zE : (PointVector × (ℝ × (X.bundle i.succ).Total)) ×
      (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Total}
    (hE : zE ∈ X.link i j) (hv : zE.1.2.2 = zS.2) :
    ∃ y : PointVector, ((zS.1, zE.1.1), y) ∈ W i j β ∧ ∃ δ > 0, ∀ a : ℝ, 0 ≤ a → a < δ →
      ((((Pi.single (radialCoord k i) a + y.1, zS.1.1.2),
          (Pi.single (radialCoord k i) zE.1.2.1 + y.2, zS.1.2.2)), zE.2) :
        X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l) ∈
          G (j.castLE (Nat.succ_le_succ i.isLt.le)) β := by
  obtain ⟨ι, hW, -, -, hproj, -⟩ := h.2.2.1 i j β
  have hD : (zS.1, zE.1.1) ∈ X.wallDomain i j (G i.succ β) :=
    ⟨zS, hS, zE, hE, congrArg TotalSpace.proj hv, rfl⟩
  have hy : ((zS.1, zE.1.1), ι (zS.1, zE.1.1)) ∈ W i j β := hW ▸ ⟨_, hD, rfl⟩
  obtain ⟨ε, -, hpos, hε⟩ := h.2.2.2.1 i j β
  refine ⟨_, hy, ε zS.1.1.2, hpos _ ((h.1 i.succ).subset_box β hS), fun a ha haε =>
    (hε _ ?_).2 ⟨zS, hS, zE, hE, _, hy, a, zE.1.2.1, ha, Prod.ext rfl hv, rfl, rfl, rfl⟩⟩
  show ((Pi.single (radialCoord k i) a : ℕ → ℝ) + (ι (zS.1, zE.1.1)).1) (radialCoord k i) < _
  simp only [Pi.add_apply, Pi.single_eq_same, (hproj _ hD).2.2.1, add_zero]
  exact haε

/-- A point where a radial coordinate vanishes lies over a point of the deeper stratum at the
same time, with the value of the link at the radial component of its vector. -/
theorem exists_stratum_of_radial_eq_zero (h : X.IsTuple I G W) (i : Fin k)
    (j : Fin ((i : ℕ) + 1)) (β : Fin m)
    {z : X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l}
    (hz : z ∈ G (j.castLE (Nat.succ_le_succ i.isLt.le)) β)
    (h0 : z.1.1.1 (radialCoord k i) = 0) :
    ∃ zS ∈ G i.succ β, zS.1.1.2 = z.1.1.2 ∧ ∃ zE ∈ X.link i j,
      zE.1.2 = (z.1.2.1 (radialCoord k i), zS.2) ∧ z.2 = zE.2 := by
  obtain ⟨ε, -, hpos, hε⟩ := h.2.2.2.1 i j β
  have hlt : z.1.1.1 (radialCoord k i) < ε z.1.1.2 :=
    h0 ▸ hpos _ ((h.1 _).subset_box β hz)
  obtain ⟨zS, hS, zE, hE, q, hq, a, b, -, hv, h1, h2, h3⟩ := (hε z hlt).1 hz
  refine ⟨zS, hS, by rw [h1], zE, hE, ?_, h3⟩
  rw [hv, h2]
  simp only [Pi.add_apply, Pi.single_eq_same,
    show q.2 (radialCoord k i) = 0 by
      obtain ⟨ι, hW, -, -, hproj, -⟩ := h.2.2.1 i j β
      rw [hW] at hq
      obtain ⟨p, hp, e⟩ := hq
      obtain rfl : ι p = q := congrArg Prod.snd e
      exact (hproj p hp).2.2.2, add_zero]

/-- An identification of a wall is smooth along the link: along a curve in it, over a point of the
stratum at rest, the point of the wall moves with the vector of the wall as velocity. -/
theorem isWallMap_velocity {n l k i : ℕ} {D : Set (FamilyVector n l × PointVector)}
    {W : Set (WallGraph n l)} (h : IsWallMap k i D W) (s : TotalInf n l)
    (e v : ℝ → PointVector)
    (hW : ∀ t, (((s, (0 : (ℕ → ℝ) × (Fin n → ℝ))), e t), v t) ∈ W)
    (he : ∀ p, HasDerivAt (fun t => (e t).1 p) ((e 0).2 p) 0) (p : ℕ) :
    HasDerivAt (fun t => (v t).1 p) ((v 0).2 p) 0 := by
  obtain ⟨ι, hι, -, -, -, -, -, hsm⟩ := h
  have hD : ∀ t, ((s, (0 : (ℕ → ℝ) × (Fin n → ℝ))), e t) ∈ D ∧ v t = ι ((s, 0), e t) := fun t => by
    obtain ⟨q, hq, hqe⟩ := hι.subset (hW t)
    obtain rfl : q = ((s, 0), e t) := (congrArg Prod.fst hqe :)
    exact ⟨hq, (congrArg Prod.snd hqe :).symm⟩
  obtain ⟨U, -, hsU, r, r', Ψ, hΨ, hr⟩ := hsm _ (hD 0).1
  choose a u hau hv using fun t => hr _ (hD t).1 hsU rfl
  replace hau : ∀ t, e t = (extendZero r (a t), extendZero r (u t)) := hau
  replace hv : ∀ t, ι ((s, 0), e t) =
      (extendZero r' (Ψ s (a t)), extendZero r' (fderiv ℝ (Ψ s) (a t) (u t))) := hv
  have ha : HasDerivAt a (u 0) 0 := hasDerivAt_pi.2 fun q => by
    simpa [hau, extendZero] using he q
  by_cases hp : p < r'
  · have hd := hasDerivAt_pi.1
      (((hΨ.1 s hsU).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) ha) ⟨p, hp⟩
    simpa [hD, hv, extendZero, hp, Function.comp_def] using hd
  · simpa [hD, hv, extendZero, hp] using hasDerivAt_const (0 : ℝ) (0 : ℝ)

/-- In a bordism the point of a wall moves along a curve in a link with the vector of the wall as
velocity. -/
theorem wall_velocity (h : X.IsTuple I G W) (i : Fin k) (j : Fin ((i : ℕ) + 1)) (β : Fin m)
    (s : TotalInf n l) (e v : ℝ → PointVector)
    (hW : ∀ t, (((s, (0 : (ℕ → ℝ) × (Fin n → ℝ))), e t), v t) ∈ W i j β)
    (he : ∀ p, HasDerivAt (fun t => (e t).1 p) ((e 0).2 p) 0) (p : ℕ) :
    HasDerivAt (fun t => (v t).1 p) ((v 0).2 p) 0 :=
  isWallMap_velocity (h.2.2.1 i j β) s e v hW he p

/-- **The ambient space.** All strata of all members lie in one `ℝ^r ⊆ ℝ^∞`: a simplex is one of
the bordisms embedded in a finite-dimensional ambient space, and these spaces are united. -/
theorem exists_common_ambient (h : X.IsTuple I G W) :
    ∃ r : ℕ, ∀ j β, ∀ z ∈ G j β, ∀ p : ℕ, r ≤ p → z.1.1.1 p = 0 ∧ z.1.2.1 p = 0 := by
  choose r σ _ hσ using h.1
  refine ⟨Finset.univ.sup r, fun j β z hz p hp => ?_⟩
  obtain ⟨F, -, -, hG⟩ := (hσ j β).2.2
  rw [hG] at hz
  obtain ⟨q, rfl⟩ := hz
  have hlt : ¬ p < r j := not_lt.2 ((Finset.le_sup (Finset.mem_univ j)).trans hp)
  exact ⟨dif_neg hlt, dif_neg hlt⟩

/-- **Non-example.** A singular point over which the link has a point cannot be isolated. -/
theorem not_isTuple_isolated (i : Fin k) (j : Fin ((i : ℕ) + 1)) (β : Fin m)
    (hG : G (j.castLE (Nat.succ_le_succ i.isLt.le)) β = ∅)
    {zS : X.Graph i.succ l} (hS : zS ∈ G i.succ β)
    {zE : (PointVector × (ℝ × (X.bundle i.succ).Total)) ×
      (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Total}
    (hE : zE ∈ X.link i j) (hv : zE.1.2.2 = zS.2) : ¬ X.IsTuple I G W := by
  intro h
  obtain ⟨y, -, δ, hδ, hmem⟩ := exists_near_of_link h i j β hS hE hv
  exact Set.notMem_empty _ (hG ▸ hmem 0 le_rfl hδ)

/-- **Non-example.** Without singular points of a codimension there are no points at its radial
coordinate zero. -/
theorem not_isTuple_wall_point (i : Fin k) (j : Fin ((i : ℕ) + 1)) (β : Fin m)
    (hG : G i.succ β = ∅) {z : X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l}
    (hz : z ∈ G (j.castLE (Nat.succ_le_succ i.isLt.le)) β)
    (h0 : z.1.1.1 (radialCoord k i) = 0) : ¬ X.IsTuple I G W := by
  intro h
  obtain ⟨zS, hS, -⟩ := exists_stratum_of_radial_eq_zero h i j β hz h0
  exact Set.notMem_empty zS (hG ▸ hS)

end Tuples

/-! ### Identifications of walls -/

/-- The source of the wall along the line of times with one point at rest as link. -/
def restSource : Set (FamilyVector 1 0 × PointVector) :=
  {p | p.1.1.1 = 0 ∧ p.1.2.1 = 0 ∧ p.2 = 0}

/-- The sources over the line of times. -/
noncomputable def restPoint (t τ : ℝ) : FamilyVector 1 0 × PointVector :=
  ((((0 : ℕ → ℝ), ((fun _ => t : Fin 1 → ℝ), ExtSimplex.vertex 0)),
    ((0 : ℕ → ℝ), (fun _ => τ : Fin 1 → ℝ))), 0)

/-- **Example.** At rest in radial coordinate zero the point is the identification of its wall. -/
theorem isWallMap_rest : IsWallMap 1 0 restSource ((fun p => (p, 0)) '' restSource) := by
  refine ⟨fun _ => 0, rfl, continuousOn_const, fun p hp q hq he => ?_, fun p hp => ?_,
    fun _ _ _ _ _ _ => rfl, fun _ _ => ⟨0, fun p _ _ _ => rfl⟩, fun p _ => ?_⟩
  · refine Prod.ext (Prod.ext (Prod.ext (hp.1.trans hq.1.symm) (congrArg (fun x => x.2.1) he :))
      (Prod.ext (hp.2.1.trans hq.2.1.symm) (congrArg (fun x => x.2.2) he :))) ?_
    exact hp.2.2.trans hq.2.2.symm
  · simp [hp.1, hp.2.1]
  · exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, 0, 0, fun _ => 0,
      ⟨fun _ _ => contDiff_const, fun q => by
        exact ((continuous_const (y := iteratedFDeriv ℝ q (0 : (Fin 0 → ℝ) → (Fin 0 → ℝ)) 0)).congr
          fun x => congrArg _ (Subsingleton.elim _ _)).continuousOn⟩,
      fun p hp _ _ => ⟨0, 0, by rw [hp.2.2]; ext a <;> simp [extendZero], by
        ext a <;> simp [extendZero]⟩⟩

/-- **Non-example.** The vectors of a wall have no radial component. -/
theorem not_isWallMap_radial_velocity : ¬ IsWallMap 1 0 restSource
    ((fun p => (p, ((0, Pi.single 0 (p.1.2.2 0)) : PointVector))) '' restSource) := by
  rintro ⟨ι, hW, -, -, hproj, -⟩
  obtain ⟨q, hq, he⟩ := hW.subset ⟨restPoint 0 1, ⟨rfl, rfl, rfl⟩, rfl⟩
  have h := (hproj q hq).2.2.2
  rw [show ι q = _ from congrArg Prod.snd he] at h
  simp [radialCoord, restPoint] at h

/-- **Non-example.** The point of a wall depends on the points alone, not on their velocities. -/
theorem not_isWallMap_velocity_point : ¬ IsWallMap 1 0 restSource
    ((fun p => (p, ((Pi.single 1 (p.1.2.2 0), 0) : PointVector))) '' restSource) := by
  rintro ⟨ι, hW, -, -, -, hpt, -⟩
  obtain ⟨q, hq, he⟩ := hW.subset ⟨restPoint 0 0, ⟨rfl, rfl, rfl⟩, rfl⟩
  obtain ⟨q', hq', he'⟩ := hW.subset ⟨restPoint 0 1, ⟨rfl, rfl, rfl⟩, rfl⟩
  obtain rfl : q = restPoint 0 0 := congrArg Prod.fst he
  obtain rfl : q' = restPoint 0 1 := congrArg Prod.fst he'
  have h := hpt _ hq _ hq' rfl rfl
  rw [show ι _ = _ from congrArg Prod.snd he, show ι _ = _ from congrArg Prod.snd he'] at h
  simpa [restPoint] using congrFun h 1

/-- **Non-example.** On the vectors an identification is linear: no square of a velocity. -/
theorem not_isWallMap_square : ¬ IsWallMap 1 0 restSource
    ((fun p => (p, ((0, Pi.single 1 (p.1.2.2 0 * p.1.2.2 0)) : PointVector))) '' restSource) := by
  rintro ⟨ι, hW, -, -, -, -, hlin, -⟩
  have hι : ∀ τ, restPoint 0 τ ∈ restSource ∧
      ι (restPoint 0 τ) = (0, Pi.single 1 (τ * τ)) := fun τ => by
    obtain ⟨q, hq, he⟩ := hW.subset ⟨restPoint 0 τ, ⟨rfl, rfl, rfl⟩, rfl⟩
    obtain rfl : q = restPoint 0 τ := congrArg Prod.fst he
    exact ⟨hq, congrArg Prod.snd he⟩
  obtain ⟨L, hL⟩ := hlin (restPoint 0 0).1.1 0
  have e1 := hL _ (hι 1).1 rfl rfl
  have e2 := hL _ (hι 2).1 rfl rfl
  have hv : ((restPoint 0 2).1.2, (restPoint 0 2).2.2) =
      (2 : ℝ) • ((restPoint 0 1).1.2, (restPoint 0 1).2.2) := by
    simp only [restPoint, Prod.smul_mk, smul_zero, Prod.snd_zero]
    congr 2; funext a; simp
  rw [hv, map_smul, ← e1, (hι 1).2, (hι 2).2] at e2
  have := congrFun e2 1
  norm_num at this

/-- **Non-example.** An identification varies continuously along the stratum. -/
theorem not_isWallMap_jump : ¬ IsWallMap 1 0 restSource ((fun p => (p,
    ((0, Pi.single 1 (if p.1.1.2.1 0 < 0 then 0 else p.1.2.2 0)) : PointVector))) ''
      restSource) := by
  rintro ⟨ι, hW, hc, -⟩
  have hι : ∀ t, restPoint t 1 ∈ restSource ∧
      ι (restPoint t 1) = (0, Pi.single 1 (if t < 0 then 0 else 1)) := fun t => by
    obtain ⟨q, hq, he⟩ := hW.subset ⟨restPoint t 1, ⟨rfl, rfl, rfl⟩, rfl⟩
    obtain rfl : q = restPoint t 1 := congrArg Prod.fst he
    exact ⟨hq, congrArg Prod.snd he⟩
  have hcont : Continuous fun t => (ι (restPoint t 1)).2 1 :=
    (continuous_apply 1).comp (continuous_snd.comp
      (hc.comp_continuous (by unfold restPoint; fun_prop) fun t => (hι t).1))
  have hd : Continuous fun t : ℝ => if t < 0 then (0 : ℝ) else 1 :=
    hcont.congr fun t => by rw [(hι t).2]; simp
  obtain ⟨c, hc'⟩ := intermediate_value_univ (-1 : ℝ) 0 hd
    (show (1 / 2 : ℝ) ∈ Set.Icc (if (-1 : ℝ) < 0 then (0 : ℝ) else 1) (if (0 : ℝ) < 0 then 0 else 1)
      by
      norm_num)
  dsimp only at hc'
  split_ifs at hc' <;> norm_num at hc'

/-- **Example.** The cone on two points with different labels, its wall the product, is a
simplex: it has a singular point, a regular point at radial coordinate zero and a wall. -/
theorem exists_isTuple_cone (n : ℕ) :
    ∃ (X : StructuredShape (n + 1) 1) (I : ∀ _ : Fin (n + 1), IntSimplex _ 0)
      (G : ∀ j : Fin 2, Fin 1 → Set (X.Graph j 0))
      (W : ∀ (i : Fin 1) (_ : Fin ((i : ℕ) + 1)), Fin 1 → Set (WallGraph (n + 1) 0)),
      X.IsTuple (K := fun d => (morphismIndex (n + 1) 1 d).len) I G W ∧
        (G 1 0).Nonempty ∧ (W 0 0 0).Nonempty ∧ ∃ z ∈ G 0 0, z.1.1.1 (radialCoord 1 0) = 0 := by
  let Y := wallDatum n
  let p := Y.toStructuredTuple (Y.cone PUnit.unit)
  let zS : Y.toStructured.toStructuredShape.Graph (Fin.last 1) 0 :=
    ((((0 : ℕ → ℝ), ((fun _ => 1 / 2 : Fin (n + 1) → ℝ), ExtSimplex.vertex 0)),
      ((0 : ℕ → ℝ), (0 : Fin (n + 1) → ℝ))),
      ⟨WithTopology.toTopology ⊥ PUnit.unit, vertexFrame Y.length_le 0⟩)
  have hS : zS ∈ p.strata (Fin.last 1) (0 : Fin 1) := by
    refine (Set.ext_iff.1 (SingularityDatum.coneGraphs_last Y PUnit.unit 0) zS).2 ?_
    refine ⟨rfl, fun d => ?_, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl⟩
    rw [(SingularityDatum.coneIntervals_span d _).1, (SingularityDatum.coneIntervals_span d _).2]
    exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  let t : Fin (n + 1) → ℝ := fun d => if (d : ℕ) = 0 then 7 / 8 else 1 / 2
  have hbox : ((t, ExtSimplex.vertex 0) : (Fin (n + 1) → ℝ) × ExtSimplex 0) ∈
      boxFamily (linkIntervals (n + 1) 0) := by
    intro d
    simp only [linkIntervals, Nat.not_lt_zero, if_false]
    by_cases hd : (d : ℕ) = 0
    · simp only [hd, if_true, t]
      exact ⟨show (3 / 4 : ℝ) < 7 / 8 by norm_num, show (7 / 8 : ℝ) < 1 by norm_num⟩
    · simp only [hd, if_false, t]
      exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  obtain ⟨zL, hL, -, -, hv, -⟩ := wallDatum_exists_point true hbox 0
  let zE : (PointVector × (ℝ × (Y.toStructured.bundle (Fin.succ 0)).Total)) ×
      (Y.toStructured.bundle ((0 : Fin 1).castLE (Nat.le_succ 1))).Total :=
    (((zL.1.1.1, zL.1.2.1), (0, zS.2)), zL.2)
  have hE : zE ∈ Y.toStructured.toStructuredShape.link 0 0 := by
    refine ⟨zL, hL, rfl, ?_, rfl⟩
    show zL.1.2.2 = linkDirection (n + 1) 0 0 (vertexFrame Y.length_le 0)
    rw [hv]
    funext d
    simp [linkDirection, vertexFrame]
  obtain ⟨y, hy, δ, hδ, hmem⟩ := exists_near_of_link p.2 0 0 0 (zS := zS) hS hE rfl
  refine ⟨Y.toStructured.toStructuredShape, p.intervals, p.strata, p.walls, p.2, ⟨zS, hS⟩,
    ⟨_, hy⟩, _, hmem 0 le_rfl hδ, ?_⟩
  show ((Pi.single (radialCoord 1 0) (0 : ℝ) : ℕ → ℝ) + y.1) (radialCoord 1 0) = 0
  rw [Pi.single_zero, zero_add]
  exact (wall_map p.2 0 0 0 hy hy).1

/-- **Non-example.** The cone on two points without its regular points is not a simplex. -/
theorem exists_not_isTuple (n : ℕ) :
    ∃ (X : StructuredShape (n + 1) 1) (I : ∀ _ : Fin (n + 1), IntSimplex _ 0)
      (G : ∀ j : Fin 2, Fin 1 → Set (X.Graph j 0))
      (W : ∀ (i : Fin 1) (_ : Fin ((i : ℕ) + 1)), Fin 1 → Set (WallGraph (n + 1) 0)),
      (G 1 0).Nonempty ∧
        ¬ X.IsTuple (K := fun d => (morphismIndex (n + 1) 1 d).len) I G W := by
  obtain ⟨X, I, G, W, h, hG, -, z, hz, h0⟩ := exists_isTuple_cone n
  obtain ⟨zS, hS, -, zE, hE, hv, -⟩ := exists_stratum_of_radial_eq_zero h 0 0 0 (z := z) hz h0
  refine ⟨X, I, fun j β => if j = 0 then ∅ else G j β, W, ?_, ?_⟩
  · simpa using hG
  · exact not_isTuple_isolated 0 0 0 (if_pos rfl) (zS := zS)
      (by simpa using hS) hE (congrArg Prod.snd hv)

/-- **Corners.** The cone on an interval is a simplex of length two with corners: arbitrarily near
the vertex, at positive radii, points of the walls of codimension two lie over points of the walls
inside the link.  With the ends of the interval exchanged in the walls inside the link, and nothing
else changed, it is none, and fails already the conditions that ask nothing of the links: at
the corners the identifications of the walls must agree with those inside the links. -/
theorem exists_not_isTuple_corner (n : ℕ) :
    ∃ (X : StructuredShape (n + 2) 2)
      (L' : ∀ (i : Fin 2) (i' : Fin (i : ℕ)) (_ : Fin ((i' : ℕ) + 1)),
        Set ((((X.bundle i.succ).Base × PointVector) × PointVector) × PointVector))
      (I : ∀ _ : Fin (n + 2), IntSimplex _ 0) (G : ∀ j : Fin 3, Fin 1 → Set (X.Graph j 0))
      (W : ∀ (i : Fin 2) (_ : Fin ((i : ℕ) + 1)), Fin 1 → Set (WallGraph (n + 2) 0)),
      X.IsTuple (K := fun d => (morphismIndex (n + 2) 2 d).len) I G W ∧
      (∃ zS ∈ G (Fin.succ 1) (0 : Fin 1),
        ∃ eS ∈ X.link 1 (⟨1, Nat.one_lt_two⟩ : Fin ((1 : Fin 2).val + 1)),
          ∀ δ : ℝ, 0 < δ → ∃ y e' p p' : PointVector, ∃ a b : ℝ,
            0 < a ∧ a < δ ∧ eS.1.2 = (b, zS.2) ∧
            ((zS.1, eS.1.1), y) ∈ W 1 (⟨1, Nat.one_lt_two⟩ : Fin ((1 : Fin 2).val + 1)) 0 ∧
            ((((Pi.single (radialCoord 2 1) a + y.1, zS.1.1.2),
              (Pi.single (radialCoord 2 1) b + y.2, zS.1.2.2)), e'), p) ∈ W 0 0 0 ∧
            (((zS.2.proj, eS.1.1), e'), p') ∈ X.linkWall 1 ⟨0, Nat.zero_lt_one⟩ 0) ∧
        ¬ StructuredShape.IsStratified (n := n + 2) (k := 2) ⟨X.1, X.2.1, L'⟩
          (K := fun d => (morphismIndex (n + 2) 2 d).len) I G W := by
  let Y := intervalDatum n
  let X := Y.toStructured.toStructuredShape
  let p := Y.toStructuredTuple (Y.cone PUnit.unit)
  let i' : Fin ((1 : Fin 2) : ℕ) := ⟨0, Nat.zero_lt_one⟩
  -- the vertex, one end of the interval, and the point over it
  let zS : X.Graph (Fin.last 2) 0 :=
    ((((0 : ℕ → ℝ), ((fun _ => 1 / 2 : Fin (n + 2) → ℝ), ExtSimplex.vertex 0)),
      ((0 : ℕ → ℝ), (0 : Fin (n + 2) → ℝ))),
      ⟨WithTopology.toTopology ⊥ PUnit.unit, vertexFrame Y.length_le 0⟩)
  have hS : zS ∈ p.strata (Fin.last 2) (0 : Fin 1) := by
    refine (Set.ext_iff.1 (SingularityDatum.coneGraphs_last Y PUnit.unit 0) zS).2 ?_
    refine ⟨rfl, fun d => ?_, fun _ _ => rfl, rfl, fun _ _ => rfl, rfl⟩
    rw [(SingularityDatum.coneIntervals_span d _).1, (SingularityDatum.coneIntervals_span d _).2]
    exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  obtain ⟨zF, hzF, hend⟩ :=
    (intervalDatum_link_ends n (PUnit.unit : Y.Label (Fin.succ 1))).2 1 (Or.inl rfl)
  obtain ⟨v, hv⟩ := (Y.isLink 1 PUnit.unit).exists_mem_vector (j := i'.succ) hzF
    (linkDirection (n + 2) 1 0 zS.2.snd) fun d hd => linkDirection_of_lt _ _ _ hd
  let eS : (PointVector × (ℝ × (X.bundle (Fin.succ 1)).Total)) ×
      (X.bundle (i'.succ.castLE (Nat.succ_le_succ (1 : Fin 2).isLt.le))).Total :=
    (((zF.1.1.1, zF.1.2.1), ((0 : ℝ), zS.2)), ⟨zF.2.proj, v⟩)
  have heS : eS ∈ X.link 1 i'.succ := ⟨_, hv, rfl, rfl, rfl⟩
  obtain ⟨y, hy, δ, hδ, hmem⟩ := exists_near_of_link p.2 1 i'.succ 0 (zS := zS) hS heS rfl
  obtain ⟨t, ht, -⟩ := exists_linkTime (n + 2) 0
  let zE : StratumGraph (n + 2) 0 PUnit 0 :=
    (((0, t), (0, 0)), ⟨WithTopology.toTopology ⊥ PUnit.unit,
      (WithLp.toLp 2 (0 : Fin (n + 2) → ℝ) : EuclideanSpace ℝ (Fin (n + 2)))⟩)
  have hzE : zE ∈ Y.toShape.link 0 zF.2.proj.ofTopology 0 := ⟨rfl, ht, rfl, rfl⟩
  obtain ⟨zE', hzE', he, hproj⟩ :=
    SingularityShape.exists_mem_toStructured_link (j := 0) Y.isLink hzE
  refine ⟨X, fun i i' j => {w | (w.1, -w.2) ∈ X.linkWall i i' j}, p.intervals, p.strata, p.walls,
    p.2, ⟨zS, hS, eS, heS, fun r hr => ?_⟩, fun h => ?_⟩
  · -- at a positive radius less than `r`
    let a := min r δ / 2
    have ha : 0 < a := half_pos (lt_min hr hδ)
    have hza := hmem a ha.le ((half_lt_self (lt_min hr hδ)).trans_le (min_le_right _ _))
    obtain ⟨ι, hW, -⟩ := p.2.2.2.1 0 0 0
    refine ⟨y, zE'.1.1, ι _, productPoint 1 0 eS.1.1 zE'.1.1, a, 0, ha,
      (half_lt_self (lt_min hr hδ)).trans_le (min_le_left _ _), rfl, hy,
      hW.superset ⟨_, ⟨_, hza, zE', hzE', hproj, rfl⟩, rfl⟩,
      ⟨zF, hzF, rfl, zE, hzE, he.symm, rfl⟩⟩
  have hzy : ((((y.1, zS.1.1.2), (y.2, zS.1.2.2)), eS.2) :
      X.Graph (i'.succ.castLE (Nat.succ_le_succ (1 : Fin 2).isLt.le)) 0) ∈
        p.strata (i'.succ.castLE (Nat.succ_le_succ (1 : Fin 2).isLt.le)) (0 : Fin 1) := by
    simpa only [eS, Pi.single_zero, zero_add] using hmem 0 le_rfl hδ
  have hdom : (((((y.1, zS.1.1.2), (y.2, zS.1.2.2)), zE'.1.1) :
      FamilyVector (n + 2) 0 × PointVector)) ∈ X.wallDomain 0 0
        (p.strata (Fin.succ 0) (0 : Fin 1)) :=
    ⟨_, hzy, zE', hzE', hproj, rfl⟩
  obtain ⟨ι, hW, -⟩ := p.2.2.2.1 0 0 0
  have hq : ((((y.1, zS.1.1.2), (y.2, zS.1.2.2)), zE'.1.1), ι _) ∈ p.walls 0 0 (0 : Fin 1) :=
    hW.superset ⟨_, hdom, rfl⟩
  let q' := productPoint 1 0 eS.1.1 zE'.1.1
  have hq' : (((zS.2.proj, eS.1.1), zE'.1.1), q') ∈ X.linkWall 1 i' 0 :=
    ⟨zF, hzF, rfl, zE, hzE, he.symm, rfl⟩
  -- the walls agree at the corner with the link, and would agree with the exchanged ends
  obtain ⟨ε, -, hpos, hε⟩ := p.2.2.2.2.2.1 1 i' 0 0
  obtain ⟨ε', -, hpos', hε'⟩ := h.2.2.2.2 1 i' 0 0
  have hb := (h.1 (Fin.last 2)).subset_box (0 : Fin 1) hS
  have good := hε zS hS eS heS y zE'.1.1 (ι _) q' 0 0 0 0 le_rfl (hpos _ hb) le_rfl (hpos _ hb)
    rfl hy (by simp only [Pi.single_zero, zero_add]; exact hq) hq'
  have bad := hε' zS hS eS heS y zE'.1.1 (ι _) (-q') 0 0 0 0 le_rfl (hpos' _ hb) le_rfl
    (hpos' _ hb) rfl hy (by simp only [Pi.single_zero, zero_add]; exact hq)
    (show (_, - -q') ∈ X.linkWall 1 i' 0 by rw [neg_neg]; exact hq')
  simp only [Pi.single_zero, zero_add, sub_zero] at good bad
  have e := congrArg Prod.fst ((SingularityShape.mem_productWalls.1 good).2.symm.trans
    (SingularityShape.mem_productWalls.1 bad).2)
  have e1 : q'.1 = -q'.1 := linkEmb_injective (le_refl 1 |>.trans (Nat.le_succ 1))
    (add_right_cancel e)
  have e2 : q'.1 2 = 1 := by
    show linkEmb 1 0 zE'.1.1.1 2 + zF.1.1.1 2 = 1
    rw [he, hend]
    show linkEmb 1 0 (0 : ℕ → ℝ) 2 + 1 = 1
    rw [linkEmb_zero (Nat.zero_le 1)]
    simp
  have e3 := congrFun e1 2
  rw [Pi.neg_apply, e2] at e3
  norm_num at e3

/-! ### The laws of the datum -/

/-- **The fibres.** For a singularity datum every fibre, read through a frame and with the walls
inside it, is a tuple of the shorter datum. -/
theorem isTuple_fibre {n k : ℕ} {X : StructuredShape n k} (hX : X.IsDatumShape) (i : Fin k)
    (α : OrthonormalFrameB (n - ((i : ℕ) + 1)) (X.bundle i.succ).Fiber) :
    (X.truncate i i.isLt.le).IsTuple (K := fun d => (morphismIndex n i d).len) (m := 1)
      (linkIntervals n i) (fun j _ => X.frameCylinder i α j)
      (fun i' j _ => X.frameWalls i α i' j) :=
  StructuredShape.IsStratified.isTuple (hX.2.1 i α) (hX.truncate i.isLt.le)

/-- A fibre read through a frame is a morphism with identity in the later directions: it sits at
the time `1/2` of the looped directions with no component there, strata and walls alike, and
does not change along the other times of its box. -/
theorem frame_looped {n k : ℕ} (X : StructuredShape n k) (i : Fin k)
    (α : OrthonormalFrameB (n - ((i : ℕ) + 1)) (X.bundle i.succ).Fiber) :
    (∀ (j : Fin ((i : ℕ) + 1)), ∀ z ∈ X.frameCylinder i α j,
      (∀ d : Fin n, (d : ℕ) < i → z.1.1.2.1 d = 1 / 2 ∧ z.1.2.2 d = 0) ∧
        ∀ t : Fin n → ℝ, (∀ d : Fin n, (d : ℕ) < i → t d = 1 / 2) →
          ((t, z.1.1.2.2) : (Fin n → ℝ) × ExtSimplex 0) ∈ boxFamily (linkIntervals n i) →
          ((((z.1.1.1, (t, z.1.1.2.2)), z.1.2), z.2) : (X.truncate i i.isLt.le).Graph j 0) ∈
            X.frameCylinder i α j) ∧
    ∀ (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1)), ∀ w ∈ X.frameWalls i α i' j,
      ∀ d : Fin n, (d : ℕ) < i → w.1.1.1.2.1 d = 1 / 2 ∧ w.1.1.2.2 d = 0 := by
  refine ⟨fun j z ⟨_, ht, b, v, hv, hz⟩ => ⟨fun d hd => ⟨ht d hd, ?_⟩,
    fun t ht' hbox => ⟨hbox, ht', b, v, hv, hz⟩⟩, fun i' j w hw => hw.2.1⟩
  rw [hv, linkDirection, dif_neg (by omega), if_neg (by omega)]

/-- **The laws are those of data.** A shape has them exactly when it is the shape of a singularity
datum. -/
theorem isDatumShape_iff_exists_datum {n k : ℕ} (S : StructuredShape n k) :
    S.IsDatumShape ↔ ∃ X : StructuredSingularityDatum n k, X.toStructuredShape = S := by
  refine ⟨fun h => ⟨
    { length_le := h.1
      bundle := S.bundle
      link := S.link
      linkWall := S.linkWall
      isLink := h.2.1
      isLinkBundle := h.2.2 }, rfl⟩, ?_⟩
  rintro ⟨X, rfl⟩
  exact X.isDatumShape

/-- The shape of length one with given bundles and link. -/
def linkShape {N : ℕ} (B0 : StratumBundle N) (B1 : StratumBundle (N - 1))
    (S : Set ((PointVector × (ℝ × B1.Total)) × B0.Total)) : StructuredShape N 1 :=
  ⟨fun j => match j with | ⟨0, _⟩ => B0 | ⟨1, _⟩ => B1,
    fun i j => match i, j with | ⟨0, _⟩, ⟨0, _⟩ => S,
    fun i i' => match i, i' with | ⟨0, _⟩, ⟨_, h⟩ => absurd h (Nat.not_lt_zero _)⟩

/-- A radial component followed by the components along the stratum. -/
noncomputable def radialHead {n : ℕ} (b : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cons b (fun a => v a) : Fin (n + 1) → ℝ)

/-- A label of the real line as a real number. -/
def labelReal {n : ℕ} (x : (trivialBundle ℝ n).Base) : ℝ := x

/-- The label of the one point of the link jumps at `0`. -/
noncomputable def stepShape (n : ℕ) : StructuredShape (n + 1) 1 :=
  linkShape (trivialBundle Bool (n + 1)) (trivialBundle ℝ n)
    {q | q.1.1 = 0 ∧ q.2 = ⟨decide (0 ≤ labelReal q.1.2.2.proj),
      radialHead q.1.2.1 q.1.2.2.2⟩}

/-- The one point of the link is there only over the labels `x ≥ 0`. -/
noncomputable def jumpShape (n : ℕ) : StructuredShape (n + 1) 1 :=
  linkShape (trivialBundle PUnit (n + 1)) (trivialBundle ℝ n)
    {q | q.1.1 = 0 ∧ 0 ≤ labelReal q.1.2.2.proj ∧
      q.2 = ⟨PUnit.unit, radialHead q.1.2.1 q.1.2.2.2⟩}

/-- A unit vector in the coordinate `m` over the label `m`, the origin over `∞`. -/
noncomputable def escapePlace : OnePoint ℕ → ℕ → ℝ :=
  fun x p => ({(p : OnePoint ℕ)} : Set (OnePoint ℕ)).indicator 1 x

/-- The one point of the link leaves every finite set of coordinates near the label `∞`. -/
noncomputable def escapeShape (n : ℕ) : StructuredShape (n + 1) 1 :=
  linkShape (trivialBundle PUnit (n + 1)) (trivialBundle (OnePoint ℕ) n)
    {q | q.1.1 = (escapePlace q.1.2.2.proj, 0) ∧
      q.2 = ⟨PUnit.unit, radialHead q.1.2.1 q.1.2.2.2⟩}

/-- **Non-example.** A label that jumps gives no bundle of links. -/
theorem stepShape_not_isLinkBundle (n : ℕ) : ¬ (stepShape n).IsLinkBundle 0 := by
  intro hb
  obtain ⟨F, hF, hlink⟩ := hb.1 0
  let c : ℝ → PointVector × (ℝ × (trivialBundle ℝ n).Total) := fun x =>
    (0, (0, ⟨x, (0 : EuclideanSpace ℝ (Fin n))⟩))
  let val : ℝ → (trivialBundle Bool (n + 1)).Total := fun x =>
    ⟨decide (0 ≤ x), radialHead 0 0⟩
  have hc : ∀ x, ((c x, val x) :
      (PointVector × (ℝ × (trivialBundle ℝ n).Total)) × (trivialBundle Bool (n + 1)).Total) ∈
      (stepShape n).link 0 0 := fun x => ⟨rfl, rfl⟩
  have hcc : Continuous c := continuous_const.prodMk (continuous_const.prodMk
    (OrthonormalFrameB.continuous_trivial_mk ℝ continuous_id _))
  let cP : ℝ → ↥(Prod.fst '' (stepShape n).link 0 0) := fun x => ⟨c x, _, hc x, rfl⟩
  have hFv : ∀ x, F (cP x) = val x := fun x => by
    have hx := hc x
    rw [hlink] at hx
    obtain ⟨q, hq⟩ := hx
    have e : q = cP x := Subtype.ext (congrArg Prod.fst hq :)
    subst e
    exact (congrArg Prod.snd hq :)
  have hd : Continuous fun x : ℝ => decide (0 ≤ x) :=
    ((FiberBundle.continuous_proj _ _).comp
      (hF.comp (hcc.subtype_mk fun x => ⟨_, hc x, rfl⟩))).congr
      fun x => congrArg TotalSpace.proj (hFv x)
  have := PreconnectedSpace.constant inferInstance hd (x := (0 : ℝ)) (y := -1)
  norm_num at this

/-- **Non-example.** A point that appears at a label gives no bundle of links. -/
theorem jumpShape_not_isLinkBundle (n : ℕ) : ¬ (jumpShape n).IsLinkBundle 0 := by
  intro hb
  obtain ⟨U, r, ε, hU, hx₀, -, htriv, -⟩ := hb.2.2.2 (show ℝ from 0)
  have hU' : IsOpen (X := ℝ) U := hU
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU' 0 hx₀
  obtain ⟨f, g, -, -, hfg, -⟩ := htriv 0
  have hmem : ((show ℝ from 0), (0 : PointVector)) ∈ (jumpShape n).linkVectors 0 0 :=
    ⟨((0, (0, (⟨(show ℝ from 0), (0 : EuclideanSpace ℝ (Fin n))⟩ : (trivialBundle ℝ n).Total))),
      (⟨PUnit.unit, radialHead 0 0⟩ : (trivialBundle PUnit (n + 1)).Total)),
      ⟨rfl, le_refl (0 : ℝ), rfl⟩, rfl⟩
  have hin : (show ℝ from -(δ / 2)) ∈ U := hball (show -(δ / 2) ∈ Metric.ball (0 : ℝ) δ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith)
  obtain ⟨⟨z, ⟨-, hpos, -⟩, he⟩, -⟩ := (hfg _ hin).1 _ hmem
  have hz : labelReal z.1.2.2.proj = -(δ / 2) := congrArg Prod.fst he
  rw [hz] at hpos
  linarith

section

open scoped OnePoint

/-- **Non-example.** A point that leaves every finite set of coordinates near a label gives no
bundle of links. -/
theorem escapeShape_not_isLinkBundle (n : ℕ) : ¬ (escapeShape n).IsLinkBundle 0 := by
  intro hb
  obtain ⟨U, r, -, hU, hx₀, -, htriv, -⟩ := hb.2.2.2 (show OnePoint ℕ from ∞)
  have hU' : IsOpen (X := OnePoint ℕ) U := hU
  have hfin : (((↑) : ℕ → OnePoint ℕ) ⁻¹' U)ᶜ.Finite :=
    ((OnePoint.isOpen_iff_of_mem hx₀).1 hU').2.finite_of_discrete
  obtain ⟨m, hrm, hm⟩ := ((Set.Ici_infinite r).sdiff hfin).nonempty
  obtain ⟨f, g, -, -, hfg, ψ, -, hψ⟩ := htriv 0
  have hmem : ∀ x : OnePoint ℕ, (x, ((escapePlace x, 0) : PointVector)) ∈
      (escapeShape n).linkVectors 0 0 := fun x =>
    ⟨(((escapePlace x, 0), (0, (⟨x, (0 : EuclideanSpace ℝ (Fin n))⟩ :
        (trivialBundle (OnePoint ℕ) n).Total))),
      (⟨PUnit.unit, radialHead 0 0⟩ : (trivialBundle PUnit (n + 1)).Total)), ⟨rfl, rfl⟩, rfl⟩
  have hin : (show (escapeShape n).bundle (Fin.succ 0) |>.Base from (m : OnePoint ℕ)) ∈ U := by
    exact not_not.1 hm
  obtain ⟨z, ⟨hz, -⟩, he⟩ := ((hfg _ hin).1 _ (hmem ∞)).1
  obtain ⟨e, u, -, hh⟩ := hψ _ hin _ (hmem ∞)
  have hq : z.1.1 = _ := congrArg Prod.snd he
  have hp : z.1.2.2.proj = (m : OnePoint ℕ) := congrArg Prod.fst he
  rw [hh, hz, hp] at hq
  have := congrFun (congrArg Prod.fst hq) m
  simp [escapePlace, extendZero, not_lt.2 (Set.mem_Ici.1 hrm)] at this

end

/-- **Non-example.** Over a shape that is no singularity datum there are no tuples, not even
empty ones. -/
theorem not_isTuple_jumpShape (n m l : ℕ) (K : Fin (n + 1) → ℕ)
    (I : ∀ d : Fin (n + 1), IntSimplex (K d) l)
    (G : ∀ j : Fin 2, Fin m → Set ((jumpShape n).Graph j l))
    (W : ∀ (i : Fin 1) (_ : Fin ((i : ℕ) + 1)), Fin m → Set (WallGraph (n + 1) l)) :
    ¬ (jumpShape n).IsTuple I G W := fun h =>
  jumpShape_not_isLinkBundle n (h.isDatumShape.2.2 0)

/-- The structure at the one point of the link forgets all vectors. -/
noncomputable def collapseShape (n : ℕ) : StructuredShape (n + 1) 1 :=
  linkShape (trivialBundle PUnit (n + 1)) (trivialBundle PUnit n)
    {q | q.1.1 = 0 ∧ q.2 = ⟨PUnit.unit, (0 : EuclideanSpace ℝ (Fin (n + 1)))⟩}

/-- **Non-example.** A link whose structure is no isomorphism is no manifold with singularities
of the shorter datum, though such links form a bundle. -/
theorem collapseShape_not_isDatumShape (n : ℕ) : ¬ (collapseShape n).IsDatumShape := by
  rintro ⟨-, hl, -⟩
  let α : OrthonormalFrameB (n + 1 - ((0 : Fin 1) + 1 : ℕ))
      ((collapseShape n).bundle (0 : Fin 1).succ).Fiber :=
    ⟨PUnit.unit, EuclideanSpace.basisFun _ ℝ⟩
  obtain ⟨r, σ, -, hσ⟩ := (hl 0 α).1 0
  obtain ⟨F, -, he, hG⟩ := (hσ 0).2.2
  obtain ⟨⟨t, u⟩, ht, -⟩ := exists_linkTime (n + 1) 0
  have hmem : ∀ b : ℝ, ((((0, (t, u)), (0, linkDirection (n + 1) 0 b 0)),
      ⟨PUnit.unit, (0 : EuclideanSpace ℝ (Fin (n + 1)))⟩) :
        ((collapseShape n).truncate 0 (Nat.zero_le 1)).Graph 0 0) ∈
      (collapseShape n).frameCylinder 0 α 0 := fun b =>
    ⟨ht, fun d hd => absurd hd (Nat.not_lt_zero _), b, 0, rfl, rfl, rfl⟩
  obtain ⟨q, hq⟩ := (Set.ext_iff.1 hG _).1 (hmem 1)
  obtain ⟨q', hq'⟩ := (Set.ext_iff.1 hG _).1 (hmem 0)
  have hx : q'.1.1 = q.1.1 :=
    Total.toInf_injective
      ((congrArg (fun z => z.1.1) hq').trans (congrArg (fun z => z.1.1) hq).symm)
  obtain ⟨a, e, hF⟩ := he q.1.1 q.2.1.1 q.2.2
  have h := (hF q rfl).symm.trans (((congrArg Prod.snd hq).trans
    (congrArg Prod.snd hq').symm).trans (hF q' hx))
  have he' := e.injective (TotalSpace.mk_injective a h)
  have h1 : q.1.2.2 = q'.1.2.2 := congrArg (fun v => v.1.2) he'
  have h2 := congrFun ((congrArg (fun z => z.1.2.2) hq).symm.trans
    (h1.trans (congrArg (fun z => z.1.2.2) hq'))) ⟨0, n.succ_pos⟩
  simp [linkDirection] at h2

/-- **Non-example.** No tuples over a shape longer than its dimension. -/
theorem not_isTuple_too_long {n k l m : ℕ} (hk : n < k) (X : StructuredShape n k) {K : Fin n → ℕ}
    (I : ∀ d : Fin n, IntSimplex (K d) l) (G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l))
    (W : ∀ (i : Fin k) (_ : Fin ((i : ℕ) + 1)), Fin m → Set (WallGraph n l)) :
    ¬ X.IsTuple I G W := fun h => (Nat.not_le.2 hk) h.isDatumShape.1

/-! ### The manifold with singularities of a tuple -/

section Recovered

variable {n k l m : ℕ} {K : Fin n → ℕ} (X : StructuredSingularityDatum n k)
  (p : X.toStructuredShape.Tuple m K l) (i : Fin k) (β : Fin m)

/-- **The singular stratum.** In the space glued from a member the stratum of codimension `i + 1`
is closed and its complement is the open part glued from the lower strata. -/
theorem tuple_stratum_closed_complement_open :
    Topology.IsClosedEmbedding (ConeSpace.stratum (p.isConfiguration_pointSets β) i) ∧
      Topology.IsOpenEmbedding fun a : {a : ConeSpace.Space (p.isConfiguration_pointSets β) (i : ℕ)
        // ConeSpace.radialOn (p.isConfiguration_pointSets β) i a ≠ 0} =>
          ConeSpace.collapse (p.isConfiguration_pointSets β) i a.1 :=
  ⟨ConeSpace.isClosedEmbedding_stratum _ i, ConeSpace.isOpenEmbedding_collapse_compl _ i⟩

/-- **The collar.** Some open neighbourhood of the stratum in the glued space receives the product
of `(0, 1]` with the wall: below `1` by an open embedding that misses the stratum, at `1` by the
projection of the wall, and by a quotient map when the link at every label of the stratum has a
point. -/
theorem tuple_collar_quotient :
    ∃ ε, ∃ hε : ConeSpace.IsCollarHeight (P := p.pointSets β) (B := boxFamily p.intervals) i ε,
      IsOpen (ConeSpace.collarSet (p.isConfiguration_pointSets β) i ε) ∧
      (∀ y, ConeSpace.stratum (p.isConfiguration_pointSets β) i y ∈
        ConeSpace.collarSet (p.isConfiguration_pointSets β) i ε) ∧
      (Topology.IsOpenEmbedding fun q : {q : Set.Ioc (0 : ℝ) 1 ×
          ConeSpace.Wall (p.isConfiguration_pointSets β) i // q.1.1 < 1} =>
        (ConeSpace.collarMap hε q.1).1) ∧
      (∀ a, (ConeSpace.collarMap hε (⟨1, zero_lt_one, le_rfl⟩, a)).1 =
        ConeSpace.stratum (p.isConfiguration_pointSets β) i
          (ConeSpace.wallPoint (p.isConfiguration_pointSets β) i a)) ∧
      ((∀ zS ∈ p.strata i.succ β, ∃ j, ∃ zE ∈ X.link i j, zE.1.2.2.proj = zS.2.proj) →
        Topology.IsQuotientMap (ConeSpace.collarMap (h := p.isConfiguration_pointSets β) hε)) := by
  obtain ⟨ε, hε⟩ := ConeSpace.exists_isCollarHeight (p.isConfiguration_pointSets β) i
  exact ⟨ε, hε, ConeSpace.isOpen_collarSet hε, fun y => ConeSpace.stratum_mem_collarSet y,
    ConeSpace.isOpenEmbedding_collarMap hε, fun a => ConeSpace.collarMap_one hε a,
    fun hne => ConeSpace.isQuotientMap_collarMap hε ((X.wallPoint_surjective_iff p i β).2 hne)⟩

/-- **The wall is the pullback of the links.** The points of radial coordinate zero of a stratum
are, over the stratum of codimension `i + 1`, the pullback of the links. -/
theorem tuple_wall_homeomorph (j : Fin ((i : ℕ) + 1)) :
    ∃ e : X.PullbackPoints p i β j ≃ₜ
        {x : TotalInf n l // x ∈ p.pointSets β (j.castLE (Nat.succ_le_succ i.isLt.le)) ∧
          ConeSpace.radial i x = 0},
      ∀ q, ConeSpace.stratumPoint i (e q).1 = q.1.1 :=
  X.exists_wall_homeomorph p i β j

/-- **The doubles are no datum.** Two symmetric doubles of one stratum are the same family. -/
theorem stratum_double_unique {j c r r' : ℕ} {B : StratumBundle (n - j)}
    {σ : PBordSimplex r (n - j) n K l} {σ' : PBordSimplex r' (n - j) n K l}
    {G : Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) B.Fiber n l)}
    (hsym : IsWallSymmetric σ.M c) (hG : IsBundleGraph σ c G)
    (hsym' : IsWallSymmetric σ'.M c) (hG' : IsBundleGraph σ' c G) :
    Total.toInf '' σ.M = Total.toInf '' σ'.M :=
  hG.double_unique hsym hsym' hG'

end Recovered

end CobordismSingularities.StructuredBordSanity
