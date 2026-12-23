import Canon.CobordismSingularities.Structured.Stratum
import Canon.Lemmas.CobordismSingularities.Structured.Stratum
import Canon.CobordismSingularities.Bord
import Canon.CobordismSingularities.Datum
import Canon.HigherCat.NUple
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Canon.Topology.OrthonormalFrameBundle
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.VectorBundle.Riemannian

/-!
# Bordisms with conical singularities over spaces of labels

This file contains the geometry of bordisms with conical singularities whose labels form spaces,
following Definition 4.3.2 of Lurie.  A shape of length `k` has, for every `j ≤ k`, a space with a
bundle of rank `n - j` with inner product and, for every point of a space of positive codimension
`i + 1`, the strata of a link.  Which shapes are singularity data is said by
`StructuredShape.IsDatumShape`; the data are in `Canon.CobordismSingularities.Structured.Datum`.

## The model

It is the model of `Canon.CobordismSingularities.Bord` with the same coordinates.  As the link
now varies with the point of the stratum, the wall along a stratum is no longer a product of
embedded manifolds.  It is given together with its identification with the pulled back links: a
map on the fibre product, over the space of labels, of the vectors of the stratum and the vectors
of the link, which is continuous, over every point of the stratum smooth along the link, and lies
over the stratum in the coordinates of the stratum.  Near the wall a bordism is exactly the
product of the wall with the radial half-line.

## Main definitions

* `CobordismSingularities.StructuredShape n k`: bundles and links, with no condition on them.
* `CobordismSingularities.IsWallMap`: the graphs of identifications of walls.
* `CobordismSingularities.StructuredShape.IsTuple`: the simplices of the bordisms.
* `CobordismSingularities.StructuredShape.bord X`: the `Γ`-object of these bordisms.
-/

open CategoryTheory Opposite Bundle HigherBord

open scoped ContDiff

namespace CobordismSingularities

/-- A space with a real vector bundle of rank `r` whose fibres have inner products that vary
continuously: a pair `(X, ζ)`, the data of a singularity datum in one codimension.

See more: lurie-classification-tft-cobordism-hypothesis p.98
Convention: any small space, as in the source; the rank r is n - j in codimension j; the bundle is locally trivial with model fibre ℝ^r. -/
structure StratumBundle (r : ℕ) where
  /-- The space. -/
  Base : Type
  [topBase : TopologicalSpace Base]
  /-- The fibres. -/
  Fiber : Base → Type
  [normedAddCommGroup : ∀ x, NormedAddCommGroup (Fiber x)]
  [innerProductSpace : ∀ x, InnerProductSpace ℝ (Fiber x)]
  [topTotal : TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin r)) Fiber)]
  [fiberBundle : FiberBundle (EuclideanSpace ℝ (Fin r)) Fiber]
  [vectorBundle : VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) Fiber]
  [riemannian : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin r)) Fiber]

namespace StratumBundle

variable {r : ℕ} (B : StratumBundle r)

/-- The topology of the space of a bundle. -/
instance : TopologicalSpace B.Base := B.topBase

/-- The fibres of a bundle are normed. -/
noncomputable instance (x : B.Base) : NormedAddCommGroup (B.Fiber x) := B.normedAddCommGroup x

/-- The fibres of a bundle have inner products. -/
noncomputable instance (x : B.Base) : InnerProductSpace ℝ (B.Fiber x) := B.innerProductSpace x

/-- The topology of the total space of a bundle. -/
instance : TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin r)) B.Fiber) := B.topTotal

/-- A bundle is a fibre bundle. -/
instance : FiberBundle (EuclideanSpace ℝ (Fin r)) B.Fiber := B.fiberBundle

/-- A bundle is a vector bundle. -/
instance : VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) B.Fiber := B.vectorBundle

/-- The inner products of a bundle vary continuously. -/
instance : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin r)) B.Fiber := B.riemannian

end StratumBundle

/-- The total space of a bundle. -/
abbrev StratumBundle.Total {r : ℕ} (B : StratumBundle r) : Type :=
  TotalSpace (EuclideanSpace ℝ (Fin r)) B.Fiber

/-- A point of `ℝ^∞` with a vector at it. -/
abbrev PointVector : Type := (ℕ → ℝ) × (ℕ → ℝ)

/-- A point of a family in `ℝ^∞ × ℝ^n` with a vertical vector at it. -/
abbrev FamilyVector (n l : ℕ) : Type := TotalInf n l × ((ℕ → ℝ) × (Fin n → ℝ))

/-- The space of the graphs of identifications of walls: a vector of a stratum, a vector of the
link, and the point and the body component of the vector of the wall that they give. -/
abbrev WallGraph (n l : ℕ) : Type := (FamilyVector n l × PointVector) × PointVector

/-- The map of the sources of identifications of walls induced by a map of vertex sets. -/
def mapSource {n l l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1))
    (p : FamilyVector n l' × PointVector) : FamilyVector n l × PointVector :=
  ((TotalInf.map f p.1.1, p.1.2), p.2)

/-- The map of graphs of identifications of walls induced by a map of vertex sets. -/
def WallGraph.map {n l l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1)) (w : WallGraph n l') :
    WallGraph n l :=
  (mapSource f w.1, w.2)

/-- The map of graphs of identifications of walls of the identity is the identity. -/
theorem WallGraph.map_id {n l : ℕ} (w : WallGraph n l) : WallGraph.map id w = w := by
  refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) rfl) rfl
  exact Prod.ext rfl (Prod.ext rfl (ExtSimplex.map_id w.1.1.1.2.2))

/-- The map of graphs of identifications of walls of a composite is the composite. -/
theorem WallGraph.map_comp {n l l' l'' : ℕ} (f : Fin (l' + 1) → Fin (l + 1))
    (g : Fin (l + 1) → Fin (l'' + 1)) (w : WallGraph n l') :
    WallGraph.map (g ∘ f) w = WallGraph.map g (WallGraph.map f w) := by
  refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) rfl) rfl
  exact Prod.ext rfl (Prod.ext rfl (ExtSimplex.map_comp f g w.1.1.1.2.2))

/-- The graphs of identifications of walls moved off a new hyperplane: `1` in front of the points
of the stratum and of the wall, `0` in front of their vectors; the link is unchanged. -/
def WallGraph.shift {n l : ℕ} (w : WallGraph n l) : WallGraph n l :=
  ((((shiftInf 1 w.1.1.1.1, w.1.1.1.2), (shiftInf 0 w.1.1.2.1, w.1.1.2.2)), w.1.2),
    (shiftInf 1 w.2.1, shiftInf 0 w.2.2))

/-- A family over `U` of maps between euclidean spaces that are smooth, all their derivatives
continuous in the parameter and the point: a continuous family of smooth maps. -/
def IsSmoothFamily {A : Type} [TopologicalSpace A] {r r' : ℕ} (U : Set A)
    (Ψ : A → (Fin r → ℝ) → (Fin r' → ℝ)) : Prop :=
  (∀ a ∈ U, ContDiff ℝ ∞ (Ψ a)) ∧
    ∀ q : ℕ, ContinuousOn (fun p : A × (Fin r → ℝ) => iteratedFDeriv ℝ q (Ψ p.1) p.2)
      (U ×ˢ Set.univ)

/-- The set `W` is the graph of an identification, on `D`, of the wall at the radial coordinate
of codimension `i + 1` in length `k` with the pulled back links: of a continuous map `ι` from `D`
to the vectors of `ℝ^∞` which, with the time and the parameter, is injective, lies over the
stratum in its coordinates and has radial coordinate `0`, whose point depends on the points alone
and whose vector is linear in the vectors, and which along the link is, near every point of the
stratum, a continuous family of smooth maps in finitely many coordinates with derivative the
vector. -/
def IsWallMap {n l : ℕ} (k i : ℕ) (D : Set (FamilyVector n l × PointVector))
    (W : Set (WallGraph n l)) : Prop :=
  ∃ ι : FamilyVector n l × PointVector → PointVector,
    W = (fun p => (p, ι p)) '' D ∧ ContinuousOn ι D ∧
    Set.InjOn (fun p => (ι p, p.1.1.2, p.1.2.2)) D ∧
    (∀ p ∈ D, (stratumCoords k (i + 1)).indicator (ι p).1 = p.1.1.1 ∧
      (stratumCoords k (i + 1)).indicator (ι p).2 = p.1.2.1 ∧
      (ι p).1 (radialCoord k i) = 0 ∧ (ι p).2 (radialCoord k i) = 0) ∧
    (∀ p ∈ D, ∀ q ∈ D, p.1.1 = q.1.1 → p.2.1 = q.2.1 → (ι p).1 = (ι q).1) ∧
    (∀ s e, ∃ L : ((ℕ → ℝ) × (Fin n → ℝ)) × (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ),
      ∀ p ∈ D, p.1.1 = s → p.2.1 = e → (ι p).2 = L (p.1.2, p.2.2)) ∧
    ∀ p₀ ∈ D, ∃ U : Set (TotalInf n l), IsOpen U ∧ p₀.1.1 ∈ U ∧
      ∃ (r r' : ℕ) (Ψ : TotalInf n l → (Fin r → ℝ) → (Fin r' → ℝ)), IsSmoothFamily U Ψ ∧
        ∀ p ∈ D, p.1.1 ∈ U → p.1.2 = 0 → ∃ e u : Fin r → ℝ,
          p.2 = (extendZero r e, extendZero r u) ∧
            ι p = (extendZero r' (Ψ p.1.1 e), extendZero r' (fderiv ℝ (Ψ p.1.1) e u))

/-- An identification of a wall stays one under a map of extended simplices. -/
theorem IsWallMap.spatial {n l l' k i : ℕ} {D : Set (FamilyVector n l × PointVector)}
    {W : Set (WallGraph n l)} (h : IsWallMap k i D W) (f : Fin (l' + 1) → Fin (l + 1)) :
    IsWallMap k i (mapSource f ⁻¹' D) (WallGraph.map f ⁻¹' W) := by
  obtain ⟨ι, hW, hc, hinj, hproj, hpt, hlin, hsm⟩ := h
  refine ⟨ι ∘ mapSource f, ?_, ?_, ?_, fun p hp => hproj _ hp,
    fun p hp q hq h1 h2 => hpt _ hp _ hq (congrArg (TotalInf.map f) h1) h2,
    fun s e => ?_, fun p₀ hp₀ => ?_⟩
  · subst hW
    ext w
    constructor
    · rintro ⟨p, hp, he⟩
      have h1 : p = mapSource f w.1 := congrArg Prod.fst he
      subst h1
      exact ⟨w.1, hp, Prod.ext rfl (congrArg Prod.snd he :)⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, hp, rfl⟩
  · refine hc.comp ?_ fun p hp => hp
    have h : Continuous (mapSource (n := n) f) := by
      refine Continuous.prodMk (Continuous.prodMk ?_ (continuous_snd.comp continuous_fst))
        continuous_snd
      exact ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
        (((continuous_fst.comp continuous_snd).comp (continuous_fst.comp continuous_fst)).prodMk
          ((ExtSimplex.continuous_map f).comp
            ((continuous_snd.comp continuous_snd).comp (continuous_fst.comp continuous_fst)))))
    exact h.continuousOn
  · intro p hp q hq he
    have ht : p.1.1.2 = q.1.1.2 := congrArg (fun x => x.2.1) he
    have hv : p.1.2.2 = q.1.2.2 := congrArg (fun x => x.2.2) he
    have hf : mapSource f p = mapSource f q := hinj hp hq
      (Prod.ext (congrArg (fun x => x.1) he :)
        (Prod.ext (congrArg (fun t => (t.1, ExtSimplex.map f t.2)) ht) hv))
    exact Prod.ext (Prod.ext (Prod.ext (congrArg (fun x => x.1.1.1) hf :) ht)
      (congrArg (fun x => x.1.2) hf :)) (congrArg Prod.snd hf :)
  · obtain ⟨L, hL⟩ := hlin (TotalInf.map f s) e
    exact ⟨L, fun p hp hs he => hL _ hp (congrArg (TotalInf.map f) hs) he⟩
  · obtain ⟨U, hU, hpU, r, r', Ψ, hΨ, hr⟩ := hsm _ hp₀
    have hf : Continuous (TotalInf.map (d := n) f) :=
      continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        ((ExtSimplex.continuous_map f).comp (continuous_snd.comp continuous_snd)))
    refine ⟨TotalInf.map f ⁻¹' U, hU.preimage hf, hpU, r, r', fun s => Ψ (TotalInf.map f s),
      ⟨fun a ha => hΨ.1 _ ha, fun q => ?_⟩, fun p hp hs h0 => hr _ hp hs h0⟩
    exact (hΨ.2 q).comp (f := fun p : TotalInf n l' × (Fin r → ℝ) => (TotalInf.map f p.1, p.2))
      ((hf.comp continuous_fst).prodMk continuous_snd).continuousOn fun p hp => hp

/-- An identification of a wall cut down in the times and the parameter stays one. -/
theorem IsWallMap.inter {n l k i : ℕ} {D : Set (FamilyVector n l × PointVector)}
    {W : Set (WallGraph n l)} (h : IsWallMap k i D W) (B : Set ((Fin n → ℝ) × ExtSimplex l)) :
    IsWallMap k i (D ∩ {p | p.1.1.2 ∈ B}) (W ∩ {w | w.1.1.1.2 ∈ B}) := by
  obtain ⟨ι, hW, hc, hinj, hproj, hpt, hlin, hsm⟩ := h
  refine ⟨ι, ?_, hc.mono Set.inter_subset_left, hinj.mono Set.inter_subset_left,
    fun p hp => hproj p hp.1, fun p hp q hq => hpt p hp.1 q hq.1, fun s e => ?_, fun p₀ hp₀ => ?_⟩
  · subst hW
    exact (Set.image_inter_preimage _ _ _).symm
  · obtain ⟨L, hL⟩ := hlin s e
    exact ⟨L, fun p hp => hL p hp.1⟩
  · obtain ⟨U, hU, hpU, r, r', Ψ, hΨ, hr⟩ := hsm p₀ hp₀.1
    exact ⟨U, hU, hpU, r, r', Ψ, hΨ, fun p hp => hr p hp.1⟩

open scoped Classical in
/-- Identifications of walls of finitely many strata whose points are separated by open sets
unite. -/
theorem IsWallMap.iUnion {n l k i : ℕ} {κ : Type} (D : κ → Set (FamilyVector n l × PointVector))
    (W : κ → Set (WallGraph n l)) (h : ∀ β, IsWallMap k i (D β) (W β))
    (hsep : ∀ β, ∀ p ∈ D β, ∃ U : Set (TotalInf n l), IsOpen U ∧ p.1.1 ∈ U ∧
      ∀ β', ∀ q ∈ D β', q.1.1 ∈ U → β' = β) :
    IsWallMap k i (⋃ β, D β) (⋃ β, W β) := by
  choose ι hW hc hinj hproj hpt hlin hsm using h
  have huniq : ∀ {β β' p q}, p ∈ D β → q ∈ D β' → p.1.1 = q.1.1 → β = β' := fun hp hq e => by
    obtain ⟨U, -, hpU, hU⟩ := hsep _ _ hp
    exact (hU _ _ hq (e ▸ hpU)).symm
  let T : FamilyVector n l × PointVector → PointVector := fun p =>
    if hp : ∃ β, p ∈ D β then ι hp.choose p else 0
  have hT : ∀ {β p}, p ∈ D β → T p = ι β p := fun {β p} hp => by
    have he : ∃ β, p ∈ D β := ⟨β, hp⟩
    rw [show T p = ι he.choose p from dif_pos he, huniq he.choose_spec hp rfl]
  refine ⟨T, ?_, ?_, ?_, ?_, ?_, fun s e => ?_, fun p₀ hp₀ => ?_⟩
  · rw [Set.image_iUnion]
    refine Set.iUnion_congr fun β => (hW β).trans (Set.image_congr fun p hp => ?_)
    rw [hT hp]
  · intro p hp
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hp
    obtain ⟨U, hU, hpU, huU⟩ := hsep β p hβ
    have hU' : IsOpen {q : FamilyVector n l × PointVector | q.1.1 ∈ U} :=
      hU.preimage (continuous_fst.comp continuous_fst)
    refine (continuousWithinAt_inter (hU'.mem_nhds hpU)).1 ?_
    have hsub : (⋃ β, D β) ∩ {q | q.1.1 ∈ U} ⊆ D β := fun q hq => by
      obtain ⟨β', hq'⟩ := Set.mem_iUnion.1 hq.1
      obtain rfl := huU β' q hq' hq.2
      exact hq'
    exact ((hc β p hβ).mono hsub).congr (fun q hq => hT (hsub hq)) (hT hβ)
  · intro p hp q hq he
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hp
    obtain ⟨β', hβ'⟩ := Set.mem_iUnion.1 hq
    have h1 : (T p, p.1.1.2, p.1.2.2) = (T q, q.1.1.2, q.1.2.2) := he
    rw [hT hβ, hT hβ'] at h1
    have e1 : p.1.1 = q.1.1 := Prod.ext ((hproj β p hβ).1.symm.trans
      ((congrArg (fun x => (stratumCoords k (i + 1)).indicator x.1.1) h1).trans
        (hproj β' q hβ').1)) (congrArg (fun x => x.2.1) h1 :)
    obtain rfl := huniq hβ hβ' e1
    exact hinj β hβ hβ' h1
  · intro p hp
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hp
    rw [hT hβ]
    exact hproj β p hβ
  · intro p hp q hq h1 h2
    obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hp
    obtain ⟨β', hβ'⟩ := Set.mem_iUnion.1 hq
    obtain rfl := huniq hβ hβ' h1
    rw [hT hβ, hT hβ']
    exact hpt β p hβ q hβ' h1 h2
  · by_cases hs : ∃ β, ∃ p ∈ D β, p.1.1 = s
    · obtain ⟨β, q, hq, rfl⟩ := hs
      obtain ⟨L, hL⟩ := hlin β q.1.1 e
      refine ⟨L, fun p hp h1 h2 => ?_⟩
      obtain ⟨β', hβ'⟩ := Set.mem_iUnion.1 hp
      obtain rfl := huniq hβ' hq h1
      rw [hT hβ']
      exact hL p hβ' h1 h2
    · refine ⟨0, fun p hp h1 => absurd ?_ hs⟩
      obtain ⟨β', hβ'⟩ := Set.mem_iUnion.1 hp
      exact ⟨β', p, hβ', h1⟩
  · obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hp₀
    obtain ⟨U, hU, hpU, r, r', Ψ, hΨ, hr⟩ := hsm β p₀ hβ
    obtain ⟨V, hV, hpV, huV⟩ := hsep β p₀ hβ
    refine ⟨U ∩ V, hU.inter hV, ⟨hpU, hpV⟩, r, r', Ψ, ⟨fun a ha => hΨ.1 a ha.1, fun q =>
      (hΨ.2 q).mono (Set.prod_mono Set.inter_subset_left (Set.Subset.refl _))⟩,
      fun p hp hs h0 => ?_⟩
    obtain ⟨β', hβ'⟩ := Set.mem_iUnion.1 hp
    obtain rfl := huV β' p hβ' hs.2
    rw [hT hβ']
    exact hr p hβ' hs.1 h0

/-- A space with a bundle of rank `n - j` for every codimension `j ≤ k` and, for every
codimension `i + 1`, the strata of the links, each a set of points and vectors of `ℝ^∞`, a radial
component and a vector of the bundle of the codimension `i + 1` over the point to which the link
belongs, with their images in the bundle of the stratum, and the identifications of the walls
inside the links.  The conditions are those of a `StructuredSingularityDatum`. -/
def StructuredShape (n k : ℕ) : Type 1 :=
  Σ bundle : ∀ j : Fin (k + 1), StratumBundle (n - (j : ℕ)),
    (∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)), Set ((PointVector × (ℝ × (bundle i.succ).Total)) ×
      (bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Total)) ×
    (∀ (i : Fin k) (i' : Fin (i : ℕ)) (_ : Fin ((i' : ℕ) + 1)),
      Set ((((bundle i.succ).Base × PointVector) × PointVector) × PointVector))

namespace StructuredShape

variable {n k : ℕ} (X : StructuredShape n k)

/-- The space of labels of each codimension, with its bundle. -/
abbrev bundle : ∀ j : Fin (k + 1), StratumBundle (n - (j : ℕ)) := X.1

/-- The stratum `j` of the links of codimension `i + 1`. -/
abbrev link (i : Fin k) (j : Fin ((i : ℕ) + 1)) :
    Set ((PointVector × (ℝ × (X.bundle i.succ).Total)) ×
      (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Total) :=
  X.2.1 i j

/-- The identifications of the walls inside the links. -/
abbrev linkWall (i : Fin k) (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1)) :
    Set ((((X.bundle i.succ).Base × PointVector) × PointVector) × PointVector) :=
  X.2.2 i i' j

/-- The space of the graphs of the stratum of codimension `j`. -/
abbrev Graph (j : Fin (k + 1)) (l : ℕ) : Type :=
  GraphInf (EuclideanSpace ℝ (Fin (n - (j : ℕ)))) (X.bundle j).Fiber n l

/-- The shape of length `i ≤ k` of the strata of codimension at most `i`. -/
def truncate (i : ℕ) (hi : i ≤ k) : StructuredShape n i :=
  ⟨fun j => X.bundle (j.castLE (Nat.succ_le_succ hi)), fun d j => X.link (d.castLE hi) j,
    fun d d' j => X.linkWall (d.castLE hi) d' j⟩

variable {l l' m m' : ℕ}

/-- The vectors of a stratum `i + 1` paired with those of the stratum `j` of the links at their
labels: where the identification of the wall is defined. -/
def wallDomain (i : Fin k) (j : Fin ((i : ℕ) + 1)) (G : Set (X.Graph i.succ l)) :
    Set (FamilyVector n l × PointVector) :=
  {p | ∃ zS ∈ G, ∃ zE ∈ X.link i j, zE.1.2.2.proj = zS.2.proj ∧ p = (zS.1, zE.1.1)}

/-- The stratum `j` of the product of a graph `G` of the stratum `i + 1` with the cones on the
links at its labels, along the identification `W` of the wall: a point is a point of the wall
moved by a radial coordinate `a ≥ 0`, a vector likewise with radial component `b`, and its value
is that of the link at the vector with radial component `b` and the value of the vector of `G`. -/
def coneGraph (i : Fin k) (j : Fin ((i : ℕ) + 1)) (G : Set (X.Graph i.succ l))
    (W : Set (WallGraph n l)) : Set (X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l) :=
  {z | ∃ zS ∈ G, ∃ zE ∈ X.link i j, ∃ p : PointVector, ((zS.1, zE.1.1), p) ∈ W ∧
    ∃ a b : ℝ, 0 ≤ a ∧ zE.1.2 = (b, zS.2) ∧
      z.1.1 = (Pi.single (radialCoord k i) a + p.1, zS.1.1.2) ∧
      z.1.2 = (Pi.single (radialCoord k i) b + p.2, zS.1.2.2) ∧ z.2 = zE.2}

/-- Where the radial coordinate of codimension `i + 1` is less than `ε`, the graph `Gj` of the
stratum `j` is the product of the graph `G` of the stratum `i + 1` with the cones on the links
along the identification `W` of the wall. -/
def IsCollared (i : Fin k) (j : Fin ((i : ℕ) + 1)) (ε : (Fin n → ℝ) × ExtSimplex l → ℝ)
    (G : Set (X.Graph i.succ l))
    (Gj : Set (X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l)) (W : Set (WallGraph n l)) :
    Prop :=
  ∀ z : X.Graph (j.castLE (Nat.succ_le_succ i.isLt.le)) l,
    z.1.1.1 (radialCoord k i) < ε z.1.1.2 → (z ∈ Gj ↔ z ∈ X.coneGraph i j G W)

/-- The identifications of the walls agree with those inside the links, up to radial coordinates
less than `ε`: from the point of the wall of codimension `i' + 1` that a point `e` near the corner
of a link gives, the identification of codimension `i' + 1` reaches the point of the wall of
codimension `i + 1` that `e` gives, moved by the radial coordinates. -/
def IsNested (i : Fin k) (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1))
    (ε : (Fin n → ℝ) × ExtSimplex l → ℝ) (G : Set (X.Graph i.succ l))
    (Wij Wii' Wi'j : Set (WallGraph n l)) : Prop :=
  ∀ zS ∈ G, ∀ eS ∈ X.link i i'.succ, ∀ y e' p p' : PointVector, ∀ a a' b b' : ℝ,
    0 ≤ a → a < ε zS.1.1.2 → 0 ≤ a' → a' < ε zS.1.1.2 → eS.1.2 = (b, zS.2) →
    ((zS.1, eS.1.1), y) ∈ Wii' →
    ((((Pi.single (radialCoord k i) a + y.1, zS.1.1.2),
      (Pi.single (radialCoord k i) b + y.2, zS.1.2.2)), e'), p) ∈ Wi'j →
    (((zS.2.proj, eS.1.1), e'), p') ∈ X.linkWall i i' j →
    ((zS.1, (Pi.single (radialCoord i i') a' + p'.1, Pi.single (radialCoord i i') b' + p'.2)),
      (Pi.single (radialCoord k i') a' + p.1 - Pi.single (radialCoord k i) a,
        Pi.single (radialCoord k i') b' + p.2 - Pi.single (radialCoord k i) b)) ∈ Wij

/-- The collar of the stratum `j` of the member `β` at the wall of codimension `i + 1`: a positive
continuous width below which the stratum is the product of the wall with the radial half-line. -/
def HasCollar {K : Fin n → ℕ} (I : ∀ d : Fin n, IntSimplex (K d) l)
    (G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l))
    (W : ∀ (i : Fin k) (_ : Fin ((i : ℕ) + 1)), Fin m → Set (WallGraph n l))
    (i : Fin k) (j : Fin ((i : ℕ) + 1)) (β : Fin m) : Prop :=
  ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily I) ∧
    (∀ q ∈ boxFamily I, 0 < ε q) ∧
    X.IsCollared i j ε (G i.succ β) (G (j.castLE (Nat.succ_le_succ i.isLt.le)) β) (W i j β)

/-- A positive continuous width below which, at the corners of the codimensions `i' + 1 < i + 1`
of the member `β`, the identifications of the walls agree with those inside the links. -/
def HasCorner {K : Fin n → ℕ} (I : ∀ d : Fin n, IntSimplex (K d) l)
    (G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l))
    (W : ∀ (i : Fin k) (_ : Fin ((i : ℕ) + 1)), Fin m → Set (WallGraph n l))
    (i : Fin k) (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1)) (β : Fin m) : Prop :=
  ∃ ε : (Fin n → ℝ) × ExtSimplex l → ℝ, ContinuousOn ε (boxFamily I) ∧
    (∀ q ∈ boxFamily I, 0 < ε q) ∧
    X.IsNested i i' j ε (G i.succ β) (W i (j.castLE (Nat.succ_le_succ i'.isLt.le)) β)
      (W i i'.succ β) (W (i'.castLE i.isLt.le) j β)

/-- The conditions on an `m`-tuple of bordisms that do not ask the links to be manifolds with
singularities: the strata, their coordinates, the identifications of the walls, the collars and
the corners.  Through it the conditions on the links go by induction on the length; the tuples
are those that satisfy it over a singularity datum (`IsTuple.isStratified`,
`IsStratified.isTuple`). -/
def IsStratified {K : Fin n → ℕ} (I : ∀ d : Fin n, IntSimplex (K d) l)
    (G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l))
    (W : ∀ (i : Fin k) (_ : Fin ((i : ℕ) + 1)), Fin m → Set (WallGraph n l)) : Prop :=
  (∀ j : Fin (k + 1), IsBundleStratum (k - (j : ℕ)) I (G j)) ∧
  (∀ j β, ∀ z ∈ G j β, ∀ p ∉ stratumCoords k (j : ℕ), z.1.1.1 p = 0 ∧ z.1.2.1 p = 0) ∧
  (∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)) (β : Fin m),
    IsWallMap k i (X.wallDomain i j (G i.succ β)) (W i j β)) ∧
  (∀ i j β, X.HasCollar I G W i j β) ∧ ∀ i i' j β, X.HasCorner I G W i i' j β

/-- The stratum `j` of the link of codimension `i + 1` at the base point of the frame `α`, read
through the frame: at the times `1/2` of the directions before `i` and any other times of the box
of a link; a vector with box component `linkDirection n i b v` has the image that the link gives
at the radial component `b` and the vector of frame coordinates `v`. -/
def frameCylinder (i : Fin k)
    (α : OrthonormalFrameB (n - ((i : ℕ) + 1)) (X.bundle i.succ).Fiber)
    (j : Fin ((i : ℕ) + 1)) : Set ((X.truncate i i.isLt.le).Graph j 0) :=
  {z | z.1.1.2 ∈ boxFamily (linkIntervals n i) ∧
    (∀ d : Fin n, (d : ℕ) < i → z.1.1.2.1 d = 1 / 2) ∧
    ∃ b v, z.1.2.2 = linkDirection n i b v ∧
      (((z.1.1.1, z.1.2.1), (b, (⟨α.proj, α.basis.repr.symm v⟩ : (X.bundle i.succ).Total))), z.2) ∈
        X.link i j}

/-- The identifications of the walls inside the link at the base point of a frame, in the
cylinder: they do not depend on the times. -/
def frameWalls (i : Fin k) (α : OrthonormalFrameB (n - ((i : ℕ) + 1)) (X.bundle i.succ).Fiber)
    (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1)) : Set (WallGraph n 0) :=
  {w | w.1.1.1.2 ∈ boxFamily (linkIntervals n i) ∧
    (∀ d : Fin n, (d : ℕ) < i → w.1.1.1.2.1 d = 1 / 2 ∧ w.1.1.2.2 d = 0) ∧
    (((α.proj, (w.1.1.1.1, w.1.1.2.1)), w.1.2), w.2) ∈ X.linkWall i i' j}

/-- The fibre at the base point of a frame, read through the frame, is a closed manifold with
singularities of the shorter shape: with the identifications of the walls inside it, it is a cell
with the intervals of a link. -/
def IsLinkFibre (i : Fin k) (α : OrthonormalFrameB (n - ((i : ℕ) + 1)) (X.bundle i.succ).Fiber) :
    Prop :=
  (X.truncate i i.isLt.le).IsStratified (K := fun d => (morphismIndex n i d).len) (m := 1)
    (linkIntervals n i) (fun j _ => X.frameCylinder i α j) fun i' j _ => X.frameWalls i α i' j

/-- The points and vectors of the stratum `j` of the links of codimension `i + 1`, over their
points of the space of labels. -/
def linkVectors (i : Fin k) (j : Fin ((i : ℕ) + 1)) : Set ((X.bundle i.succ).Base × PointVector) :=
  (fun z => (z.1.2.2.proj, z.1.1)) '' X.link i j

/-- Over a neighbourhood `U` in the space of labels the stratum `j` of the links is a trivial
family: a homeomorphism from the product of `U` with its vectors over `x₀` to its vectors over
`U`, which is a continuous family of smooth maps of the points, within the first `r` coordinates,
with derivative the map of vectors. -/
def IsTrivialOver (i : Fin k) (j : Fin ((i : ℕ) + 1)) (x₀ : (X.bundle i.succ).Base)
    (U : Set (X.bundle i.succ).Base) (r : ℕ) : Prop :=
  ∃ h g : (X.bundle i.succ).Base × PointVector → PointVector,
    ContinuousOn h (U ×ˢ {q | (x₀, q) ∈ X.linkVectors i j}) ∧
    ContinuousOn g (X.linkVectors i j ∩ Prod.fst ⁻¹' U) ∧
    (∀ x ∈ U, (∀ q, (x₀, q) ∈ X.linkVectors i j →
        (x, h (x, q)) ∈ X.linkVectors i j ∧ g (x, h (x, q)) = q) ∧
      ∀ q, (x, q) ∈ X.linkVectors i j →
        (x₀, g (x, q)) ∈ X.linkVectors i j ∧ h (x, g (x, q)) = q) ∧
    ∃ ψ : (X.bundle i.succ).Base → (Fin r → ℝ) → (Fin r → ℝ), IsSmoothFamily U ψ ∧
      ∀ x ∈ U, ∀ q, (x₀, q) ∈ X.linkVectors i j → ∃ e u : Fin r → ℝ,
        q = (extendZero r e, extendZero r u) ∧
          h (x, q) = (extendZero r (ψ x e), extendZero r (fderiv ℝ (ψ x) e u))

/-- The links of codimension `i + 1` form a bundle of manifolds with singularities: the images and
the identifications of the walls are continuous on the union over all labels, the identifications
are moreover, along the links of the links and near every label and point of their stratum, a
continuous family of smooth maps with derivative the map of vectors, and near every label every
stratum is a trivial family and the product neighbourhoods of the walls have a common width. -/
def IsLinkBundle (i : Fin k) : Prop :=
  (∀ j, ∃ F : ↥(Prod.fst '' X.link i j) →
      (X.bundle (j.castLE (Nat.succ_le_succ i.isLt.le))).Total,
    Continuous F ∧ X.link i j = Set.range fun q => (q.1, F q)) ∧
  (∀ i' j, ∃ F, X.linkWall i i' j = (fun q => (q, F q)) '' (Prod.fst '' X.linkWall i i' j) ∧
    ContinuousOn F (Prod.fst '' X.linkWall i i' j)) ∧
  (∀ i' j, ∀ w₀ ∈ X.linkWall i i' j, ∃ U : Set ((X.bundle i.succ).Base × (ℕ → ℝ)),
    IsOpen U ∧ (w₀.1.1.1, w₀.1.1.2.1) ∈ U ∧
      ∃ (r r' : ℕ) (Ψ : (X.bundle i.succ).Base × (ℕ → ℝ) → (Fin r → ℝ) → (Fin r' → ℝ)),
        IsSmoothFamily U Ψ ∧ ∀ w ∈ X.linkWall i i' j,
          (w.1.1.1, w.1.1.2.1) ∈ U → w.1.1.2.2 = 0 → ∃ e u : Fin r → ℝ,
            w.1.2 = (extendZero r e, extendZero r u) ∧
              w.2 = (extendZero r' (Ψ (w.1.1.1, w.1.1.2.1) e),
                extendZero r' (fderiv ℝ (Ψ (w.1.1.1, w.1.1.2.1)) e u))) ∧
  ∀ x₀, ∃ (U : Set (X.bundle i.succ).Base) (r : ℕ) (ε : ℝ), IsOpen U ∧ x₀ ∈ U ∧ 0 < ε ∧
    (∀ j, X.IsTrivialOver i j x₀ U r) ∧
    ∀ α : OrthonormalFrameB (n - ((i : ℕ) + 1)) (X.bundle i.succ).Fiber, α.proj ∈ U →
      (∀ (i' : Fin (i : ℕ)) (j : Fin ((i' : ℕ) + 1)),
        (X.truncate i i.isLt.le).IsCollared i' j (fun _ => ε) (X.frameCylinder i α i'.succ)
          (X.frameCylinder i α (j.castLE (Nat.succ_le_succ i'.isLt.le)))
          (X.frameWalls i α i' j)) ∧
      ∀ (i' : Fin (i : ℕ)) (i'' : Fin (i' : ℕ)) (j : Fin ((i'' : ℕ) + 1)),
        (X.truncate i i.isLt.le).IsNested i' i'' j (fun _ => ε) (X.frameCylinder i α i'.succ)
          (X.frameWalls i α i' (j.castLE (Nat.succ_le_succ i''.isLt.le)))
          (X.frameWalls i α i' i''.succ) (X.frameWalls i α (i''.castLE i'.isLt.le) j)

/-- The shape has the laws of a singularity datum: its length is at most the dimension, every
fibre, read through a frame, is a closed manifold with singularities of the shorter shape, and
the fibres form bundles. -/
def IsDatumShape : Prop :=
  k ≤ n ∧ (∀ i α, X.IsLinkFibre i α) ∧ ∀ i, X.IsLinkBundle i

/-- Intervals `I`, graphs `G j β` for each stratum `j` and `β < m`, and wall graphs `W i j β` form
an `m`-tuple of disjoint bordisms with singularities for the datum `X` in `V × ℝ^n`, `V = ℝ^r ⊆
ℝ^∞`, in Baas's cut-open form (corners, walls identified with pulled-back links):

* the `G j β` are disjoint bordisms of dimension `n - j` with a structure in bundle `j`, with
  corners where some `r_i`, `i > j`, vanishes (`IsBundleStratum`), and no coordinates outside
  `stratumCoords k j`;
* the `W i j β` identify walls of codimension `i + 1` with pulled-back links (`IsWallMap`);
* near such a wall the stratum is its product with the radial half-line (`coneGraph`);
* at corners the identifications agree with those inside the links (`IsNested`);
* `X` is a singularity datum (`IsDatumShape`): closed fibres, forming bundles.

See more: lurie-classification-tft-cobordism-hypothesis p.98
See more: lurie-classification-tft-cobordism-hypothesis p.99
See more: calaque-scheimbauer-infinity-n-cobordisms p.70
Convention: CS 9.10 simplices of Bord^X, V any ℝ^r ⊂ ℝ^∞, m members (CS 7.1), codim 0, X a datum. Cut form of (v) (Baas, p.101; blow-up): doubled corners, walls = q*E by data W; gluing q*E × (0,1] gives M, f. Exact germ, linear lifts, fixed slots: choices of collar, splitting, embedding. Radial before ζ. -/
def IsTuple {K : Fin n → ℕ} (I : ∀ d : Fin n, IntSimplex (K d) l)
    (G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l))
    (W : ∀ (i : Fin k) (_ : Fin ((i : ℕ) + 1)), Fin m → Set (WallGraph n l)) : Prop :=
  (∀ j : Fin (k + 1), IsBundleStratum (k - (j : ℕ)) I (G j)) ∧
  (∀ j β, ∀ z ∈ G j β, ∀ p ∉ stratumCoords k (j : ℕ), z.1.1.1 p = 0 ∧ z.1.2.1 p = 0) ∧
  (∀ (i : Fin k) (j : Fin ((i : ℕ) + 1)) (β : Fin m),
    IsWallMap k i (X.wallDomain i j (G i.succ β)) (W i j β)) ∧
  (∀ i j β, X.HasCollar I G W i j β) ∧ (∀ i i' j β, X.HasCorner I G W i i' j β) ∧
  X.IsDatumShape

/-- A tuple satisfies the conditions that do not ask anything of the links. -/
theorem IsTuple.isStratified {X : StructuredShape n k} {K : Fin n → ℕ}
    {I : ∀ d : Fin n, IntSimplex (K d) l} {G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l)}
    {W : ∀ (i : Fin k) (_ : Fin ((i : ℕ) + 1)), Fin m → Set (WallGraph n l)}
    (h : X.IsTuple I G W) : X.IsStratified I G W :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- The shape of a tuple has the laws of a datum. -/
theorem IsTuple.isDatumShape {X : StructuredShape n k} {K : Fin n → ℕ}
    {I : ∀ d : Fin n, IntSimplex (K d) l} {G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l)}
    {W : ∀ (i : Fin k) (_ : Fin ((i : ℕ) + 1)), Fin m → Set (WallGraph n l)}
    (h : X.IsTuple I G W) : X.IsDatumShape :=
  h.2.2.2.2.2

/-- The truncations of a shape with the laws of a datum have these laws. -/
theorem IsDatumShape.truncate {X : StructuredShape n k} (h : X.IsDatumShape) {i : ℕ}
    (hi : i ≤ k) : (X.truncate i hi).IsDatumShape :=
  ⟨hi.trans h.1, fun d α => h.2.1 (d.castLE hi) α, fun d => h.2.2 (d.castLE hi)⟩

/-- For a shape with the laws of a datum the tuples are the stratified ones. -/
theorem IsStratified.isTuple {X : StructuredShape n k} {K : Fin n → ℕ}
    {I : ∀ d : Fin n, IntSimplex (K d) l} {G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l)}
    {W : ∀ (i : Fin k) (_ : Fin ((i : ℕ) + 1)), Fin m → Set (WallGraph n l)}
    (h : X.IsStratified I G W) (hX : X.IsDatumShape) : X.IsTuple I G W :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, hX⟩

/-- For a shape of length `k + 1`: the graphs of a bordism of length `k` moved off the new
hyperplane to radial coordinate `1`, with empty new stratum. -/
def shiftGraphs (X : StructuredShape n (k + 1))
    (G : ∀ j : Fin (k + 1), Fin m → Set ((X.truncate k (Nat.le_succ k)).Graph j l)) :
    ∀ j : Fin (k + 2), Fin m → Set (X.Graph j l) :=
  Fin.lastCases (fun _ => ∅) fun j β => GraphInf.shift 1 '' G j β

/-- For length `k + 1`: the identifications of the walls of length `k` moved off the new
hyperplane, that of the new wall being empty. -/
def shiftWalls (W : ∀ (i : Fin k) (_ : Fin ((i : ℕ) + 1)), Fin m → Set (WallGraph n l)) :
    ∀ (i : Fin (k + 1)) (_ : Fin ((i : ℕ) + 1)), Fin m → Set (WallGraph n l) :=
  Fin.lastCases (fun _ _ => ∅) fun i j β => WallGraph.shift '' W i j β

/-- The product with the cones commutes with restriction along maps of extended simplices. -/
theorem coneGraph_preimage (f : Fin (l' + 1) → Fin (l + 1)) (i : Fin k) (j : Fin ((i : ℕ) + 1))
    (G : Set (X.Graph i.succ l)) (W : Set (WallGraph n l)) :
    X.coneGraph i j (GraphInf.map f ⁻¹' G) (WallGraph.map f ⁻¹' W) =
      GraphInf.map f ⁻¹' X.coneGraph i j G W := by
  ext z
  constructor
  · rintro ⟨zS, hS, zE, hE, p, hp, a, b, ha, hv, h1, h2, h3⟩
    exact ⟨GraphInf.map f zS, hS, zE, hE, p, hp, a, b, ha, hv, congrArg (TotalInf.map f) h1, h2,
      h3⟩
  · rintro ⟨zS, hS, zE, hE, p, hp, a, b, ha, hv, h1, h2, h3⟩
    have hx : z.1.1.1 = Pi.single (radialCoord k i) a + p.1 :=
      congrArg (fun y : TotalInf n l => y.1) h1
    have ht : (z.1.1.2.1, ExtSimplex.map f z.1.1.2.2) = zS.1.1.2 :=
      congrArg (fun y : TotalInf n l => y.2) h1
    have e : GraphInf.map f (((zS.1.1.1, z.1.1.2), zS.1.2), zS.2) = zS :=
      Prod.ext (Prod.ext (Prod.ext rfl ht) rfl) rfl
    refine ⟨(((zS.1.1.1, z.1.1.2), zS.1.2), zS.2), ?_, zE, hE, p, ?_, a, b, ha, hv,
      Prod.ext hx rfl, h2, h3⟩
    · exact e.symm ▸ hS
    · have e' : WallGraph.map f ((((zS.1.1.1, z.1.1.2), zS.1.2), zE.1.1), p) =
          ((zS.1, zE.1.1), p) :=
        Prod.ext (Prod.ext (Prod.ext (Prod.ext rfl ht) rfl) rfl) rfl
      show WallGraph.map f _ ∈ W
      rw [e']
      exact hp

/-- The product with the cones commutes with cutting down in the times and the parameter. -/
theorem coneGraph_inter (B : Set ((Fin n → ℝ) × ExtSimplex l)) (i : Fin k)
    (j : Fin ((i : ℕ) + 1)) (G : Set (X.Graph i.succ l)) (W : Set (WallGraph n l)) :
    X.coneGraph i j (G ∩ {z | z.1.1.2 ∈ B}) (W ∩ {w | w.1.1.1.2 ∈ B}) =
      X.coneGraph i j G W ∩ {z | z.1.1.2 ∈ B} := by
  ext z
  constructor
  · rintro ⟨zS, ⟨hS, hB⟩, zE, hE, p, ⟨hp, -⟩, a, b, ha, hv, h1, h⟩
    refine ⟨⟨zS, hS, zE, hE, p, hp, a, b, ha, hv, h1, h⟩, ?_⟩
    have ht : z.1.1.2 = zS.1.1.2 := by rw [h1]
    show z.1.1.2 ∈ B
    rw [ht]
    exact hB
  · rintro ⟨⟨zS, hS, zE, hE, p, hp, a, b, ha, hv, h1, h⟩, hB⟩
    have hB' : zS.1.1.2 ∈ B := by
      have ht : z.1.1.2 = zS.1.1.2 := by rw [h1]
      rw [← ht]
      exact hB
    exact ⟨zS, ⟨hS, hB'⟩, zE, hE, p, ⟨hp, hB'⟩, a, b, ha, hv, h1, h⟩

/-- An `l`-simplex of level `K` of the `m`-tuples of disjoint bordisms of shape `X`: intervals,
the graphs of the strata and those of the identifications of the walls. -/
def Tuple (m : ℕ) (K : Fin n → ℕ) (l : ℕ) : Type :=
  {p : (∀ d : Fin n, IntSimplex (K d) l) × (∀ j : Fin (k + 1), Fin m → Set (X.Graph j l)) ×
      (∀ (i : Fin k) (_ : Fin ((i : ℕ) + 1)), Fin m → Set (WallGraph n l)) //
    X.IsTuple p.1 p.2.1 p.2.2}

namespace Tuple

variable {X} {K K' : Fin n → ℕ}

/-- The intervals of a tuple. -/
abbrev intervals (p : X.Tuple m K l) : ∀ d : Fin n, IntSimplex (K d) l := p.1.1

/-- The graph of a stratum of a tuple. -/
abbrev strata (p : X.Tuple m K l) : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l) := p.1.2.1

/-- The graphs of the identifications of the walls of a tuple. -/
abbrev walls (p : X.Tuple m K l) :
    ∀ (i : Fin k) (_ : Fin ((i : ℕ) + 1)), Fin m → Set (WallGraph n l) :=
  p.1.2.2

/-- The graphs of a tuple lie over the box of its intervals. -/
theorem subset_box (p : X.Tuple m K l) (j : Fin (k + 1)) (β : Fin m) :
    p.strata j β ⊆ {z | z.1.1.2 ∈ boxFamily p.intervals} :=
  (p.2.1 j).subset_box β

/-- The identifications of the walls of a tuple lie over the box of its intervals. -/
theorem walls_subset_box (p : X.Tuple m K l) (i : Fin k) (j : Fin ((i : ℕ) + 1)) (β : Fin m) :
    p.walls i j β ⊆ {w | w.1.1.1.2 ∈ boxFamily p.intervals} := by
  obtain ⟨ι, hW, -⟩ := p.2.2.2.1 i j β
  intro w hw
  change w ∈ p.1.2.2 i j β at hw
  rw [hW] at hw
  obtain ⟨q, ⟨zS, hS, zE, -, -, rfl⟩, rfl⟩ := hw
  exact p.subset_box i.succ β hS

/-- The preimages of the graphs of a tuple under a map of extended simplices form a tuple. -/
theorem spatial_property (f : Fin (l' + 1) → Fin (l + 1)) (p : X.Tuple m K l) :
    X.IsTuple (fun d => (p.intervals d).spatial f) (fun j β => GraphInf.map f ⁻¹' p.strata j β)
      fun i j β => WallGraph.map f ⁻¹' p.walls i j β := by
  have hcont : Continuous fun q : (Fin n → ℝ) × ExtSimplex l' => (q.1, ExtSimplex.map f q.2) :=
    continuous_fst.prodMk ((ExtSimplex.continuous_map f).comp continuous_snd)
  refine ⟨fun j => (p.2.1 j).spatial f, fun j β z hz => p.2.2.1 j β _ hz, fun i j β => ?_,
    fun i j β => ?_, fun i i' j β => ?_, p.2.isDatumShape⟩
  · have e : mapSource f ⁻¹' X.wallDomain i j (p.strata i.succ β) =
        X.wallDomain i j (GraphInf.map f ⁻¹' p.strata i.succ β) := by
      ext q
      constructor
      · rintro ⟨zS, hS, zE, hE, hx, hq⟩
        have e1 : GraphInf.map f (q.1, zS.2) = zS :=
          Prod.ext (congrArg (fun x => x.1) hq :) rfl
        exact ⟨(q.1, zS.2), e1.symm ▸ hS, zE, hE, hx,
          Prod.ext rfl (congrArg Prod.snd hq :)⟩
      · rintro ⟨zS, hS, zE, hE, hx, rfl⟩
        exact ⟨GraphInf.map f zS, hS, zE, hE, hx, rfl⟩
    exact e ▸ (p.2.2.2.1 i j β).spatial f
  · obtain ⟨ε, hc, hpos, hε⟩ := p.2.2.2.2.1 i j β
    refine ⟨fun q => ε (q.1, ExtSimplex.map f q.2), hc.comp hcont.continuousOn fun q hq => hq,
      fun q hq => hpos _ hq, fun z hz => ?_⟩
    rw [X.coneGraph_preimage]
    exact hε (GraphInf.map f z) hz
  · obtain ⟨ε, hc, hpos, hε⟩ := p.2.2.2.2.2.1 i i' j β
    refine ⟨fun q => ε (q.1, ExtSimplex.map f q.2), hc.comp hcont.continuousOn fun q hq => hq,
      fun q hq => hpos _ hq,
      fun zS hS eS heS y e' q q' a a' b b' ha ha1 ha' ha'1 hv hy hq hq' => ?_⟩
    exact hε (GraphInf.map f zS) hS eS heS y e' q q' a a' b b' ha ha1 ha' ha'1 hv hy hq hq'

/-- The spatial structure map. -/
def spatial (f : Fin (l' + 1) → Fin (l + 1)) (p : X.Tuple m K l) : X.Tuple m K l' :=
  ⟨(fun d => (p.intervals d).spatial f, fun j β => GraphInf.map f ⁻¹' p.strata j β,
    fun i j β => WallGraph.map f ⁻¹' p.walls i j β), spatial_property f p⟩

/-- The parts of the graphs of a tuple over selected intervals form a tuple. -/
theorem reindex_property (g : ∀ d : Fin n, Fin (K' d + 1) →o Fin (K d + 1))
    (p : X.Tuple m K l) :
    X.IsTuple (fun d => (p.intervals d).reindex (g d))
      (fun j β => p.strata j β ∩
        {z | z.1.1.2 ∈ boxFamily fun d => (p.intervals d).reindex (g d)})
      fun i j β => p.walls i j β ∩
        {w | w.1.1.1.2 ∈ boxFamily fun d => (p.intervals d).reindex (g d)} := by
  refine ⟨fun j => (p.2.1 j).reindex g, fun j β z hz => p.2.2.1 j β z hz.1, fun i j β => ?_,
    fun i j β => ?_, fun i i' j β => ?_, p.2.isDatumShape⟩
  · have e : X.wallDomain i j (p.strata i.succ β) ∩
        {q | q.1.1.2 ∈ boxFamily fun d => (p.intervals d).reindex (g d)} =
        X.wallDomain i j (p.strata i.succ β ∩
          {z | z.1.1.2 ∈ boxFamily fun d => (p.intervals d).reindex (g d)}) := by
      ext q
      constructor
      · rintro ⟨⟨zS, hS, zE, hE, hx, rfl⟩, hB⟩
        exact ⟨zS, ⟨hS, hB⟩, zE, hE, hx, rfl⟩
      · rintro ⟨zS, ⟨hS, hB⟩, zE, hE, hx, rfl⟩
        exact ⟨⟨zS, hS, zE, hE, hx, rfl⟩, hB⟩
    exact e ▸ (p.2.2.2.1 i j β).inter _
  · obtain ⟨ε, hc, hpos, hε⟩ := p.2.2.2.2.1 i j β
    refine ⟨ε, hc.mono (boxFamily_reindex_subset p.1.1 g),
      fun q hq => hpos q (boxFamily_reindex_subset p.1.1 g hq), fun z hz => ?_⟩
    rw [X.coneGraph_inter]
    exact and_congr_left fun _ => hε z hz
  · obtain ⟨ε, hc, hpos, hε⟩ := p.2.2.2.2.2.1 i i' j β
    exact ⟨ε, hc.mono (boxFamily_reindex_subset p.1.1 g),
      fun q hq => hpos q (boxFamily_reindex_subset p.1.1 g hq),
      fun zS hS eS heS y e' q q' a a' b b' ha ha1 ha' ha'1 hv hy hq hq' =>
        ⟨hε zS hS.1 eS heS y e' q q' a a' b b' ha ha1 ha' ha'1 hv hy.1 hq.1 hq', hS.2⟩⟩

/-- The simplicial structure map. -/
def reindex (g : ∀ d : Fin n, Fin (K' d + 1) →o Fin (K d + 1)) (p : X.Tuple m K l) :
    X.Tuple m K' l :=
  ⟨(fun d => (p.intervals d).reindex (g d),
      fun j β => p.strata j β ∩
        {z | z.1.1.2 ∈ boxFamily fun d => (p.intervals d).reindex (g d)},
      fun i j β => p.walls i j β ∩
        {w | w.1.1.1.2 ∈ boxFamily fun d => (p.intervals d).reindex (g d)}),
    reindex_property g p⟩

/-- The places of a wall graph and of a point of the stratum under it are the same. -/
theorem eq_of_mem_walls (p : X.Tuple m K l) {i : Fin k} {j : Fin ((i : ℕ) + 1)} {β β' : Fin m}
    {zS : X.Graph i.succ l} (hS : zS ∈ p.strata i.succ β) {w : WallGraph n l}
    (hw : w ∈ p.walls i j β') (h : w.1.1.1 = zS.1.1) : β' = β := by
  obtain ⟨ι, hW, -⟩ := p.2.2.2.1 i j β'
  change w ∈ p.1.2.2 i j β' at hw
  rw [hW] at hw
  obtain ⟨q, ⟨zS', hS', zE, -, -, rfl⟩, rfl⟩ := hw
  obtain ⟨U, -, hU, hu⟩ := (p.2.1 i.succ).exists_isOpen β hS
  have h' : zS'.1.1 = zS.1.1 := h
  exact hu β' zS' hS' (h'.symm ▸ hU)

/-- The unions of the graphs of a tuple over the fibres of a pointed map form a tuple. -/
theorem gamma_property (f : Fin (m + 1) → Fin (m' + 1)) (p : X.Tuple m K l) :
    X.IsTuple p.intervals (fun j b => ⋃ β : Fin m, ⋃ (_ : f β.succ = b.succ), p.strata j β)
      fun i j b => ⋃ β : Fin m, ⋃ (_ : f β.succ = b.succ), p.walls i j β := by
  refine ⟨fun j => (p.2.1 j).gamma f, fun j b z hz => ?_, fun i j b => ?_, fun i j b => ?_,
    fun i i' j b => ?_, p.2.isDatumShape⟩
  · obtain ⟨β, hβ⟩ := Set.mem_iUnion.1 hz
    obtain ⟨-, hz'⟩ := Set.mem_iUnion.1 hβ
    exact p.2.2.1 j β z hz'
  · have h := IsWallMap.iUnion
      (fun β : {β : Fin m // f β.succ = b.succ} => X.wallDomain i j (p.strata i.succ β.1))
      (fun β => p.walls i j β.1) (fun β => p.2.2.2.1 i j β.1) fun β q hq => by
        obtain ⟨zS, hS, zE, -, -, rfl⟩ := hq
        obtain ⟨U, hU, hzU, hu⟩ := (p.2.1 i.succ).exists_isOpen β.1 hS
        refine ⟨U, hU, hzU, fun β' q' hq' hU' => ?_⟩
        obtain ⟨zS', hS', zE', -, -, rfl⟩ := hq'
        exact Subtype.ext (hu β'.1 zS' hS' hU')
    have e : X.wallDomain i j (⋃ β : Fin m, ⋃ (_ : f β.succ = b.succ), p.strata i.succ β) =
        ⋃ β : {β : Fin m // f β.succ = b.succ}, X.wallDomain i j (p.strata i.succ β.1) := by
      ext q
      simp only [wallDomain, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun ⟨zS, ⟨β, hf, hS⟩, h⟩ => ⟨⟨β, hf⟩, zS, hS, h⟩,
        fun ⟨β, zS, hS, h⟩ => ⟨zS, ⟨β.1, β.2, hS⟩, h⟩⟩
    rw [e]
    convert h using 1
    ext w
    simp only [Set.mem_iUnion, Subtype.exists]
  · choose ε hc hpos hε using p.2.2.2.2.1 i j
    refine ⟨fun q => Finset.univ.inf' Finset.univ_nonempty fun o : Option (Fin m) =>
        o.elim 1 fun β => ε β q, ?_, fun q hq => ?_, fun z hz => ?_⟩
    · refine ContinuousOn.finset_inf'_apply _ fun o _ => ?_
      cases o with
      | none => exact continuousOn_const
      | some β => exact hc β
    · refine (Finset.lt_inf'_iff _).2 fun o _ => ?_
      cases o with
      | none => exact one_pos
      | some β => exact hpos β q hq
    · have hlt : ∀ β, z.1.1.1 (radialCoord k i) < ε β z.1.1.2 := fun β =>
        hz.trans_le (Finset.inf'_le (fun o : Option (Fin m) => o.elim 1 fun β => ε β z.1.1.2)
          (Finset.mem_univ (some β)))
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨β, hf, hz'⟩
        obtain ⟨zS, hS, zE, hE, q, hq, h⟩ := (hε β z (hlt β)).1 hz'
        exact ⟨zS, Set.mem_iUnion₂.2 ⟨β, hf, hS⟩, zE, hE, q,
          Set.mem_iUnion₂.2 ⟨β, hf, hq⟩, h⟩
      · rintro ⟨zS, hS, zE, hE, q, hq, h⟩
        obtain ⟨β, hf, hS⟩ := Set.mem_iUnion₂.1 hS
        obtain ⟨β', -, hq⟩ := Set.mem_iUnion₂.1 hq
        obtain rfl := p.eq_of_mem_walls hS hq rfl
        exact ⟨_, hf, (hε _ z (hlt _)).2 ⟨zS, hS, zE, hE, q, hq, h⟩⟩
  · choose ε hc hpos hε using p.2.2.2.2.2.1 i i' j
    choose δ hδc hδpos hδ using p.2.2.2.2.1 i i'.succ
    refine ⟨fun q => Finset.univ.inf' Finset.univ_nonempty fun o : Option (Fin m) =>
        o.elim 1 fun β => min (ε β q) (δ β q), ?_, fun q hq => ?_, ?_⟩
    · refine ContinuousOn.finset_inf'_apply _ fun o _ => ?_
      cases o with
      | none => exact continuousOn_const
      | some β => exact (hc β).inf (hδc β)
    · refine (Finset.lt_inf'_iff _).2 fun o _ => ?_
      cases o with
      | none => exact one_pos
      | some β => exact lt_min (hpos β q hq) (hδpos β q hq)
    intro zS hS eS heS y e' q q' a a' b' b'' ha ha1 ha' ha'1 hv hy hq hq'
    obtain ⟨β, hf, hS⟩ := Set.mem_iUnion₂.1 hS
    obtain ⟨β', -, hy⟩ := Set.mem_iUnion₂.1 hy
    obtain rfl := p.eq_of_mem_walls hS hy rfl
    have hle : ∀ r, r < Finset.univ.inf' Finset.univ_nonempty (fun o : Option (Fin m) =>
        o.elim 1 fun β => min (ε β zS.1.1.2) (δ β zS.1.1.2)) →
        r < min (ε β' zS.1.1.2) (δ β' zS.1.1.2) := fun r hr =>
      hr.trans_le (Finset.inf'_le (fun o : Option (Fin m) =>
        o.elim 1 fun β => min (ε β zS.1.1.2) (δ β zS.1.1.2)) (Finset.mem_univ (some β')))
    have hy0 : y.1 (radialCoord k i) = 0 := by
      obtain ⟨ι, hW, -, -, hproj, -⟩ := p.2.2.2.1 i i'.succ β'
      have hy' : ((zS.1, eS.1.1), y) ∈ p.1.2.2 i i'.succ β' := hy
      rw [hW] at hy'
      obtain ⟨s, hs, he⟩ := hy'
      have h1 : ι s = y := congrArg Prod.snd he
      exact h1 ▸ (hproj s hs).2.2.1
    let zy : X.Graph (i'.succ.castLE (Nat.succ_le_succ i.isLt.le)) l :=
      (((Pi.single (radialCoord k i) a + y.1, zS.1.1.2),
        (Pi.single (radialCoord k i) b' + y.2, zS.1.2.2)), eS.2)
    have hzy : zy ∈ p.strata (i'.succ.castLE (Nat.succ_le_succ i.isLt.le)) β' := by
      refine (hδ β' zy ?_).2 ⟨zS, hS, eS, heS, y, hy, a, b', ha, hv, rfl, rfl, rfl⟩
      show (Pi.single (radialCoord k i) a : ℕ → ℝ) (radialCoord k i) + y.1 (radialCoord k i) <
        δ β' zS.1.1.2
      rw [Pi.single_eq_same, hy0, add_zero]
      exact (hle a ha1).trans_le (min_le_right _ _)
    obtain ⟨β'', -, hq⟩ := Set.mem_iUnion₂.1 hq
    obtain rfl := p.eq_of_mem_walls (i := i'.castLE i.isLt.le) (zS := zy) hzy hq rfl
    exact Set.mem_iUnion₂.2 ⟨_, hf, hε _ zS hS eS heS y e' q q' a a' b' b'' ha
      ((hle a ha1).trans_le (min_le_left _ _)) ha' ((hle a' ha'1).trans_le (min_le_left _ _))
      hv hy hq hq'⟩

/-- The action of a pointed map: unions over its fibres, stratum by stratum and wall by wall. -/
def gamma (f : Fin (m + 1) → Fin (m' + 1)) (p : X.Tuple m K l) : X.Tuple m' K l :=
  ⟨(p.intervals, fun j b => ⋃ β : Fin m, ⋃ (_ : f β.succ = b.succ), p.strata j β,
    fun i j b => ⋃ β : Fin m, ⋃ (_ : f β.succ = b.succ), p.walls i j β), gamma_property f p⟩

/-- Two tuples with the same intervals, strata and walls are equal. -/
theorem ext {p q : X.Tuple m K l} (hI : p.intervals = q.intervals)
    (hG : ∀ j β, p.strata j β = q.strata j β) (hW : ∀ i j β, p.walls i j β = q.walls i j β) :
    p = q :=
  Subtype.ext (Prod.ext hI (Prod.ext (funext fun j => funext fun β => hG j β)
    (funext fun i => funext fun j => funext fun β => hW i j β)))

/-- The spatial structure map of the identity is the identity. -/
theorem spatial_id (p : X.Tuple m K l) : p.spatial id = p := by
  refine Tuple.ext (funext fun d => IntSimplex.spatial_id (p.1.1 d)) (fun j β => ?_) fun i j β => ?_
  · ext z
    change GraphInf.map id z ∈ p.strata j β ↔ z ∈ p.strata j β
    rw [GraphInf.map_id]
  · ext w
    change WallGraph.map id w ∈ p.walls i j β ↔ w ∈ p.walls i j β
    rw [WallGraph.map_id]

/-- The spatial structure map of a composite is the composite. -/
theorem spatial_comp {l'' : ℕ} (f : Fin (l' + 1) → Fin (l + 1))
    (g : Fin (l + 1) → Fin (l'' + 1)) (p : X.Tuple m K l'') :
    p.spatial (g ∘ f) = (p.spatial g).spatial f := by
  refine Tuple.ext (funext fun d => IntSimplex.spatial_comp f g (p.1.1 d)) (fun j β => ?_)
    fun i j β => ?_
  · ext z
    change GraphInf.map (g ∘ f) z ∈ p.strata j β ↔
      GraphInf.map g (GraphInf.map f z) ∈ p.strata j β
    rw [GraphInf.map_comp]
  · ext w
    change WallGraph.map (g ∘ f) w ∈ p.walls i j β ↔
      WallGraph.map g (WallGraph.map f w) ∈ p.walls i j β
    rw [WallGraph.map_comp]

/-- Selecting all intervals changes nothing. -/
theorem reindex_id (p : X.Tuple m K l) : p.reindex (fun _ => OrderHom.id) = p :=
  Tuple.ext rfl (fun j β => Set.inter_eq_left.2 (p.subset_box j β))
    fun i j β => Set.inter_eq_left.2 (p.walls_subset_box i j β)

/-- Selecting intervals in two steps is selecting along the composite. -/
theorem reindex_comp {K'' : Fin n → ℕ} (g : ∀ d : Fin n, Fin (K' d + 1) →o Fin (K d + 1))
    (h : ∀ d : Fin n, Fin (K'' d + 1) →o Fin (K' d + 1)) (p : X.Tuple m K l) :
    (p.reindex g).reindex h = p.reindex fun d => (g d).comp (h d) := by
  have key := boxFamily_reindex_subset (fun d => (p.intervals d).reindex (g d)) h
  refine Tuple.ext rfl (fun j β => ?_) fun i j β => ?_ <;>
  · ext z
    exact ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz => ⟨⟨hz.1, key hz.2⟩, hz.2⟩⟩

/-- The spatial and the simplicial structure maps commute. -/
theorem spatial_reindex (f : Fin (l' + 1) → Fin (l + 1))
    (g : ∀ d : Fin n, Fin (K' d + 1) →o Fin (K d + 1)) (p : X.Tuple m K l) :
    (p.reindex g).spatial f = (p.spatial f).reindex g :=
  Tuple.ext rfl (fun _ _ => rfl) fun _ _ _ => rfl

/-- The identity of `⟨m⟩` acts as the identity. -/
theorem gamma_id (p : X.Tuple m K l) : p.gamma id = p := by
  refine Tuple.ext rfl (fun j b => ?_) fun i j b => ?_ <;>
  · ext z
    simp only [gamma, strata, walls, id, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨β, hβ, hz⟩ => Fin.succ_injective _ hβ ▸ hz, fun hz => ⟨b, rfl, hz⟩⟩

/-- The action of pointed maps is compatible with composition. -/
theorem gamma_comp {m'' : ℕ} (f : Fin (m + 1) → Fin (m' + 1)) (g : Fin (m' + 1) → Fin (m'' + 1))
    (hg : g 0 = 0) (p : X.Tuple m K l) : p.gamma (g ∘ f) = (p.gamma f).gamma g := by
  refine Tuple.ext rfl (fun j b => ?_) fun i j b => ?_ <;>
  · ext z
    simp only [gamma, strata, walls, Function.comp_apply, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨β, hβ, hz⟩
      have hne : f β.succ ≠ 0 := by
        intro h0
        rw [h0, hg] at hβ
        exact (Fin.succ_ne_zero b).symm hβ
      obtain ⟨β', hβ'⟩ := Fin.exists_succ_eq.2 hne
      exact ⟨β', by rw [hβ']; exact hβ, β, hβ'.symm, hz⟩
    · rintro ⟨β', hβ', β, hβ, hz⟩
      exact ⟨β, by rw [hβ]; exact hβ', hz⟩

/-- The action of pointed maps commutes with the spatial structure maps. -/
theorem gamma_spatial (f : Fin (m + 1) → Fin (m' + 1)) (e : Fin (l' + 1) → Fin (l + 1))
    (p : X.Tuple m K l) : (p.spatial e).gamma f = (p.gamma f).spatial e := by
  refine Tuple.ext rfl (fun j b => ?_) fun i j b => ?_ <;>
  · ext z
    simp only [gamma, spatial, strata, walls, Set.mem_iUnion, Set.mem_preimage]

/-- The action of pointed maps commutes with the simplicial structure maps. -/
theorem gamma_reindex (f : Fin (m + 1) → Fin (m' + 1))
    (g : ∀ d : Fin n, Fin (K' d + 1) →o Fin (K d + 1)) (p : X.Tuple m K l) :
    (p.reindex g).gamma f = (p.gamma f).reindex g := by
  refine Tuple.ext rfl (fun j b => ?_) fun i j b => ?_ <;>
  · ext z
    simp only [gamma, reindex, strata, walls, Set.mem_iUnion, Set.mem_inter_iff, exists_and_right]

end Tuple

/-- The `n`-uple simplicial space of `m`-tuples of disjoint bordisms of shape `X`. -/
def tuples (m : ℕ) : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj K :=
    { obj := fun L => X.Tuple m (fun d => (K.unop d).len) L.unop.len
      map := fun f => TypeCat.ofHom (Tuple.spatial f.unop.toOrderHom)
      map_id := fun L => by
        ext p : 3
        exact Tuple.spatial_id p
      map_comp := fun f g => by
        ext p : 3
        exact Tuple.spatial_comp g.unop.toOrderHom f.unop.toOrderHom p }
  map g :=
    { app := fun L => TypeCat.ofHom (Tuple.reindex fun d => (g.unop d).toOrderHom)
      naturality := fun L L' f => by
        ext p : 3
        exact (Tuple.spatial_reindex f.unop.toOrderHom (fun d => (g.unop d).toOrderHom) p).symm }
  map_id K := by
    ext L p : 4
    exact Tuple.reindex_id p
  map_comp g h := by
    ext L p : 4
    exact (Tuple.reindex_comp (fun d => (g.unop d).toOrderHom)
      (fun d => (h.unop d).toOrderHom) p).symm

/-- The `Γ`-object in `n`-uple simplicial spaces of bordisms with singularities of shape `X`: its
value at `⟨m⟩` consists of the `m`-tuples of disjoint bordisms, and a pointed map acts by unions
over its fibres. -/
def bord : HigherCat.SegalGamma ⥤ (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj m := X.tuples m
  map f :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom (Tuple.gamma f.hom.toFun)
          naturality := fun L L' e => by
            ext p : 3
            exact Tuple.gamma_spatial f.hom.toFun e.unop.toOrderHom p }
      naturality := fun K K' g => by
        ext L p : 4
        exact Tuple.gamma_reindex f.hom.toFun (fun d => (g.unop d).toOrderHom) p }
  map_id m := by
    ext K L p : 6
    exact Tuple.gamma_id p
  map_comp f g := by
    ext K L p : 6
    exact Tuple.gamma_comp f.hom.toFun g.hom.toFun g.hom.map_point p

end StructuredShape

end CobordismSingularities
