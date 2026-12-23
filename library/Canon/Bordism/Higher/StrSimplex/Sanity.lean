import Canon.Bordism.Higher.StrSimplex
import Canon.Bordism.Higher.FramedPoint
import Canon.Lemmas.Bordism.Higher.GaussStructure
import Canon.Lemmas.Bordism.Higher.OrientedGaussStructure
import Canon.Lemmas.Bordism.Higher.StrBox
import Canon.Lemmas.Bordism.Higher.StrBundle
import Canon.Lemmas.Bordism.Higher.TautologicalBundle

/-!
# Tests for simplices of embedded bordisms with a tangential structure

Examples: the open unit interval with the framing given by its coordinate, a framed
one-dimensional bordism; the open unit square framed by its two coordinates; every family of
boxes, framed by the coordinates; the family of boxes with the structure, over the base `ℝ^d`,
given by the position of a point and the coordinates of a vector; the empty family, for any
vector bundle; every family of embedded bordisms, with its Gauss structure for the tautological
bundle over the Grassmannian of `n`-planes of `ℝ^(r+d)`, a finite stage of the classifying space
of the orthogonal group, for which a structure asks nothing of the bordisms: the Gauss map with
the identity of the tangent planes, the only such structure whose isomorphisms are the identity;
it is constant for a family of boxes;
the orientations of a family of embedded bordisms, the structures for the tautological bundle
over the oriented Grassmannian, a finite stage of the classifying space of the rotation group: a
family of boxes has two of them, opposite to each other, and the two orientations of the unit
interval are different structures.
Properties: the fibres of the bundle over the image of a structured simplex have the dimension
of the bordisms, so that an interval has no structure for a bundle of rank two, and the bundle
of a structured simplex that is not empty has the rank of the bordisms; the map to a discrete
base is locally constant, and a map that jumps along the simplex is not the map of a structure;
the structure is determined by the map of total spaces; the opposite framing of the interval is
another structure; a framing of the interval cannot change sign from one point to another, since
it is continuous; the inverse of a structure is continuous, and the map from the vertical
tangent bundle to the product of the family and of the total space of the bundle is a
topological embedding with the pullback of the bundle as its range; a structure for the
tautological bundle over the oriented Grassmannian whose isomorphisms are the identity is a
continuous orientation of the vertical tangent planes and is determined by it, every continuous
orientation gives one, two orientations agree on a set that is open and closed, and on a
connected family an orientation is determined by its value at one point.
-/

namespace HigherBord

namespace StrSimplexSanity

open Bundle

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-! ### Examples -/

/-- The open unit interval, embedded in `ℝ^0 × ℝ^1`, with the framing given by its coordinate:
a framed one-dimensional bordism over the interval `[0, 1]`. -/
noncomputable def framedInterval :
    StrSimplex (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
      0 1 1 (fun _ => 0) 0 :=
  StrSimplex.box (fun _ => IntSimplex.unitFamily 0 0) PUnit.unit
    (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm

/-- The points of the framed interval are those with coordinate strictly between `0` and `1`. -/
theorem mem_framedInterval_iff (x : Total 0 1 0) :
    x ∈ framedInterval.M ↔ 0 < x.2.1 0 ∧ x.2.1 0 < 1 := by
  change (∀ i : Fin 1, (0 : ℝ) < x.2.1 i ∧ x.2.1 i < 1) ↔ _
  constructor
  · intro h
    exact h 0
  · intro h i
    rw [Subsingleton.elim i 0]
    exact h

/-- Every vector is vertical at a point of the framed interval, and the framing sends a vector to
its coordinate. -/
theorem framedInterval_triv_apply (x : framedInterval.M) (v : verticalSpace framedInterval.M x) :
    framedInterval.triv x v = WithLp.toLp 2 v.1.2 :=
  rfl

/-- The map of total spaces of the framed interval sends a tangent vector to its coordinate, with
the sign and the length that it has. -/
theorem snd_total_framedInterval (q : verticalBundle framedInterval.M) :
    (framedInterval.total q).snd 0 = q.1.2.2 0 :=
  rfl

/-- The open unit square, embedded in `ℝ^0 × ℝ^2`, with the framing given by its two
coordinates: a framed two-dimensional bordism over the interval `[0, 1]` in both directions. -/
noncomputable def framedSquare :
    StrSimplex (EuclideanSpace ℝ (Fin 2)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))
      0 2 2 (fun _ => 0) 0 :=
  StrSimplex.box (fun _ => IntSimplex.unitFamily 0 0) PUnit.unit
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm

/-- The points of the framed square are those with both coordinates strictly between `0` and
`1`. -/
theorem mem_framedSquare_iff (x : Total 0 2 0) :
    x ∈ framedSquare.M ↔ ∀ i : Fin 2, 0 < x.2.1 i ∧ x.2.1 i < 1 :=
  Iff.rfl

/-- The tangent space of the framed square at each of its points is the whole plane. -/
theorem verticalSpace_framedSquare (x : framedSquare.M) : verticalSpace framedSquare.M x = ⊤ :=
  verticalSpace_box _ x.1 x.2

/-- The framing of the square sends a tangent vector to its two coordinates. -/
theorem framedSquare_triv_apply (x : framedSquare.M) (v : verticalSpace framedSquare.M x) :
    framedSquare.triv x v = WithLp.toLp 2 v.1.2 :=
  rfl

/-- The family of boxes spanned by intervals `I`, with the structure for the trivial bundle with
fibre `ℝ^d` over the base `ℝ^d` given by the position of a point in the box and by the
coordinates of a tangent vector. -/
noncomputable def positionedBox (I : ∀ i : Fin d, IntSimplex (k i) l) :
    StrSimplex (EuclideanSpace ℝ (Fin d))
      (Bundle.Trivial (Fin d → ℝ) (EuclideanSpace ℝ (Fin d))) 0 d d k l :=
  StrSimplex.ofContinuous (PBordSimplex.box I) (fun x => x.1.2.1)
    (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
    (fun x => (LinearEquiv.ofTop _ (verticalSpace_box I x.1 x.2)).trans
      (LinearEquiv.uniqueProd.trans (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm))
    (by
      have h1 : Continuous fun p : verticalBundle (PBordSimplex.box I).M => p.1.1.2.1 :=
        continuous_fst.comp (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))
      have h2 : Continuous fun p : verticalBundle (PBordSimplex.box I).M =>
          (WithLp.toLp 2 p.1.2.2 : EuclideanSpace ℝ (Fin d)) :=
        (PiLp.continuous_toLp 2 _).comp
          (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
      exact (Bundle.Trivial.isInducing_toProd (Fin d → ℝ)
        (EuclideanSpace ℝ (Fin d))).continuous_iff.2 (h1.prodMk h2))

/-- The map to the base of the positioned box is the position of the point. -/
theorem positionedBox_base (I : ∀ i : Fin d, IntSimplex (k i) l) (x : (positionedBox I).M) :
    (positionedBox I).base x = x.1.2.1 :=
  rfl

/-- The empty family of bordisms with its only structure, for any vector bundle. -/
noncomputable def emptyStr {X : Type} [TopologicalSpace X] (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    [VectorBundle ℝ F E] (r n : ℕ) (I : ∀ i : Fin d, IntSimplex (k i) l) :
    StrSimplex F E r n d k l :=
  StrSimplex.ofContinuous (PBordSimplex.empty r n I) (fun x => absurd x.2 (Set.notMem_empty _))
    (by
      have : IsEmpty (PBordSimplex.empty r n I).M := ⟨fun x => absurd x.2 (Set.notMem_empty _)⟩
      exact continuous_of_discreteTopology)
    (fun x => absurd x.2 (Set.notMem_empty _))
    (by
      have : IsEmpty (verticalBundle (PBordSimplex.empty r n I).M) :=
        ⟨fun p => absurd p.2.1 (Set.notMem_empty _)⟩
      exact continuous_of_discreteTopology)

/-! ### Properties -/

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- The fibre of the bundle over the image of a point of a structured simplex has the dimension
of the bordisms: it is isomorphic to the vertical tangent space at that point. -/
theorem finrank_fibre_eq (σ : StrSimplex F E r n d k l) (x : σ.M) :
    Module.finrank ℝ (E (σ.base x)) = n :=
  σ.finrank_fibre x

/-- A one-dimensional bordism with a structure for the trivial bundle of rank two is empty: an
interval has no such structure. -/
theorem isEmpty_of_rank_two
    (σ : StrSimplex (EuclideanSpace ℝ (Fin 2)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)))
      r 1 d k l) : IsEmpty σ.M := by
  refine ⟨fun x => ?_⟩
  have h := finrank_fibre_eq σ x
  have h2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have h3 : Module.finrank ℝ (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2)) (σ.base x)) = 2 := h2
  omega

/-- The map to a discrete base is locally constant: each point of the bordisms has a
neighbourhood on which the structure lies over one point of the base. -/
theorem isLocallyConstant_base [DiscreteTopology X] (σ : StrSimplex F E r n d k l) :
    IsLocallyConstant σ.base :=
  (IsLocallyConstant.iff_continuous _).2 σ.continuous_base

/-- The map of the line to the two truth values that jumps at the point `1` is not
continuous. -/
private theorem not_continuous_jump : ¬ Continuous fun t : ℝ => decide (1 - t < 0) := by
  intro hb
  have hc : Continuous fun t : ℝ => if 1 - t < 0 then (0 : ℝ) else 1 := by
    have h2 : Continuous fun b : Bool => if b then (0 : ℝ) else 1 := continuous_of_discreteTopology
    exact (h2.comp hb).congr fun t => if_congr decide_eq_true_iff rfl rfl
  have h1 : ∀ᶠ t in nhds (1 : ℝ), (1 / 2 : ℝ) < if 1 - t < 0 then (0 : ℝ) else 1 := by
    have hpos : (1 / 2 : ℝ) < if 1 - (1 : ℝ) < 0 then (0 : ℝ) else 1 := by norm_num
    exact (hc.tendsto 1).eventually (lt_mem_nhds hpos)
  obtain ⟨t, ht, ht1⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (1 : ℝ) ∈ nhdsWithin (1 : ℝ) (Set.Ioi 1))).exists
  have ht1' : (1 : ℝ) < t := ht1
  rw [if_pos (by linarith)] at ht
  norm_num at ht

/-- A map to the base that jumps is not the map of a structure.  On the family of one-point
bordisms over the extended `1`-simplex, for the trivial bundle of rank zero over the discrete
space of two points, no structured simplex has as its map to the base the map that sends the
points over the part of the simplex where the first coordinate is negative to one point and all
other points to the other. -/
theorem base_ne_jump
    (σ : StrSimplex (EuclideanSpace ℝ (Fin 0)) (Bundle.Trivial Bool (EuclideanSpace ℝ (Fin 0)))
      0 0 0 (fun _ => 0) 1)
    (hσ : σ.toPBordSimplex = PBordSimplex.box (fun i : Fin 0 => i.elim0)) :
    ¬ ∀ x : σ.M, σ.base x = decide (x.1.2.2.1 0 < 0) := by
  intro h
  have hM : ∀ t : ℝ, ((0, 0, ExtSimplex.segment t) : Total 0 0 1) ∈ σ.M := by
    intro t
    rw [hσ]
    exact fun i => i.elim0
  have hs : Continuous fun t : ℝ => (⟨(0, 0, ExtSimplex.segment t), hM t⟩ : σ.M) := by
    refine Continuous.subtype_mk (continuous_const.prodMk (continuous_const.prodMk ?_)) _
    refine Continuous.subtype_mk ?_ _
    exact ExtSimplex.contDiff_segment.continuous
  exact not_continuous_jump ((σ.continuous_base.comp hs).congr fun t => h _)

/-- A structured simplex is determined by its underlying family of bordisms and by the map from
the vertical tangent bundle to the total space of the bundle. -/
theorem eq_of_total_eq {σ τ : StrSimplex F E r n d k l} (h : σ.toPBordSimplex = τ.toPBordSimplex)
    (ht : ∀ (q : Total r d l × ((Fin r → ℝ) × (Fin d → ℝ))) (hq : q ∈ verticalBundle σ.M)
      (hq' : q ∈ verticalBundle τ.M), σ.total ⟨q, hq⟩ = τ.total ⟨q, hq'⟩) : σ = τ :=
  StrSimplex.ext_total h ht

/-- Equal structured simplices have the same map of total spaces. -/
theorem total_eq_of_eq {σ τ : StrSimplex F E r n d k l} (h : σ = τ)
    (q : Total r d l × ((Fin r → ℝ) × (Fin d → ℝ))) (hq : q ∈ verticalBundle σ.M)
    (hq' : q ∈ verticalBundle τ.M) : σ.total ⟨q, hq⟩ = τ.total ⟨q, hq'⟩ := by
  subst h
  rfl

/-- The interval with the opposite framing is another structured simplex with the same
underlying bordism. -/
theorem framedInterval_ne_opposite :
    framedInterval ≠ StrSimplex.box (fun _ => IntSimplex.unitFamily 0 0) PUnit.unit
      ((LinearEquiv.neg ℝ).trans (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm) := by
  intro h
  have hx : ((0, fun _ => 1 / 2, ExtSimplex.vertex 0) : Total 0 1 0) ∈ framedInterval.M := by
    rw [mem_framedInterval_iff]
    norm_num
  have hv : ((0, fun _ => 1) : (Fin 0 → ℝ) × (Fin 1 → ℝ)) ∈
      verticalSpace (Prod.snd ⁻¹' boxFamily (fun _ : Fin 1 => IntSimplex.unitFamily 0 0) :
        Set (Total 0 1 0)) ((0, fun _ => 1 / 2, ExtSimplex.vertex 0) : Total 0 1 0) := by
    rw [verticalSpace_box _ _ hx]
    trivial
  have h1 := total_eq_of_eq h
    (((0, fun _ => 1 / 2, ExtSimplex.vertex 0), (0, fun _ => 1)) :
      Total 0 1 0 × ((Fin 0 → ℝ) × (Fin 1 → ℝ))) ⟨hx, hv⟩ ⟨hx, hv⟩
  have h2 : (WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ)) : EuclideanSpace ℝ (Fin 1)) 0 =
      (WithLp.toLp 2 (-(fun _ : Fin 1 => (1 : ℝ))) : EuclideanSpace ℝ (Fin 1)) 0 :=
    congrArg (fun p : TotalSpace (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) => p.snd 0) h1
  norm_num at h2

/-- A framing of the unit interval cannot change sign along the interval: the trivialisation is
continuous, so the images of the unit tangent vector at two points have the same sign. -/
theorem framing_sign_eq
    (σ : StrSimplex (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
      0 1 1 (fun _ => 0) 0)
    (hσ : σ.toPBordSimplex = PBordSimplex.box (fun _ => IntSimplex.unitFamily 0 0))
    {s s' : ℝ}
    (hq : (((0, fun _ => s, ExtSimplex.vertex 0), (0, fun _ => 1)) :
      Total 0 1 0 × ((Fin 0 → ℝ) × (Fin 1 → ℝ))) ∈ verticalBundle σ.M)
    (hq' : (((0, fun _ => s', ExtSimplex.vertex 0), (0, fun _ => 1)) :
      Total 0 1 0 × ((Fin 0 → ℝ) × (Fin 1 → ℝ))) ∈ verticalBundle σ.M) :
    0 < (σ.total ⟨_, hq⟩).snd 0 * (σ.total ⟨_, hq'⟩).snd 0 := by
  have hM : σ.M = framedInterval.M := by rw [hσ]; rfl
  have hIoo : ∀ {u : ℝ}, ((0, fun _ => u, ExtSimplex.vertex 0) : Total 0 1 0) ∈ σ.M ↔
      u ∈ Set.Ioo (0 : ℝ) 1 := by
    intro u
    rw [hM, mem_framedInterval_iff]
    rfl
  have hmem : ∀ u ∈ Set.Ioo (0 : ℝ) 1, (((0, fun _ => u, ExtSimplex.vertex 0), (0, fun _ => 1)) :
      Total 0 1 0 × ((Fin 0 → ℝ) × (Fin 1 → ℝ))) ∈ verticalBundle σ.M := by
    intro u hu
    have hx := hIoo.2 hu
    refine ⟨hx, ?_⟩
    have hx' : ((0, fun _ => u, ExtSimplex.vertex 0) : Total 0 1 0).2 ∈
        boxFamily (fun _ : Fin 1 => IntSimplex.unitFamily 0 0) := by
      rw [hM] at hx
      exact hx
    have hv := verticalSpace_box (r := 0) (fun _ : Fin 1 => IntSimplex.unitFamily 0 0)
      ((0, fun _ => u, ExtSimplex.vertex 0) : Total 0 1 0) hx'
    have hM' : σ.M = (Prod.snd ⁻¹' boxFamily (fun _ : Fin 1 => IntSimplex.unitFamily 0 0) :
        Set (Total 0 1 0)) := hM
    rw [hM', hv]
    trivial
  let g : Set.Ioo (0 : ℝ) 1 → ℝ := fun u => (σ.total ⟨_, hmem u.1 u.2⟩).snd 0
  have hpath : Continuous fun u : Set.Ioo (0 : ℝ) 1 =>
      (⟨_, hmem u.1 u.2⟩ : verticalBundle σ.M) :=
    Continuous.subtype_mk ((continuous_const.prodMk
      ((continuous_pi fun _ => continuous_subtype_val).prodMk continuous_const)).prodMk
      continuous_const) _
  have htot : Continuous σ.total := σ.continuous_triv
  have hsnd : Continuous fun p : TotalSpace (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) => p.snd 0 :=
    ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd).comp
      (Bundle.Trivial.isInducing_toProd PUnit (EuclideanSpace ℝ (Fin 1))).continuous
  have hg : Continuous g := hsnd.comp (htot.comp hpath)
  have hne : ∀ u, g u ≠ 0 := by
    intro u h0
    have hzero : σ.triv ⟨_, (hmem u.1 u.2).1⟩ ⟨_, (hmem u.1 u.2).2⟩ = 0 := by
      ext i
      rw [Subsingleton.elim i 0]
      exact h0
    have h1 := (LinearEquiv.map_eq_zero_iff _).1 hzero
    have h2 := congrArg (fun v : verticalSpace σ.M _ => v.1.2 0) h1
    simp at h2
  have hs : s ∈ Set.Ioo (0 : ℝ) 1 := hIoo.1 hq.1
  have hs' : s' ∈ Set.Ioo (0 : ℝ) 1 := hIoo.1 hq'.1
  have : PreconnectedSpace (Set.Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
  change 0 < g ⟨s, hs⟩ * g ⟨s', hs'⟩
  by_contra hcon
  rw [not_lt] at hcon
  rcases lt_or_gt_of_ne (hne ⟨s, hs⟩) with h | h
  · have h' : 0 < g ⟨s', hs'⟩ := by
      rcases lt_or_gt_of_ne (hne ⟨s', hs'⟩) with h2 | h2
      · nlinarith
      · exact h2
    obtain ⟨c, hc⟩ := intermediate_value_univ (⟨s, hs⟩ : Set.Ioo (0 : ℝ) 1) ⟨s', hs'⟩ hg
      ⟨h.le, h'.le⟩
    exact hne c hc
  · have h' : g ⟨s', hs'⟩ < 0 := by
      rcases lt_or_gt_of_ne (hne ⟨s', hs'⟩) with h2 | h2
      · exact h2
      · nlinarith
    obtain ⟨c, hc⟩ := intermediate_value_univ (⟨s', hs'⟩ : Set.Ioo (0 : ℝ) 1) ⟨s, hs⟩ hg
      ⟨h'.le, h.le⟩
    exact hne c hc

/-! ### The isomorphism of vector bundles -/

/-- The bundle of a structured simplex that is not empty has the rank of the bordisms: its model
fibre is a space of dimension `n`. -/
theorem finrank_modelFibre_eq (σ : StrSimplex F E r n d k l) (x : σ.M) :
    FiniteDimensional ℝ F ∧ Module.finrank ℝ F = n := by
  have e : E (σ.base x) ≃L[ℝ] F :=
    (trivializationAt F E (σ.base x)).continuousLinearEquivAt ℝ (σ.base x)
      (FiberBundle.mem_baseSet_trivializationAt' (σ.base x))
  have h1 : FiniteDimensional ℝ (E (σ.base x)) := (σ.triv x).finiteDimensional
  exact ⟨e.toLinearEquiv.finiteDimensional,
    by rw [← e.toLinearEquiv.finrank_eq, finrank_fibre_eq σ x]⟩

/-- Every family of boxes has a framing, a structure for the trivial bundle of rank `d` over a
point: the coordinates of the tangent vectors. -/
theorem exists_framed_box (I : ∀ i : Fin d, IntSimplex (k i) l) :
    ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin d))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin d))) 0 d d k l,
      σ.toPBordSimplex = PBordSimplex.box I :=
  ⟨StrSimplex.box I PUnit.unit (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm, rfl⟩

/-- The map from the vertical tangent bundle of a structured simplex to the product of the total
space of the family and of the total space of the bundle has the pullback of the bundle along
the map to the base as its range: the pairs of a point `x` of the family and of a vector of the
bundle over the image of `x`. -/
theorem range_total (σ : StrSimplex F E r n d k l) :
    Set.range (fun q : verticalBundle σ.M => ((q.1.1 : Total r d l), σ.total q)) =
      {p | ∃ hx : p.1 ∈ σ.M, p.2.proj = σ.base ⟨p.1, hx⟩} :=
  σ.range_total

/-- The structure of a structured simplex, read in the product of the total space of the family
and of the total space of the bundle: the map from the vertical tangent bundle to this product
is a topological embedding, a homeomorphism onto the pullback of the bundle. -/
theorem isEmbedding_total (σ : StrSimplex F E r n d k l) :
    Topology.IsEmbedding fun q : verticalBundle σ.M => ((q.1.1 : Total r d l), σ.total q) :=
  σ.isEmbedding_total

/-- The inverse of the structure of a structured simplex is continuous: the vertical tangent
vector at `x` that the structure sends to a vector `e` of the fibre of the bundle over the image
of `x` depends continuously on the pair of `x` and `e`, a point of the total space of the
pullback of the bundle. -/
theorem continuous_symm_triv (σ : StrSimplex F E r n d k l) :
    Continuous fun z : TotalSpace F (Bundle.Pullback σ.base E) =>
      (((z.proj : σ.M) : Total r d l),
        (((σ.triv z.proj).symm z.snd : verticalSpace σ.M z.proj) :
          (Fin r → ℝ) × (Fin d → ℝ))) := by
  let h := IsHomeomorph.homeomorph _ σ.isHomeomorph_triv
  refine (continuous_subtype_val.comp h.symm.continuous).congr fun z => ?_
  have hz : h ⟨(((z.proj : σ.M) : Total r d l), (((σ.triv z.proj).symm z.snd :
      verticalSpace σ.M z.proj) : (Fin r → ℝ) × (Fin d → ℝ))), z.proj.2,
      ((σ.triv z.proj).symm z.snd).2⟩ = z := by
    obtain ⟨x, e⟩ := z
    exact congrArg (fun y : E (σ.base x) =>
      (TotalSpace.mk' F x y : TotalSpace F (Bundle.Pullback σ.base E)))
      ((σ.triv x).apply_symm_apply e)
  exact congrArg Subtype.val (h.symm_apply_eq.2 hz.symm)

/-! ### The tautological bundle -/

/-- Every simplex of the space of embedded bordisms underlies a structured simplex for the
tautological bundle over the Grassmannian of `n`-planes of `ℝ^(r+d)`, whose fibre over a plane is
the plane.  The Grassmannian is a finite stage of the classifying space of the orthogonal group
`O(n)`: for this bundle a structure asks nothing of the bordisms. -/
theorem exists_tautological (σ : PBordSimplex r n d k l) :
    ∃ τ : StrSimplex (EuclideanSpace ℝ (Fin n))
        (RealGrassmannian.Tautological n (EuclideanSpace ℝ (Fin r ⊕ Fin d))) r n d k l,
      τ.toPBordSimplex = σ :=
  ⟨σ.gaussStr, rfl⟩

/-- The map to the base of the Gauss structure is the Gauss map: the plane over a point of the
family is the vertical tangent plane at that point, seen in the Euclidean space `ℝ^(r+d)`. -/
theorem toSubmodule_gaussStr_base (σ : PBordSimplex r n d k l) (x : σ.gaussStr.M) :
    (σ.gaussStr.base x).toSubmodule = verticalPlane σ.M x :=
  σ.toSubmodule_gauss x

/-- The isomorphism of the Gauss structure at a point is the identity of the vertical tangent
plane: a vertical tangent vector goes to itself. -/
theorem val_gaussStr_triv (σ : PBordSimplex r n d k l) (x : σ.gaussStr.M)
    (v : verticalSpace σ.gaussStr.M x) : (σ.gaussStr.triv x v).val = euclid r d v :=
  rfl

/-- For a family of boxes the Gauss map is constant: the vertical tangent plane at each point is
the whole space, the only point of the Grassmannian of `d`-planes of `ℝ^d`. -/
theorem toSubmodule_gaussStr_box_base (I : ∀ i : Fin d, IntSimplex (k i) l)
    (x : (PBordSimplex.box I).gaussStr.M) :
    ((PBordSimplex.box I).gaussStr.base x).toSubmodule = ⊤ := by
  have h : verticalSpace (PBordSimplex.box I).M x = ⊤ := verticalSpace_box I x.1 x.2
  rw [toSubmodule_gaussStr_base]
  unfold verticalPlane
  rw [h, Submodule.map_top]
  exact LinearEquiv.range _

/-- The Gauss structure is the only structure for the tautological bundle whose isomorphisms are
the identity of the vertical tangent planes: the map to the base of such a structure has to be
the Gauss map. -/
theorem eq_gaussStr_of_val_triv
    (τ : StrSimplex (EuclideanSpace ℝ (Fin n))
      (RealGrassmannian.Tautological n (EuclideanSpace ℝ (Fin r ⊕ Fin d))) r n d k l)
    (h : ∀ (x : τ.M) (v : verticalSpace τ.M x), (τ.triv x v).val = euclid r d v) :
    τ = τ.toPBordSimplex.gaussStr :=
  τ.eq_gaussStr h

/-! ### Orientations -/

/-- An orientation of the vertical tangent planes of a simplex of the space of embedded bordisms
that depends continuously on the point, that is, a continuous lift of the Gauss map to the
oriented Grassmannian of `n`-planes of `ℝ^(r+d)`, a finite stage of the classifying space of the
rotation group `SO(n)`, is the map to the base of a structure for the tautological bundle over
the oriented Grassmannian, with the same underlying simplex and with the identity of the
vertical tangent planes as isomorphisms. -/
theorem exists_oriented_of_lift (σ : PBordSimplex r n d k l)
    (g : σ.M → RealGrassmannian.Oriented n (EuclideanSpace ℝ (Fin r ⊕ Fin d)))
    (hg : Continuous g) (hlift : ∀ x, (g x).plane = σ.gauss x) :
    ∃ τ : StrSimplex (EuclideanSpace ℝ (Fin n))
        (RealGrassmannian.Oriented.Tautological n (EuclideanSpace ℝ (Fin r ⊕ Fin d))) r n d k l,
      τ.toPBordSimplex = σ ∧
      (∀ (x : τ.M) (v : verticalSpace τ.M x), (τ.triv x v).val = euclid r d v) ∧
      ∀ (x : Total r d l) (hx : x ∈ τ.M) (hx' : x ∈ σ.M), τ.base ⟨x, hx⟩ = g ⟨x, hx'⟩ :=
  ⟨σ.orientedGaussStr g hg hlift, rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- The map to the base of a structure for the tautological bundle over the oriented
Grassmannian whose isomorphisms are the identity is an orientation of the vertical tangent
planes: the plane over a point of the family is the vertical tangent plane at that point. -/
theorem toSubmodule_plane_base
    (τ : StrSimplex (EuclideanSpace ℝ (Fin n))
      (RealGrassmannian.Oriented.Tautological n (EuclideanSpace ℝ (Fin r ⊕ Fin d))) r n d k l)
    (h : ∀ (x : τ.M) (v : verticalSpace τ.M x), (τ.triv x v).val = euclid r d v) (x : τ.M) :
    (τ.base x).plane.toSubmodule = verticalPlane τ.M x := by
  rw [τ.plane_base_eq_gauss h]
  exact τ.toPBordSimplex.toSubmodule_gauss x

/-- Two structures for the tautological bundle over the oriented Grassmannian with the same
underlying simplex, whose isomorphisms are the identity of the vertical tangent planes, are
equal as soon as they have the same map to the base: such a structure is an orientation of the
vertical tangent planes and nothing more. -/
theorem eq_of_base_eq
    {τ τ' : StrSimplex (EuclideanSpace ℝ (Fin n))
      (RealGrassmannian.Oriented.Tautological n (EuclideanSpace ℝ (Fin r ⊕ Fin d))) r n d k l}
    (hσ : τ.toPBordSimplex = τ'.toPBordSimplex)
    (h : ∀ (x : τ.M) (v : verticalSpace τ.M x), (τ.triv x v).val = euclid r d v)
    (h' : ∀ (x : τ'.M) (v : verticalSpace τ'.M x), (τ'.triv x v).val = euclid r d v)
    (hb : ∀ (x : Total r d l) (hx : x ∈ τ.M) (hx' : x ∈ τ'.M),
      τ.base ⟨x, hx⟩ = τ'.base ⟨x, hx'⟩) : τ = τ' := by
  refine StrSimplex.ext_total hσ fun q hq hq' => ?_
  refine RealGrassmannian.Oriented.Tautological.ext _ (hb q.1 hq.1 hq'.1) ?_
  exact (h ⟨q.1, hq.1⟩ ⟨q.2, hq.2⟩).trans (h' ⟨q.1, hq'.1⟩ ⟨q.2, hq'.2⟩).symm

/-- An orientation is locally constant: for two structures for the tautological bundle over the
oriented Grassmannian with the same underlying simplex, whose isomorphisms are the identity of
the vertical tangent planes, the points of the family at which the two orientations agree form
a set that is open and closed. -/
theorem isClopen_setOf_base_eq
    {τ τ' : StrSimplex (EuclideanSpace ℝ (Fin n))
      (RealGrassmannian.Oriented.Tautological n (EuclideanSpace ℝ (Fin r ⊕ Fin d))) r n d k l}
    (hσ : τ.toPBordSimplex = τ'.toPBordSimplex)
    (h : ∀ (x : τ.M) (v : verticalSpace τ.M x), (τ.triv x v).val = euclid r d v)
    (h' : ∀ (x : τ'.M) (v : verticalSpace τ'.M x), (τ'.triv x v).val = euclid r d v) :
    IsClopen {x : τ.M | ∃ hx' : x.1 ∈ τ'.M, τ.base x = τ'.base ⟨x.1, hx'⟩} := by
  have hM : τ.M = τ'.M := congrArg PBordSimplex.M hσ
  have hmem : ∀ x : τ.M, x.1 ∈ τ'.M := fun x => hM ▸ x.2
  have hg' : Continuous fun x : τ.M => τ'.base ⟨x.1, hmem x⟩ :=
    τ'.continuous_base.comp (Continuous.subtype_mk continuous_subtype_val _)
  have hplane : ∀ x : τ.M, (τ.base x).plane = (τ'.base ⟨x.1, hmem x⟩).plane := by
    intro x
    refine RealGrassmannian.eq_of_toSubmodule_le ?_
    rw [toSubmodule_plane_base τ h, toSubmodule_plane_base τ' h']
    exact (congrArg (fun M => verticalPlane M (x : Total r d l)) hM).le
  have hset : {x : τ.M | ∃ hx' : x.1 ∈ τ'.M, τ.base x = τ'.base ⟨x.1, hx'⟩} =
      {x : τ.M | τ.base x = τ'.base ⟨x.1, hmem x⟩} :=
    Set.ext fun x => ⟨fun ⟨_, e⟩ => e, fun e => ⟨_, e⟩⟩
  rw [hset]
  exact RealGrassmannian.Oriented.isClopen_setOf_eq τ.continuous_base hg' hplane

/-- On a connected family an orientation is determined by its value at one point: two structures
for the tautological bundle over the oriented Grassmannian with the same underlying simplex,
whose isomorphisms are the identity of the vertical tangent planes, are equal as soon as their
maps to the base agree at one point. -/
theorem eq_of_base_eq_at
    {τ τ' : StrSimplex (EuclideanSpace ℝ (Fin n))
      (RealGrassmannian.Oriented.Tautological n (EuclideanSpace ℝ (Fin r ⊕ Fin d))) r n d k l}
    [PreconnectedSpace τ.M] (hσ : τ.toPBordSimplex = τ'.toPBordSimplex)
    (h : ∀ (x : τ.M) (v : verticalSpace τ.M x), (τ.triv x v).val = euclid r d v)
    (h' : ∀ (x : τ'.M) (v : verticalSpace τ'.M x), (τ'.triv x v).val = euclid r d v)
    (x₀ : Total r d l) (hx : x₀ ∈ τ.M) (hx' : x₀ ∈ τ'.M)
    (h₀ : τ.base ⟨x₀, hx⟩ = τ'.base ⟨x₀, hx'⟩) : τ = τ' := by
  have huniv := (isClopen_setOf_base_eq hσ h h').eq_univ ⟨⟨x₀, hx⟩, hx', h₀⟩
  refine eq_of_base_eq hσ h h' fun x hx₁ hx₁' => ?_
  have hx₂ : (⟨x, hx₁⟩ : τ.M) ∈
      {x : τ.M | ∃ hx' : x.1 ∈ τ'.M, τ.base x = τ'.base ⟨x.1, hx'⟩} := by
    rw [huniv]
    trivial
  obtain ⟨_, e⟩ := hx₂
  exact e

/-- Two structures whose maps to the oriented Grassmannian take opposite values at a point are
different: the opposite orientation is another structure. -/
theorem ne_of_base_eq_neg
    {τ τ' : StrSimplex (EuclideanSpace ℝ (Fin n))
      (RealGrassmannian.Oriented.Tautological n (EuclideanSpace ℝ (Fin r ⊕ Fin d))) r n d k l}
    (x : Total r d l) (hx : x ∈ τ.M) (hx' : x ∈ τ'.M)
    (h : τ'.base ⟨x, hx'⟩ = (τ.base ⟨x, hx⟩).neg) : τ ≠ τ' := by
  rintro rfl
  exact (τ.base ⟨x, hx⟩).neg_ne h.symm

/-- A family of boxes has the two orientations: there are two structures for the tautological
bundle over the oriented Grassmannian of `d`-planes of `ℝ^d`, with the family of boxes as
underlying simplex and the identity of the tangent planes as isomorphisms, whose maps to the
base take opposite values at every point. -/
theorem exists_oriented_box (I : ∀ i : Fin d, IntSimplex (k i) l) :
    ∃ τ τ' : StrSimplex (EuclideanSpace ℝ (Fin d))
        (RealGrassmannian.Oriented.Tautological d (EuclideanSpace ℝ (Fin 0 ⊕ Fin d))) 0 d d k l,
      τ.toPBordSimplex = PBordSimplex.box I ∧ τ'.toPBordSimplex = PBordSimplex.box I ∧
      (∀ (x : τ.M) (v : verticalSpace τ.M x), (τ.triv x v).val = euclid 0 d v) ∧
      (∀ (x : τ'.M) (v : verticalSpace τ'.M x), (τ'.triv x v).val = euclid 0 d v) ∧
      ∀ (x : Total 0 d l) (hx : x ∈ τ.M) (hx' : x ∈ τ'.M),
        τ'.base ⟨x, hx'⟩ = (τ.base ⟨x, hx⟩).neg := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 0 ⊕ Fin d)) = d := by simp
  have := RealGrassmannian.subsingleton_of_finrank_eq hfin
  obtain ⟨p⟩ := RealGrassmannian.Oriented.nonempty_of_finrank_eq hfin
  exact ⟨(PBordSimplex.box I).orientedGaussStr (fun _ => p) continuous_const
      fun _ => Subsingleton.elim _ _,
    (PBordSimplex.box I).orientedGaussStr (fun _ => p.neg) continuous_const
      fun _ => Subsingleton.elim _ _,
    rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- The open unit interval has two different orientations: two different structures for the
tautological bundle over the oriented Grassmannian of lines of `ℝ^1` with the interval as
underlying bordism and the identity of the tangent lines as isomorphisms. -/
theorem exists_oriented_interval_ne :
    ∃ τ τ' : StrSimplex (EuclideanSpace ℝ (Fin 1))
        (RealGrassmannian.Oriented.Tautological 1 (EuclideanSpace ℝ (Fin 0 ⊕ Fin 1)))
        0 1 1 (fun _ => 0) 0,
      τ.toPBordSimplex = framedInterval.toPBordSimplex ∧
      τ'.toPBordSimplex = framedInterval.toPBordSimplex ∧
      (∀ (x : τ.M) (v : verticalSpace τ.M x), (τ.triv x v).val = euclid 0 1 v) ∧
      (∀ (x : τ'.M) (v : verticalSpace τ'.M x), (τ'.triv x v).val = euclid 0 1 v) ∧ τ ≠ τ' := by
  obtain ⟨τ, τ', hτ, hτ', h, h', hneg⟩ :=
    exists_oriented_box (fun _ : Fin 1 => IntSimplex.unitFamily 0 0)
  have hx : ((0, fun _ => 1 / 2, ExtSimplex.vertex 0) : Total 0 1 0) ∈ framedInterval.M := by
    rw [mem_framedInterval_iff]
    norm_num
  have hM : τ.M = framedInterval.M := congrArg PBordSimplex.M hτ
  have hM' : τ'.M = framedInterval.M := congrArg PBordSimplex.M hτ'
  exact ⟨τ, τ', hτ, hτ', h, h',
    ne_of_base_eq_neg _ (hM ▸ hx) (hM' ▸ hx) (hneg _ _ _)⟩

end StrSimplexSanity

end HigherBord
