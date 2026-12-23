/-
Framed bordisms from smooth families of embeddings of a closed framed manifold.
-/
import Canon.Bordism.Higher.Framed
import Canon.Lemmas.Bordism.Higher.EmbeddedImage
import Canon.Lemmas.Bordism.Higher.PBordSimplex
import Canon.Lemmas.Bordism.Higher.StrBox
import Canon.Lemmas.Bordism.Higher.StrHomeomorph
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Families of embeddings as simplices of the framed bordisms

A smooth family of embeddings `s ↦ (j_s : M → ℝ^r × ℝ^n)` of a closed `n`-manifold `M`,
parametrised by the extended `l`-simplex, with a continuous family of framings of `M` and with
intervals between which all the images lie, is an `l`-simplex of the level `(1, …, 1)` of the
space of framed bordisms: a family of closed framed manifolds.

## Main definitions and results

* `HigherBord.EmbeddedFamily`: such a family.
* `HigherBord.EmbeddedFamily.toPBordSimplex`, `HigherBord.EmbeddedFamily.toStrSimplex`,
  `HigherBord.EmbeddedFamily.simplex`: the simplex of bordisms that it gives, without and with
  framing, and as a simplex of the `Γ`-object.
-/

open CategoryTheory Opposite Bundle Set Function
open scoped Manifold ContDiff Simplicial Topology

namespace HigherBord

variable {n r l : ℕ} {k : Fin n → ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [NeZero n]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M]
  [BoundarylessManifold (𝓡∂ n) M]

/-- A smooth family of embeddings of the closed manifold `M` in `ℝ^r × ℝ^n` over the extended
`l`-simplex, bounded in `ℝ^r`, with a continuous family of framings of `M` and with intervals
strictly between which all the images lie. -/
structure EmbeddedFamily (n r l : ℕ) [NeZero n] (k : Fin n → ℕ) (M : Type) [TopologicalSpace M]
    [T2Space M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ n) M] where
  /-- The family of maps, defined for all parameters in `ℝ^(l+1)`. -/
  map : (Fin (l + 1) → ℝ) × M → (Fin r → ℝ) × (Fin n → ℝ)
  /-- It is smooth in the parameter and the point together. -/
  smooth : ContMDiff (𝓘(ℝ, Fin (l + 1) → ℝ).prod (𝓡∂ n))
    𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ map
  /-- Each map of the family is injective. -/
  injective : ∀ s : ExtSimplex l, Injective fun x => map (s.1, x)
  /-- Each map of the family has injective differentials. -/
  immersive : ∀ (s : ExtSimplex l) (x : M),
    Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (fun y => map (s.1, y)) x)
  /-- The family is bounded in `ℝ^r`. -/
  bounded : Bornology.IsBounded (range fun q : ExtSimplex l × M => (map (q.1.1, q.2)).1)
  /-- The framing at each parameter. -/
  frame : ExtSimplex l → (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x
  /-- The framings are continuous in the parameter, the point and the vector together. -/
  continuous_frame : Continuous fun q : ExtSimplex l × (M × EuclideanSpace ℝ (Fin n)) =>
    (⟨q.2.1, frame q.1 q.2.1 q.2.2⟩ : TangentBundle (𝓡∂ n) M)
  /-- There are two intervals in each direction. -/
  level : ∀ i, k i = 1
  /-- The intervals. -/
  I : ∀ i : Fin n, IntSimplex (k i) l
  /-- Every image lies strictly between the two intervals in each direction. -/
  between : ∀ (s : ExtSimplex l) (x : M) (i : Fin n),
    (I i).b 0 s < (map (s.1, x)).2 i ∧ (map (s.1, x)).2 i < (I i).a (Fin.last _) s

namespace EmbeddedFamily

variable (D : EmbeddedFamily n r l k M)

/-- The total space of the family. -/
def carrier : Set (Total r n l) :=
  range fun q : ExtSimplex l × M => ((D.map (q.1.1, q.2)).1, (D.map (q.1.1, q.2)).2, q.1)

/-- The point of the extended simplex with the given displacement from its first vertex. -/
def point (w : simplexDirection l) : ExtSimplex l :=
  ⟨(ExtSimplex.vertex (l := l) 0).1 + w.1, by
    have h : ∑ i, w.1 i = 0 := by simpa [simplexDirection] using w.2
    simp [Finset.sum_add_distrib, h, (ExtSimplex.vertex (l := l) 0).2]⟩

/-- The displacements from the first vertex exhaust the extended simplex. -/
theorem point_surjective : Surjective (point (l := l)) := fun s =>
  ⟨⟨s.1 - (ExtSimplex.vertex (l := l) 0).1, by
    simp [simplexDirection, Finset.sum_sub_distrib, s.2, (ExtSimplex.vertex (l := l) 0).2]⟩,
    Subtype.ext (add_sub_cancel _ _)⟩

/-- The graph of the family in the ambient vector space, as a map of manifolds. -/
def graphMap (q : simplexDirection l × M) : Ambient r n l :=
  ((D.map ((point q.1).1, q.2)).1, (D.map ((point q.1).1, q.2)).2, (point q.1).1)

/-- The graph is smooth. -/
theorem contMDiff_graphMap :
    ContMDiff (𝓘(ℝ, simplexDirection l).prod (𝓡∂ n)) 𝓘(ℝ, Ambient r n l) ∞ D.graphMap := by
  have hp : ContMDiff 𝓘(ℝ, simplexDirection l) 𝓘(ℝ, Fin (l + 1) → ℝ) ∞
      fun w => (point (l := l) w).1 :=
    (contDiff_const.add (simplexDirection l).subtypeL.contDiff).contMDiff
  have hK : ContMDiff (𝓘(ℝ, simplexDirection l).prod (𝓡∂ n))
      𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ (fun q : simplexDirection l × M => D.map
          ((point q.1).1, q.2)) :=
    D.smooth.comp ((hp.comp contMDiff_fst).prodMk contMDiff_snd)
  have h1 := ((ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin n → ℝ)).contMDiff (n := ∞)).comp hK
  have h2 := ((ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin n → ℝ)).contMDiff (n := ∞)).comp hK
  exact h1.prodMk_space (h2.prodMk_space (hp.comp contMDiff_fst))

/-- The graph is injective. -/
theorem injective_graphMap : Injective D.graphMap := fun q q' h => by
  have h3 : (point q.1).1 = (point q'.1).1 := congrArg (fun e => e.2.2) h
  have hw : q.1 = q'.1 := Subtype.ext (add_left_cancel h3)
  refine Prod.ext hw (D.injective (point q.1) ?_)
  have hp : (point q.1).1 = (point q'.1).1 := h3
  change D.map ((point q.1).1, q.2) = D.map ((point q.1).1, q'.2)
  conv_rhs => rw [hp]
  exact Prod.ext (congrArg (fun e => e.1) h :) (congrArg (fun e => e.2.1) h :)

/-- The projection of the graph to the simplex coordinates has the first factor as its
differential. -/
theorem simplexProj_mfderiv_graphMap (q : simplexDirection l × M)
    (v : TangentSpace (𝓘(ℝ, simplexDirection l).prod (𝓡∂ n)) q) :
    (mfderiv (𝓘(ℝ, simplexDirection l).prod (𝓡∂ n)) 𝓘(ℝ, Ambient r n l) D.graphMap q v).2.2 =
      (v.1 : simplexDirection l).1 := by
  let L : Ambient r n l →L[ℝ] (Fin (l + 1) → ℝ) :=
    (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin (l + 1) → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (Fin r → ℝ) _)
  let A : simplexDirection l → (Fin (l + 1) → ℝ) :=
    fun w => (ExtSimplex.vertex (l := l) 0).1 + (simplexDirection l).subtypeL w
  have hA : ∀ w, HasFDerivAt A (simplexDirection l).subtypeL w := fun w =>
    (simplexDirection l).subtypeL.hasFDerivAt.const_add _
  have h1 := (L.hasFDerivAt.hasMFDerivAt.comp q
    (D.contMDiff_graphMap.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  have h2 := ((hA q.1).hasMFDerivAt.comp q
    (mdifferentiableAt_fst.hasMFDerivAt
      (f := (Prod.fst : simplexDirection l × M → simplexDirection l))
      (I := 𝓘(ℝ, simplexDirection l).prod (𝓡∂ n))
      (I' := 𝓘(ℝ, simplexDirection l)))).mfderiv
  have heq : (⇑L ∘ D.graphMap) = A ∘ Prod.fst := rfl
  rw [heq, h2, mfderiv_fst] at h1
  exact (congrArg (fun T => T v) h1).symm

/-- The differential of the graph along the manifold is that of the map at the parameter. -/
theorem mfderiv_graphMap_zero (w : simplexDirection l) (x : M)
    (v : TangentSpace (𝓡∂ n) x) :
    mfderiv (𝓘(ℝ, simplexDirection l).prod (𝓡∂ n)) 𝓘(ℝ, Ambient r n l) D.graphMap (w, x)
        ((0 : simplexDirection l), v) =
      ((mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ))
          (fun y => D.map ((point w).1, y)) x v).1,
        (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ))
          (fun y => D.map ((point w).1, y)) x v).2, 0) := by
  let L : ((Fin r → ℝ) × (Fin n → ℝ)) →L[ℝ] Ambient r n l :=
    (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin n → ℝ)).prod
      ((ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin n → ℝ)).prod 0)
  let A : (Fin r → ℝ) × (Fin n → ℝ) → Ambient r n l :=
    fun u => L u + (0, 0, (point w).1)
  have hA : ∀ u, HasFDerivAt A L u := fun u => L.hasFDerivAt.add_const _
  have hj : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ))
      (fun y => D.map ((point w).1, y)) x :=
    (D.smooth.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
  have hs : MDifferentiableAt (𝓡∂ n) (𝓘(ℝ, simplexDirection l).prod (𝓡∂ n))
      (fun y : M => (w, y)) x := mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have h1 := ((D.contMDiff_graphMap.mdifferentiableAt (by simp)).hasMFDerivAt.comp x
    hs.hasMFDerivAt).mfderiv
  have h2 := ((hA (D.map ((point w).1, x))).hasMFDerivAt.comp x hj.hasMFDerivAt).mfderiv
  have heq : D.graphMap ∘ (fun y : M => (w, y)) = A ∘ fun y => D.map ((point w).1, y) := by
    funext y
    simp [graphMap, A, L]
  rw [heq, h2, mfderiv_prod_right] at h1
  exact (congrArg (fun T => T v) h1).symm

/-- The graph has injective differentials. -/
theorem injective_mfderiv_graphMap (q : simplexDirection l × M) :
    Injective (mfderiv (𝓘(ℝ, simplexDirection l).prod (𝓡∂ n)) 𝓘(ℝ, Ambient r n l)
      D.graphMap q) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h1 : (v.1 : simplexDirection l) = 0 := by
    have h := D.simplexProj_mfderiv_graphMap q v
    rw [hv] at h
    exact Subtype.ext h.symm
  obtain ⟨w, x⟩ := q
  obtain ⟨a, b⟩ := v
  obtain rfl : a = 0 := h1
  rw [D.mfderiv_graphMap_zero w x b] at hv
  have h0 : mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ))
      (fun y => D.map ((point w).1, y)) x b = 0 :=
    Prod.ext (congrArg (fun e : Ambient r n l => e.1) hv)
      (congrArg (fun e : Ambient r n l => e.2.1) hv)
  exact Prod.ext rfl ((injective_iff_map_eq_zero _).1 (D.immersive (point w) x) b h0)

/-- The graph is a closed embedding, since the manifold is compact. -/
theorem isClosedEmbedding_graphMap : Topology.IsClosedEmbedding D.graphMap := by
  have hc : Continuous D.graphMap := D.contMDiff_graphMap.continuous
  refine .of_continuous_injective_isClosedMap hc D.injective_graphMap
    (IsProperMap.isClosedMap (isProperMap_iff_isCompact_preimage.2 ⟨hc, fun K hK => ?_⟩))
  have hW : IsCompact ((fun w : simplexDirection l =>
      (ExtSimplex.vertex (l := l) 0).1 + w.1) ⁻¹' ((fun e : Ambient r n l => e.2.2) '' K)) := by
    refine Topology.IsClosedEmbedding.isCompact_preimage ?_
      (hK.image (continuous_snd.comp continuous_snd))
    exact ((Homeomorph.addLeft _).isClosedEmbedding.comp
      (simplexDirection l).closed_of_finiteDimensional.isClosedEmbedding_subtypeVal)
  exact (hW.prod isCompact_univ).of_isClosed_subset (hK.isClosed.preimage hc)
    fun q hq => ⟨⟨_, hq, rfl⟩, trivial⟩

/-- The total space in the ambient vector space is the range of the graph. -/
theorem image_carrier : Total.toAmbient '' D.carrier = range D.graphMap := by
  ext e
  constructor
  · rintro ⟨_, ⟨⟨s, x⟩, rfl⟩, rfl⟩
    obtain ⟨w, rfl⟩ := point_surjective s
    exact ⟨(w, x), rfl⟩
  · rintro ⟨q, rfl⟩
    exact ⟨_, ⟨(point q.1, q.2), rfl⟩, rfl⟩

/-- The total space in the ambient vector space is a submanifold of dimension `n + l`. -/
theorem isSubmanifold_carrier : IsSubmanifold (n + l) (Total.toAmbient '' D.carrier) := by
  rw [D.image_carrier]
  have h := isSubmanifold_range_of_isClosedEmbedding D.contMDiff_graphMap
    D.isClosedEmbedding_graphMap D.injective_mfderiv_graphMap
  rwa [Module.finrank_prod, finrank_simplexDirection_eq, finrank_euclideanSpace_fin,
    Nat.add_comm l n] at h

/-- The differential of the graph lands in the tangent space of the total space. -/
theorem mfderiv_graphMap_mem (q : simplexDirection l × M)
    (v : TangentSpace (𝓘(ℝ, simplexDirection l).prod (𝓡∂ n)) q) :
    (mfderiv (𝓘(ℝ, simplexDirection l).prod (𝓡∂ n)) 𝓘(ℝ, Ambient r n l) D.graphMap q v :
      Ambient r n l) ∈ tangentSpace (Total.toAmbient '' D.carrier) (D.graphMap q) := by
  refine (mem_tangentSpace_iff (E := Ambient r n l)).2 fun c F hF => ?_
  obtain ⟨U, hU, hqU, hMU⟩ := hF.2.2
  have h0 : (F ∘ D.graphMap) =ᶠ[𝓝 q] fun _ => 0 := by
    filter_upwards [D.contMDiff_graphMap.continuous.continuousAt.preimage_mem_nhds
      (hU.mem_nhds hqU)] with q' hq'
    have h : D.graphMap q' ∈ Total.toAmbient '' D.carrier ∩ U :=
      ⟨D.image_carrier ▸ mem_range_self q', hq'⟩
    rw [hMU] at h
    exact h.1
  have h1 := ((hF.1.differentiable (by simp) _).hasFDerivAt.hasMFDerivAt.comp q
    (D.contMDiff_graphMap.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  rw [h0.mfderiv_eq, mfderiv_const] at h1
  exact (congrArg (fun T => T v) h1).symm

/-- The tangent space of the total space is the image of the differential of the graph. -/
theorem tangentSpace_carrier (q : simplexDirection l × M) :
    tangentSpace (Total.toAmbient '' D.carrier) (D.graphMap q) =
      LinearMap.range (mfderiv (𝓘(ℝ, simplexDirection l).prod (𝓡∂ n)) 𝓘(ℝ, Ambient r n l)
        D.graphMap q).toLinearMap := by
  refine (Submodule.eq_of_le_of_finrank_le ?_ (le_of_eq ?_)).symm
  · rintro _ ⟨v, rfl⟩
    exact D.mfderiv_graphMap_mem q v
  · rw [finrank_tangentSpace D.isSubmanifold_carrier (D.image_carrier ▸ mem_range_self q)]
    refine Eq.trans ?_ (LinearMap.finrank_range_of_inj (D.injective_mfderiv_graphMap q)).symm
    change _ = Module.finrank ℝ (simplexDirection l × EuclideanSpace ℝ (Fin n))
    rw [Module.finrank_prod, finrank_simplexDirection_eq, finrank_euclideanSpace_fin, add_comm]

/-- The total space lies between the intervals. -/
theorem carrier_subset_box {x : Total r n l} (hx : x ∈ D.carrier) : x.2 ∈ boxFamily D.I := by
  obtain ⟨⟨s, y⟩, rfl⟩ := hx
  intro i
  exact ⟨lt_trans ((D.I i).lt 0 s) (D.between s y i).1,
    lt_trans (D.between s y i).2 ((D.I i).lt _ s)⟩

/-- The total space is closed. -/
theorem isClosed_carrier : IsClosed D.carrier := by
  have hi : Injective (Total.toAmbient (r := r) (d := n) (l := l)) := fun a b h => by
    have h1 : a.1 = b.1 := congrArg (fun e => e.1) h
    have h2 : a.2.1 = b.2.1 := congrArg (fun e => e.2.1) h
    have h3 : a.2.2.1 = b.2.2.1 := congrArg (fun e => e.2.2) h
    exact Prod.ext h1 (Prod.ext h2 (Subtype.ext h3))
  have hc : Continuous (Total.toAmbient (r := r) (d := n) (l := l)) :=
    continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  rw [← hi.preimage_image D.carrier, D.image_carrier]
  exact D.isClosedEmbedding_graphMap.isClosed_range.preimage hc

/-- The family of closed manifolds as a simplex of the space of embedded bordisms. -/
def toPBordSimplex : PBordSimplex r n n k l where
  I := D.I
  M := D.carrier
  subset_box _ hx := D.carrier_subset_box hx
  isBounded := D.bounded.subset (by
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    exact ⟨q, rfl⟩)
  isClosed _ hx _ := D.isClosed_carrier.closure_subset hx
  proper _ hK hKc :=
    isCompact_inter_preimage_of_isBounded (D.bounded.subset (by
      rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
      exact ⟨q, rfl⟩)) (fun _ hx _ => D.isClosed_carrier.closure_subset hx) hK hKc
  submersion := by
    rintro _ ⟨⟨s, y⟩, rfl⟩
    obtain ⟨w₀, rfl⟩ := point_surjective s
    have hx : D.graphMap (w₀, y) ∈ Total.toAmbient '' D.carrier :=
      D.image_carrier ▸ mem_range_self _
    obtain ⟨c, F, hc, hF⟩ := D.isSubmanifold_carrier _ hx
    refine (isSubmersiveOnAt_iff_map_tangentSpace hx).2
      ⟨⟨c, F, hc, hF⟩, le_antisymm ?_ fun w hw => ?_⟩
    · rintro _ ⟨e, he, rfl⟩
      rw [SetLike.mem_coe, tangentSpace_eq_ker hF hx] at he
      exact hF.mem_simplexDirection (fun _ => sum_eq_one_of_mem_toAmbient_image) hx
        (by simpa using he)
    exact ⟨_, D.mfderiv_graphMap_mem (w₀, y)
      ((⟨w, hw⟩ : simplexDirection l), (0 : TangentSpace (𝓡∂ n) y)),
      D.simplexProj_mfderiv_graphMap _ _⟩
  cut_submersive := by
    rintro i j _ ⟨⟨s, y⟩, rfl⟩ h1 h2
    obtain ⟨hb, ha⟩ := D.between s y i
    exfalso
    have hj : j = 0 ∨ j = Fin.last (k i) := by
      have h := j.isLt
      have hk := D.level i
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last]
      omega
    rcases hj with rfl | rfl
    · exact absurd h2 (not_le.2 hb)
    · exact absurd h1 (not_le.2 ha)

/-- A vector is vertical at the point of parameter `s` and manifold point `x` exactly when it is
the image of a tangent vector of the manifold under the differential of the map at `s`. -/
theorem verticalSpace_carrier (s : ExtSimplex l) (x : M) :
    verticalSpace D.carrier ((D.map (s.1, x)).1, (D.map (s.1, x)).2, s) =
      LinearMap.range (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ))
        (fun y => D.map (s.1, y)) x).toLinearMap := by
  obtain ⟨w, rfl⟩ := point_surjective s
  ext u
  change (u.1, u.2, (0 : Fin (l + 1) → ℝ)) ∈ tangentSpace (Total.toAmbient '' D.carrier)
    (D.graphMap (w, x)) ↔ _
  rw [D.tangentSpace_carrier (w, x)]
  constructor
  · rintro ⟨⟨a, b⟩, hab⟩
    have ha : a = 0 := by
      have h := D.simplexProj_mfderiv_graphMap (w, x) (a, b)
      exact Subtype.ext (h.symm.trans (congrArg (fun e : Ambient r n l => e.2.2) hab))
    subst ha
    have h := (D.mfderiv_graphMap_zero w x b).symm.trans hab
    exact ⟨b, Prod.ext (congrArg (fun e : Ambient r n l => e.1) h)
      (congrArg (fun e : Ambient r n l => e.2.1) h)⟩
  · rintro ⟨b, rfl⟩
    exact ⟨((0 : simplexDirection l), b), D.mfderiv_graphMap_zero w x b⟩

/-- The point of the total space with the given parameter and manifold point. -/
def carrierPoint (q : ExtSimplex l × M) : D.carrier :=
  ⟨((D.map (q.1.1, q.2)).1, (D.map (q.1.1, q.2)).2, q.1), q, rfl⟩

/-- The points of the total space correspond bijectively to parameters and manifold points. -/
theorem bijective_carrierPoint : Bijective D.carrierPoint := by
  refine ⟨fun q q' h => ?_, fun ⟨_, q, hq⟩ => ⟨q, Subtype.ext hq⟩⟩
  have h' := congrArg Subtype.val h
  have hs : q.1 = q'.1 := congrArg (fun e : Total r n l => e.2.2) h'
  refine Prod.ext hs (D.injective q.1 ?_)
  change D.map (q.1.1, q.2) = D.map (q.1.1, q'.2)
  have e : q'.1.1 = q.1.1 := by rw [hs]
  conv_rhs => rw [← e]
  exact Prod.ext (congrArg (fun e : Total r n l => e.1) h')
    (congrArg (fun e : Total r n l => e.2.1) h')

/-- The homeomorphism between parameters and manifold points and the total space. -/
noncomputable def carrierHomeomorph : ExtSimplex l × M ≃ₜ D.carrier := by
  refine (Equiv.ofBijective _ D.bijective_carrierPoint).toHomeomorphOfContinuousClosed ?_ ?_
  · have hK : Continuous fun q : ExtSimplex l × M => D.map (q.1.1, q.2) :=
      D.smooth.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    exact Continuous.subtype_mk
      (hK.fst.prodMk (hK.snd.prodMk continuous_fst)) _
  · intro C hC
    have hcl : IsClosedMap fun q : ExtSimplex l × M =>
        (((D.map (q.1.1, q.2)).1, (D.map (q.1.1, q.2)).2, q.1) : Total r n l) := by
      intro C hC
      have h1 := D.isClosedEmbedding_graphMap.isClosedMap _
        (hC.preimage (f := fun q : simplexDirection l × M => (point q.1, q.2))
          (((continuous_const.add continuous_subtype_val).subtype_mk _).comp continuous_fst
              |>.prodMk
            continuous_snd))
      have hc : Continuous (Total.toAmbient (r := r) (d := n) (l := l)) :=
        continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
      convert h1.preimage hc using 1
      ext z
      constructor
      · rintro ⟨⟨s, x⟩, hq, rfl⟩
        obtain ⟨w, rfl⟩ := point_surjective s
        exact ⟨(w, x), hq, rfl⟩
      · rintro ⟨⟨w, x⟩, hq, he⟩
        refine ⟨(point w, x), hq, ?_⟩
        have e1 : (D.map ((point w).1, x)).1 = z.1 := congrArg (fun e : Ambient r n l => e.1) he
        have e2 : (D.map ((point w).1, x)).2 = z.2.1 :=
          congrArg (fun e : Ambient r n l => e.2.1) he
        have e3 : (point w).1 = z.2.2.1 := congrArg (fun e : Ambient r n l => e.2.2) he
        exact Prod.ext e1 (Prod.ext e2 (Subtype.ext e3))
    have h := (hcl C hC).preimage (continuous_subtype_val (p := fun z => z ∈ D.carrier))
    convert h using 1
    ext z
    exact ⟨fun ⟨q, hq, he⟩ => ⟨q, hq, congrArg Subtype.val he⟩,
      fun ⟨q, hq, he⟩ => ⟨q, hq, Subtype.ext he⟩⟩

/-- The image of the framing under the differential: the linear map from `ℝ^n` to `ℝ^r × ℝ^n`
that is the inverse of the framing of the bordism at a point. -/
noncomputable def frameImage (q : ExtSimplex l × M) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    ((mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (fun y => D.map (q.1.1, y))
      q.2).toLinearMap ∘ₗ (D.frame q.1 q.2).toLinearMap)

/-- The image of the framing is given by the differential. -/
theorem frameImage_apply (q : ExtSimplex l × M) (v : EuclideanSpace ℝ (Fin n)) :
    D.frameImage q v = mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ))
      (fun y => D.map (q.1.1, y)) q.2 (D.frame q.1 q.2 v) :=
  rfl

/-- The image of the framing is injective. -/
theorem injective_frameImage (q : ExtSimplex l × M) : Injective (D.frameImage q) :=
  (D.immersive q.1 q.2).comp (D.frame q.1 q.2).injective

/-- The image of the framing is continuous in the parameter and the point. -/
theorem continuous_frameImage : Continuous D.frameImage := by
  refine continuous_clm_apply.2 fun v => ?_
  have h1 := D.smooth.continuous_tangentMap (by simp)
  have h2 := (contMDiff_equivTangentBundleProd_symm (n := ∞) (I := 𝓘(ℝ, Fin (l + 1) → ℝ))
    (M := Fin (l + 1) → ℝ) (I' := 𝓡∂ n) (M' := M)).continuous
  have h3 : Continuous fun q : ExtSimplex l × M =>
      (⟨q.1.1, 0⟩ : TangentBundle 𝓘(ℝ, Fin (l + 1) → ℝ) (Fin (l + 1) → ℝ)) :=
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin (l + 1) → ℝ)).symm.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const))
  have h4 : Continuous fun q : ExtSimplex l × M =>
      (⟨q.2, D.frame q.1 q.2 v⟩ : TangentBundle (𝓡∂ n) M) :=
    D.continuous_frame.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have h5 := continuous_snd.comp
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ))).continuous.comp
      (h1.comp (h2.comp (h3.prodMk h4))))
  refine h5.congr fun q => ?_
  refine (mfderiv_prod_eq_add_apply (f := D.map) (p := (q.1.1, q.2))
    (D.smooth.mdifferentiableAt (by simp))).trans ?_
  exact (congrArg₂ (· + ·) (map_zero _) rfl).trans ((zero_add _).trans
    (D.frameImage_apply q v).symm)

/-- A continuous family of injective linear maps has continuously varying coordinates: where
`u q = A q (c q)` with `A` and `u` continuous, `c` is continuous. -/
theorem continuous_of_injective_apply {X E F : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {A : X → E →L[ℝ] F} {u : X → F} {c : X → E} (hA : Continuous A)
    (hu : Continuous u) (hinj : ∀ q, Injective (A q)) (h : ∀ q, A q (c q) = u q) :
    Continuous c := by
  refine continuous_iff_continuousAt.2 fun q₀ => ?_
  obtain ⟨L, hL⟩ := (A q₀).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (hinj q₀))
  let Lc : F →L[ℝ] E := LinearMap.toContinuousLinearMap L
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let B : X → (E →L[ℝ] E) := fun q => Lc.comp (A q)
  have hB : Continuous B := continuous_const.clm_comp hA
  have hB₀ : B q₀ = 1 := ContinuousLinearMap.ext fun v => LinearMap.congr_fun hL v
  have hU : IsUnit (B q₀) := hB₀ ▸ isUnit_one
  have hunit : ∀ᶠ q in 𝓝 q₀, IsUnit (B q) :=
    (hB.tendsto q₀).eventually ((Units.isOpen (R := E →L[ℝ] E)).mem_nhds hU)
  have hinv : ContinuousAt (fun q => Ring.inverse (B q) (Lc (u q))) q₀ := by
    refine ContinuousAt.clm_apply ?_ (Lc.continuous.comp hu).continuousAt
    have h1 : ContinuousAt Ring.inverse (B q₀) := by
      rw [hB₀, ← Units.val_one]
      exact NormedRing.inverse_continuousAt 1
    exact h1.comp hB.continuousAt
  refine hinv.congr (hunit.mono fun q hq => ?_)
  change Ring.inverse (B q) (Lc (u q)) = c q
  rw [← h q]
  change Ring.inverse (B q) (B q (c q)) = c q
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
    Ring.inverse_mul_cancel _ hq]
  rfl

/-- The image of the framing at a point lies in the vertical space there. -/
theorem frameImage_mem (z : D.carrier) (v : EuclideanSpace ℝ (Fin n)) :
    D.frameImage (D.carrierHomeomorph.symm z) v ∈ verticalSpace D.carrier z.1 := by
  obtain ⟨q, rfl⟩ := D.carrierHomeomorph.surjective z
  rw [D.carrierHomeomorph.symm_apply_apply]
  change _ ∈ verticalSpace D.carrier ((D.map (q.1.1, q.2)).1, (D.map (q.1.1, q.2)).2, q.1)
  rw [D.verticalSpace_carrier]
  exact ⟨_, rfl⟩

/-- The vertical space at a point is identified with `ℝ^n` by the framing. -/
noncomputable def triv (z : D.carrier) :
    verticalSpace D.carrier z.1 ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (LinearEquiv.ofBijective
    ((D.frameImage (D.carrierHomeomorph.symm z)).toLinearMap.codRestrict _ (D.frameImage_mem z))
    ⟨fun _ _ h => D.injective_frameImage _ (congrArg Subtype.val h), fun ⟨u, hu⟩ => by
      obtain ⟨q, rfl⟩ := D.carrierHomeomorph.surjective z
      have hu' : u ∈ verticalSpace D.carrier
          ((D.map (q.1.1, q.2)).1, (D.map (q.1.1, q.2)).2, q.1) := hu
      rw [D.verticalSpace_carrier] at hu'
      obtain ⟨b, rfl⟩ := hu'
      refine ⟨(D.frame q.1 q.2).symm b, Subtype.ext ?_⟩
      change D.frameImage (D.carrierHomeomorph.symm (D.carrierHomeomorph q))
        ((D.frame q.1 q.2).symm b) = _
      rw [D.carrierHomeomorph.symm_apply_apply, D.frameImage_apply,
        LinearEquiv.apply_symm_apply]
      rfl⟩).symm

/-- The framing inverts the image of the framing. -/
theorem frameImage_triv (z : D.carrier) (u : verticalSpace D.carrier z.1) :
    D.frameImage (D.carrierHomeomorph.symm z) (D.triv z u) = u.1 :=
  congrArg Subtype.val ((D.triv z).symm_apply_apply u)

/-- The family of closed framed manifolds as a simplex of the space of framed bordisms. -/
noncomputable def toStrSimplex :
    StrSimplex (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      r n n k l :=
  StrSimplex.ofContinuous D.toPBordSimplex (fun _ => PUnit.unit) continuous_const D.triv (by
    refine (Bundle.Trivial.isInducing_toProd PUnit.{1}
      (EuclideanSpace ℝ (Fin n))).continuous_iff.2 (continuous_const.prodMk ?_)
    refine continuous_of_injective_apply
      (A := fun p : verticalBundle D.carrier =>
        D.frameImage (D.carrierHomeomorph.symm ⟨p.1.1, p.2.1⟩))
      (u := fun p => p.1.2)
      (D.continuous_frameImage.comp (D.carrierHomeomorph.symm.continuous.comp
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _)))
      (continuous_snd.comp continuous_subtype_val)
      (fun p => D.injective_frameImage _) fun p => ?_
    exact D.frameImage_triv ⟨p.1.1, p.2.1⟩ ⟨p.1.2, p.2.2⟩)

/-- The family of closed framed manifolds as an `l`-simplex of the level `(1, …, 1)` of the
`Γ`-object of framed bordisms, at `⟨1⟩`. -/
noncomputable def simplex :
    StableStrTuple (EuclideanSpace ℝ (Fin n)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
      n n 1 k l :=
  ⟨(D.I, fun _ => D.toStrSimplex.graphInf), ⟨r, fun _ => ⟨D.toStrSimplex, rfl, rfl⟩⟩,
    Subsingleton.pairwise⟩

/-- The manifold of the simplex is the image of the family. -/
theorem support_simplex :
    GraphInf.support (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (D.simplex.1.2 0) =
      range fun q : ExtSimplex l × M =>
        Total.toInf ((D.map (q.1.1, q.2)).1, (D.map (q.1.1, q.2)).2, q.1) := by
  refine D.toStrSimplex.image_graphInf.trans ?_
  exact (range_comp _ _).symm

/-- The framing of the simplex at the parameter `s` sends the image of the framing of `M` at `s`
under the differential of the map at `s` to the vector framed. -/
theorem mem_simplex (s : ExtSimplex l) (x : M) (v : EuclideanSpace ℝ (Fin n)) :
    ((Total.toInf ((D.map (s.1, x)).1, (D.map (s.1, x)).2, s),
        (extendZero r (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ))
            (fun y => D.map (s.1, y)) x (D.frame s x v)).1,
          (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ))
            (fun y => D.map (s.1, y)) x (D.frame s x v)).2)),
      (⟨PUnit.unit, v⟩ : TotalSpace (EuclideanSpace ℝ (Fin n))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))))) ∈ D.simplex.1.2 0 := by
  let z : D.carrier := D.carrierHomeomorph (s, x)
  have hv : D.frameImage (s, x) v ∈ verticalSpace D.carrier z.1 := by
    have h := D.frameImage_mem z v
    rwa [D.carrierHomeomorph.symm_apply_apply] at h
  refine ⟨⟨(z.1, D.frameImage (s, x) v), z.2, hv⟩, Prod.ext rfl ?_⟩
  change (⟨PUnit.unit, D.triv z ⟨_, hv⟩⟩ : TotalSpace (EuclideanSpace ℝ (Fin n))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))) = _
  refine congrArg (TotalSpace.mk PUnit.unit) (D.injective_frameImage (s, x) ?_)
  have h := D.frameImage_triv z ⟨_, hv⟩
  rwa [D.carrierHomeomorph.symm_apply_apply] at h

end EmbeddedFamily

end HigherBord
