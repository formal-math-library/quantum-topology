import Canon.Bridge.Proofs.CGP.Graph.Realisation
import Canon.Lemmas.RibbonGraph.TangleBridge.Param
import Canon.Lemmas.Tangle.FramingClass
import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph.Isotopy

/-!
# Closed diagrams as embedded ribbon graphs

A diagram without free bases, put into normal form and moved into a manifold by an embedding of a
neighbourhood, gives a closed embedded ribbon graph: its annuli are the circles, its other ribbons
the arcs, both run in their directions with their side vectors as framings, and its squares are the
coupons. The colours are any colours of the ribbons and any labels of the coupons with the ends
that the graph prescribes.

## Main definitions

* `RibbonGraphB.Labelling`: colours for the ribbons and labels for the coupons.
* `RibbonGraphB.IsEmbeddingOn`: a map that embeds an open set of space.
* `RibbonGraphB.Diagram.Realisation.embedded`: the closed embedded ribbon graph.

## Main results

* `RibbonGraphB.Diagram.Realisation.image_embedded`: it covers the image of the diagram.
-/

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

universe v u v' u'

noncomputable section

namespace RibbonGraphB

/-- Colours for the ribbons and labels for the coupons, with the ends that the graph prescribes:
an end is directed upwards or downwards at its coupon as the ribbon is. -/
structure Labelling (Γ : RibbonGraphB) (κ : Type u')
    (Coupon : List (Canon.TangleEnd κ) → List (Canon.TangleEnd κ) → Type v') where
  /-- The colour of a ribbon. -/
  col : Fin Γ.ribbons → κ
  /-- The label of a coupon. -/
  lab : Fin Γ.coupons → Canon.CouponLabel κ Coupon
  bottom_eq : ∀ c, (lab c).bottom = (Γ.legs c false).map fun b => (col b.1, Γ.upward b true)
  top_eq : ∀ c, (lab c).top = (Γ.legs c true).map fun b => (col b.1, Γ.upward b false)

/-- A map of space embeds the open set `U` into a manifold. -/
structure IsEmbeddingOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (ψ : ℝ × ℝ × ℝ → M) (U : Set (ℝ × ℝ × ℝ)) : Prop where
  isOpen : IsOpen U
  smooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ ψ U
  injOn : InjOn ψ U
  immersed : ∀ p ∈ U, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ p)

/-- The ends in the two parameters. -/
theorem dirParam_end (d : Bool) (b : Fin 2) :
    dirParam d ((b : ℕ) : ℝ) = level (finTwoEquiv b == d) := by
  fin_cases b <;> cases d <;> simp [dirParam, level, finTwoEquiv]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B : Boundary C}

/-- A diagram between empty boundaries has no free base. -/
theorem not_isFree_empty (D : Diagram (Boundary.empty : Boundary C) Boundary.empty)
    (b : Fin D.graph.ribbons × Bool) : ¬ D.graph.IsFree b := fun hb => by
  obtain ⟨top, a, ha, -⟩ := D.free_end b hb
  cases top <;> simp [Boundary.empty] at ha

/-- The points of an annulus are those with parameters in the interval. -/
theorem strand_fract (D : Diagram A B) {r : Fin D.graph.ribbons}
    (hr : D.graph.annular r = true) (s : ℝ) : D.strand r (Int.fract s) = D.strand r s := by
  rw [Int.fract]
  simpa using ((D.annular_periodic r hr).1.int_mul ⌊s⌋).sub_eq (x := s)

/-- A point of an annulus belongs to the diagram. -/
theorem strand_mem_support_or (D : Diagram A B) (r : Fin D.graph.ribbons) {s : ℝ}
    (hs : D.graph.annular r = true ∨ s ∈ Icc (0 : ℝ) 1) : D.strand r s ∈ D.support := by
  refine Or.inl (mem_iUnion.2 ⟨r, ?_⟩)
  rcases hs with h | h
  · rw [← D.strand_fract h]
    exact mem_image_of_mem _ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  · exact mem_image_of_mem _ h

namespace Realisation

variable {D : Diagram A B} (R : D.Realisation)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {ψ : ℝ × ℝ × ℝ → M} {U : Set (ℝ × ℝ × ℝ)}

variable (I) (ψ) in
/-- A ribbon in the manifold, run in its direction, with its side vector. -/
def band (r : Fin D.graph.ribbons) (t : ℝ) : TangentBundle I M :=
  tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ
    ⟨D.strand r (dirParam (D.graph.dir r) t), R.side r (dirParam (D.graph.dir r) t)⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The core of a ribbon in the manifold. -/
theorem band_proj (r : Fin D.graph.ribbons) (t : ℝ) :
    (R.band I ψ r t).proj = ψ (D.strand r (dirParam (D.graph.dir r) t)) := rfl

omit [FiniteDimensional ℝ E] in
/-- A ribbon in the manifold is smooth where its core lies in the open set. -/
theorem contMDiffOn_band (hψ : IsEmbeddingOn I ψ U) (r : Fin D.graph.ribbons) {J : Set ℝ}
    (hJ : ∀ t ∈ J, D.strand r (dirParam (D.graph.dir r) t) ∈ U) :
    ContMDiffOn 𝓘(ℝ) I.tangent ∞ (R.band I ψ r) J := by
  have h1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ∞ (fun t =>
      (⟨D.strand r (dirParam (D.graph.dir r) t), R.side r (dirParam (D.graph.dir r) t)⟩ :
        TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))) := by
    have h2 := (((D.strand_contDiff r).comp (contDiff_dirParam (D.graph.dir r))).contMDiff).prodMk
      ((R.side_contDiff r).comp (contDiff_dirParam (D.graph.dir r))).contMDiff
    rw [chartedSpaceSelf_prod] at h2
    exact contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp h2
  have h3 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ).tangent I.tangent ∞
      (tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ) (Bundle.TotalSpace.proj ⁻¹' U) :=
    (hψ.smooth.contMDiffOn_tangentMapWithin (by simp) hψ.isOpen.uniqueMDiffOn).congr fun p hp =>
      (tangentMapWithin_eq_tangentMap (hψ.isOpen.uniqueMDiffOn _ hp)
        ((hψ.smooth.contMDiffAt (hψ.isOpen.mem_nhds hp)).mdifferentiableAt (by simp))).symm
  exact h3.comp h1.contMDiffOn hJ

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The velocity of a ribbon in the manifold. -/
theorem hasMFDerivAt_core (hψ : IsEmbeddingOn I ψ U) (r : Fin D.graph.ribbons) {t : ℝ}
    (ht : D.strand r (dirParam (D.graph.dir r) t) ∈ U) :
    ∃ L, HasMFDerivAt 𝓘(ℝ) I (fun u => ψ (D.strand r (dirParam (D.graph.dir r) u))) t L ∧
      L (1 : ℝ) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (D.strand r (dirParam (D.graph.dir r) t))
        (D.dirVel r (dirParam (D.graph.dir r) t)) := by
  have h1 : HasDerivAt (fun u => D.strand r (dirParam (D.graph.dir r) u))
      (D.dirVel r (dirParam (D.graph.dir r) t)) t :=
    (((D.strand_contDiff r).differentiable (by simp)) _).hasDerivAt.scomp t
      (hasDerivAt_dirParam (D.graph.dir r) t)
  have h2 := ((hψ.smooth.contMDiffAt (hψ.isOpen.mem_nhds ht)).mdifferentiableAt
    (by simp)).hasMFDerivAt
  refine ⟨_, HasMFDerivAt.comp (g := ψ) t h2 (hasMFDerivAt_iff_hasFDerivAt.2 h1.hasFDerivAt), ?_⟩
  show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ _ ((1 : ℝ) • D.dirVel r (dirParam (D.graph.dir r) t)) = _
  rw [one_smul]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The velocity of a ribbon in the manifold, within any set of parameters with unique
derivatives. -/
theorem velocity_band (hψ : IsEmbeddingOn I ψ U) (r : Fin D.graph.ribbons) {t : ℝ}
    (ht : D.strand r (dirParam (D.graph.dir r) t) ∈ U) {J : Set ℝ}
    (hJ : UniqueMDiffWithinAt 𝓘(ℝ) J t) :
    (mfderivWithin 𝓘(ℝ) I (fun u => (R.band I ψ r u).proj) J t (1 : ℝ) : E) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (D.strand r (dirParam (D.graph.dir r) t))
        (D.dirVel r (dirParam (D.graph.dir r) t)) := by
  obtain ⟨L, hL, hL1⟩ := hasMFDerivAt_core hψ r ht
  exact (DFunLike.congr_fun (hL.hasMFDerivWithinAt.mfderivWithin hJ) (1 : ℝ)).trans hL1

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Velocity and framing of a ribbon in the manifold are independent. -/
theorem independent_band (hψ : IsEmbeddingOn I ψ U) (r : Fin D.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hU : D.strand r s ∈ U) :
    LinearIndependent ℝ ![(mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (D.strand r s) (D.dirVel r s) : E),
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (D.strand r s) (R.side r s) : E)] := by
  have h := linearIndependent_of_det3_pos (R.side_pos r s hs)
  refine LinearIndependent.pair_iff.2 fun a b hab => LinearIndependent.pair_iff.1 h a b ?_
  refine (injective_iff_map_eq_zero _).1 (hψ.immersed _ hU) _ ?_
  refine (map_add _ _ _).trans ?_
  refine Eq.trans (congrArg₂ (· + ·) (map_smul _ a _) (map_smul _ b _)) hab

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A smooth map of the plane into the domain of the embedding of a reparametrised square, the
identity on the square. -/
theorem exists_clamp (hψ : IsEmbeddingOn I ψ U) (hU : D.support ⊆ U) (c : Fin D.graph.coupons) :
    ∃ ρ : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ ρ ∧ EqOn ρ id unitSquare ∧
      ∀ q, D.plaque c (shear (R.g c) (ρ q)) ∈ U := by
  have hW : IsOpen ((fun q => D.plaque c (shear (R.g c) q)) ⁻¹' U) :=
    hψ.isOpen.preimage ((D.plaque_contDiff c).continuous.comp
      (contDiff_shear (R.isSquareShear.contDiff c)).continuous)
  have hsub : unitSquare ⊆ (fun q => D.plaque c (shear (R.g c) q)) ⁻¹' U := fun q hq =>
    hU (Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ ((bijOn_shear (R.isSquareShear.contDiff c)
      (R.isSquareShear.side c) (R.isSquareShear.pos c)).mapsTo hq)⟩))
  obtain ⟨δ, hδ, hδU⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_cthickening_subset_open hW hsub
  obtain ⟨ρ, hρ, hρid, hρmem⟩ := TangleB.Curve.exists_contDiff_clamp hδ
  refine ⟨fun q => (ρ q.1, ρ q.2), (hρ.comp contDiff_fst).prodMk (hρ.comp contDiff_snd),
    fun q hq => Prod.ext (hρid _ hq.1) (hρid _ hq.2), fun q => hδU ?_⟩
  refine Metric.mem_cthickening_of_dist_le _
    ((projIcc (0 : ℝ) 1 zero_le_one (ρ q.1) : ℝ), (projIcc (0 : ℝ) 1 zero_le_one (ρ q.2) : ℝ))
    δ _ ⟨Subtype.prop _, Subtype.prop _⟩ ?_
  have key : ∀ x : ℝ, x ∈ Icc (-δ) (1 + δ) →
      dist x (projIcc (0 : ℝ) 1 zero_le_one x : ℝ) ≤ δ := fun x hx => by
    rw [coe_projIcc, Real.dist_eq, abs_le]
    rcases le_total x 0 with h | h <;> rcases le_total x 1 with h' | h' <;>
      simp only [h, h', min_eq_left, min_eq_right, max_eq_left, max_eq_right, zero_le_one] <;>
      constructor <;> linarith [hx.1, hx.2]
  exact max_le (key _ (hρmem _)) (key _ (hρmem _))

/-- A coupon in the manifold. -/
def coupon (hψ : IsEmbeddingOn I ψ U) (hU : D.support ⊆ U) (c : Fin D.graph.coupons)
    (q : ℝ × ℝ) : M :=
  ψ (D.plaque c (shear (R.g c) ((R.exists_clamp hψ hU c).choose q)))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- On the square a coupon in the manifold is the image of the reparametrised square. -/
theorem coupon_eq (hψ : IsEmbeddingOn I ψ U) (hU : D.support ⊆ U) (c : Fin D.graph.coupons)
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    R.coupon hψ hU c q = ψ (D.plaque c (shear (R.g c) q)) := by
  rw [coupon, (R.exists_clamp hψ hU c).choose_spec.2.1 hq]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A coupon in the manifold is smooth. -/
theorem contMDiff_coupon (hψ : IsEmbeddingOn I ψ U) (hU : D.support ⊆ U)
    (c : Fin D.graph.coupons) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (R.coupon hψ hU c) :=
  hψ.smooth.comp_contMDiff
    ((D.plaque_contDiff c).comp ((contDiff_shear (R.isSquareShear.contDiff c)).comp
      (R.exists_clamp hψ hU c).choose_spec.1)).contMDiff
    (R.exists_clamp hψ hU c).choose_spec.2.2

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The differential of a coupon in the manifold. -/
theorem differential_coupon (hψ : IsEmbeddingOn I ψ U) (hU : D.support ⊆ U)
    (c : Fin D.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) (v : ℝ × ℝ) :
    (Canon.differential 𝓘(ℝ, ℝ × ℝ) I (R.coupon hψ hU c) q v : E) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (D.plaque c (shear (R.g c) q))
        (fderiv ℝ (fun q => D.plaque c (shear (R.g c) q)) q v) := by
  obtain ⟨hρ, hid, hmem⟩ := (R.exists_clamp hψ hU c).choose_spec
  set ρ := (R.exists_clamp hψ hU c).choose
  have hK := (D.plaque_contDiff c).comp (contDiff_shear (R.isSquareShear.contDiff c))
  have hu : UniqueDiffWithinAt ℝ unitSquare q :=
    (UniqueDiffOn.prod uniqueDiffOn_Icc_zero_one uniqueDiffOn_Icc_zero_one) _ hq
  have hρd : fderiv ℝ ρ q = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    rw [← (hρ.differentiable (by simp) q).fderivWithin hu,
      fderivWithin_congr hid (hid hq), fderivWithin_id hu]
  have hρq : ρ q = q := hid hq
  have h1 : HasFDerivAt (fun q => D.plaque c (shear (R.g c) (ρ q)))
      ((fderiv ℝ (fun q => D.plaque c (shear (R.g c) q)) q).comp
        (ContinuousLinearMap.id ℝ (ℝ × ℝ))) q := by
    have := HasFDerivAt.comp (g := fun q => D.plaque c (shear (R.g c) q)) q
      ((hK.differentiable (by simp)) (ρ q)).hasFDerivAt (hρd ▸ (hρ.differentiable (by simp) q).hasFDerivAt)
    rwa [hρq] at this
  have hp : D.plaque c (shear (R.g c) (ρ q)) ∈ U := hmem q
  have h2 := ((hψ.smooth.contMDiffAt (hψ.isOpen.mem_nhds hp)).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have h3 := (HasMFDerivAt.comp (g := ψ) q h2 (hasMFDerivAt_iff_hasFDerivAt.2 h1)).mfderiv
  refine (DFunLike.congr_fun h3 v).trans ?_
  show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (D.plaque c (shear (R.g c) (ρ q))) _ = _
  rw [hρq]
  rfl

/-- The annuli of a diagram, numbered. -/
def loopIndex (D : Diagram A B) :
    Fin (Fintype.card {r : Fin D.graph.ribbons // D.graph.annular r = true}) ≃
      {r : Fin D.graph.ribbons // D.graph.annular r = true} :=
  (Fintype.equivFin _).symm

/-- The ribbons of a diagram that are not annuli, numbered. -/
def edgeIndex (D : Diagram A B) :
    Fin (Fintype.card {r : Fin D.graph.ribbons // D.graph.annular r = false}) ≃
      {r : Fin D.graph.ribbons // D.graph.annular r = false} :=
  (Fintype.equivFin _).symm

/-- Without free bases every base of a ribbon that is no annulus is a leg. -/
def legEquiv (hfree : ∀ b, ¬ D.graph.IsFree b) :
    D.graph.Leg ≃ {r : Fin D.graph.ribbons // D.graph.annular r = false} × Bool :=
  Equiv.ofBijective (fun ℓ => (⟨(D.graph.legEnd ℓ).1, D.graph.annular_legEnd ℓ⟩,
    (D.graph.legEnd ℓ).2)) ⟨fun ℓ ℓ' h => D.graph.legEnd_injective
      (Prod.ext (congrArg (fun x => x.1.1) h :) (congrArg Prod.snd h :)), fun b => by
      have h := hfree (b.1.1, b.2)
      simp only [IsFree, b.1.2, true_and, not_forall, not_not] at h
      obtain ⟨c, top, hm⟩ := h
      obtain ⟨i, hi⟩ := D.graph.exists_legEnd_eq hm
      exact ⟨⟨c, top, i⟩, Prod.ext (Subtype.ext (congrArg Prod.fst hi)) (congrArg Prod.snd hi : _)⟩⟩

variable {κ : Type u'} {Coupon : List (Canon.TangleEnd κ) → List (Canon.TangleEnd κ) → Type v'}
  (Λ : D.graph.Labelling κ Coupon)

/-- The places on the coupons are the legs. -/
def portEquiv : (Σ c, (Λ.lab c).Port) ≃ D.graph.Leg where
  toFun x := Sum.elim
    (fun j => ⟨x.1, false, j.cast (by rw [Λ.bottom_eq, List.length_map])⟩)
    (fun j => ⟨x.1, true, j.cast (by rw [Λ.top_eq, List.length_map])⟩) x.2
  invFun ℓ := ⟨ℓ.coupon, match ℓ with
    | ⟨c, false, j⟩ => Sum.inl (j.cast (by rw [Λ.bottom_eq, List.length_map]))
    | ⟨c, true, j⟩ => Sum.inr (j.cast (by rw [Λ.top_eq, List.length_map]))⟩
  left_inv := by rintro ⟨c, j | j⟩ <;> rfl
  right_inv := by rintro ⟨c, _ | _, j⟩ <;> rfl

/-- The place on a coupon is the equidistant place of its leg. -/
theorem portPoint_eq (c : Fin D.graph.coupons) (p : (Λ.lab c).Port) :
    (Λ.lab c).portPoint p = portAt (portEquiv Λ ⟨c, p⟩) := by
  rcases p with p | p
  · have e : ((Λ.lab c).bottom.length : ℝ) = (D.graph.legs c false).length := by
      rw [Λ.bottom_eq, List.length_map]
    simp [Canon.CouponLabel.portPoint, portEquiv, portAt, level, e]
  · have e : ((Λ.lab c).top.length : ℝ) = (D.graph.legs c true).length := by
      rw [Λ.top_eq, List.length_map]
    simp [Canon.CouponLabel.portPoint, portEquiv, portAt, level, e]

/-- The end at a place of a coupon. -/
theorem portEnd_eq (c : Fin D.graph.coupons) (p : (Λ.lab c).Port) :
    (Λ.lab c).portEnd p = (Λ.col (D.graph.legEnd (portEquiv Λ ⟨c, p⟩)).1,
      D.graph.upward (D.graph.legEnd (portEquiv Λ ⟨c, p⟩))
        !(portEquiv Λ ⟨c, p⟩).top) := by
  rcases p with p | p
  · show (Λ.lab c).bottom.get p = _
    rw [List.get_eq_getElem, List.getElem_of_eq (Λ.bottom_eq c), List.getElem_map]
    rfl
  · show (Λ.lab c).top.get p = _
    rw [List.get_eq_getElem, List.getElem_of_eq (Λ.top_eq c), List.getElem_map]
    rfl

/-- A strand arrives at a place exactly if its directed parameter ends there. -/
theorem arrives_eq (c : Fin D.graph.coupons) (p : (Λ.lab c).Port) :
    (Λ.lab c).arrives p = ((D.graph.legEnd (portEquiv Λ ⟨c, p⟩)).2 ==
      D.graph.dir (D.graph.legEnd (portEquiv Λ ⟨c, p⟩)).1) := by
  have h := congrArg Prod.snd (portEnd_eq Λ c p)
  rcases p with p | p
  · show ((Λ.lab c).bottom.get p).2 = _
    exact h.trans (by simp [upward, portEquiv])
  · show (!((Λ.lab c).top.get p).2) = _
    exact (congrArg Bool.not h).trans (by simp [upward, portEquiv])

/-- Where the ends of the arcs are. -/
def endpointEquiv (hfree : ∀ b, ¬ D.graph.IsFree b) :
    Fin (Fintype.card {r : Fin D.graph.ribbons // D.graph.annular r = false}) × Fin 2 ≃
      (Σ c, (Λ.lab c).Port) ⊕ Fin 0 :=
  (((edgeIndex D).prodCongr finTwoEquiv).trans
    ⟨fun x => (x.1, x.2 == D.graph.dir x.1.1), fun x => (x.1, x.2 == D.graph.dir x.1.1),
      fun x => Prod.ext rfl (by dsimp only; cases x.2 <;> cases D.graph.dir x.1.1 <;> rfl),
      fun x => Prod.ext rfl (by dsimp only; cases x.2 <;> cases D.graph.dir x.1.1 <;> rfl)⟩).trans
    ((legEquiv hfree).symm.trans ((portEquiv Λ).symm.trans (Equiv.sumEmpty _ _).symm))

/-- The end of a ribbon at a given place of a coupon. -/
theorem legEnd_of_endpointEquiv (hfree : ∀ b, ¬ D.graph.IsFree b)
    {i : Fin (Fintype.card {r : Fin D.graph.ribbons // D.graph.annular r = false})} {b : Fin 2}
    {x : Σ c, (Λ.lab c).Port} (h : endpointEquiv Λ hfree (i, b) = Sum.inl x) :
    D.graph.legEnd (portEquiv Λ x) =
      ((edgeIndex D i).1, finTwoEquiv b == D.graph.dir (edgeIndex D i).1) := by
  have h' : x = (portEquiv Λ).symm ((legEquiv hfree).symm
      (edgeIndex D i, finTwoEquiv b == D.graph.dir (edgeIndex D i).1)) := by
    simpa [endpointEquiv, eq_comm] using h
  have h2 := congrArg (legEquiv hfree) ((portEquiv Λ).eq_symm_apply.1 h')
  rw [Equiv.apply_symm_apply] at h2
  exact Prod.ext (congrArg (fun y => y.1.1) h2) (congrArg Prod.snd h2 : _)

variable (hψ : IsEmbeddingOn I ψ U) (hU : D.support ⊆ U) (hfree : ∀ b, ¬ D.graph.IsFree b)

/-- **A diagram without free bases, in normal form, as a closed embedded ribbon graph.** -/
def embedded : Canon.ClosedEmbeddedRibbonGraph κ Coupon I M :=
  ⟨{  numLoops := Fintype.card {r : Fin D.graph.ribbons // D.graph.annular r = true}
      numEdges := Fintype.card {r : Fin D.graph.ribbons // D.graph.annular r = false}
      numCoupons := D.graph.coupons
      numEnds := 0
      loop := fun i => R.band I ψ (loopIndex D i).1
      edge := fun i => R.band I ψ (edgeIndex D i).1
      coupon := R.coupon hψ hU
      loopColour := fun i => Λ.col (loopIndex D i).1
      edgeColour := fun i => Λ.col (edgeIndex D i).1
      label := Λ.lab
      endpoint := endpointEquiv Λ hfree
      isFramedLinkBand :=
        { smooth := fun i => contMDiffOn_univ.1 (R.contMDiffOn_band hψ _ fun t _ =>
            hU (D.strand_mem_support_or _ (Or.inl (loopIndex D i).2)))
          periodic := fun i t => by
            have hr := (loopIndex D i).2
            obtain ⟨h1, -⟩ := D.annular_periodic _ hr
            have h2 := R.side_periodic _ hr
            have key : ∀ (f : ℝ → ℝ × ℝ × ℝ), Function.Periodic f 1 →
                f (dirParam (D.graph.dir (loopIndex D i).1) (t + 1)) =
                  f (dirParam (D.graph.dir (loopIndex D i).1) t) := fun f hf => by
              cases D.graph.dir (loopIndex D i).1
              · simp only [dirParam, Bool.false_eq_true, if_false]
                rw [show (1 : ℝ) - (t + 1) = 1 - t - 1 by ring, hf.sub_eq]
              · simp only [dirParam, if_true, hf t]
            exact congrArg (tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ)
              (Bundle.TotalSpace.ext (key _ h1) (heq_of_eq (key _ h2)))
          injective := fun i j s t h => by
            simp only [band_proj] at h
            have hi := hU (D.strand_mem_support_or (loopIndex D i).1
              (s := dirParam (D.graph.dir (loopIndex D i).1) s) (Or.inl (loopIndex D i).2))
            have hj := hU (D.strand_mem_support_or (loopIndex D j).1
              (s := dirParam (D.graph.dir (loopIndex D j).1) t) (Or.inl (loopIndex D j).2))
            have h' := hψ.injOn hi hj h
            rw [← D.strand_fract (loopIndex D i).2, ← D.strand_fract (loopIndex D j).2] at h'
            obtain ⟨hr, hs⟩ := D.strand_injective _ _ _ _
              ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
              ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ h'
            obtain rfl : i = j := (loopIndex D).injective (Subtype.ext hr)
            refine ⟨rfl, ?_⟩
            have he : Int.fract (dirParam (D.graph.dir (loopIndex D i).1) s) =
                Int.fract (dirParam (D.graph.dir (loopIndex D i).1) t) := by
              refine hs.resolve_right fun h1 => (abs_sub_lt_iff.2 ⟨?_, ?_⟩).ne h1.2 <;>
                linarith [Int.fract_nonneg (dirParam (D.graph.dir (loopIndex D i).1) s),
                  Int.fract_lt_one (dirParam (D.graph.dir (loopIndex D i).1) s),
                  Int.fract_nonneg (dirParam (D.graph.dir (loopIndex D i).1) t),
                  Int.fract_lt_one (dirParam (D.graph.dir (loopIndex D i).1) t)]
            obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 he
            cases hd : D.graph.dir (loopIndex D i).1 <;> rw [hd] at hk
            · simp only [dirParam, Bool.false_eq_true, if_false] at hk
              exact ⟨k, by linarith⟩
            · simp only [dirParam, if_true] at hk
              exact ⟨-k, by push_cast; linarith⟩
          independent := fun i t => by
            have hr := (loopIndex D i).2
            set r := (loopIndex D i).1
            have e := R.velocity_band hψ r
              (hU (D.strand_mem_support_or r (s := dirParam (D.graph.dir r) t) (Or.inl hr)))
              (uniqueMDiffWithinAt_univ 𝓘(ℝ))
            rw [mfderivWithin_univ] at e
            obtain ⟨h1, h2⟩ := D.annular_periodic r hr
            have h3 := R.side_periodic r hr
            set u := dirParam (D.graph.dir r) t with hu
            have hf : ∀ {β : Type} (f : ℝ → β), Function.Periodic f 1 →
                f (Int.fract u) = f u := fun f hf => by
              rw [Int.fract]; simpa using (hf.int_mul ⌊u⌋).sub_eq (x := u)
            have h := R.independent_band hψ r ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩
              (hU (D.strand_mem_support_or r (Or.inl hr)))
            have hd : D.dirVel r (Int.fract u) = D.dirVel r u := by
              rw [dirVel, dirVel, hf _ fun x => deriv_add_one_of_periodic h1 x]
            rw [hd, hf _ h1, hf _ h3] at h
            rw [← e] at h
            exact h }
      smooth_edge := fun i => R.contMDiffOn_band hψ _ fun t ht =>
        hU (D.strand_mem_support_or _ (Or.inr (dirParam_mem_Icc ht)))
      independent_edge := fun i t ht => by
        have h := R.independent_band hψ (edgeIndex D i).1
          (s := dirParam (D.graph.dir (edgeIndex D i).1) t) (dirParam_mem_Icc ht)
          (hU (D.strand_mem_support_or _ (Or.inr (dirParam_mem_Icc ht))))
        rw [← R.velocity_band hψ (edgeIndex D i).1
          (hU (D.strand_mem_support_or _ (Or.inr (dirParam_mem_Icc ht))))
          ((uniqueDiffOn_Icc zero_lt_one _ ht).uniqueMDiffWithinAt)] at h
        exact h
      smooth_coupon := R.contMDiff_coupon hψ hU
      immersed_coupon := fun c p hp => by
        rw [Icc_prod_eq] at hp
        refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
        rw [R.differential_coupon hψ hU c hp] at hv
        exact (injective_iff_map_eq_zero _).1 (R.isSquareShear.plaque_immersion c hp) v
          ((injective_iff_map_eq_zero _).1 (hψ.immersed _ (hU (Or.inr (mem_iUnion.2
            ⟨c, mem_image_of_mem _ ((bijOn_shear (R.isSquareShear.contDiff c)
              (R.isSquareShear.side c) (R.isSquareShear.pos c)).mapsTo hp)⟩)))) _ hv)
      injOn_edge := fun p hp q hq h => by
        simp only [band_proj] at h
        have h' := hψ.injOn (hU (D.strand_mem_support_or _ (Or.inr (dirParam_mem_Icc hp))))
          (hU (D.strand_mem_support_or _ (Or.inr (dirParam_mem_Icc hq)))) h
        obtain ⟨hr, hs⟩ := D.strand_injective _ _ _ _ (dirParam_mem_Icc hp) (dirParam_mem_Icc hq) h'
        have hpq : p.1 = q.1 := (edgeIndex D).injective (Subtype.ext hr)
        refine Prod.ext hpq ?_
        have hs' := hs.resolve_right fun h1 => by simp [(edgeIndex D p.1).2] at h1
        rw [← hpq] at hs'
        simpa [dirParam_dirParam] using congrArg (dirParam (D.graph.dir (edgeIndex D p.1).1)) hs'
      injOn_coupon := fun p hp q hq h => by
        have hp' : p.2 ∈ unitSquare := (Icc_prod_eq (0 : ℝ × ℝ) 1).subset hp
        have hq' : q.2 ∈ unitSquare := (Icc_prod_eq (0 : ℝ × ℝ) 1).subset hq
        have hm : ∀ x : Fin D.graph.coupons × (ℝ × ℝ), x.2 ∈ unitSquare →
            D.plaque x.1 (shear (R.g x.1) x.2) ∈ D.support := fun x hx =>
          Or.inr (mem_iUnion.2 ⟨x.1, mem_image_of_mem _
            ((bijOn_shear (R.isSquareShear.contDiff x.1) (R.isSquareShear.side x.1)
              (R.isSquareShear.pos x.1)).mapsTo hx)⟩)
        simp only at h
        rw [R.coupon_eq hψ hU _ hp', R.coupon_eq hψ hU _ hq'] at h
        obtain ⟨h1, h2⟩ := R.isSquareShear.plaque_injective hp' hq'
          (hψ.injOn (hU (hm p hp')) (hU (hm q hq')) h)
        exact Prod.ext h1 h2
      loop_ne_edge := fun i j s t ht h => by
        simp only [band_proj] at h
        have h' := hψ.injOn (hU (D.strand_mem_support_or _ (Or.inl (loopIndex D i).2)))
          (hU (D.strand_mem_support_or _ (Or.inr (dirParam_mem_Icc ht)))) h
        rw [← D.strand_fract (loopIndex D i).2] at h'
        obtain ⟨hr, -⟩ := D.strand_injective _ _ _ _
          ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ (dirParam_mem_Icc ht) h'
        exact Bool.noConfusion ((loopIndex D i).2.symm.trans (hr ▸ (edgeIndex D j).2))
      loop_notMem_coupon := fun i s c => by
        rintro ⟨q, hq, h⟩
        rw [Icc_prod_eq] at hq
        rw [R.coupon_eq hψ hU c hq, band_proj] at h
        have hm := (bijOn_shear (R.isSquareShear.contDiff c) (R.isSquareShear.side c)
          (R.isSquareShear.pos c)).mapsTo hq
        have h' := hψ.injOn (hU (D.strand_mem_support_or _ (Or.inl (loopIndex D i).2)))
          (hU (Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hm⟩))) h.symm
        rw [← D.strand_fract (loopIndex D i).2] at h'
        obtain ⟨e, top, hl, -⟩ := D.strand_plaque _ c _ _
          ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ hm h'
        exact D.graph.annular_not_leg _ _ _ _ (loopIndex D i).2 hl
      edge_notMem_coupon := fun i t ht c => by
        rintro ⟨q, hq, h⟩
        rw [Icc_prod_eq] at hq
        rw [R.coupon_eq hψ hU c hq, band_proj] at h
        have hm := (bijOn_shear (R.isSquareShear.contDiff c) (R.isSquareShear.side c)
          (R.isSquareShear.pos c)).mapsTo hq
        have h' := hψ.injOn
          (hU (D.strand_mem_support_or _ (Or.inr (dirParam_mem_Icc (Ioo_subset_Icc_self ht)))))
          (hU (Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hm⟩))) h.symm
        obtain ⟨e, top, -, hs, -⟩ := D.strand_plaque _ c _ _
          (dirParam_mem_Icc (Ioo_subset_Icc_self ht)) hm h'
        have := dirParam_mem_Ioo (d := D.graph.dir (edgeIndex D i).1) ht
        rw [hs] at this
        cases e <;> simp [level] at this
      end_notMem_coupon := fun i b e => e.elim0
      attached := fun i b c p h => by
        have hl := legEnd_of_endpointEquiv Λ hfree h
        have hp := portPoint_eq Λ c p
        have hd := dirParam_end (D.graph.dir (edgeIndex D i).1) b
        set ℓ := portEquiv Λ ⟨c, p⟩ with hℓ
        have hc : ℓ.coupon = c := by rcases p with p | p <;> rfl
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [portEnd_eq, ← hℓ, hl]
        · rw [arrives_eq, ← hℓ, hl]
          fin_cases b <;> cases D.graph.dir (edgeIndex D i).1 <;> simp [finTwoEquiv]
        all_goals
          have hsq : portAt ℓ ∈ unitSquare := portAt_mem ℓ
          have hbase := (D.isLegAt_leg ℓ).1
          rw [hl, ← hd] at hbase
        · rw [hp, ← hc, R.coupon_eq hψ hU _ hsq, R.isSquareShear.shear_port, band_proj, hbase]
          rfl
        · obtain ⟨β, hβ, hv⟩ := R.isSquareShear.dirVel_leg ℓ
          obtain ⟨γ, hγ, hs⟩ := R.side_leg ℓ
          rw [hl, ← hd] at hv hs
          have hmem : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
          have hvel := R.velocity_band hψ (edgeIndex D i).1
            (hU (D.strand_mem_support_or _ (Or.inr (dirParam_mem_Icc hmem))))
            ((uniqueDiffOn_Icc zero_lt_one _ hmem).uniqueMDiffWithinAt)
          have hpt : D.plaque ℓ.coupon (shear (R.g ℓ.coupon) (portAt ℓ)) =
              D.strand (edgeIndex D i).1 (dirParam (D.graph.dir (edgeIndex D i).1) (b : ℕ)) := by
            rw [R.isSquareShear.shear_port, hbase]
            rfl
          refine ⟨legSign D.graph ℓ * β, γ * -legSign D.graph ℓ, ?_, ?_, ?_, ?_⟩
          · have he : ((Λ.lab c).portEnd p).2 =
                D.graph.upward (D.graph.legEnd ℓ) !ℓ.top := congrArg Prod.snd (portEnd_eq Λ c p)
            rw [he, legSign]
            cases D.graph.upward (D.graph.legEnd ℓ) !ℓ.top <;> simp [outward, hβ]
          · nlinarith [mul_pos hβ hγ, legSign_mul_self D.graph ℓ]
          · refine hvel.trans ?_
            rw [hv, hp, ← hc, R.differential_coupon hψ hU _ hsq, hpt]
            exact map_smul _ _ _
          · show (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ _ _ : E) = _
            rw [hs, baseSide, smul_smul, hp, ← hc, R.differential_coupon hψ hU _ hsq, hpt]
            exact map_smul _ _ _ }, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- **The embedded graph covers the image of the diagram.** -/
theorem image_embedded : (R.embedded Λ hψ hU hfree).1.image = ψ '' D.support := by
  have hsq : ∀ c, R.coupon hψ hU c '' Icc (0 : ℝ × ℝ) 1 = ψ '' (D.plaque c '' unitSquare) := by
    intro c
    rw [show Icc (0 : ℝ × ℝ) 1 = unitSquare from Icc_prod_eq 0 1, image_congr (f := R.coupon hψ hU c)
      (g := fun q => ψ (D.plaque c (shear (R.g c) q))) fun q hq => R.coupon_eq hψ hU c hq]
    conv_rhs => rw [← (bijOn_shear (R.isSquareShear.contDiff c) (R.isSquareShear.side c)
        (R.isSquareShear.pos c)).image_eq, image_image, image_image]
  have hpar : ∀ d, dirParam d '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := fun d =>
    Subset.antisymm (image_subset_iff.2 fun t ht => dirParam_mem_Icc ht)
      fun t ht => ⟨dirParam d t, dirParam_mem_Icc ht, dirParam_dirParam d t⟩
  apply Subset.antisymm
  · rintro x (hx | hx)
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx |>.imp fun e => id
      rcases e with i | i
      · exact ⟨_, D.strand_mem_support_or _ (Or.inl (loopIndex D i).2), rfl⟩
      · exact ⟨_, D.strand_mem_support_or _ (Or.inr (dirParam_mem_Icc ht)), rfl⟩
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hx
      exact image_mono (subset_union_of_subset_right (subset_iUnion
        (fun c => D.plaque c '' unitSquare) c) _) ((hsq c).subset hc)
  · rintro x ⟨p, hp | hp, rfl⟩
    · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp |>.imp fun e => id
      refine Or.inl (mem_iUnion.2 ?_)
      cases ha : D.graph.annular r
      · refine ⟨Sum.inr ((edgeIndex D).symm ⟨r, ha⟩), dirParam (D.graph.dir r) s, ?_, ?_⟩
        · exact dirParam_mem_Icc hs
        · show ψ (D.strand (edgeIndex D _).1 _) = _
          rw [Equiv.apply_symm_apply, dirParam_dirParam]
      · refine ⟨Sum.inl ((loopIndex D).symm ⟨r, ha⟩), dirParam (D.graph.dir r) s, mem_univ _, ?_⟩
        show ψ (D.strand (loopIndex D _).1 _) = _
        rw [Equiv.apply_symm_apply, dirParam_dirParam]
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hp
      exact Or.inr (mem_iUnion.2 ⟨c, (hsq c).superset (mem_image_of_mem _ hc)⟩)

end Realisation

end Diagram

end RibbonGraphB

end
