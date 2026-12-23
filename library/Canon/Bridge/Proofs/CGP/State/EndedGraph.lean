/-
Diagrams with free ends as embedded ribbon graphs.
-/
import Canon.Bridge.Proofs.CGP.State.EndedPath

/-!
# Diagrams with free ends as embedded ribbon graphs

A diagram in normal form, moved into a manifold by an embedding of a neighbourhood of its part in
the open cube and followed near every free end by a framed curve, gives an embedded ribbon graph
whose free ends are the starts of these curves.

## Main definitions

* `RibbonGraphB.Diagram.Realisation.ended`: the embedded ribbon graph.

## Main results

* `RibbonGraphB.Diagram.Realisation.exists_strand_ended`: every ribbon is met.
* `RibbonGraphB.Diagram.Realisation.image_ended`: the points it covers.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped Manifold ContDiff Topology

universe v u v' u'

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- A base of a ribbon that is no annulus is a leg or is free. -/
def baseEquiv (D : Diagram A B) :
    {r : Fin D.graph.ribbons // D.graph.annular r = false} × Bool ≃
      D.graph.Leg ⊕ {b // D.graph.IsFree b} :=
  (Equiv.ofBijective (Sum.elim
      (fun ℓ => ((⟨(D.graph.legEnd ℓ).1, D.graph.annular_legEnd ℓ⟩ :
        {r : Fin D.graph.ribbons // D.graph.annular r = false}), (D.graph.legEnd ℓ).2))
      fun b : {b // D.graph.IsFree b} => (⟨b.1.1, b.2.1⟩, b.1.2)) <| by
    constructor
    · rintro (ℓ | b) (ℓ' | b') h
      · exact congrArg Sum.inl (D.graph.legEnd_injective
          (Prod.ext (congrArg (fun x => x.1.1) h :) (congrArg Prod.snd h :)))
      · exact absurd (D.graph.legEnd_mem ℓ) ((show b'.1 = D.graph.legEnd ℓ from
          Prod.ext (congrArg (fun x => x.1.1) h :).symm (congrArg Prod.snd h :).symm) ▸ b'.2.2 _ _)
      · exact absurd (D.graph.legEnd_mem ℓ') ((show b.1 = D.graph.legEnd ℓ' from
          Prod.ext (congrArg (fun x => x.1.1) h :) (congrArg Prod.snd h :)) ▸ b.2.2 _ _)
      · exact congrArg Sum.inr (Subtype.ext
          (Prod.ext (congrArg (fun x => x.1.1) h :) (congrArg Prod.snd h :)))
    · rintro ⟨⟨r, hr⟩, e⟩
      by_cases h : D.graph.IsFree (r, e)
      · exact ⟨Sum.inr ⟨(r, e), h⟩, rfl⟩
      · simp only [IsFree, hr, true_and, not_forall, not_not] at h
        obtain ⟨c, top, hm⟩ := h
        obtain ⟨i, hi⟩ := D.graph.exists_legEnd_eq hm
        exact ⟨Sum.inl ⟨c, top, i⟩,
          Prod.ext (Subtype.ext (congrArg Prod.fst hi)) (congrArg Prod.snd hi :)⟩).symm

namespace Realisation

variable {D : Diagram A B} (R : D.Realisation)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {ψ : ℝ × ℝ × ℝ → M} {U : Set (ℝ × ℝ × ℝ)}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A smooth map of the plane, the identity on the square, whose reparametrised square stays in
the domain of the embedding. -/
theorem exists_endedClamp (hψ : IsEmbeddingOn I ψ U) (hU : D.support ∩ openCube ⊆ U)
    (c : Fin D.graph.coupons) :
    ∃ ρ : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ ρ ∧ EqOn ρ id unitSquare ∧
      ∀ q, D.plaque c (shear (R.g c) (ρ q)) ∈ U := by
  have hW : IsOpen ((fun q => D.plaque c (shear (R.g c) q)) ⁻¹' U) :=
    hψ.isOpen.preimage ((D.plaque_contDiff c).continuous.comp
      (contDiff_shear (R.isSquareShear.contDiff c)).continuous)
  have hsub : unitSquare ⊆ (fun q => D.plaque c (shear (R.g c) q)) ⁻¹' U := fun q hq => by
    have hm := (bijOn_shear (R.isSquareShear.contDiff c) (R.isSquareShear.side c)
      (R.isSquareShear.pos c)).mapsTo hq
    exact hU ⟨Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hm⟩), D.plaque_mem_openCube c _ hm⟩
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
def endedCoupon (hψ : IsEmbeddingOn I ψ U) (hU : D.support ∩ openCube ⊆ U)
    (c : Fin D.graph.coupons) (q : ℝ × ℝ) : M :=
  ψ (D.plaque c (shear (R.g c) ((R.exists_endedClamp hψ hU c).choose q)))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- On the square a coupon in the manifold is the image of the reparametrised square. -/
theorem endedCoupon_eq (hψ : IsEmbeddingOn I ψ U) (hU : D.support ∩ openCube ⊆ U)
    (c : Fin D.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    R.endedCoupon hψ hU c q = ψ (D.plaque c (shear (R.g c) q)) := by
  rw [endedCoupon, (R.exists_endedClamp hψ hU c).choose_spec.2.1 hq]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The differential of a coupon in the manifold. -/
theorem differential_endedCoupon (hψ : IsEmbeddingOn I ψ U) (hU : D.support ∩ openCube ⊆ U)
    (c : Fin D.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) (v : ℝ × ℝ) :
    (Canon.differential 𝓘(ℝ, ℝ × ℝ) I (R.endedCoupon hψ hU c) q v : E) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (D.plaque c (shear (R.g c) q))
        (fderiv ℝ (fun q => D.plaque c (shear (R.g c) q)) q v) := by
  obtain ⟨hρ, hid, hmem⟩ := (R.exists_endedClamp hψ hU c).choose_spec
  set ρ := (R.exists_endedClamp hψ hU c).choose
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
      ((hK.differentiable (by simp)) (ρ q)).hasFDerivAt
      (hρd ▸ (hρ.differentiable (by simp) q).hasFDerivAt)
    rwa [hρq] at this
  have hp : D.plaque c (shear (R.g c) (ρ q)) ∈ U := hmem q
  have h2 := ((hψ.smooth.contMDiffAt (hψ.isOpen.mem_nhds hp)).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have h3 := (HasMFDerivAt.comp (g := ψ) q h2 (hasMFDerivAt_iff_hasFDerivAt.2 h1)).mfderiv
  refine (DFunLike.congr_fun h3 v).trans ?_
  show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (D.plaque c (shear (R.g c) (ρ q))) _ = _
  rw [hρq]
  rfl

variable {κ : Type u'} {Coupon : List (Canon.TangleEnd κ) → List (Canon.TangleEnd κ) → Type v'}
  (Λ : D.graph.Labelling κ Coupon) {n : ℕ} (ends : {b // D.graph.IsFree b} ≃ Fin n)
  (F : ∀ b, D.graph.IsFree b → D.EndFlow I ψ U b)

/-- Where the ends of the arcs are. -/
def endedEndpoint :
    Fin (Fintype.card {r : Fin D.graph.ribbons // D.graph.annular r = false}) × Fin 2 ≃
      (Σ c, (Λ.lab c).Port) ⊕ Fin n :=
  (((edgeIndex D).prodCongr finTwoEquiv).trans
    ⟨fun x => (x.1, x.2 == D.graph.dir x.1.1), fun x => (x.1, x.2 == D.graph.dir x.1.1),
      fun x => Prod.ext rfl (by dsimp only; cases x.2 <;> cases D.graph.dir x.1.1 <;> rfl),
      fun x => Prod.ext rfl (by dsimp only; cases x.2 <;> cases D.graph.dir x.1.1 <;> rfl)⟩).trans
    (D.baseEquiv.trans (Equiv.sumCongr (portEquiv Λ).symm ends))

/-- The base of a ribbon at a place of a coupon or at a free end. -/
theorem base_endedEndpoint
    (i : Fin (Fintype.card {r : Fin D.graph.ribbons // D.graph.annular r = false})) (b : Fin 2) :
    Sum.elim (fun x => D.graph.legEnd (portEquiv Λ x)) (fun k => (ends.symm k).1)
        (endedEndpoint Λ ends (i, b)) =
      ((edgeIndex D i).1, finTwoEquiv b == D.graph.dir (edgeIndex D i).1) := by
  have key : ∀ z, Sum.elim D.graph.legEnd (fun b : {b // D.graph.IsFree b} => b.1)
      (D.baseEquiv z) = (z.1.1, z.2) := fun z => by
    obtain ⟨x, rfl⟩ := D.baseEquiv.symm.surjective z
    rw [Equiv.apply_symm_apply]
    rcases x with ℓ | b <;> rfl
  rw [← key (edgeIndex D i, finTwoEquiv b == D.graph.dir (edgeIndex D i).1)]
  simp only [endedEndpoint, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.coe_fn_mk, Equiv.sumCongr_apply]
  rcases D.baseEquiv (edgeIndex D i, finTwoEquiv b == D.graph.dir (edgeIndex D i).1) with ℓ | b <;>
    simp

variable (hψ : IsEmbeddingOn I ψ U) (hU : D.support ∩ openCube ⊆ U)

/-- The band of an arc. -/
def endedEdge (i : Fin (Fintype.card {r : Fin D.graph.ribbons // D.graph.annular r = false})) :
    ℝ → TangentBundle I M :=
  (R.exists_isEndedPath F hψ hU (r := (edgeIndex D i).1)).choose_spec.choose

/-- The change of parameter of an arc. -/
def endedParam (i : Fin (Fintype.card {r : Fin D.graph.ribbons // D.graph.annular r = false})) :
    ℝ → ℝ :=
  (R.exists_isEndedPath F hψ hU (r := (edgeIndex D i).1)).choose

omit [FiniteDimensional ℝ E] in
/-- The band of an arc is ended by the flows. -/
theorem isEndedPath_endedEdge
    (i : Fin (Fintype.card {r : Fin D.graph.ribbons // D.graph.annular r = false})) :
    R.IsEndedPath F (edgeIndex D i).1 (R.endedParam F hψ hU i) (R.endedEdge F hψ hU i) :=
  (R.exists_isEndedPath F hψ hU (r := (edgeIndex D i).1)).choose_spec.choose_spec

omit [FiniteDimensional ℝ E] in
/-- A point of an arc is the image of a point of its ribbon in the cube, or the start of the
flow at a free end. -/
theorem endedEdge_point
    (i : Fin (Fintype.card {r : Fin D.graph.ribbons // D.graph.annular r = false})) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (∃ s ∈ Icc (0 : ℝ) 1, s = dirParam (D.graph.dir (edgeIndex D i).1) (R.endedParam F hψ hU i t) ∧
      (R.endedEdge F hψ hU i t).proj = ψ (D.strand (edgeIndex D i).1 s) ∧
      D.strand (edgeIndex D i).1 s ∈ U ∧ D.strand (edgeIndex D i).1 s ∈ openCube) ∨
    ∃ (b : Fin 2) (h : D.graph.IsFree ((edgeIndex D i).1,
        finTwoEquiv b == D.graph.dir (edgeIndex D i).1)),
      t = ((b : ℕ) : ℝ) ∧ R.endedEdge F hψ hU i t = (F _ h).flow 0 := by
  have hp := R.isEndedPath_endedEdge F hψ hU i
  set r := (edgeIndex D i).1
  have hlev : ∀ b : Fin 2, dirParam (D.graph.dir r) ((b : ℕ) : ℝ) =
      level (finTwoEquiv b == D.graph.dir r) := fun b => dirParam_end _ b
  have hmem : ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) 1 →
      (∀ e, D.graph.IsFree (r, e) → dirParam (D.graph.dir r) u ≠ level e) →
      D.strand r (dirParam (D.graph.dir r) u) ∈ U ∧
        D.strand r (dirParam (D.graph.dir r) u) ∈ openCube := fun {u} hu hne =>
    strand_mem_of_inter_openCube hU (Or.inr (dirParam_mem_Icc hu)) hne
  have hends : ∀ b : Fin 2, t = ((b : ℕ) : ℝ) → R.endedParam F hψ hU i t = t := fun b hb => by
    obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
    · simp only [Fin.val_zero, Nat.cast_zero] at hb
      rw [hb, hp.zero]
    · simp only [Fin.val_one, Nat.cast_one] at hb
      rw [hb, hp.one]
  by_cases hend : ∃ b : Fin 2, t = ((b : ℕ) : ℝ) ∧
      D.graph.IsFree (r, finTwoEquiv b == D.graph.dir r)
  · obtain ⟨b, rfl, h⟩ := hend
    exact Or.inr ⟨b, h, rfl, (hp.free b h).1⟩
  left
  have hθ : R.endedParam F hψ hU i t ∈ Icc (0 : ℝ) 1 :=
    ⟨hp.zero ▸ hp.strictMono.monotone ht.1, hp.one ▸ hp.strictMono.monotone ht.2⟩
  have hne : ∀ e, D.graph.IsFree (r, e) →
      dirParam (D.graph.dir r) (R.endedParam F hψ hU i t) ≠ level e := fun e he hse => by
    obtain ⟨b, hb⟩ : ∃ b : Fin 2, (finTwoEquiv b == D.graph.dir r) = e := by
      refine ⟨finTwoEquiv.symm (e == D.graph.dir r), ?_⟩
      rw [Equiv.apply_symm_apply]
      cases e <;> cases D.graph.dir r <;> rfl
    rw [← hb, ← hlev b] at hse
    have hu : R.endedParam F hψ hU i t = ((b : ℕ) : ℝ) := by
      simpa [dirParam_dirParam] using congrArg (dirParam (D.graph.dir r)) hse
    refine hend ⟨b, hp.strictMono.injective (hu.trans ?_), hb ▸ he⟩
    obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
    · simp [hp.zero]
    · simp [hp.one]
  refine ⟨_, dirParam_mem_Icc hθ, rfl, ?_, hmem hθ hne⟩
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · have hb : t = (((0 : Fin 2) : ℕ) : ℝ) := by simp [← h0]
    rw [hends 0 hb, hb, (hp.attached 0 fun h => hend ⟨0, hb, h⟩).1]
    rfl
  rcases eq_or_lt_of_le ht.2 with h1 | h1
  · have hb : t = (((1 : Fin 2) : ℕ) : ℝ) := by simp [h1]
    rw [hends 1 hb, hb, (hp.attached 1 fun h => hend ⟨1, hb, h⟩).1]
    rfl
  rw [(hp.inside t ⟨h0, h1⟩).2.1]
  rfl

variable (hout : ∀ b hb, ((F b hb).flow 0).proj ∉ ψ '' U)
  (hinj : ∀ b hb b' hb', ((F b hb).flow 0).proj = ((F b' hb').flow 0).proj → b = b')

/-- **A diagram in normal form with its free ends on flows, as an embedded ribbon graph.** -/
def ended : Canon.EmbeddedRibbonGraph κ Coupon I M where
  numLoops := Fintype.card {r : Fin D.graph.ribbons // D.graph.annular r = true}
  numEdges := Fintype.card {r : Fin D.graph.ribbons // D.graph.annular r = false}
  numCoupons := D.graph.coupons
  numEnds := n
  loop i := R.band I ψ (loopIndex D i).1
  edge := R.endedEdge F hψ hU
  coupon := R.endedCoupon hψ hU
  loopColour i := Λ.col (loopIndex D i).1
  edgeColour i := Λ.col (edgeIndex D i).1
  label := Λ.lab
  endpoint := endedEndpoint Λ ends
  isFramedLinkBand :=
    { smooth := fun i => contMDiffOn_univ.1 (R.contMDiffOn_band hψ _ fun t _ =>
        (strand_mem_of_inter_openCube hU (Or.inl (loopIndex D i).2)
          fun e he => absurd he.1 (by simp [(loopIndex D i).2])).1)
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
        have hmem : ∀ k u, D.strand (loopIndex D k).1 u ∈ U := fun k u =>
          (strand_mem_of_inter_openCube hU (Or.inl (loopIndex D k).2)
            fun e he => absurd he.1 (by simp [(loopIndex D k).2])).1
        simp only [band_proj] at h
        have h' := hψ.injOn (hmem i _) (hmem j _) h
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
        have hmem : ∀ u, D.strand r u ∈ U := fun u =>
          (strand_mem_of_inter_openCube hU (Or.inl hr) fun e he => absurd he.1 (by simp [hr])).1
        have e := R.velocity_band hψ r (hmem (dirParam (D.graph.dir r) t))
          (uniqueMDiffWithinAt_univ 𝓘(ℝ))
        rw [mfderivWithin_univ] at e
        obtain ⟨h1, h2⟩ := D.annular_periodic r hr
        have h3 := R.side_periodic r hr
        set u := dirParam (D.graph.dir r) t with hu
        have hf : ∀ {β : Type} (f : ℝ → β), Function.Periodic f 1 →
            f (Int.fract u) = f u := fun f hf => by
          rw [Int.fract]; simpa using (hf.int_mul ⌊u⌋).sub_eq (x := u)
        have h := R.independent_band hψ r ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩ (hmem _)
        have hd : D.dirVel r (Int.fract u) = D.dirVel r u := by
          rw [dirVel, dirVel, hf _ fun x => deriv_add_one_of_periodic h1 x]
        rw [hd, hf _ h1, hf _ h3] at h
        rw [← e] at h
        exact h }
  smooth_edge i := (R.isEndedPath_endedEdge F hψ hU i).smooth
  independent_edge i t ht := (R.isEndedPath_endedEdge F hψ hU i).independent t ht
  smooth_coupon c := hψ.smooth.comp_contMDiff
    ((D.plaque_contDiff c).comp ((contDiff_shear (R.isSquareShear.contDiff c)).comp
      (R.exists_endedClamp hψ hU c).choose_spec.1)).contMDiff
    (R.exists_endedClamp hψ hU c).choose_spec.2.2
  immersed_coupon c p hp := by
    rw [Icc_prod_eq] at hp
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [R.differential_endedCoupon hψ hU c hp] at hv
    have hm := (bijOn_shear (R.isSquareShear.contDiff c) (R.isSquareShear.side c)
      (R.isSquareShear.pos c)).mapsTo hp
    exact (injective_iff_map_eq_zero _).1 (R.isSquareShear.plaque_immersion c hp) v
      ((injective_iff_map_eq_zero _).1 (hψ.immersed _ (hU ⟨Or.inr (mem_iUnion.2
        ⟨c, mem_image_of_mem _ hm⟩), D.plaque_mem_openCube c _ hm⟩)) _ hv)
  injOn_edge := by
    rintro ⟨i, t⟩ ht ⟨j, u⟩ hu h
    change (R.endedEdge F hψ hU i t).proj = (R.endedEdge F hψ hU j u).proj at h
    rcases R.endedEdge_point F hψ hU i ht with ⟨s, hs, hse, hp, hm, -⟩ | ⟨b, hb, rfl, hp⟩ <;>
      rcases R.endedEdge_point F hψ hU j hu with ⟨s', hs', hse', hp', hm', -⟩ | ⟨b', hb', rfl, hp'⟩
    · rw [hp, hp'] at h
      obtain ⟨hr, hss⟩ := D.strand_injective _ _ _ _ hs hs' (hψ.injOn hm hm' h)
      obtain rfl : i = j := (edgeIndex D).injective (Subtype.ext hr)
      have hss' := hss.resolve_right fun h1 => by simp [(edgeIndex D i).2] at h1
      refine Prod.ext rfl ((R.isEndedPath_endedEdge F hψ hU i).strictMono.injective ?_)
      rw [hse, hse'] at hss'
      simpa [dirParam_dirParam] using congrArg (dirParam (D.graph.dir (edgeIndex D i).1)) hss'
    · rw [hp, hp'] at h
      exact absurd (h ▸ mem_image_of_mem ψ hm) (hout _ hb')
    · rw [hp, hp'] at h
      exact absurd (h.symm ▸ mem_image_of_mem ψ hm') (hout _ hb)
    · rw [hp, hp'] at h
      have e := hinj _ hb _ hb' h
      obtain rfl : i = j := (edgeIndex D).injective (Subtype.ext (congrArg Prod.fst e :))
      obtain rfl : b = b' := by
        have e2 := congrArg Prod.snd e
        revert e2
        dsimp only
        fin_cases b <;> fin_cases b' <;> cases D.graph.dir (edgeIndex D i).1 <;> decide
      rfl
  injOn_coupon := fun p hp q hq h => by
    have hp' : p.2 ∈ unitSquare := (Icc_prod_eq (0 : ℝ × ℝ) 1).subset hp
    have hq' : q.2 ∈ unitSquare := (Icc_prod_eq (0 : ℝ × ℝ) 1).subset hq
    have hm : ∀ x : Fin D.graph.coupons × (ℝ × ℝ), x.2 ∈ unitSquare →
        D.plaque x.1 (shear (R.g x.1) x.2) ∈ U := fun x hx => by
      have hm := (bijOn_shear (R.isSquareShear.contDiff x.1) (R.isSquareShear.side x.1)
        (R.isSquareShear.pos x.1)).mapsTo hx
      exact hU ⟨Or.inr (mem_iUnion.2 ⟨x.1, mem_image_of_mem _ hm⟩),
        D.plaque_mem_openCube _ _ hm⟩
    simp only at h
    rw [R.endedCoupon_eq hψ hU _ hp', R.endedCoupon_eq hψ hU _ hq'] at h
    obtain ⟨h1, h2⟩ := R.isSquareShear.plaque_injective hp' hq'
      (hψ.injOn (hm p hp') (hm q hq') h)
    exact Prod.ext h1 h2
  loop_ne_edge i j s t ht h := by
    have hi := (strand_mem_of_inter_openCube hU (r := (loopIndex D i).1)
      (s := dirParam (D.graph.dir (loopIndex D i).1) s) (Or.inl (loopIndex D i).2)
      fun e he => absurd he.1 (by simp [(loopIndex D i).2])).1
    rw [band_proj] at h
    rcases R.endedEdge_point F hψ hU j ht with ⟨s', hs', -, hp, hm, -⟩ | ⟨b, hb, -, hp⟩
    · rw [hp] at h
      have h' := hψ.injOn hi hm h
      rw [← D.strand_fract (loopIndex D i).2] at h'
      obtain ⟨hr, -⟩ := D.strand_injective _ _ _ _
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ hs' h'
      exact Bool.noConfusion ((loopIndex D i).2.symm.trans (hr ▸ (edgeIndex D j).2))
    · rw [hp] at h
      exact hout _ hb (h ▸ mem_image_of_mem ψ hi)
  loop_notMem_coupon i s c := by
    rintro ⟨q, hq, h⟩
    rw [Icc_prod_eq] at hq
    rw [R.endedCoupon_eq hψ hU c hq, band_proj] at h
    have hm := (bijOn_shear (R.isSquareShear.contDiff c) (R.isSquareShear.side c)
      (R.isSquareShear.pos c)).mapsTo hq
    have hi := (strand_mem_of_inter_openCube hU (r := (loopIndex D i).1)
      (s := dirParam (D.graph.dir (loopIndex D i).1) s) (Or.inl (loopIndex D i).2)
      fun e he => absurd he.1 (by simp [(loopIndex D i).2])).1
    have h' := hψ.injOn hi (hU ⟨Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hm⟩),
      D.plaque_mem_openCube c _ hm⟩) h.symm
    rw [← D.strand_fract (loopIndex D i).2] at h'
    obtain ⟨e, top, hl, -⟩ := D.strand_plaque _ c _ _
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ hm h'
    exact D.graph.annular_not_leg _ _ _ _ (loopIndex D i).2 hl
  edge_notMem_coupon i t ht c := by
    rintro ⟨q, hq, h⟩
    rw [Icc_prod_eq] at hq
    rw [R.endedCoupon_eq hψ hU c hq] at h
    have hm := (bijOn_shear (R.isSquareShear.contDiff c) (R.isSquareShear.side c)
      (R.isSquareShear.pos c)).mapsTo hq
    have hc : D.plaque c (shear (R.g c) q) ∈ U :=
      hU ⟨Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hm⟩), D.plaque_mem_openCube c _ hm⟩
    rcases R.endedEdge_point F hψ hU i (Ioo_subset_Icc_self ht) with
      ⟨s, hs, hse, hp, hmem, -⟩ | ⟨b, hb, htb, -⟩
    · rw [hp] at h
      obtain ⟨e, top, -, hs', -⟩ := D.strand_plaque _ c _ _ hs hm (hψ.injOn hmem hc h.symm)
      have hpath := R.isEndedPath_endedEdge F hψ hU i
      have hI : R.endedParam F hψ hU i t ∈ Ioo (0 : ℝ) 1 :=
        ⟨hpath.zero ▸ hpath.strictMono ht.1, hpath.one ▸ hpath.strictMono ht.2⟩
      have := dirParam_mem_Ioo (d := D.graph.dir (edgeIndex D i).1) hI
      rw [← hse, hs'] at this
      cases e <;> simp [level] at this
    · fin_cases b <;> simp at htb <;> linarith [ht.1, ht.2]
  end_notMem_coupon i b k hk c := by
    rintro ⟨q, hq, h⟩
    rw [Icc_prod_eq] at hq
    rw [R.endedCoupon_eq hψ hU c hq] at h
    have hm := (bijOn_shear (R.isSquareShear.contDiff c) (R.isSquareShear.side c)
      (R.isSquareShear.pos c)).mapsTo hq
    have hfree : D.graph.IsFree ((edgeIndex D i).1,
        finTwoEquiv b == D.graph.dir (edgeIndex D i).1) := by
      rw [← base_endedEndpoint Λ ends i b, hk]
      exact (ends.symm k).2
    rw [((R.isEndedPath_endedEdge F hψ hU i).free b hfree).1] at h
    exact hout _ hfree (h ▸ mem_image_of_mem ψ
      (hU ⟨Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hm⟩), D.plaque_mem_openCube c _ hm⟩))
  attached i b c p h := by
    have hl : D.graph.legEnd (portEquiv Λ ⟨c, p⟩) =
        ((edgeIndex D i).1, finTwoEquiv b == D.graph.dir (edgeIndex D i).1) := by
      rw [← base_endedEndpoint Λ ends i b, h]
      rfl
    have hp := portPoint_eq Λ c p
    have hd := dirParam_end (D.graph.dir (edgeIndex D i).1) b
    set ℓ := portEquiv Λ ⟨c, p⟩ with hℓ
    have hc : ℓ.coupon = c := by rcases p with p | p <;> rfl
    have hnf : ¬ D.graph.IsFree ((edgeIndex D i).1,
        finTwoEquiv b == D.graph.dir (edgeIndex D i).1) := fun hf =>
      hf.2 _ _ (hl ▸ D.graph.legEnd_mem ℓ)
    obtain ⟨hval, hvel⟩ := (R.isEndedPath_endedEdge F hψ hU i).attached b hnf
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [portEnd_eq, ← hℓ, hl]
    · rw [arrives_eq, ← hℓ, hl]
      fin_cases b <;> cases D.graph.dir (edgeIndex D i).1 <;> simp [finTwoEquiv]
    all_goals
      have hsq : portAt ℓ ∈ unitSquare := portAt_mem ℓ
      have hbase := (D.isLegAt_leg ℓ).1
      rw [hl, ← hd] at hbase
    · rw [hp, ← hc, R.endedCoupon_eq hψ hU _ hsq, R.isSquareShear.shear_port, hval,
        endBand_proj, hbase]
      rfl
    · obtain ⟨β, hβ, hv⟩ := R.isSquareShear.dirVel_leg ℓ
      obtain ⟨γ, hγ, hs⟩ := R.side_leg ℓ
      rw [hl, ← hd] at hv hs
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
        rw [hv, hp, ← hc, R.differential_endedCoupon hψ hU _ hsq, hpt]
        exact map_smul _ _ _
      · rw [hval]
        show (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ _ _ : E) = _
        have hside : R.endSide (edgeIndex D i).1
            (dirParam (D.graph.dir (edgeIndex D i).1) (b : ℕ)) =
            R.side (edgeIndex D i).1 (dirParam (D.graph.dir (edgeIndex D i).1) (b : ℕ)) := by
          rw [hd]
          exact R.endSide_level _ hnf
        rw [hside, hs, baseSide, smul_smul, hp, ← hc, R.differential_endedCoupon hψ hU _ hsq, hpt]
        exact map_smul _ _ _

/-- The ribbon of a strand of the graph. -/
def endedRibbon :
    (R.ended Λ ends F hψ hU hout hinj).Strand → Fin D.graph.ribbons :=
  Sum.elim (fun i => (loopIndex D i).1) (fun i => (edgeIndex D i).1)

omit [FiniteDimensional ℝ E] in
/-- The colour of a strand is that of its ribbon. -/
theorem strandColour_ended (e : (R.ended Λ ends F hψ hU hout hinj).Strand) :
    (R.ended Λ ends F hψ hU hout hinj).strandColour e =
      Λ.col (R.endedRibbon Λ ends F hψ hU hout hinj e) := by
  rcases e with i | i <;> rfl

omit [FiniteDimensional ℝ E] in
/-- **Every point of a ribbon in the cube is met**, by a strand of the ribbon. -/
theorem exists_strand_ended (r : Fin D.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hcube : D.strand r s ∈ openCube) :
    ∃ e, R.endedRibbon Λ ends F hψ hU hout hinj e = r ∧
      ∃ t ∈ (R.ended Λ ends F hψ hU hout hinj).domain e,
        (R.ended Λ ends F hψ hU hout hinj).curve e t = ψ (D.strand r s) := by
  cases ha : D.graph.annular r
  · obtain ⟨i, hi⟩ := (edgeIndex D).surjective ⟨r, ha⟩
    have hr : (edgeIndex D i).1 = r := congrArg Subtype.val hi
    have hp := R.isEndedPath_endedEdge F hψ hU i
    obtain ⟨t, ht, htu⟩ := intermediate_value_Icc zero_le_one hp.continuous.continuousOn
      (show dirParam (D.graph.dir r) s ∈
        Icc (R.endedParam F hψ hU i 0) (R.endedParam F hψ hU i 1) by
        rw [hp.zero, hp.one]; exact dirParam_mem_Icc hs)
    refine ⟨Sum.inr i, hr, t, ht, ?_⟩
    show (R.endedEdge F hψ hU i t).proj = _
    rcases R.endedEdge_point F hψ hU i ht with ⟨s', -, hse, hp', -⟩ | ⟨b, hb, htb, -⟩
    · rw [hp', hse, htu, hr, dirParam_dirParam]
    · exfalso
      obtain ⟨top, a, -, -, -, hend⟩ := D.free_end _ hb
      have hsb : s = level (finTwoEquiv b == D.graph.dir r) := by
        rw [← dirParam_dirParam (D.graph.dir r) s, ← htu, ← dirParam_end, htb]
        obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
        · simp [hp.zero]
        · simp [hp.one]
      have h2 : (D.strand r s).2.2 = level top := by
        rw [hsb]
        simp only [hr] at hend
        rw [hend.1]
      cases top <;> simp [level] at h2 <;> linarith [hcube.2.1, hcube.2.2]
  · obtain ⟨i, hi⟩ := (loopIndex D).surjective ⟨r, ha⟩
    refine ⟨Sum.inl i, congrArg Subtype.val hi, dirParam (D.graph.dir r) s, mem_univ _, ?_⟩
    show (R.band I ψ (loopIndex D i).1 _).proj = _
    rw [band_proj, show (loopIndex D i).1 = r from congrArg Subtype.val hi, dirParam_dirParam]

omit [FiniteDimensional ℝ E] in
/-- **The points of the graph**: the image of the diagram in the open cube and the starts of the
flows. -/
theorem image_ended : (R.ended Λ ends F hψ hU hout hinj).image =
    ψ '' (D.support ∩ openCube) ∪ range fun b : {b // D.graph.IsFree b} =>
      ((F b.1 b.2).flow 0).proj := by
  have hsq : ∀ c, R.endedCoupon hψ hU c '' Icc (0 : ℝ × ℝ) 1 =
      ψ '' (D.plaque c '' unitSquare) := by
    intro c
    rw [show Icc (0 : ℝ × ℝ) 1 = unitSquare from Icc_prod_eq 0 1,
      image_congr (f := R.endedCoupon hψ hU c) (g := fun q => ψ (D.plaque c (shear (R.g c) q)))
        fun q hq => R.endedCoupon_eq hψ hU c hq]
    conv_rhs => rw [← (bijOn_shear (R.isSquareShear.contDiff c) (R.isSquareShear.side c)
        (R.isSquareShear.pos c)).image_eq, image_image, image_image]
  apply Subset.antisymm
  · rintro x (hx | hx)
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx |>.imp fun e => id
      rcases e with i | i
      · obtain ⟨hU', hc⟩ := strand_mem_of_inter_openCube hU (r := (loopIndex D i).1)
          (s := dirParam (D.graph.dir (loopIndex D i).1) t) (Or.inl (loopIndex D i).2)
          fun e he => absurd he.1 (by simp [(loopIndex D i).2])
        exact Or.inl ⟨_, ⟨D.strand_mem_support_or _ (Or.inl (loopIndex D i).2), hc⟩, rfl⟩
      · rcases R.endedEdge_point F hψ hU i ht with ⟨s, hs, -, hp, -, hc⟩ | ⟨b, hb, -, hp⟩
        · exact Or.inl ⟨_, ⟨D.strand_mem_support_or _ (Or.inr hs), hc⟩, hp.symm⟩
        · exact Or.inr ⟨⟨_, hb⟩, (congrArg Bundle.TotalSpace.proj hp).symm⟩
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hx
      obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := (hsq c).subset hc
      exact Or.inl ⟨_, ⟨Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩),
        D.plaque_mem_openCube c q hq⟩, rfl⟩
  · rintro x (⟨p, ⟨hp | hp, hcube⟩, rfl⟩ | ⟨⟨b, hb⟩, rfl⟩)
    · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp |>.imp fun e => id
      obtain ⟨e, -, t, ht, he⟩ := R.exists_strand_ended Λ ends F hψ hU hout hinj r hs hcube
      exact Or.inl (mem_iUnion.2 ⟨e, t, ht, he⟩)
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hp
      exact Or.inr (mem_iUnion.2 ⟨c, (hsq c).superset (mem_image_of_mem _ hc)⟩)
    · obtain ⟨⟨i, b'⟩, hi⟩ := (endedEndpoint Λ ends).surjective (Sum.inr (ends ⟨b, hb⟩))
      have hbase : ((edgeIndex D i).1, finTwoEquiv b' == D.graph.dir (edgeIndex D i).1) = b := by
        rw [← base_endedEndpoint Λ ends i b', hi]
        simp
      refine Or.inl (mem_iUnion.2 ⟨Sum.inr i, ((b' : ℕ) : ℝ), ?_, ?_⟩)
      · show ((b' : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1
        fin_cases b' <;> simp
      · show (R.endedEdge F hψ hU i _).proj = ((F b hb).flow 0).proj
        have h' := ((R.isEndedPath_endedEdge F hψ hU i).free b' (hbase ▸ hb)).1
        rw [h']
        subst hbase
        rfl

end Realisation

end RibbonGraphB.Diagram

end
