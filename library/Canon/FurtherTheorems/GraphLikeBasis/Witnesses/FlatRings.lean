/-
Flat rings at several levels in the thickened annulus.
-/
import Canon.FurtherTheorems.GraphLikeBasis
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatLinks
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatPresentation
import Canon.FurtherTheorems.GraphLikeBasis.Witnesses.SolidTorus
import Canon.Lemmas.FurtherTheory.GraphPoints.Basic
import Canon.Lemmas.Skein.BandLift
import Canon.Lemmas.Skein.RingTwoStrands
import Canon.Lemmas.Skein.StripGraphExamples
import Canon.Lemmas.WRT.PointStateSpace.Empty
import Canon.Lemmas.WRT.PointStateSpaceEmpty

/-!
# Flat rings

Parallel flat rings round the hole of the annulus, one at each of several levels, carried into a
handlebody which is presented as a product.

## Main results

* `FurtherTheorems.GraphLikeBasis.FlatRings.isBandFamily_rings`: the rings.
* `FurtherTheorems.GraphLikeBasis.FlatRings.isFlatVector_of_bands`: flat bands over the core of the
  annulus have a flat vector.
* `FurtherTheorems.GraphLikeBasis.FlatRings.exists_isFlatVector`: the flat vectors of the loop coloured
  zero with any circles.
* `FurtherTheorems.GraphLikeBasis.FlatRings.isFlatGraphVector_two`: the values at `p = 2`.
-/

open scoped Manifold ContDiff
open BordismB WRT Set Skein Skein.RingGraph FurtherTheorems.GraphLikeBasis.FlatLinks

noncomputable section

namespace FurtherTheorems.GraphLikeBasis.FlatRings

/-- For two involutions `a` and `b` without fixed points, `x` and `b x` are in different cycles of
`a * b`. -/
theorem not_sameCycle_mul {α : Type*} {a b : Equiv.Perm α} (ha : ∀ x, a (a x) = x)
    (ha' : ∀ x, a x ≠ x) (hb : ∀ x, b (b x) = x) (hb' : ∀ x, b x ≠ x) (x : α) :
    ¬ (a * b).SameCycle x (b x) := by
  have hai : a⁻¹ = a := inv_eq_of_mul_eq_one_right (Equiv.ext fun y => ha y)
  have hbi : b⁻¹ = b := inv_eq_of_mul_eq_one_right (Equiv.ext fun y => hb y)
  have hr (j : ℤ) (y : α) : b (((a * b) ^ j) y) = ((a * b) ^ (-j)) (b y) := by
    have h : SemiconjBy b (a * b) (a * b)⁻¹ := by
      show b * (a * b) = (a * b)⁻¹ * b
      rw [mul_inv_rev, hai, hbi, mul_assoc]
    have h' := h.zpow_right j
    rw [inv_zpow'] at h'
    exact congrArg (fun σ : Equiv.Perm α => σ y) h'.eq
  rintro ⟨k, hk⟩
  obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' k
  · refine hb' (((a * b) ^ j) x) ?_
    rw [hr, ← hk, ← Equiv.Perm.mul_apply, ← zpow_add, show -j + 2 * j = j by ring]
  · refine ha' (b (((a * b) ^ j) x)) ?_
    have h1 : a (b (((a * b) ^ j) x)) = ((a * b) ^ (j + 1)) x := by
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    rw [h1, hr, ← hk, ← Equiv.Perm.mul_apply, ← zpow_add,
      show -j + (2 * j + 1) = j + 1 by ring]

/-- The half rings are immersed. -/
theorem injective_mfderiv_half (b : Bool) (q : ℝ × ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (half b) q) := by
  have hval : MDifferentiableAt (𝓡 2) (𝓡 2) (Subtype.val : region → _) (half b q) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  refine Function.Injective.of_comp (f := mfderiv (𝓡 2) (𝓡 2) (Subtype.val : region → _) _) ?_
  rw [← ContinuousLinearMap.coe_comp,
    ← mfderiv_comp q hval ((contMDiff_half b q).mdifferentiableAt (by simp))]
  show Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (halfPlane b) q)
  rw [mfderiv_eq_fderiv]
  exact fderiv_halfPlane_injective b q

/-- The ring at the level `l i`. -/
def rings {n : ℕ} (l : Fin n → ℝ) (i : Fin n) (q : ℝ × ℝ) : region × ℝ :=
  (half true (2 * q.1, Real.arctan q.2 / 4), l i)

/-- The rings are smooth. -/
theorem contMDiff_rings {n : ℕ} (l : Fin n → ℝ) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (rings l i) :=
  ((contMDiff_half true).comp ((contDiff_const.mul contDiff_fst).prodMk
    ((Real.contDiff_arctan.comp contDiff_snd).div_const 4)).contMDiff).prodMk contMDiff_const

/-- Rings at different levels are a family of bands. -/
theorem isBandFamily_rings {n : ℕ} {l : Fin n → ℝ} (hl : Function.Injective l) :
    IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) (rings l) := by
  refine ⟨contMDiff_rings l, fun i s t => ?_, fun i s t _ => ?_, fun i j s t s' t' _ _ h => ?_,
    fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
  · refine Prod.ext ?_ rfl
    have h := unroll_add_two_int (2 * s) (Real.arctan t / 4) 1
    rw [Int.cast_one, mul_one] at h
    show unroll (2 * (s + 1), Real.arctan t / 4) = unroll (2 * s, Real.arctan t / 4)
    rw [← h]
    congr 2
    ring
  · let φ : ℝ × ℝ → ℝ × ℝ := fun q => (2 * q.1, Real.arctan q.2 / 4)
    have hφ : HasFDerivAt φ (((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((4⁻¹ : ℝ) • ((1 / (1 + t ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ))) (s, t) := by
      refine (hasFDerivAt_fst.const_mul 2).prodMk ?_
      have h := ((Real.hasDerivAt_arctan t).comp_hasFDerivAt (s, t)
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (s, t)))).const_mul (4⁻¹ : ℝ)
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => div_eq_inv_mul _ _)
    have hr := ((contMDiff_rings l i) (s, t)).mdifferentiableAt (by simp)
    have h1 := mfderiv_comp (s, t) (mdifferentiableAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ))) hr
    have h2 := mfderiv_comp (s, t) (((contMDiff_half true) (φ (s, t))).mdifferentiableAt (by simp))
      hφ.differentiableAt.mdifferentiableAt
    rw [show Prod.fst ∘ rings l i = half true ∘ φ from rfl, h2, mfderiv_eq_fderiv, hφ.fderiv] at h1
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h3 := DFunLike.congr_fun h1 v
    have h4 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (half true) (φ (s, t))
        ((2 : ℝ) * (v : ℝ × ℝ).1, 4⁻¹ * (1 / (1 + t ^ 2) * (v : ℝ × ℝ).2)) = 0 :=
      h3.trans ((congrArg (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 2) Prod.fst (rings l i (s, t)))
        hv).trans (ContinuousLinearMap.map_zero _))
    obtain ⟨e1, e2⟩ := Prod.mk.inj
      ((injective_iff_map_eq_zero _).1 (injective_mfderiv_half true _) _ h4)
    have e1' : (2 : ℝ) * (v : ℝ × ℝ).1 = 0 := e1
    have e2' : (4⁻¹ : ℝ) * (1 / (1 + t ^ 2) * (v : ℝ × ℝ).2) = 0 := e2
    have ht : (1 : ℝ) / (1 + t ^ 2) ≠ 0 := by positivity
    exact Prod.ext ((mul_eq_zero.1 e1').resolve_left two_ne_zero)
      ((mul_eq_zero.1 ((mul_eq_zero.1 e2').resolve_left (by norm_num))).resolve_left ht)
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    obtain ⟨ht, k, hk⟩ := unroll_eq h1
    refine ⟨hl h2, Real.arctan_injective (by simp only at ht; linarith), k, ?_⟩
    simp only at hk
    linarith

/-- The rings lie in the solid torus when their levels are small. -/
theorem rings_sq {n : ℕ} {l : Fin n → ℝ} {i : Fin n} (hl : |l i| ≤ 1) (q : ℝ × ℝ) :
    SolidTorus.width ‖((rings l i q).1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 + (rings l i q).2 ^ 2 <
      9 / 4 := by
  have h1 : ‖((rings l i q).1 : EuclideanSpace ℝ (Fin 2))‖ = radius (Real.arctan q.2 / 4) :=
    norm_halfPlane _ _
  have h2 : |Real.arctan q.2 / 4| ≤ 1 := by
    have ha := Real.neg_pi_div_two_lt_arctan q.2
    have hb := Real.arctan_lt_pi_div_two q.2
    have hπ := Real.pi_lt_four
    rw [abs_le]
    constructor <;> linarith
  rw [h1, SolidTorus.width_radius]
  show _ + l i ^ 2 < _
  linarith [(sq_le_one_iff_abs_le_one _).2 h2, (sq_le_one_iff_abs_le_one _).2 hl]

variable {S E : ExtendedSurface} {p : ℕ} {A : ℂˣ} [IsEmpty E.surface.carrier]
  {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → region × ℝ}

omit [IsEmpty E.surface.carrier] in
/-- A link is a tangle without points. -/
theorem isTangle_bandSet {m : ℕ} {b : Fin m → ℝ × ℝ → H.toBordismB.carrier}
    (hb : IsBandFamily (𝓡∂ (2 + 1)) b) :
    (BandedPoints.empty S).IsTangle H.toBordismB.outCollar (bandSet b) := by
  have hi := isEmpty_fin_strandCount (S := S)
  refine ⟨(⟨bandSet b, m, b, hb, rfl⟩ :
    Skein.FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier).isDirectedRelLink_univ _, ?_⟩
  have hclosed : IsClosed (bandSet b) := by
    rw [Skein.bandSet_eq_iUnion]
    exact isClosed_iUnion_of_finite fun i => (hb.isCompact_band i).isClosed
  have hcont : Continuous H.toBordismB.outCollar :=
    H.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.continuous
  have hsub : ({Manifold.halfLineMk 0} : Set (EuclideanHalfSpace 1)) ×ˢ
      (univ : Set S.surface.carrier) ⊆ (H.toBordismB.outCollar ⁻¹' bandSet b)ᶜ := by
    rintro ⟨x, y⟩ ⟨hx, -⟩ hmem
    obtain rfl : x = Manifold.halfLineMk 0 := hx
    have hbd : H.toBordismB.outCollar (Manifold.halfLineMk 0, y) ∈
        (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier :=
      H.toBordismB.boundary_eq ▸ Or.inr ⟨_, by simp [Manifold.halfLineMk], rfl⟩
    obtain ⟨i, r, t, ht, he⟩ := hmem
    obtain ⟨_, _, _, _, hint⟩ := id hb
    have h := hint i r t ht
    rw [he] at h
    exact hbd.2 h
  obtain ⟨u, v, hu, -, h0u, hv, huv⟩ := generalized_tube_lemma
    (isCompact_singleton (x := Manifold.halfLineMk 0)) (isCompact_univ (X := S.surface.carrier))
    (hclosed.preimage hcont).isOpen_compl hsub
  obtain ⟨V, hV, rfl⟩ : ∃ V : Set (EuclideanSpace ℝ (Fin 1)), IsOpen V ∧
      (fun x : EuclideanHalfSpace 1 => x.1) ⁻¹' V = u := isOpen_induced_iff.1 hu
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV (Manifold.halfLineMk 0).1
    (h0u (mem_singleton _))
  refine ⟨ε, hε, fun q hq => ?_⟩
  have h0 : (Manifold.halfLineMk 0).1 0 = (0 : ℝ) := by simp [Manifold.halfLineMk]
  have hq0 : 0 ≤ q.1.1 0 := q.1.2
  have hq1 : q.1.1 0 < ε := hq
  have hd : dist q.1.1 (Manifold.halfLineMk 0).1 < ε := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg, Real.dist_eq, h0,
      sub_zero, abs_of_nonneg hq0]
    exact hq1
  have hqn : q ∈ (H.toBordismB.outCollar ⁻¹' bandSet b)ᶜ :=
    huv ⟨hball (Metric.mem_ball.2 hd), hv (mem_univ _)⟩
  have hqc : q.2 ∉ (BandedPoints.empty S).cableSet := by simp [BandedPoints.cableSet]
  exact iff_of_false hqn hqc

/-- Bands over the core of the annulus, each at its own level, have a flat vector of the loop
coloured zero. -/
theorem isFlatVector_of_bands {colour : Fin 1 → ℕ} (h0 : ∀ e, colour e = 0)
    (D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)) {n : Fin 1 → ℕ}
    {s : Finset (Σ i, Fin (n i))} {l : (Σ i, Fin (n i)) → ℝ} (hl0 : ∀ q ∈ s, 0 < l q)
    (hli : InjOn l s) {b : Fin s.card → ℝ × ℝ → H.toBordismB.carrier}
    (hb : IsBandFamily (𝓡∂ (2 + 1)) b) (hlev : ∀ i q, (κ (b i q)).2 = l (s.equivFin.symm i))
    (hcore : ∀ i, range (fun r => (κ (b i (r, 0))).1) = core) :
    IsFlatVector StripGraphExamples.ring id H κ colour D s
      (PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, _, isTangle_bandSet hb⟩) := by
  let K : Set H.toBordismB.carrier := {x | ∃ i r, b i (r, 0) = x}
  have hi := isEmpty_fin_strandCount (S := S)
  have hstate : ∀ q ∈ s, 0 < l q ∧ ∃ D', StripGraphExamples.ring.IsTangleState
      (Pi.single (id q.1) 1) D' core := fun q hq => by
    rw [show (Pi.single (id q.1) 1 : Fin 1 → ℕ) = fun _ => 1 from
      funext fun j => by simp [Subsingleton.elim j q.1]]
    refine ⟨hl0 q hq, _, (FurtherTheory.GraphPoints.isTangleState_iff_isState (fun v => ?_) _ _ _).2
      StripGraphExamples.isState_ring_core⟩
    rw [Subsingleton.elim v 0, StripGraphExamples.card_halfEdges_ring]
    omega
  have hparam : IsRelLinkParam (𝓡∂ (2 + 1)) univ
      (fun j t => H.toBordismB.outCollar (Manifold.halfLineMk 0, (BandedPoints.empty S).cable j t))
      b (Fin.elim0 : Fin 0 → ℝ × ℝ → H.toBordismB.carrier) :=
    ⟨hb, fun _ _ _ _ => by simp, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
      fun _ j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun i => hi.elim i⟩
  have harc : bandSet b =
      bandSet b ∪ arcSet (Fin.elim0 : Fin 0 → ℝ × ℝ → H.toBordismB.carrier) := by
    rw [eq_comm, union_eq_left]
    rintro x ⟨j, -⟩
    exact j.elim0
  refine ⟨∅, fun _ => core, l, bandSet b, K, isTangle_bandSet hb, isTangleState_empty h0, hstate,
    hli, ⟨(isTangle_bandSet hb).1.1, _, _, _, _, hparam, harc, ?_⟩, ?_, ?_, rfl⟩
  · ext x
    exact ⟨Or.inl, fun h => h.resolve_right fun ⟨j, _⟩ => j.elim0⟩
  · rw [empty_prod, empty_union]
    ext y
    constructor
    · rintro ⟨_, ⟨i, r, rfl⟩, rfl⟩
      exact mem_iUnion₂.2 ⟨_, (s.equivFin.symm i).2, (hcore i).subset ⟨r, rfl⟩, hlev i _⟩
    · intro hy
      obtain ⟨q, hq, hy1, hy2⟩ := mem_iUnion₂.1 hy
      obtain ⟨r, hr⟩ := (hcore (s.equivFin ⟨q, hq⟩)).symm.subset hy1
      refine ⟨_, ⟨s.equivFin ⟨q, hq⟩, r, rfl⟩, Prod.ext hr ((hlev _ _).trans ?_)⟩
      rw [Equiv.symm_apply_apply]
      exact hy2.symm
  · rintro _ ⟨_, ⟨i, r, t, -, rfl⟩, rfl⟩
    exact ⟨mem_univ _, Or.inr ⟨_, (s.equivFin.symm i).2, (hlev i _).symm⟩⟩

/-- **Flat vectors of the loop coloured zero exist** with any circles when the solid torus is raised
by `u`. -/
theorem exists_isFlatVector {u : ℝ} (hu : 0 ≤ u) (hinj : Function.Injective κ)
    (hloc : ∀ w ∉ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier,
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ κ w)
    (hint : ∀ q : region × ℝ,
      SolidTorus.width ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 + q.2 ^ 2 < 9 / 4 →
        ∃ w ∉ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier, κ w = q)
    {colour : Fin 1 → ℕ} (h0 : ∀ e, colour e = 0)
    (D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)) {n : Fin 1 → ℕ}
    (s : Finset (Σ i, Fin (n i))) :
    ∃ w : PointStateSpace p A (BandedPoints.empty S),
      IsFlatVector StripGraphExamples.ring id H (fun x => ((κ x).1, (κ x).2 + u)) colour D s w := by
  let N := Fintype.card (Σ i, Fin (n i))
  let l : (Σ i, Fin (n i)) → ℝ := fun q => u + ((Fintype.equivFin _ q : ℕ) + 1) / (N + 1)
  have hN : (0 : ℝ) < N + 1 := by positivity
  have hl0 : ∀ q, 0 < l q := fun q => by positivity
  have hl1 : ∀ q, |l q - u| ≤ 1 := fun q => by
    rw [add_sub_cancel_left, abs_of_pos (by positivity), div_le_iff₀ hN]
    have : ((Fintype.equivFin (Σ i, Fin (n i)) q : ℕ) : ℝ) + 1 ≤ N := by
      exact_mod_cast (Fintype.equivFin (Σ i, Fin (n i)) q).2
    linarith
  have hli : Function.Injective l := fun q q' h => by
    have h' : ((Fintype.equivFin (Σ i, Fin (n i)) q : ℕ) : ℝ) + 1 =
        (Fintype.equivFin (Σ i, Fin (n i)) q' : ℕ) + 1 :=
      (div_left_inj' hN.ne').1 (add_left_cancel h)
    exact (Fintype.equivFin _).injective (Fin.ext (by exact_mod_cast add_right_cancel h'))
  obtain ⟨b, hb, hκb⟩ := exists_isBandFamily_lift hinj hloc
    (isBandFamily_rings (l := fun i : Fin s.card => l (s.equivFin.symm i) - u)
      ((sub_left_injective (b := u)).comp
        (hli.comp (Subtype.val_injective.comp s.equivFin.symm.injective))))
    fun i q => hint _ (rings_sq (hl1 _) q)
  refine ⟨_, isFlatVector_of_bands h0 D (fun q _ => hl0 q) hli.injOn hb (fun i q => ?_) fun i => ?_⟩
  · simp only [hκb]
    exact sub_add_cancel _ _
  · rw [← range_core]
    exact congrArg range (funext fun r => by simp [hκb, rings])

/-- At `p = 2` and `A⁴ = -1` the vector of a 3-manifold with a nonempty tangle is zero. -/
private theorem mk_two_eq_zero {P : BandedPoints S} (F : PointFilling P) (hA : (A : ℂ) ^ 4 = -1)
    (hne : F.2.2.1.Nonempty) : PointStateSpace.mk 2 A F = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_left ?_)
  simp only [pointKernel, Submodule.mem_iInf, LinearMap.mem_ker,
    Finsupp.linearCombination_single, one_smul]
  intro E' N K z
  rcases z.2 F with ⟨X, LX, j₁, j₂, g₁, g₂, g₃, g₄, n, U, v, g₅, g₆, hcover, hval, hz⟩ | ⟨-, h0⟩
  · obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 (hcover ▸ mem_univ (j₁ x₀) : j₁ x₀ ∈ ⋃ i, (U i : Set _))
    obtain ⟨oU, Λ, hΛ₁, hΛ₂, hpair⟩ := hval i₀
    have hΛ : (Λ : Set (U i₀)).Nonempty := by
      refine ⟨⟨j₁ x₀, hi₀⟩, ?_⟩
      rw [hΛ₂]
      show j₁ x₀ ∈ (LX : Set X.toBordismB.carrier)
      rw [g₂]
      exact Or.inl ⟨x₀, hx₀, rfl⟩
    have hinv : ((A : ℂ) ^ 2)⁻¹ = -(A : ℂ) ^ 2 :=
      inv_eq_of_mul_eq_one_right (by linear_combination -hA)
    -- The value vanishes because a circle has the value `-A² - A⁻² = 0` and `Λ` is not empty.
    have hv : v i₀ = 0 := by
      obtain ⟨d, o, f, c, hd, hp⟩ := hpair
      have hc : Nonempty d.Component := by
        obtain ⟨k, l, L, T, e, g, h₁, h₂, -, -, hΛe⟩ := hd
        have he : Function.Surjective e := by
          first
            | exact h₁
            | exact h₂
            | exact h₁.2
            | exact h₂.2
            | exact h₁.1.2
            | exact h₂.1.2
            | exact h₁.2.1.2
            | exact h₂.2.1.2
            | exact h₁.2.2.1.2
            | exact h₂.2.2.1.2
            | exact h₁.2.2
            | exact h₂.2.2
            | (obtain ⟨_, h, -⟩ := h₁; exact h.2)
            | (obtain ⟨_, h, -⟩ := h₂; exact h.2)
            | (obtain ⟨_, _, h, -⟩ := h₁; exact h.2)
            | (obtain ⟨_, _, h, -⟩ := h₂; exact h.2)
            | (obtain ⟨p₁, q₁⟩ := h₁; obtain ⟨p₂, q₂⟩ := h₂)
            | (obtain ⟨p₁, q₁⟩ := h₁)
            | (obtain ⟨p₂, q₂⟩ := h₂)
            | skip
        obtain ⟨y, hy⟩ := hΛ
        rw [hΛe] at hy
        have hj : Nonempty (Fin (k + l)) := by
          first
            | (obtain ⟨w, ⟨j, -⟩, -⟩ := hy; exact ⟨Fin.natAdd k j⟩)
            | (obtain ⟨w, ⟨t, ⟨j, -⟩, -⟩, -⟩ := hy; exact ⟨Fin.natAdd k j⟩)
            | skip
        obtain ⟨j⟩ := hj
        obtain ⟨a, -⟩ := he j
        exact ⟨a⟩
      rw [hp]
      unfold pairDiagramValue
      refine mul_eq_zero_of_right _ ?_
      unfold LinkPoly.multiBracketAt
      simp only [twistedColor, levelColours]
      obtain ⟨a⟩ := hc
      refine Finset.sum_eq_zero fun m hm => mul_eq_zero_of_right _ ?_
      have hm1 : ∀ i, m i = 1 := by
        intro i
        by_contra h
        refine Polynomial.mem_support_iff.1 (Fintype.mem_piFinset.1 hm i) ?_
        rcases Bool.eq_false_or_eq_true (c i) with hi | hi
        · simp [hi]
        · simp only [hi, Bool.false_eq_true, if_false, Polynomial.coeff_C_mul, Polynomial.coeff_X,
            Ne.symm h, mul_zero]
      have hδ : -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = 0 := by
        rw [Units.val_inv_eq_inv_val, inv_pow, hinv]
        ring
      have hs : ∀ x, d.strandMult m x = 1 := by
        intro x
        first
          | exact hm1 _
          | (unfold Diagram.PD.strandMult; exact hm1 _)
          | unfold Diagram.PD.strandMult
      have hne : 0 < (d.cable m).numCrossings ∨ 0 < (d.cable m).loops := by
        by_cases hx : ∃ x : d.Dart, d.componentOf x = a
        · left
          obtain ⟨x, -⟩ := hx
          have h : (d.cable m).numCrossings = d.numCrossings := by
            simp [Diagram.PD.cable, hs]
          rw [h]
          exact Fin.pos x.1
        · right
          dsimp only [Diagram.PD.cable]
          refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨a, Finset.mem_univ a, ?_⟩
          split_ifs with hq
          · rw [hm1]
            exact one_pos
          · exact (hq fun x h => (hx ⟨x, h⟩).elim).elim
      have he : ∀ D : Diagram.PD, ∀ x, D.edgePerm (D.edgePerm x) = x := by
        intro D
        first
          | exact fun x => D.edgePerm.symm_apply_apply x
          | (cases D; assumption)
          | (have h : D.edgePerm * D.edgePerm = 1 := by (cases D; assumption)
             exact fun x => Equiv.congr_fun h x)
          | cases D
      have he' : ∀ D : Diagram.PD, ∀ x, D.edgePerm x ≠ x := by
        intro D
        first
          | (cases D; assumption)
          | cases D
      have hσ : ∀ (D : Diagram.PD) (s : D.State), ∀ x, D.smoothPerm s (D.smoothPerm s x) = x := by
        intro D s
        first
          | exact fun x => (D.smoothPerm s).symm_apply_apply x
          | (rintro ⟨i, j⟩
             cases hi : s i <;> fin_cases j <;> simp [Diagram.PD.smoothPerm, hi]
             done)
          | unfold Diagram.PD.smoothPerm
      have hσ' : ∀ (D : Diagram.PD) (s : D.State), ∀ x, D.smoothPerm s x ≠ x := by
        rintro D s ⟨i, j⟩ h
        replace h := congrArg Prod.snd h
        change (D.smooth s (i, j)).2 = j at h
        unfold Diagram.PD.smooth at h
        have h4 : ∀ k : ZMod 4, k + 1 ≠ k ∧ k - 1 ≠ k := by decide
        have h5 : ∀ (q : Prop) (_ : Decidable q),
            (if q then (i, j + 1) else (i, j - 1)).2 ≠ j := by
          intro q _
          by_cases hq : q
          · rw [if_pos hq]
            exact (h4 j).1
          · rw [if_neg hq]
            exact (h4 j).2
        exact h5 _ _ h
      have htwo : ∀ n l : ℕ, 1 < n → n / 2 + l ≠ 0 := fun n l h => by omega
      have hpos : ∀ s, (d.cable m).numCircles s ≠ 0 := by
        intro s h0
        unfold Diagram.PD.numCircles at h0
        rcases hne with hn | hl
        · obtain ⟨x⟩ : Nonempty (d.cable m).Dart := ⟨(⟨0, hn⟩, 0)⟩
          have hx := not_sameCycle_mul (hσ (d.cable m) s) (hσ' (d.cable m) s) (he (d.cable m))
            (he' (d.cable m)) x
          refine htwo _ _ ?_ h0
          unfold Diagram.numCycles
          have hcard : ∀ (α : Type) (_ : Fintype α), (∃ a b : α, a ≠ b) → 1 < Fintype.card α :=
            fun _ _ h => Fintype.one_lt_card_iff.2 h
          refine hcard _ _ ?_
          exact ⟨Quotient.mk _ x, Quotient.mk _ ((d.cable m).edgePerm x), fun h =>
            have h' := Quotient.exact h
            hx h'⟩
        · omega
      unfold LinkPoly.bracketAt
      try unfold LinkPoly.bracket
      refine Finset.sum_eq_zero fun s _ => mul_eq_zero_of_right _ ?_
      rw [hδ]
      exact zero_pow (hpos s)
    rw [hz, Finset.prod_eq_zero (Finset.mem_univ i₀) hv, mul_zero]
  · exact h0

/-- At `p = 2` and `A⁴ = -1` the graph-like vector of the loop coloured `a`, which is the
combination of the flat vectors of the loop coloured zero with any of the `a` circles, is
`(2 (1 - A²)⁻¹) ^ a` times the vector of the solid torus, raised by `u`. -/
theorem isGraphLikeVector_two {u : ℝ} (hu : 0 ≤ u) (hinj : Function.Injective κ)
    (hloc : ∀ w ∉ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier,
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ κ w)
    (hint : ∀ q : region × ℝ,
      SolidTorus.width ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 + q.2 ^ 2 < 9 / 4 →
        ∃ w ∉ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier, κ w = q)
    (hA : (A : ℂ) ^ 4 = -1) (a : ℕ)
    (D : ∀ e, TemperleyLiebB.Diagram
      (halfStickColouring StripGraphExamples.ring id (fun _ => a) e)
      (halfStickColouring StripGraphExamples.ring id (fun _ => a) e))
    (v : PointStateSpace 2 A (BandedPoints.empty S)) :
    (∃ w : Finset (Σ i, Fin (loopExponent StripGraphExamples.ring id (fun _ => a) i)) →
        PointStateSpace 2 A (BandedPoints.empty S),
      (∀ s, IsFlatVector StripGraphExamples.ring id H (fun x => ((κ x).1, (κ x).2 + u))
        (halfStickColouring StripGraphExamples.ring id (fun _ => a)) D s (w s)) ∧
      v = relLollipopFactor StripGraphExamples.ring id A (fun _ => a) •
        ∑ s : Finset (Σ i, Fin (loopExponent StripGraphExamples.ring id (fun _ => a) i)),
          ((1 - (A : ℂ) ^ 2)⁻¹ ^ (∑ i, loopExponent StripGraphExamples.ring id (fun _ => a) i) *
            2 ^ sᶜ.card) • w s) ↔
      v = (2 * (1 - (A : ℂ) ^ 2)⁻¹) ^ a • emptyVector 2 A H := by
  have h0 : ∀ e, halfStickColouring StripGraphExamples.ring id (fun _ => a) e = 0 :=
    halfStickColouring_ring _
  have hexp : ∑ i, loopExponent StripGraphExamples.ring id (fun _ => a) i = a :=
    sum_loopExponent_ring a
  have hval : ∀ (s : Finset (Σ i, Fin (loopExponent StripGraphExamples.ring id (fun _ => a) i)))
      (w : PointStateSpace 2 A (BandedPoints.empty S)),
      IsFlatVector StripGraphExamples.ring id H (fun x => ((κ x).1, (κ x).2 + u))
        (halfStickColouring StripGraphExamples.ring id (fun _ => a)) D s w →
        w = if s.Nonempty then 0 else emptyVector 2 A H := by
    rintro s w ⟨C, Z, l, T, K, hT, hC, hZ, -, hK, hκK, -, rfl⟩
    have hs := nonempty_iff_of_image_eq h0 hC hZ ⟨hT.1.1, hK.2⟩ hκK
    split_ifs with h
    · exact mk_two_eq_zero _ hA (hs.2 h)
    · exact mk_eq_emptyVector hT (hs.not.2 h)
  have hsum : ∀ w : Finset (Σ i, Fin (loopExponent StripGraphExamples.ring id (fun _ => a) i)) →
        PointStateSpace 2 A (BandedPoints.empty S),
      (∀ s, w s = if s.Nonempty then 0 else emptyVector 2 A H) →
      ∑ s : Finset (Σ i, Fin (loopExponent StripGraphExamples.ring id (fun _ => a) i)),
        ((1 - (A : ℂ) ^ 2)⁻¹ ^ (∑ i, loopExponent StripGraphExamples.ring id (fun _ => a) i) *
          2 ^ sᶜ.card) • w s = (2 * (1 - (A : ℂ) ^ 2)⁻¹) ^ a • emptyVector 2 A H := by
    intro w hw
    rw [Finset.sum_eq_single ∅]
    · rw [hw ∅, if_neg Finset.not_nonempty_empty]
      simp only [Finset.compl_empty, Finset.card_univ, Fintype.card_sigma, Fintype.card_fin, hexp]
      rw [← mul_pow, mul_comm (2 : ℂ)]
    · intro s _ hs
      rw [hw s, if_pos (Finset.nonempty_iff_ne_empty.2 hs), smul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [relLollipopFactor_ring]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [one_smul]
    exact hsum w fun s => hval s _ (hw s)
  · rintro rfl
    choose w hw using exists_isFlatVector (p := 2) (A := A) hu hinj hloc hint h0 D
      (n := loopExponent StripGraphExamples.ring id (fun _ => a))
    refine ⟨w, hw, ?_⟩
    rw [one_smul]
    exact (hsum w fun s => hval s _ (hw s)).symm

/-- At `p = 2` and `A⁴ = -1` the combination that gives the graph-like vector of the loop coloured
`a` is `(2 (1 - A²)⁻¹) ^ a` times the vector of the solid torus, raised by `u`. -/
theorem isFlatGraphVector_two {u : ℝ} (hu : 0 ≤ u) (hinj : Function.Injective κ)
    (hloc : ∀ w ∉ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier,
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ κ w)
    (hint : ∀ q : region × ℝ,
      SolidTorus.width ‖(q.1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 + q.2 ^ 2 < 9 / 4 →
        ∃ w ∉ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier, κ w = q)
    (hA : (A : ℂ) ^ 4 = -1) (a : ℕ) (v : PointStateSpace 2 A (BandedPoints.empty S)) :
    IsFlatGraphVector StripGraphExamples.ring id H (fun x => ((κ x).1, (κ x).2 + u))
      (fun _ => a) v ↔ v = (2 * (1 - (A : ℂ) ^ 2)⁻¹) ^ a • emptyVector 2 A H := by
  have h0 : ∀ e, halfStickColouring StripGraphExamples.ring id (fun _ => a) e = 0 :=
    halfStickColouring_ring _
  have hexp : ∑ i, loopExponent StripGraphExamples.ring id (fun _ => a) i = a :=
    sum_loopExponent_ring a
  let f : Finset (Σ i, Fin (loopExponent StripGraphExamples.ring id (fun _ => a) i)) → ℂ := fun s =>
    (1 - (A : ℂ) ^ 2)⁻¹ ^ (∑ i, loopExponent StripGraphExamples.ring id (fun _ => a) i) *
      2 ^ sᶜ.card
  have hf : f ∅ = (2 * (1 - (A : ℂ) ^ 2)⁻¹) ^ a := by
    simp only [f, Finset.compl_empty, Finset.card_univ, Fintype.card_sigma, Fintype.card_fin, hexp]
    rw [← mul_pow, mul_comm (2 : ℂ)]
  have hsum : ∀ w, (∀ D s, IsFlatVector StripGraphExamples.ring id H
        (fun x => ((κ x).1, (κ x).2 + u))
        (halfStickColouring StripGraphExamples.ring id (fun _ => a)) D s (w D s)) →
      graphLikeSum StripGraphExamples.ring id A (fun _ => a) w =
        (2 * (1 - (A : ℂ) ^ 2)⁻¹) ^ a • emptyVector 2 A H := fun w hw => by
    have hval : ∀ D s, w D s = if s.Nonempty then 0 else emptyVector 2 A H := fun D s => by
      obtain ⟨C, Z, l, T, K, hT, hC, hZ, -, hK, hκK, -, h⟩ := hw D s
      have hs := nonempty_iff_of_image_eq h0 hC hZ ⟨hT.1.1, hK.2⟩ hκK
      rw [← h]
      split_ifs with hne
      · exact mk_two_eq_zero _ hA (hs.2 hne)
      · exact mk_eq_emptyVector hT (hs.not.2 hne)
    rw [graphLikeSum, relLollipopFactor_ring, one_smul, ← hf]
    exact sum_eq h0 f (fun D => by rw [hval, if_neg Finset.not_nonempty_empty])
      fun D s hs => by rw [hval, if_pos hs]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hsum w hw
  · rintro rfl
    choose w hw using fun D => exists_isFlatVector (p := 2) (A := A) hu hinj hloc hint h0 D
      (n := loopExponent StripGraphExamples.ring id (fun _ => a))
    exact ⟨w, hw, (hsum w hw).symm⟩

end FurtherTheorems.GraphLikeBasis.FlatRings
