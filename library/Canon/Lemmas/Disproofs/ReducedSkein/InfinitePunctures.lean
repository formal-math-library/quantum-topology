/-
The skein algebra of a plane with infinitely many punctures is not finitely generated.
-/
import Canon.Lemmas.FurtherTheory.TwistEigenvalue.PlaneTurn
import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Skein.Domain.Genus0
import Canon.Lemmas.Skein.FiniteGeneration.Reduction
import Canon.Lemmas.Skein.MarkedClosedComponent
import Canon.Skein.MarkedSurface

/-!
# A plane with infinitely many punctures

The reduced skein algebra of a compact marked surface is finitely generated
(`Skein.ReducedSkeinAlgebra.finiteType_and_isOreDomain`).  Compactness cannot be left out: the
skein algebra of the plane without the points `(2k, 0)`, `k = 0, 1, 2, …`, is not finitely
generated.

Filling in all punctures but one gives a homomorphism to the skein algebra of the plane without its
origin.  A link is compact, so it goes to a scalar as soon as the puncture that is kept is far
enough away; but the circle around the puncture that is kept does not go to a scalar.

## Main results

* `Disproofs.ReducedSkein.exists_orientation_not_finiteType`: the skein algebra.
* `Skein.ReducedSkeinAlgebra.exists_not_finiteType`: the reduced skein algebra of a marked surface.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace WRT Skein FurtherTheory.TwistEigenvalue

noncomputable section

namespace Disproofs.ReducedSkein

/-- The punctures: the points `(2k, 0)` of the plane. -/
def puncture (k : ℕ) : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 0 (2 * k : ℝ)

theorem norm_puncture (k : ℕ) : ‖puncture k‖ = 2 * k := by
  rw [puncture, PiLp.norm_single, Real.norm_of_nonneg (by positivity)]

/-- Two punctures have distance at least two. -/
theorem two_le_dist_puncture {k l : ℕ} (h : k ≠ l) : 2 ≤ dist (puncture k) (puncture l) := by
  rw [puncture, puncture, PiLp.dist_single_same, Real.dist_eq, ← mul_sub, abs_mul, abs_two]
  have h1 : (1 : ℝ) ≤ |(k : ℝ) - l| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 (Nat.cast_injective.ne h : (k : ℤ) ≠ l))
  linarith

/-- The plane without the punctures. -/
def puncturedPlane : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨(range puncture)ᶜ, (Metric.isClosed_of_pairwise_le_dist two_pos (by
    rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ h
    exact two_le_dist_puncture fun e => h (congrArg puncture e))).isOpen_compl⟩

theorem connectedSpace_puncturedPlane : ConnectedSpace puncturedPlane :=
  isConnected_iff_connectedSpace.1 ((countable_range puncture).isConnected_compl_of_one_lt_rank
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num))

/-- An orientation of the plane which translations preserve and for which polar coordinates
preserve orientation. -/
theorem exists_orientation : ∃ o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)),
    (∀ c, o.Preserves o fun x => c + x) ∧
      (o.restrictOpens planeWithoutOrigin).Preserves annulusOrientation polar := by
  have : ConnectedSpace planeWithoutOrigin :=
    isConnected_iff_connectedSpace.1 (isConnected_compl_singleton_of_one_lt_rank
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0)
  rcases Manifold.Orientation.preserves_or_neg_of_diffeomorph
    ((Manifold.Orientation.euclidean 2).restrictOpens planeWithoutOrigin) annulusOrientation
    polar with h | h
  · exact ⟨_, Manifold.Orientation.euclidean_preserves_add_left, h⟩
  · exact ⟨-Manifold.Orientation.euclidean 2, fun c => Manifold.Orientation.preserves_neg_neg_iff.2
      (Manifold.Orientation.euclidean_preserves_add_left c),
      Manifold.Orientation.neg_preserves_iff.2 h⟩

/-- The plane without its punctures in the plane without its origin, the puncture of number `k`
being moved to the origin and the others being filled in. -/
def fill (k : ℕ) (x : puncturedPlane) : planeWithoutOrigin :=
  ⟨-puncture k + x, fun h => x.2 ⟨k, neg_add_eq_zero.1 h⟩⟩

theorem contMDiff_fill (k : ℕ) : ContMDiff (𝓡 2) (𝓡 2) ∞ (fill k) :=
  Manifold.contMDiff_opens_iff.2 ((contDiff_const.add contDiff_id).contMDiff.comp
    contMDiff_subtype_val)

theorem injective_fill (k : ℕ) : Injective (fill k) := fun _ _ h =>
  Subtype.ext (add_left_cancel (congrArg Subtype.val h))

section Orientation

variable {o : Manifold.Orientation (𝓡 2) (EuclideanSpace ℝ (Fin 2))}
  (ho : ∀ c, o.Preserves o fun x => c + x)

include ho in
theorem preserves_fill (k : ℕ) :
    (o.restrictOpens puncturedPlane).Preserves (o.restrictOpens planeWithoutOrigin) (fill k) :=
  Manifold.Orientation.preserves_restrictOpens_of_eq
    (φ := fun x => -puncture k + x) (contDiff_const.add contDiff_id).contMDiff
    (fun x => ho _ x) fun _ => rfl

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The homomorphism of skein algebras that fills in all punctures but that of number `k`. -/
def fillHom (k : ℕ) : SkeinAlgebra (o.restrictOpens puncturedPlane) R A →ₐ[R]
    SkeinAlgebra (o.restrictOpens planeWithoutOrigin) R A :=
  SkeinAlgebra.mapAlgHom (contMDiff_fill k) (injective_fill k) (preserves_fill ho k)

/-- An open disc of the plane is a plane. -/
theorem isOfType_of_eq_ball {U : Opens planeWithoutOrigin} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : 0 < r) (hU : Subtype.val '' (U : Set planeWithoutOrigin) = Metric.ball c r) :
    Surface.IsOfType U 0 0 1 := by
  let e := OpenPartialHomeomorph.univBall (E := EuclideanSpace ℝ (Fin 2)) c r
  have h1 : EuclideanSpace ℝ (Fin 2) ≃ₜ Metric.ball c r :=
    (Homeomorph.Set.univ _).symm.trans ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source
      c r).symm).trans (e.toHomeomorphSourceTarget.trans (Homeomorph.setCongr
        (OpenPartialHomeomorph.univBall_target c hr))))
  have h2 : U ≃ₜ range fun u : U => (u.1 : EuclideanSpace ℝ (Fin 2)) :=
    (Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal).toHomeomorph
  refine Surface.isOfType_plane.of_homeomorph (h1.trans ((Homeomorph.setCongr ?_).trans h2.symm))
  rw [← hU, ← Subtype.range_coe (s := (U : Set planeWithoutOrigin)), ← range_comp]
  rfl

/-- Every element goes to a scalar when the puncture that is kept is far enough away. -/
theorem exists_forall_fillHom_mem_bot (x : SkeinAlgebra (o.restrictOpens puncturedPlane) R A) :
    ∃ n : ℕ, ∀ k ≥ n, fillHom ho R A k x ∈ (⊥ : Subalgebra R _) := by
  refine SkeinModule.induction_on (thickenedOrientation (o.restrictOpens puncturedPlane)) R A
    (p := fun x => ∃ n : ℕ, ∀ k ≥ n, fillHom ho R A k x ∈ (⊥ : Subalgebra R _)) x
    (fun L => ?_) (fun x y ⟨m, hm⟩ ⟨n, hn⟩ => ⟨max m n, fun k hk => ?_⟩) fun r x ⟨n, hn⟩ =>
      ⟨n, fun k hk => ?_⟩
  · obtain ⟨r, hr0, hr⟩ := (L.isCompact_coe.image
      (continuous_subtype_val.comp continuous_fst)).isBounded.exists_pos_norm_lt
    refine ⟨⌈r⌉₊, fun k hk => ?_⟩
    have hkr : r ≤ 2 * k := by
      have := Nat.ceil_le.1 hk
      linarith [Nat.cast_nonneg (α := ℝ) k]
    let U : Opens planeWithoutOrigin := ⟨Subtype.val ⁻¹' Metric.ball (-puncture k) r,
      Metric.isOpen_ball.preimage continuous_subtype_val⟩
    have hsub : Metric.ball (-puncture k) r ⊆ (planeWithoutOrigin : Set _) := by
      rintro z hz rfl
      rw [mem_ball_iff_norm, sub_neg_eq_add, zero_add, norm_puncture] at hz
      exact hz.not_ge hkr
    have hU : Surface.IsOfType U 0 0 1 := isOfType_of_eq_ball hr0
      ((Subtype.image_preimage_coe _ _).trans (inter_eq_right.2 hsub))
    obtain ⟨y, hy⟩ := SkeinAlgebra.mk_mem_range_inclOpens (o.restrictOpens planeWithoutOrigin) R A
      (U := U) (L := L.map (Prod.map (fill k) id)) (by
        rw [FramedLink.coe_map_prodMap_id (contMDiff_fill k) (injective_fill k)
          (preserves_fill ho k)]
        rintro _ ⟨p, hp, rfl⟩
        show -puncture k + (p.1 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball (-puncture k) r
        rw [mem_ball_iff_norm, add_sub_cancel_left]
        exact hr _ ⟨p, hp, rfl⟩)
    obtain ⟨a, rfl⟩ := (SkeinAlgebra.bijective_algebraMap_of_isOfType_plane _ hU R A).2 y
    refine Algebra.mem_bot.2 ⟨a, ?_⟩
    have h := SkeinModule.map_prodMap_id_mk (R := R) (A := A) (contMDiff_fill k) (injective_fill k)
      (preserves_fill ho k) L
    exact ((AlgHom.commutes _ a).symm.trans hy).trans h.symm
  · rw [map_add]
    exact add_mem (hm k (le_of_max_le_left hk)) (hn k (le_of_max_le_right hk))
  · rw [map_smul]
    exact Subalgebra.smul_mem _ (hn k hk) r

/-- The part of the plane without its origin that is at distance less than two from the origin. -/
def nearOrigin : Opens planeWithoutOrigin :=
  ⟨{z | ‖z.1‖ < 2}, isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const⟩

/-- The surroundings of the puncture of number `k`. -/
def around (k : ℕ) (z : nearOrigin) : puncturedPlane :=
  ⟨puncture k + z.1.1, by
    rintro ⟨l, hl⟩
    rcases eq_or_ne l k with rfl | h
    · exact z.1.2 (add_eq_left.1 hl.symm)
    · refine (two_le_dist_puncture h).not_gt ?_
      rw [dist_eq_norm, hl, add_sub_cancel_left]
      exact z.2⟩

theorem contMDiff_around (k : ℕ) : ContMDiff (𝓡 2) (𝓡 2) ∞ (around k) :=
  Manifold.contMDiff_opens_iff.2 ((contDiff_const.add contDiff_id).contMDiff.comp
    (contMDiff_subtype_val.comp contMDiff_subtype_val))

theorem injective_around (k : ℕ) : Injective (around k) := fun _ _ h =>
  Subtype.ext (Subtype.ext (add_left_cancel (congrArg Subtype.val h)))

theorem fill_comp_around (k : ℕ) : fill k ∘ around k = Subtype.val :=
  funext fun _ => Subtype.ext (neg_add_cancel_left _ _)

include ho in
theorem preserves_around (k : ℕ) : ((o.restrictOpens planeWithoutOrigin).restrictOpens
    nearOrigin).Preserves (o.restrictOpens puncturedPlane) (around k) :=
  Manifold.Orientation.preserves_restrictOpens_of_eq (φ := fun z => puncture k + z.1)
    ((contDiff_const.add contDiff_id).contMDiff.comp contMDiff_subtype_val)
    (fun _ => (ho _ _).comp (o.restrictOpens_preserves _ _)
      ((contDiff_const.add contDiff_id).contMDiff.mdifferentiableAt one_ne_zero)
      (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)) fun _ => rfl

/-- Some element of the skein algebra of the plane without its origin that lives near the origin
is not a scalar. -/
theorem exists_inclOpens_notMem_bot [Nontrivial R]
    (hp : (o.restrictOpens planeWithoutOrigin).Preserves annulusOrientation polar) :
    ∃ x, SkeinAlgebra.inclOpens (o.restrictOpens planeWithoutOrigin) R A nearOrigin x ∉
      (⊥ : Subalgebra R _) := by
  obtain ⟨b, hb⟩ := exists_basis_annulus_core_pow R A
  obtain ⟨L, hL⟩ := exists_framedLink_prod_parallelStrip contMDiff_annulusCoreParam
    periodic_annulusCoreParam mfderiv_annulusCoreParam_ne_zero (fun _ _ => annulusCoreParam_eq)
    (fun _ => BoundarylessManifold.isInteriorPoint) 1
  have hL1 : SkeinModule.mk (thickenedOrientation annulusOrientation) R A L = b 1 :=
    (curveClass_annulus_core_pow R A 1 hL).symm.trans (hb 1).symm
  have hp' := hp.diffeomorph_symm
  have hK : ((L.map (Prod.map polar.symm id) : FramedLink _ _) : Set (planeWithoutOrigin × ℝ)) =
      Prod.map polar.symm id '' (L : Set ((Circle × ℝ) × ℝ)) :=
    FramedLink.coe_map_prodMap_id polar.symm.contMDiff polar.symm.injective hp' L
  obtain ⟨x, hx⟩ := SkeinAlgebra.mk_mem_range_inclOpens (o.restrictOpens planeWithoutOrigin) R A
    (U := nearOrigin) (L := L.map (Prod.map polar.symm id)) (by
      rw [hK, hL]
      rintro _ ⟨⟨_, t⟩, ⟨⟨s, rfl⟩, -⟩, rfl⟩
      have h : polar.symm (annulusCoreParam s) ∈ {z : planeWithoutOrigin | ‖z.1‖ = 1} :=
        range_polar_symm ▸ ⟨_, rfl⟩
      exact (mem_ofPred_eq ▸ h).trans_lt one_lt_two)
  refine ⟨x, fun h => ?_⟩
  obtain ⟨a, ha⟩ := Algebra.mem_bot.1 (hx ▸ h)
  have h1 := SkeinModule.map_prodMap_id_mk_of_coe_eq (R := R) (A := A) polar.contMDiff
    polar.injective hp (L := L.map (Prod.map polar.symm id)) (L' := L) (by
      rw [hK, ← image_comp, Prod.map_comp_map, show polar ∘ polar.symm = id from
        funext polar.apply_symm_apply, id_comp, Prod.map_id, image_id])
  have h2 : b 1 = a • b 0 := by
    rw [← hL1, hb 0, pow_zero, ← Algebra.algebraMap_eq_smul_one, ← h1]
    exact (congrArg (SkeinAlgebra.mapAlgHom polar.contMDiff polar.injective hp) ha).symm.trans
      (AlgHom.commutes _ a)
  have h3 := DFunLike.congr_fun (congrArg b.repr h2) 1
  rw [map_smul, b.repr_self, b.repr_self, Finsupp.single_eq_same, Finsupp.smul_apply,
    Finsupp.single_eq_of_ne one_ne_zero, smul_zero] at h3
  exact one_ne_zero h3

/-- Some element goes to no scalar. -/
theorem exists_fillHom_notMem_bot [Nontrivial R]
    (hp : (o.restrictOpens planeWithoutOrigin).Preserves annulusOrientation polar) (k : ℕ) :
    ∃ x, fillHom ho R A k x ∉ (⊥ : Subalgebra R _) := by
  obtain ⟨x, hx⟩ := exists_inclOpens_notMem_bot R A hp
  refine ⟨SkeinAlgebra.mapAlgHom (contMDiff_around k) (injective_around k)
    (preserves_around ho k) x, ?_⟩
  have h := LinearMap.congr_fun (SkeinModule.map_prodMap_id_comp (R := R) (A := A)
    (contMDiff_fill k) (injective_fill k) (preserves_fill ho k) (contMDiff_around k)
    (injective_around k) (preserves_around ho k)) x
  rw [fill_comp_around] at h
  exact fun h' => hx (h.symm ▸ h')

end Orientation

/-- Homomorphisms to algebras that send any finite set of elements, but not all elements, to
scalars exclude finite generation. -/
theorem not_finiteType_of_forall_exists {R A B : Type*} [CommRing R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] {ι : Type*} (φ : ι → A →ₐ[R] B)
    (h : ∀ s : Finset A, ∃ i, (∀ x ∈ s, φ i x ∈ (⊥ : Subalgebra R B)) ∧
      ∃ x, φ i x ∉ (⊥ : Subalgebra R B)) : ¬ Algebra.FiniteType R A := by
  rintro ⟨s, hs⟩
  obtain ⟨i, hi, x, hx⟩ := h s
  refine hx (SetLike.le_def.1 (Algebra.adjoin_le fun y hy => hi y hy :
    Algebra.adjoin R (s : Set A) ≤ (⊥ : Subalgebra R B).comap (φ i)) (hs ▸ Algebra.mem_top))

/-- **The skein algebra of a plane with infinitely many punctures is not finitely generated.** -/
theorem exists_orientation_not_finiteType.{u} :
    ∃ o : Manifold.Orientation (𝓡 2) puncturedPlane, ∀ (R : Type u) [CommRing R] [Nontrivial R]
      (A : Rˣ), ¬ Algebra.FiniteType R (SkeinAlgebra o R A) := by
  obtain ⟨o, ho, hp⟩ := exists_orientation
  refine ⟨o.restrictOpens puncturedPlane, fun R _ _ A =>
    not_finiteType_of_forall_exists (fillHom ho R A) fun s => ?_⟩
  choose n hn using exists_forall_fillHom_mem_bot ho R A
  exact ⟨s.sup n, fun x hx => hn x _ (Finset.le_sup hx), exists_fillHom_notMem_bot ho R A hp _⟩

/-- An algebra is finitely generated if the opposite algebra is. -/
theorem finiteType_of_mulOpposite {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (h : Algebra.FiniteType R Aᵐᵒᵖ) : Algebra.FiniteType R A := by
  classical
  obtain ⟨s, hs⟩ := h
  have h1 := Subalgebra.unop_adjoin (R := R) (s : Set Aᵐᵒᵖ)
  rw [hs, Subalgebra.unop_top] at h1
  refine ⟨s.image MulOpposite.unop, (congrArg _ ?_).trans h1.symm⟩
  ext x
  simp

end Disproofs.ReducedSkein

namespace Skein.ReducedSkeinAlgebra

open Disproofs.ReducedSkein

/-- **Without compactness the reduced skein algebra need not be finitely generated.**  There is a
connected marked surface without marked points, a plane with infinitely many punctures, whose
reduced skein algebra is not finitely generated, over any nonzero commutative ring and at any unit.
The corollary of Przytycki and Sikora (`Skein.ReducedSkeinAlgebra.finiteType_and_isOreDomain`) does
not extend to such surfaces. -/
theorem exists_not_finiteType.{u} : ∃ (F : Type) (_ : TopologicalSpace F) (_ : T2Space F)
    (_ : SecondCountableTopology F) (_ : ConnectedSpace F)
    (_ : ChartedSpace (EuclideanHalfSpace 2) F) (_ : IsManifold (𝓡∂ 2) ∞ F)
    (S : MarkedSurface F ∅), ∀ (R : Type u) [CommRing R] [Nontrivial R] (A : Rˣ),
      ¬ Algebra.FiniteType R (ReducedSkeinAlgebra S.orientation ∅ R A) := by
  obtain ⟨o, ho⟩ := exists_orientation_not_finiteType
  obtain ⟨F, _, _, _, o', Φ, hΦ⟩ := Manifold.exists_overHalfSpace finrank_euclideanSpace_fin o
  have h1 : T2Space F := Φ.toHomeomorph.t2Space
  have h2 : SecondCountableTopology F := Φ.toHomeomorph.symm.secondCountableTopology
  have := connectedSpace_puncturedPlane
  have h3 : ConnectedSpace F := Φ.toHomeomorph.surjective.connectedSpace Φ.continuous
  refine ⟨F, _, h1, h2, h3, _, ‹_›, ⟨o', finite_empty, empty_subset _⟩, fun R _ _ A h => ?_⟩
  obtain ⟨e⟩ := nonempty_algEquiv_op_skeinAlgebra o' R A
  exact ho R A ((finiteType_of_mulOpposite (h.equiv e)).equiv
    (SkeinAlgebra.mapAlgEquiv Φ hΦ).symm)

end Skein.ReducedSkeinAlgebra

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
