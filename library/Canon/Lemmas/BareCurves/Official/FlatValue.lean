/-
Lemmas only: the value of the curves in the flat part.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Degree
import Canon.Lemmas.BareCurves.Brane.PhaseValue
import Canon.Lemmas.BareCurves.Crossings
import Canon.Lemmas.BareCurves.FlatConormal
import Canon.Lemmas.BareCurves.Path.FlatArea
import Canon.Lemmas.BareCurves.Path.FlatComponents
import Canon.Lemmas.BareCurves.Path.FlatEmbedding
import Canon.Lemmas.BareCurves.ScaledTube
import Canon.Lemmas.BareCurves.Value.Brane
import Canon.Lemmas.BareCurves.Value.OpenClasses
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryLinkExists
import Canon.Lemmas.FurtherProofs.SkeinCount.Degree

/-!
# The value of the curves in the flat part

## Main result

* `BareCurves.IsFlatBrane.eq_of_isGood`: the value is the sum of the counts of the classes.
-/

open AlgebraicTopology ConifoldTransition Filter KnotContact Manifold Metric Set SkeinCount Topology
open Homfly (Annulus.region vertical)
open scoped ContDiff LaurentSeries

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {e : X → Coord}
  {i : thickening Annulus.region → X} {K K₁ : SpaceKnot} {b g φ : ℝ → ℝ} {N N' : ℝ → Space}
  {R h β : ℝ} {d : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →+ ℤ × ℤ}
  {p₀ : OrientedFrameBundle (thickeningOrientation Annulus.region)} {𝔰 : SpinStructureB _ p₀}
  {J : EndoField E X} {σ : SymplecticForm 𝓘(ℝ, E) X}

/-- A sum in the completed skein, up to a power of `z`. -/
theorem map_eq_sum_of_apply_eq {F : Set ℂ} {ι : Type*} {s : Finset ι} {r : ι → Scalars}
    (hr : ∀ m, r m ∈ integralRing) {Z : ι → CompletedSkein F} {N : ℤ} {z : ι → CountSkein F}
    (hz : ∀ m, (Z m).1 N = (z m : CountSkein F)) {y : CountSkein F}
    (hy : (∑ m ∈ s, r m • Z m).1 N = (y : CountSkein F)) {V : Type*} [AddCommGroup V]
    {π : CountSkein F →+ V} (hπ : ∀ x ∈ orderSubgroup F N, π x = 0) :
    π y = ∑ m ∈ s, π (r m • z m) := by
  have h1 : (∑ m ∈ s, r m • Z m).1 N = ((∑ m ∈ s, r m • z m : CountSkein F) :
      CountSkein F ⧸ orderSubgroup F N) := by
    refine (map_sum ((Pi.evalAddMonoidHom _ N).comp (orderLimit F).subtype) _ s).trans ?_
    refine (Finset.sum_congr rfl fun m _ => ?_).trans
      (map_sum (QuotientAddGroup.mk' (orderSubgroup F N)) _ s).symm
    exact smul_apply_eq (M := 0) (hr m) (hz m) (zero_add N).ge
  have h2 := hπ _ (QuotientAddGroup.eq.1 (hy.symm.trans h1))
  rw [map_add, map_neg, neg_add_eq_zero] at h2
  rw [h2, map_sum]

omit [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- There are finitely many classes with a given winding number and finitely many degrees. -/
theorem finite_setOf_degree (hd : IsDegree e i d) (k : ℤ) (M : Finset ℤ) :
    {A | (d A).1 = k ∧ (d A).2 ∈ M}.Finite := by
  refine Finite.of_finite_image (f := d) (({k} ×ˢ M : Finset (ℤ × ℤ)).finite_toSet.subset ?_)
    hd.injective.injOn
  rintro _ ⟨A, hA, rfl⟩
  exact Finset.mem_product.2 ⟨Finset.mem_singleton.2 hA.1, hA.2⟩

section Open

variable {κ R' : ℝ} {ψ : flatPart R' h → X} {j : thickening Annulus.region → flatPart R' h}
  {σ₀ σ' : SymplecticForm 𝓘(ℝ, Phase) (flatPart R' h)}
  (ho : IsOpenPart (spinTest 𝔰) σ' (slopeField κ) j (spinTest 𝔰) σ J i ψ id) {u : BareMap (range j)}

include ho

/-- Curves in the flat part are holomorphic at the boundary. -/
theorem IsOpenPart.isEdgeHolomorphic_of_push (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Phase) ∞ u.toFun)
    (h' : IsEdgeHolomorphic J (ho.push u).toFun) : IsEdgeHolomorphic (slopeField κ) u.toFun := by
  refine ⟨hu, fun p hp => (ho.isLocalDiffeomorph.isInvertible_mfderiv (u.toFun p)).injective ?_⟩
  refine (ho.mfderiv_push hu p _).symm.trans ((h'.2 p hp).trans ?_)
  refine (congrArg (J _) (ho.mfderiv_push hu p _)).trans (ho.structure_eq _ _).symm

/-- Boundary links of curves in the flat part. -/
theorem IsOpenPart.isBoundaryLink_of_push
    {v : ∀ m : thickening Annulus.region, TangentSpace (𝓡 3) m}
    {D : Homfly.ClosedLink Annulus.region} (hD : IsBoundaryLink i v (ho.push u).toFun D) :
    IsBoundaryLink j v u.toFun D := by
  obtain ⟨γ, h1, h2, h3, h4⟩ := hD
  refine ⟨γ, h1, h2, h3, fun l t => ?_⟩
  obtain ⟨m, h5, h6⟩ := h4 l t
  exact ⟨m, ho.injective ((ho.comm m).trans h5), h6⟩

/-- Curves in the flat part have no closed components. -/
theorem IsOpenPart.mem_reduced_of_push (hκ : 0 < κ) (hh : 0 < h)
    (hσ' : ∀ q (v w : Phase), let J := slopeStructure (κ * ‖q.1.2‖)
      |σ'.toFun q ![v, w] - phaseForm ![v, w]| ≤
        1 / 10 * √(phaseForm ![v, J v]) * √(phaseForm ![w, J w])) {J' : u.carrier → EndoField E X}
    (hJ' : ∀ p, IsWithin σ J (1 / 2) ((ho.push u).toFun p) (J' p ((ho.push u).toFun p))
      (J ((ho.push u).toFun p))) (hu : (ho.push u).IsHolomorphic J') :
    u ∈ BareMap.reduced (range j) :=
  mem_reduced_of_isWithin hκ hh hσ' (fun p => ho.isWithin_structure (hJ' p))
    (ho.isHolomorphic_push_iff.1 hu)

/-- The area of a curve in the flat part is a multiple of the winding number. -/
theorem IsFlatConormal.area_eq (hK : IsFlatConormal E K b g N N' R h e i)
    (hφ : IsParameter K b φ K₁ β) (hd : IsDegree e i d) (hψ : ∀ q, e (ψ q) = flatPoint q)
    (hσ₀ : ∀ q (v w : Phase), σ₀.toFun q ![v, w] = phaseForm ![v, w])
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Phase) ∞ u.toFun) {A}
    (hA : HasClass (range i) (ho.push u).toFun A) :
    area u σ₀ = (d A).1 * (2 * Real.pi * β) := by
  refine Eq.trans ?_ (hK.integral_phaseForm hφ hd (v := fun p => (u.toFun p : Phase))
    (contMDiff_subtype_val.comp hu) hA fun p =>
      ⟨norm_pos_iff.1 (hK.height_pos.trans (u.toFun p).2.2), hψ _⟩)
  refine congrArg (integral (𝓡∂ 2) (BorderedRiemannSurface.orientation u.carrier))
    (funext fun p => ContinuousAlternatingMap.ext fun w => ?_)
  have h2 := mfderiv_comp p ((contMDiff_subtype_val (I := 𝓘(ℝ, Phase))
    (n := ∞)).mdifferentiableAt (by simp)) (hu.mdifferentiableAt (by simp) (x := p))
  rw [mfderiv_opens_subtype_val] at h2
  refine (congrArg (σ₀.toFun (u.toFun p)) (funext fun l => ?_)).trans
    ((hσ₀ _ (mfderiv (𝓡∂ 2) 𝓘(ℝ, Phase) u.toFun p (w 0))
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, Phase) u.toFun p (w 1))).trans
        (congrArg phaseForm (funext fun l => ?_)))
  · fin_cases l <;> rfl
  · fin_cases l
    · exact (DFunLike.congr_fun h2 (w 0)).symm
    · exact (DFunLike.congr_fun h2 (w 1)).symm

/-- The classes of curves in the flat part with a given area. -/
theorem IsFlatConormal.exists_mem_areaClass_iff (hK : IsFlatConormal E K b g N N' R h e i)
    (hφ : IsParameter K b φ K₁ β) (hd : IsDegree e i d) (hψ : ∀ q, e (ψ q) = flatPoint q)
    (hσ₀ : ∀ q (v w : Phase), σ₀.toFun q ![v, w] = phaseForm ![v, w]) {k : ℤ}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Phase) ∞ u.toFun) {A}
    (hA : HasClass (range i) (ho.push u).toFun A) :
    (∃ A' ∈ areaClass σ₀ (k * (2 * Real.pi * β)), HasClass (range j) u.toFun A') ↔
      (d A).1 = k := by
  have h1 : Continuous ψ := ho.isLocalDiffeomorph.contMDiff.continuous
  have h2 : MapsTo ψ (range j) (range i) := by
    rintro _ ⟨m, rfl⟩
    exact ⟨m, (ho.comm m).symm⟩
  constructor
  · rintro ⟨A', hA', huA⟩
    exact_mod_cast mul_right_cancel₀ (mul_pos Real.two_pi_pos hφ.pos).ne'
      ((hK.area_eq ho hφ hd hψ hσ₀ hu hA).symm.trans (hA' u hu huA))
  · rintro rfl
    obtain ⟨A', hA', -⟩ := existsUnique_hasClass u.continuous_toFun u.mapsTo_boundary
    refine ⟨A', fun v hv hvA => hK.area_eq ho hφ hd hψ hσ₀ hv ?_, hA'⟩
    rw [(existsUnique_hasClass (ho.push u).continuous_toFun (ho.push u).mapsTo_boundary).unique
      hA (hA'.map ⟨ψ, h1⟩ h2)]
    exact hvA.map ⟨ψ, h1⟩ h2

end Open

variable [FiniteDimensional ℝ E] {B : Brane J i 𝔰} {hJ : IsAlmostComplexStructure J}

/-- **The value of the curves in the flat part** is the sum of the counts of the classes. -/
theorem IsFlatBrane.eq_of_isGood {r κ R' : ℝ} (hκ : 0 < κ)
    (hB : IsFlatBrane K b g N N' R' h r κ e B) (hK : IsFlatConormal E K b g N N' R h e i)
    (hφ : IsParameter K b φ K₁ β) (hd : IsDegree e i d) (hσ : σ.IsTamed J)
    (hL : σ.IsLagrangianEmbedding (𝓡 3) i) {ξ : Space → Space}
    (hdeg : ∀ (u : BareMap (range i)) (v : u.carrier → Phase) (A),
      HasClass (range i) u.toFun A → (∀ p, (v p).2 ≠ 0 ∧ e (u.toFun p) = flatPoint (v p)) →
        sheetHits (U := thickening (ball 0 (1 / 2))) (zeroSheet ξ) (zeroSheet (-ξ)) v = (d A).2)
    {ψ : flatPart R' h → X} {j : thickening Annulus.region → flatPart R' h}
    {σ₀ σ' : SymplecticForm 𝓘(ℝ, Phase) (flatPart R' h)} (hψ : ∀ q, e (ψ q) = flatPoint q)
    (ho : IsOpenPart (spinTest 𝔰) σ' (slopeField κ) j (spinTest 𝔰) σ J i ψ id)
    (hσ₀ : ∀ q (v w : Phase), σ₀.toFun q ![v, w] = phaseForm ![v, w])
    (hσ' : ∀ q (v w : Phase), let J := slopeStructure (κ * ‖q.1.2‖)
      |σ'.toFun q ![v, w] - phaseForm ![v, w]| ≤
        1 / 10 * √(phaseForm ![v, J v]) * √(phaseForm ![w, J w])) {k : ℤ} {M : Finset ℤ} {ε : ℝ}
    (hε : 0 < ε) (hM : ∀ (u : BareMap (range i)) (J' : u.carrier → EndoField E X),
      (∀ p, IsWithin σ J ε (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) →
      u.IsHolomorphic J' → ∀ A, HasClass (range i) u.toFun A → (d A).1 = k →
        ((∀ p, u.toFun p ∈ range ψ) → (d A).2 ∈ M) ∧
          (u ∈ BareMap.reduced (range i) → (d A).2 ∈ M → ∀ p, u.toFun p ∈ range ψ))
    {Z : ℤ → CompletedSkein Annulus.region} (hZ : ∀ A, (d A).1 = k → (d A).2 ∈ M →
      IsBraneSeries B σ hJ A (Z (d A).2)) (hZ0 : ∀ m, (k, m) ∉ range d → Z m = 0) {M₁ n : ℤ}
    (hgood : ∀ δ > 0, ∃ Λ : StaticFamily σ J (range i), Λ.IsSmall δ ∧
      ∀ u ∈ Λ.solutions {A | (d A).1 = k ∧ (d A).2 ∈ M} n (), IsGood (spinTest 𝔰) B.chain Λ () u)
    {V : Type} [AddCommGroup V] [Module ℚ V] {π : CountSkein Annulus.region →+ V}
    (hπ : ∀ x ∈ orderSubgroup Annulus.region (1 - n), π x = 0) {f : BareMap (range j) → V} {y : V}
    (hf : ∀ u, IsClean Phase u → IsEdgeHolomorphic (slopeField κ) u.toFun →
      u ∈ BareMap.reduced (range j) → ∀ D, IsBoundaryLink j (fun _ => vertical) u.toFun D →
        f u = π ((((rootVar ^ (M₁ * sheetHits (U := thickening (ball 0 (1 / 2))) (zeroSheet ξ)
            (zeroSheet (-ξ)) fun p => (u.toFun p : Phase)) : Scalarsˣ) : Scalars) *
          HahnSeries.single (-eulerCharacteristic u.carrier) (LaurentPolynomial.T
            (sheetHits (U := thickening Annulus.region) (conormalSheet K b g N N' r 0)
              (conormalSheet K b g N N' (-r) 0) fun p => (u.toFun p : Phase)))) • linkClass D))
    (hy : IsValue (spinTest 𝔰) (areaClass σ₀ (k * (2 * Real.pi * β))) n σ' (slopeField κ) f y)
    {y₀ : CountSkein Annulus.region}
    (hy₀ : (∑ m ∈ M, ((rootVar ^ (M₁ * m) : Scalarsˣ) : Scalars) • Z m).1 (1 - n) =
      (y₀ : CountSkein Annulus.region)) : π y₀ = y := by
  classical
  have he := hK.isSmoothEmbedding.isEmbedding
  have hi := hK.isClosedEmbedding.isEmbedding
  -- the classes
  obtain ⟨s, hs⟩ : ∃ s : Finset (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2),
      (s : Set _) = {A | (d A).1 = k ∧ (d A).2 ∈ M} :=
    (finite_setOf_degree hd k M).exists_finset_coe
  have hs' (A) : A ∈ s ↔ (d A).1 = k ∧ (d A).2 ∈ M := Set.ext_iff.1 hs A
  -- the counts of the classes
  choose z hz using fun m => QuotientAddGroup.mk_surjective ((Z m).1 (1 - n))
  have hZ' (A) (hA : A ∈ s) : IsBraneValue B σ hJ A n (z (d A).2) :=
    (hZ A ((hs' A).1 hA).1 ((hs' A).1 hA).2 n _).2 (hz _).symm
  choose! F hF hFv using hZ'
  choose! δ hδ hFδ using hF
  let T (m : ℤ) : CountSkein Annulus.region →+ V :=
    π.comp (DistribSMul.toAddMonoidHom _ ((rootVar ^ (M₁ * m) : Scalarsˣ) : Scalars))
  have hT (m : ℤ) : ∀ x ∈ orderSubgroup Annulus.region (1 - n), T m x = 0 := fun x hx => hπ _ <| by
    have h1 := smul_mem_orderSubgroup (M := 0) (rootVar_zpow_mem_integralRing (M₁ * m)) hx
    rwa [zero_add] at h1
  have h1 : π y₀ = ∑ A ∈ s, T (d A).2 (z (d A).2) := by
    rw [map_eq_sum_of_apply_eq (fun m => rootVar_zpow_mem_integralRing (M₁ * m))
      (fun m => (hz m).symm) hy₀ hπ]
    refine (Finset.sum_of_injOn (fun A => (d A).2) (fun A hA A' hA' h1 => ?_)
      (fun A hA => ((hs' A).1 hA).2) (fun m hm hm' => ?_) fun A hA => rfl).symm
    · exact hd.injective (Prod.ext (((hs' A).1 hA).1.trans ((hs' A').1 hA').1.symm) h1)
    · refine hT m _ ((QuotientAddGroup.eq_zero_iff _).1 ?_)
      rw [hz m, hZ0 m]
      · rfl
      · rintro ⟨A, hA⟩
        exact hm' ⟨A, (hs' A).2 ⟨congrArg Prod.fst hA, by rwa [hA]⟩, congrArg Prod.snd hA⟩
  rw [h1]
  refine ho.sum_eq (f := fun A u => T (d A).2 (F A u)) (fun ε' hε' => ?_)
    (fun A hA => hFv A hA V (T _) (hT _)) hy
  -- a small perturbation
  obtain ⟨η, hη, hηM, hη1, hηF⟩ : ∃ η > 0, η ≤ min ε' ε ∧ η ≤ 1 / 2 ∧ ∀ A ∈ s, η ≤ δ A := by
    have h2 {c : ℝ} (hc : 0 < c) : ∀ᶠ η in 𝓝[>] 0, η ∈ Ioo 0 c := Ioo_mem_nhdsGT hc
    obtain ⟨η, h3, h4, h5⟩ := (((Finset.eventually_all s).2 fun A hA => h2 (hδ A hA)).and
      ((h2 (lt_min hε' hε)).and (h2 one_half_pos))).exists
    exact ⟨η, h4.1, h4.2.le, h5.2.le, fun A hA => (h3 A hA).2.le⟩
  obtain ⟨Λ, hΛ, hΛg⟩ := hgood η hη
  rw [← hs] at hΛg
  have hw {η' : ℝ} (h2 : η ≤ η') (u : BareMap (range i)) (l p x) :
      IsWithin σ J η' x (Λ.branch () u l p x) (J x) :=
    isWithin_mono hσ hη.le h2 (hΛ () u l p x)
  refine ⟨Λ, fun t u l p x => hw (hηM.trans (min_le_left _ _)) u l p x,
    fun u hu => ⟨(hΛg u hu).1, (hΛg u hu).2.2⟩, fun A hA u hu hne => ?_, fun u hn hu A hA => ?_⟩
  · obtain ⟨⟨l, hl⟩, hn, A', hA', hu⟩ := hu
    obtain rfl : A' = A := hA'
    have hu' : u ∈ Λ.solutions s n () := ⟨⟨l, hl⟩, hn, A', hA, hu⟩
    have h2 := hFδ A' hA u _ (fun p => hw (hηF A' hA) u l p _) hl hn hu (hΛg u hu').1
      (isEdgeHolomorphic_of_mem_solutions (fun _ _ => rfl) hu') (hΛg u hu').2.1
    by_cases hr : u ∈ BareMap.reduced (range i)
    · exact (hM u _ (fun p => hw (hηM.trans (min_le_right _ _)) u l p _) hl A' hu
        ((hs' A').1 hA).1).2 hr ((hs' A').1 hA).2
    · exact (hne (by rw [h2.2 hr, map_zero])).elim
  · obtain ⟨l, hl⟩ := hu
    have hus : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Phase) ∞ u.toFun := (ho.isHolomorphic_push_iff.1 hl).1
    have hwl {η' : ℝ} (h2 : η ≤ η') (p) := hw h2 (ho.push u) l p ((ho.push u).toFun p)
    refine ⟨(hK.exists_mem_areaClass_iff ho hφ hd hψ hσ₀ hus hA).trans ((hs' A).trans
      (and_iff_left_of_imp fun h2 => (hM _ _ (hwl (hηM.trans (min_le_right _ _))) hl A hA h2).1
        fun p => mem_range_self _)).symm, fun hA' => ?_⟩
    have hu' : ho.push u ∈ Λ.solutions s n () := ⟨⟨l, hl⟩, hn, A, hA', hA⟩
    obtain ⟨h2, h3, -⟩ := hΛg _ hu'
    have h4 := isEdgeHolomorphic_of_mem_solutions (fun _ _ => rfl) hu'
    have hr := ho.mem_reduced_of_push hκ hK.height_pos hσ' (hwl hη1) hl
    obtain ⟨D, hD⟩ := B.exists_isBoundaryLink ⟨isImmersion_of_injective_mfderiv (by simp)
      hL.1.contMDiff hL.1.injective_mfderiv, hL.1.isEmbedding⟩ h3 h2.2.1.injOn
    have h6 := (hFδ A hA' (ho.push u) _ (hwl (hηF A hA')) hl hn hA h2 h4 h3).1 hr D hD
    have h7 (p : u.carrier) : (u.toFun p : Phase).2 ≠ 0 ∧
        e ((ho.push u).toFun p) = flatPoint (u.toFun p) :=
      ⟨norm_pos_iff.1 (hK.height_pos.trans (u.toFun p).2.2), hψ _⟩
    have hv : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = vertical := by
      ext l
      fin_cases l <;> simp [vertical]
    rw [funext hB.field_eq, hv] at hD
    have h8 := hf u (ho.isClean_of_push h2) (ho.isEdgeHolomorphic_of_push hus h4) hr D
      (ho.isBoundaryLink_of_push hD)
    have h9 : sheetHits (U := thickening (ball 0 (1 / 2))) (zeroSheet ξ) (zeroSheet (-ξ))
        (fun p => (u.toFun p : Phase)) = (d A).2 := hdeg (ho.push u) _ A hA h7
    have h10 : B.chain.linkingNumber hJ (ho.push u).toFun =
        sheetHits (U := thickening Annulus.region) (conormalSheet K b g N N' r 0)
          (conormalSheet K b g N N' (-r) 0) fun p => (u.toFun p : Phase) :=
      hB.linkingNumber_eq hJ (ho.push u) _ h7 h4 h3
    rw [h8, h9, ← h10, mul_smul]
    exact (congrArg (T (d A).2) h6).symm

end BareCurves
