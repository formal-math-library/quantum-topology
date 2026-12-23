/-
Tests of the skein-valued count.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Count
import Canon.Homfly.FramedAnnulus.SkeinCount.Sign.Witnesses.ToricBoundary
import Canon.Lemmas.BareCurves.Value.CurveSum
import Canon.Lemmas.BareCurves.Walls
import Canon.Lemmas.Manifold.HalfSpaceImmersion
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryLinkExists
import Canon.Lemmas.FurtherProofs.SkeinCount.CountExists
import Canon.Lemmas.FurtherProofs.SkeinCount.EmptySign
import Canon.Lemmas.FurtherProofs.SkeinCount.FlatMaslov
import Canon.Lemmas.FurtherProofs.SkeinCount.RenumberedBranches
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Moving
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Sheared
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.TouchingPlane
import Canon.Lemmas.FurtherProofs.SkeinCount.EmptyCurve
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Plane
import Canon.Lemmas.SingularHomology.EulerAdditivity
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryLink
import Canon.Lemmas.FurtherProofs.SkeinCount.ConstantPerturbation
import Canon.Lemmas.FurtherProofs.SkeinCount.CurveClass
import Canon.Lemmas.FurtherProofs.SkeinCount.IsomorphicTerms
import Canon.Lemmas.SkeinCount.ImmersedCurve
import Canon.Lemmas.BareCurves.BorderedCurve
import Canon.Lemmas.BareCurves.Linear.CurveSign
import Canon.Lemmas.BareCurves.Linear.SpinTest
import Canon.Lemmas.BareCurves.Value.SignLocal
import Canon.Lemmas.Manifold.MFDerivZero
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Bent

/-!
# Tests of the skein-valued count

The weight and the contribution of a curve:

* `hasWeight_iff_of_branch_eq`: the weight for one almost complex structure is the sign.
* `exists_forall_not_hasWeight`: the perturbation has to be such a structure near the curve.
* `existsUnique_hasTerm`: a curve has at most one weight and one contribution.
* `exists_hasTerm_iff`: which curves have a contribution.
* `isSmoothEmbedding_of_hasTerm`: these curves are embedded and cut out transversally.
* `exists_hasWeight_tamed`: the disc on a toric brane has the weight `1` for some almost complex
  structures and `-1` for others.
* `exists_hasTerm_toricDisc`: what the disc contributes, also when it solves some branches only.
* `exists_not_hasTerm_toricDisc`: it contributes nothing for a four-chain that it touches.

Regular perturbations:

* `isRegular_iff_of_branch_eq`: when one almost complex structure is regular.
* `not_isRegular_of_branch_eq`: it is not for the classes of curves that are counted twice.
* `isRegular_toricDisc`: the complex structure of `ℂ³` is, for the class of the disc.
* `exists_not_isRegular_ofChain`: it is not for a four-chain that the disc touches.
* `exists_isRegular_exchangedBranches`, `exists_not_isRegular`: perturbations that depend on the
  curve.

The count:

* `isMaslovZero_flat`: `ℝ³` in `ℂ³` has Maslov class zero, the Lagrangian `S¹ × ℝ²` does not.
* `not_isMaslovZero_line`: a complex line times a real one does not either.
* `IsCount.eventually_eq`: small regular perturbations have at most one count.
* `exists_isCount`: where small perturbations are regular, there is a count.
* `IsCount.unique`: at most one element of the completed skein is the count for all of them.
* `IsCount.add`: the counts of two sets of curves add.
* `isCount_of_exact`, `isCount_zero_of_exact`: for an exact Lagrangian the count is the empty link,
  which the empty curve contributes, or zero when the empty curve is left out.
* `isCount_flat`: so it is for `ℝ³` in `ℂ³`.
* `exists_isCount_toricDisc`: for the class of the disc on a toric brane there is a count, and for
  the complex structure of `ℂ³` it is what the disc contributes.
-/

namespace SkeinCount

noncomputable section

open AlgebraicTopology Filter Manifold Set
open scoped Manifold ContDiff Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {F : Set ℂ} [ConnectedSpace (thickening F)] {i : thickening F → X}
  {p₀ : Manifold.OrientedFrameBundle (thickeningOrientation F)} {𝔰 : Manifold.SpinStructureB _ p₀}
  {B : Brane J i 𝔰} {hJ : IsAlmostComplexStructure J} {S : Set (BareMap (range i))}
  {x x' : CompletedSkein F} {Λ : Perturbation σ J (range i)} {u : BareMap (range i)}

section Empty

/-- The weight of the empty curve is `1`, for any number of branches. -/
theorem hasWeight_iff_of_isEmpty [IsEmpty u.carrier] (hJ : IsAlmostComplexStructure J)
    {η : SymplecticForm 𝓘(ℝ, E) X} (hη : η.IsTamed J) (hi : η.IsLagrangianEmbedding (𝓡 3) i)
    {w : ℚ} : HasWeight 𝔰 Λ u w ↔ w = 1 := by
  have hN : (Λ.number : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Λ.number_pos.ne'
  constructor
  · rintro ⟨-, J', ε, h, -, rfl⟩
    have hε : ∀ k, ε k = 1 := fun k => (h k (isHolomorphic_of_isEmpty _)).2.eq_one_of_isEmpty
    simp [hε, isHolomorphic_of_isEmpty, finsum_eq_sum_of_fintype, hN]
  · rintro rfl
    exact ⟨⟨⟨0, Λ.number_pos⟩, isHolomorphic_of_isEmpty _⟩, fun _ => J, 1,
      fun k _ => ⟨fun p => isEmptyElim p, (hasSign_iff_of_isEmpty hJ hη hi _ _ _).2 rfl⟩,
      ⟨{v | IsEmpty v.carrier}, fun v (_ : IsEmpty v.carrier) P =>
        (eventually_isEmpty_approach P).mono fun q hq _ => hq, ‹_›, fun v (_ : IsEmpty v.carrier) =>
          ⟨1, fun k _ p => isEmptyElim p⟩⟩,
      by simp [isHolomorphic_of_isEmpty, finsum_eq_sum_of_fintype, hN]⟩

/-- The empty curve contributes the empty link. -/
theorem hasTerm_iff_of_isEmpty [IsEmpty u.carrier] (hJ : IsAlmostComplexStructure J)
    {y : CountSkein F} : HasTerm B Λ u hJ y ↔ y = linkClass (Homfly.ClosedLink.empty F) := by
  have h0 : B.chain.linkingNumber hJ u.toFun = 0 := finsum_of_isEmpty _
  have h1 : (HahnSeries.single (-eulerCharacteristic u.carrier) (LaurentPolynomial.C 1 *
      LaurentPolynomial.T (B.chain.linkingNumber hJ u.toFun)) : Scalars) = 1 := by
    rw [h0, eulerCharacteristic_of_isEmpty]
    simp
  obtain ⟨η, hη, hi⟩ := B.chain.isFourChain.exists_isLagrangianEmbedding
  constructor
  · rintro ⟨-, -, -, w, D, hw, hD, rfl⟩
    rw [(hasWeight_iff_of_isEmpty hJ hη hi).1 hw, isBoundaryLink_iff_of_isEmpty.1 hD, h1, one_smul]
  · rintro rfl
    exact ⟨⟨0, ⟨⟨0, Λ.number_pos⟩, isHolomorphic_of_isEmpty _⟩,
      hasClass_zero u.continuous_toFun fun p => isEmptyElim p⟩, fun p => isEmptyElim p,
      ⟨fun p => isEmptyElim p, fun p => isEmptyElim p, fun p => isEmptyElim p,
        fun p => isEmptyElim p⟩, 1, _,
      (hasWeight_iff_of_isEmpty hJ hη hi).2 rfl, isBoundaryLink_iff_of_isEmpty.2 rfl,
      by rw [h1, one_smul]⟩

end Empty

section OneStructure

variable {J' : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  (h : ∀ (v : BareMap (range i)) k p, Λ.branch v k p = J')

include h

/-- **One almost complex structure.** When the perturbation is one almost complex structure of `X`,
the same for all bare maps, the weight of a rigid curve is its sign. -/
theorem hasWeight_of_branch_eq (hu : u.IsHolomorphic fun _ => J') {ε : ℤˣ}
    (hε : HasSign J' u.toFun i 𝔰 ε) : HasWeight 𝔰 Λ u (ε : ℤ) := by
  have hk (k) : u.IsHolomorphic (Λ.branch u k) := by
    rwa [show Λ.branch u k = fun _ => J' from funext (h u k)]
  refine ⟨⟨⟨0, Λ.number_pos⟩, hk _⟩, fun _ => J', fun _ => ε,
    fun k _ => ⟨fun p x _ => congrFun (h u k p) x, hε⟩,
    ⟨univ, fun _ _ _ => .of_forall fun _ _ => trivial, trivial,
      fun v _ => ⟨1, fun k _ p x _ => congrFun (h v _ p) x⟩⟩, ?_⟩
  have hN : (Λ.number : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Λ.number_pos.ne'
  simp [hk, finsum_eq_sum_of_fintype, hN]

/-- So an embedded curve has a weight just if it has a sign, that is, if it is cut out
transversally. -/
theorem hasWeight_iff_of_branch_eq (hJ' : IsAlmostComplexStructure J') (ht : σ.IsTamed J')
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hu : u.IsHolomorphic fun _ => J')
    (_hinj : Function.Injective u.toFun) {w : ℚ} :
    HasWeight 𝔰 Λ u w ↔ ∃ ε : ℤˣ, HasSign J' u.toFun i 𝔰 ε ∧ w = (ε : ℤ) := by
  refine ⟨fun hw => ?_, fun ⟨ε, hε, hw⟩ => hw ▸ hasWeight_of_branch_eq h hu hε⟩
  obtain ⟨⟨k, hk⟩, J₁, ε, h1, -, -⟩ := id hw
  have h2 := (BareCurves.hasSign_iff_hasSignFor _ _ _ _ _).1 (h1 k hk).2
  have h3 : HasSign J' u.toFun i 𝔰 (ε k) := by
    refine (BareCurves.hasSign_iff_hasSignFor _ _ _ _ _).2 ⟨hJ', ⟨σ, ht, hi⟩, h2.2.2.1,
      h2.2.2.2.congr ?_⟩
    have := ChartedSpace.locallyConnectedSpace E X
    refine eventually_nhdsSet_iff_forall.2 (forall_mem_range.2 fun p => ?_)
    filter_upwards [isOpen_connectedComponent.mem_nhds mem_connectedComponent] with x hx
    rw [← (h1 k hk).1 p x hx, h]
  exact ⟨ε k, h3, hw.unique (hasWeight_of_branch_eq h hu h3)⟩

end OneStructure

/-- **The numbering of the branches** does not matter, though it may change with the bare map. -/
theorem hasWeight_renumber {w : ℚ} (h : HasWeight 𝔰 Λ u w)
    (π : BareMap (range i) → Equiv.Perm (Fin Λ.number)) :
    HasWeight 𝔰 (Λ.renumber π) u w := by
  obtain ⟨⟨k, hk⟩, J', ε, h1, ⟨O, hO, hu, hb⟩, rfl⟩ := h
  refine ⟨⟨(π u).symm k, ?_⟩, fun k => J' (π u k), fun k => ε (π u k), fun k hk => h1 _ hk,
    ⟨O, hO, hu, fun v hv => ?_⟩, ?_⟩
  · show u.IsHolomorphic (Λ.branch u (π u ((π u).symm k)))
    rwa [Equiv.apply_symm_apply]
  · obtain ⟨ρ, hρ⟩ := hb v hv
    refine ⟨(π u).trans (ρ.trans (π v).symm), fun k hk p x hx => ?_⟩
    show Λ.branch v (π v ((π v).symm (ρ (π u k)))) p x = _
    rw [Equiv.apply_symm_apply]
    exact hρ _ hk p x hx
  · exact congrArg (fun m : ℤ => (m / Λ.number : ℚ)) (finsum_comp_equiv (π u)
      (f := fun k => ∑ᶠ _ : u.IsHolomorphic (Λ.branch u k), (ε k : ℤ))).symm

open Classical in
/-- **The weight** is at most the share of the branches that the map solves. -/
theorem abs_le_of_hasWeight {w : ℚ} (h : HasWeight 𝔰 Λ u w) :
    |w| ≤ (Finset.univ.filter fun k => u.IsHolomorphic (Λ.branch u k)).card / Λ.number := by
  obtain ⟨-, J', ε, -, -, rfl⟩ := h
  have h1 : ∑ᶠ (k) (_ : u.IsHolomorphic (Λ.branch u k)), (ε k : ℤ) =
      ∑ k with u.IsHolomorphic (Λ.branch u k), (ε k : ℤ) :=
    finsum_cond_eq_sum_of_cond_iff _ fun _ => by simp
  rw [abs_div, Nat.abs_cast, h1, ← Int.cast_abs, ← Int.cast_natCast]
  exact div_le_div_of_nonneg_right
    (Int.cast_le.2 ((Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [Int.abs_eq_natAbs])))
    (Nat.cast_nonneg _)

/-- **The weight and the contribution of a curve are unique.** -/
theorem existsUnique_hasTerm (h : ∃ y, HasTerm B Λ u hJ y) :
    (∃! w, HasWeight 𝔰 Λ u w) ∧ ∃! y, HasTerm B Λ u hJ y := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨-, -, -, w, -, hw, -⟩ := id hy
  exact ⟨⟨w, hw, fun _ hw' => hw'.unique hw⟩, ⟨y, hy, fun _ hy' => hy'.unique hy⟩⟩

/-- **Which curves contribute**: the embedded ones that are transverse to the brane and have a
weight. -/
theorem exists_hasTerm_iff : (∃ y, HasTerm B Λ u hJ y) ↔
    Function.Injective u.toFun ∧ B.chain.IsTransverse u.toFun ∧ ∃ w, HasWeight 𝔰 Λ u w := by
  obtain ⟨η, -, hi⟩ := B.chain.isFourChain.exists_isLagrangianEmbedding
  refine ⟨fun ⟨_, _, hu, h, w, _, hw, _⟩ => ⟨hu, h, w, hw⟩, fun ⟨hu, h, w, hw⟩ => ?_⟩
  obtain ⟨D, hD⟩ := B.exists_isBoundaryLink ⟨isImmersion_of_injective_mfderiv (by simp)
    hi.1.contMDiff hi.1.injective_mfderiv, hi.1.isEmbedding⟩ h hu.injOn
  obtain ⟨A, hA, -⟩ := existsUnique_hasClass u.continuous_toFun u.mapsTo_boundary
  exact ⟨_, ⟨A, hw.1, hA⟩, hu, h, w, D, hw, hD, rfl⟩

/-- **A curve that contributes** is a smooth embedding.  It is holomorphic and cut out transversally
for an almost complex structure. -/
theorem isSmoothEmbedding_of_hasTerm [T2Space X] {y : CountSkein F} (h : HasTerm B Λ u hJ y) :
    IsSmoothEmbedding (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun ∧
      ∃ (J' : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (ε : ℤˣ),
        u.IsHolomorphic (fun _ => J') ∧ HasSign J' u.toFun i 𝔰 ε := by
  obtain ⟨-, hu, -, w, -, ⟨⟨k, hk⟩, J', ε, h1, -⟩, -⟩ := h
  obtain ⟨η, -, -, h6, -⟩ := B.chain.isFourChain.exists_isLagrangianEmbedding
  obtain ⟨-, -, -, hs, I, -, -, hI, -⟩ := (BareCurves.hasSign_iff_hasSignFor _ _ _ _ _).1 (h1 k hk).2
  exact ⟨HalfSpace.isSmoothEmbedding_of_injective_mfderiv (by rw [h6]; simp) hk.1 hu
    (Supplements.injective_curveDeriv hk.1 hs hI), J' k, ε k, ⟨hk.1, fun p => by
      have h := hs p (EuclideanSpace.single 1 1)
      rwa [show turn (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 1 by simp [turn]] at h⟩,
    (h1 k hk).2⟩

section Regular

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] [ConnectedSpace (thickening F)] in
/-- There is a list of the bare maps in `S` just if they are finitely many up to isomorphism. -/
theorem exists_isListOf_iff : (∃ (m : ℕ) (u : Fin m → BareMap (range i)), IsListOf S u) ↔
    ∃ T : Set (BareMap (range i)), T.Finite ∧ ∀ v ∈ S, ∃ w ∈ T, v.IsIsomorphic w := by
  refine ⟨fun ⟨m, u, hu⟩ => ⟨range u, finite_range u, fun v hv => ?_⟩, fun ⟨T, hT, h⟩ =>
    BareCurves.exists_isListFor <| (hT.image (Quotient.mk (BareCurves.isomorphism _))).subset ?_⟩
  · obtain ⟨k, hk, -⟩ := hu.2 v hv
    exact ⟨_, mem_range_self k, hk⟩
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨w, hw, h⟩ := h v hv
    exact ⟨w, hw, (Quotient.sound (s := BareCurves.isomorphism _) h).symm⟩

variable {J' : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  (h : ∀ (v : BareMap (range i)) k p, Λ.branch v k p = J') {n : ℤ}

include h

omit [FiniteDimensional ℝ E] [ConnectedSpace (thickening F)] in
/-- The solutions of one almost complex structure are its holomorphic curves. -/
theorem mem_solutions_iff_of_branch_eq : u ∈ solutions Λ S n ↔
    u ∈ S ∧ u.IsHolomorphic (fun _ => J') ∧ n ≤ eulerCharacteristic u.carrier := by
  have hb (k) : Λ.branch u k = fun _ => J' := funext (h u k)
  refine and_congr_right fun _ => and_congr_left fun _ => ⟨fun ⟨_, ⟨k, hk⟩, _⟩ => hb k ▸ hk,
    fun hu => ?_⟩
  obtain ⟨A, hA, -⟩ := existsUnique_hasClass u.continuous_toFun u.mapsTo_boundary
  exact ⟨A, ⟨⟨0, Λ.number_pos⟩, (hb _).symm ▸ hu⟩, hA⟩

/-- **One almost complex structure** of `X`, as a perturbation, is regular just if it has finitely
many holomorphic curves, up to isomorphism, and all of them are embedded, cut out transversally, and
transverse to the brane. -/
theorem isRegular_iff_of_branch_eq (hJ' : IsAlmostComplexStructure J') (ht : σ.IsTamed J')
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) : IsRegular B Λ hJ S n ↔
      (∃ T : Set (BareMap (range i)), T.Finite ∧ ∀ u ∈ S, u.IsHolomorphic (fun _ => J') →
        n ≤ eulerCharacteristic u.carrier → ∃ v ∈ T, u.IsIsomorphic v) ∧
      ∀ u ∈ S, u.IsHolomorphic (fun _ => J') → n ≤ eulerCharacteristic u.carrier →
        Function.Injective u.toFun ∧ (∃ ε, HasSign J' u.toFun i 𝔰 ε) ∧
          B.chain.IsTransverse u.toFun := by
  refine and_congr (exists_isListOf_iff.trans ?_) ?_
  · simp only [mem_solutions_iff_of_branch_eq h, and_imp]
  · simp only [mem_solutions_iff_of_branch_eq h, and_imp]
    refine forall₄_congr fun u _ hu _ => exists_hasTerm_iff.trans (and_congr_right fun hinj => ?_)
    rw [and_comm]
    refine and_congr_left fun _ => ?_
    simp only [hasWeight_iff_of_branch_eq h hJ' ht hi hu hinj]
    exact ⟨fun ⟨_, ε, hε, _⟩ => ⟨ε, hε⟩, fun ⟨ε, hε⟩ => ⟨_, ε, hε, rfl⟩⟩

/-- **Curves that are counted twice** are not embedded.  So one almost complex structure of `X` is
not regular for twice the class of a holomorphic curve, and has to be perturbed. -/
theorem not_isRegular_of_branch_eq [Nonempty u.carrier] (hu : u.IsHolomorphic fun _ => J')
    (hS : u.sum u ∈ S) (hn : n ≤ 2 * eulerCharacteristic u.carrier) : ¬ IsRegular B Λ hJ S n := by
  rintro ⟨-, hreg⟩
  obtain ⟨y, -, hy, -⟩ := hreg (u.sum u) <| (mem_solutions_iff_of_branch_eq h).2
    ⟨hS, BareCurves.isHolomorphic_sum hu hu, by rwa [BareCurves.eulerCharacteristic_sum, ← two_mul]⟩
  obtain ⟨p⟩ := ‹Nonempty u.carrier›
  exact Sum.inl_ne_inr (hy (a₁ := .inl p) (a₂ := .inr p) rfl)

end Regular

omit [FiniteDimensional ℝ E] [ConnectedSpace (thickening F)] in
/-- **The count in a class.** When `S` consists of the bare maps of one class, the solutions that
count are the points of its moduli space. -/
theorem solutions_ofClass (Λ : Perturbation σ J (range i)) (n : ℤ)
    (A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2) :
    solutions Λ (ofClass A) n = {u ∈ moduli Λ A | n ≤ eulerCharacteristic u.carrier} := by
  ext u
  exact ⟨fun ⟨hA, ⟨_, hu, _⟩, hn⟩ => ⟨⟨hu, hA⟩, hn⟩, fun ⟨hu, hn⟩ => ⟨hu.2, ⟨A, hu⟩, hn⟩⟩

section Count

variable {d : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2}

/-- **Small regular perturbations have at most one count.** -/
theorem IsCount.eventually_eq {f f' : Perturbation σ J (range i) → CompletedSkein F}
    (h : IsCount B σ hJ S f) (h' : IsCount B σ hJ S f') {v : BareMap (range i)} (hv : v ∈ S)
    (hd : v ∈ ofClass d) (n : ℤ) :
    ∀ᶠ Λ in smallPerturbations σ J (range i), IsRegular B Λ hJ (ofClass d) n →
      (f Λ).1 (1 - n) = (f' Λ).1 (1 - n) := by
  obtain ⟨-, A, g, hS, hg, h⟩ := h
  obtain ⟨-, A', g', hS', hg', h'⟩ := h'
  obtain rfl := (existsUnique_hasClass v.continuous_toFun v.mapsTo_boundary).unique hd (hS hv)
  obtain rfl := (existsUnique_hasClass v.continuous_toFun v.mapsTo_boundary).unique hd (hS' hv)
  filter_upwards [(h n).2, (h' n).2, Germ.coe_eq.1 hg, Germ.coe_eq.1 hg'] with Λ h1 h2 h3 h4 hΛ
  obtain ⟨m, u, y, hu, hy, h5⟩ := h1 hΛ
  obtain ⟨m', u', y', hu', hy', h6⟩ := h2 hΛ
  rw [h3, h4, h5, h6, sum_eq_of_isListOf hu hy hu' hy']

/-- **There is a count** where small perturbations are regular. -/
theorem exists_isCount (hM : IsMaslovZero σ J i) (hS : S ⊆ ofClass d)
    (h : ∀ n, ∃ᶠ Λ in smallPerturbations σ J (range i), IsRegular B Λ hJ (ofClass d) n) :
    ∃ f : Perturbation σ J (range i) → CompletedSkein F, IsCount B σ hJ S f := by
  choose f hf using fun Λ => exists_forall_eq_sum (B := B) (hJ := hJ) Λ S
  exact ⟨f, hM, d, f, hS, rfl, fun n => ⟨h n, .of_forall fun Λ hΛ => hf Λ n (hΛ.mono hS le_rfl)⟩⟩

/-- **At most one element of the completed skein** is the count for all small regular
perturbations. -/
theorem IsCount.unique (h : IsCount B σ hJ S x) (h' : IsCount B σ hJ S x') : x = x' := by
  obtain ⟨-, d, hS, h⟩ := isCount_coe_iff.1 h
  obtain ⟨-, d', hS', h'⟩ := isCount_coe_iff.1 h'
  refine Subtype.ext (funext fun N => ?_)
  obtain ⟨n, rfl⟩ : ∃ n, N = 1 - n := ⟨1 - N, by omega⟩
  obtain rfl | ⟨v, hv⟩ := S.eq_empty_or_nonempty
  · obtain ⟨Λ, hΛ, h1⟩ := ((h n).1.and_eventually (h n).2).exists
    obtain ⟨Λ', hΛ', h2⟩ := ((h' n).1.and_eventually (h' n).2).exists
    obtain ⟨m, u, y, hu, hy, h1⟩ := h1 hΛ
    obtain ⟨m', u', y', hu', hy', h2⟩ := h2 hΛ'
    rw [h1, h2, Finset.sum_eq_zero fun k _ => (hu.1 k).1.elim,
      Finset.sum_eq_zero fun k _ => (hu'.1 k).1.elim]
  · obtain rfl := (existsUnique_hasClass v.continuous_toFun v.mapsTo_boundary).unique (hS hv)
      (hS' hv)
    obtain ⟨Λ, hΛ, h1, h2⟩ := ((h n).1.and_eventually ((h n).2.and (h' n).2)).exists
    obtain ⟨m, u, y, hu, hy, h1⟩ := h1 hΛ
    obtain ⟨m', u', y', hu', hy', h2⟩ := h2 hΛ
    rw [h1, h2, sum_eq_of_isListOf hu hy hu' hy']

/-- **Counts add**: the count of the curves in two sets is the sum of their counts, if no curve of
the first is isomorphic to one of the second. -/
theorem IsCount.add {S' : Set (BareMap (range i))}
    {Z Z' : (smallPerturbations σ J (range i)).Germ (CompletedSkein F)}
    (h : IsCount B σ hJ S Z) (h' : IsCount B σ hJ S' Z') (hS : S.Nonempty) (hS' : S'.Nonempty)
    (hA : S ∪ S' ⊆ ofClass d) (hd : ∀ u ∈ S, ∀ v ∈ S', ¬ u.IsIsomorphic v) :
    IsCount B σ hJ (S ∪ S') (Z + Z') := by
  obtain ⟨hM, A, f, hSA, rfl, h⟩ := h
  obtain ⟨-, A', f', hSA', rfl, h'⟩ := h'
  obtain ⟨v, hv⟩ := hS
  obtain ⟨v', hv'⟩ := hS'
  obtain rfl := (existsUnique_hasClass v.continuous_toFun v.mapsTo_boundary).unique
    (hA (.inl hv)) (hSA hv)
  obtain rfl := (existsUnique_hasClass v'.continuous_toFun v'.mapsTo_boundary).unique
    (hA (.inr hv')) (hSA' hv')
  refine ⟨hM, d, f + f', hA, rfl, fun n => ⟨(h n).1, ?_⟩⟩
  filter_upwards [(h n).2, (h' n).2] with Λ h1 h2 hΛ
  obtain ⟨m, u, y, hu, hy, h1⟩ := h1 hΛ
  obtain ⟨m', u', y', hu', hy', h2⟩ := h2 hΛ
  refine ⟨m + m', Fin.append u u', Fin.append y y', ⟨?_, ?_⟩, ?_, ?_⟩
  · refine fun k => Fin.addCases (fun k => ?_) (fun k => ?_) k
    · rw [Fin.append_left]
      exact ⟨.inl (hu.1 k).1, (hu.1 k).2⟩
    · rw [Fin.append_right]
      exact ⟨.inr (hu'.1 k).1, (hu'.1 k).2⟩
  · rintro v ⟨hv | hv, hvΛ⟩
    · obtain ⟨k, hk, huniq⟩ := hu.2 v ⟨hv, hvΛ⟩
      refine ⟨Fin.castAdd m' k, by simpa using hk, fun l => Fin.addCases (fun l hl => ?_)
        (fun l hl => ?_) l⟩
      · rw [huniq l (by simpa using hl)]
      · exact (hd v hv _ (hu'.1 l).1 (by simpa using hl)).elim
    · obtain ⟨k, hk, huniq⟩ := hu'.2 v ⟨hv, hvΛ⟩
      refine ⟨Fin.natAdd m k, by simpa using hk, fun l => Fin.addCases (fun l hl => ?_)
        (fun l hl => ?_) l⟩
      · exact (hd _ (hu.1 l).1 v hv (by simpa using hl.symm)).elim
      · rw [huniq l (by simpa using hl)]
  · exact fun k => Fin.addCases (fun k => by simpa using hy k) (fun k => by simpa using hy' k) k
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    exact congrArg₂ (· + ·) h1 h2

end Count

section Exact

variable {θ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ} (hθ : IsSmoothForm 𝓘(ℝ, E) θ)
  (hσ : σ.toFun = Manifold.extDeriv 𝓘(ℝ, E) θ) (hL : VanishesOn θ (range i))
  (hM : IsMaslovZero σ J i) (hc : ∀ x v w, σ.toFun x ![J x v, J x w] = σ.toFun x ![v, w])
  {d : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2}

include hθ hσ hL hM hc

omit [ConnectedSpace (thickening F)] in
/-- For an exact Lagrangian the solutions of small perturbations are empty. -/
theorem isEmpty_of_mem_solutions (hJ : IsAlmostComplexStructure J) (hΛ : Λ.IsSmall (1 / 2)) {n : ℤ}
    (hu : u ∈ solutions Λ S n) : IsEmpty u.carrier := by
  obtain ⟨-, ⟨_, ⟨k, hk⟩, -⟩, -⟩ := hu
  exact isEmpty_of_isHolomorphic hθ hσ hL hJ hM.1 hc (by norm_num) (hΛ u k) hk

/-- For an exact Lagrangian small perturbations are regular. -/
theorem isRegular_of_exact (hΛ : Λ.IsSmall (1 / 2)) (n : ℤ) : IsRegular B Λ hJ S n := by
  have h0 {u} (hu : u ∈ solutions Λ S n) := isEmpty_of_mem_solutions hθ hσ hL hM hc hJ hΛ hu
  refine ⟨exists_isListOf_iff.2 ⟨{.empty _}, finite_singleton _, fun v hv => ⟨_, rfl, ?_⟩⟩,
    fun u hu => ?_⟩
  · have := h0 hv
    exact BareMap.isIsomorphic_of_isEmpty
  · have := h0 hu
    exact ⟨_, (hasTerm_iff_of_isEmpty hJ).2 rfl⟩

/-- There are small regular perturbations for an exact Lagrangian. -/
theorem frequently_isRegular_of_exact (n : ℤ) :
    ∃ᶠ Λ in smallPerturbations σ J (range i), IsRegular B Λ hJ S n :=
  frequently_of_apply_copies (hJ := hJ) (ht := hM.1) (hN := one_pos)
    (isRegular_of_exact hθ hσ hL hM hc (Perturbation.isSmall_copies _ _ _ _ _) n)

/-- **The count of an exact Lagrangian is the empty link**: no curve but the empty one has its
boundary on it. -/
theorem isCount_of_exact (hS : S ⊆ ofClass d) {u₀ : BareMap (range i)}
    [IsEmpty u₀.carrier] (h₀ : u₀ ∈ S) :
    IsCount B σ hJ S (CompletedSkein.of (linkClass (Homfly.ClosedLink.empty F))) := by
  refine isCount_coe_iff.2 ⟨hM, d, hS, fun n => ⟨frequently_isRegular_of_exact hθ hσ hL hM hc n,
    hasBasis_smallPerturbations.eventually_iff.2 ⟨1 / 2, one_half_pos, fun Λ hΛ _ => ?_⟩⟩⟩
  have h0 {u} (hu : u ∈ solutions Λ S n) := isEmpty_of_mem_solutions hθ hσ hL hM hc hJ hΛ hu
  by_cases hn : n ≤ 0
  · refine ⟨1, fun _ => u₀, fun _ => linkClass (Homfly.ClosedLink.empty F), ⟨fun _ => ⟨h₀,
      ⟨d, ⟨⟨0, Λ.number_pos⟩, isHolomorphic_of_isEmpty _⟩, hS h₀⟩,
        hn.trans_eq eulerCharacteristic_of_isEmpty.symm⟩, fun v hv => ?_⟩,
      fun _ => (hasTerm_iff_of_isEmpty hJ).2 rfl, by simp; rfl⟩
    have := h0 hv
    exact ⟨0, BareMap.isIsomorphic_of_isEmpty, fun k _ => Subsingleton.elim k 0⟩
  · refine ⟨0, Fin.elim0, Fin.elim0, ⟨fun k => k.elim0, fun v hv => ?_⟩, fun k => k.elim0, ?_⟩
    · have := h0 hv
      exact (hn (hv.2.2.trans_eq eulerCharacteristic_of_isEmpty)).elim
    · refine (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure
        ⟨Homfly.ClosedLink.empty F, 1, fun k hk => ?_, (one_smul _ _).symm⟩)
      rw [HahnSeries.coeff_one, if_neg (by omega)]

/-- The count of an exact Lagrangian is zero when the empty curve is left out. -/
theorem isCount_zero_of_exact (hS : S ⊆ ofClass d) (h₀ : ∀ u ∈ S, Nonempty u.carrier) :
    IsCount B σ hJ S (0 : CompletedSkein F) :=
  isCount_coe_iff.2 ⟨hM, d, hS, fun n => ⟨frequently_isRegular_of_exact hθ hσ hL hM hc n,
    hasBasis_smallPerturbations.eventually_iff.2 ⟨1 / 2, one_half_pos, fun _ hΛ _ => ⟨0, Fin.elim0,
      Fin.elim0, ⟨fun k => k.elim0, fun v hv => (not_isEmpty_of_nonempty (h := h₀ v hv.1) _
        (isEmpty_of_mem_solutions hθ hσ hL hM hc hJ hΛ hv)).elim⟩, fun k => k.elim0, rfl⟩⟩⟩⟩

end Exact

section ToricDisc

open ToricDisc Canon.Models.CayleyDisc SkeinsOnBranes

/-- The disc has no weight when it solves no branch. -/
theorem not_hasWeight_toricDisc {p₀ : OrientedFrameBundle (thickeningOrientation punctured)}
    {𝔰 : SpinStructureB _ p₀} {N : ℕ} (hN : 0 < N) {c : Fin N → ℝ} (hc : ∀ k, c k ≠ 0) (w : ℚ) :
    ¬ HasWeight 𝔰 (bentBranches hN c) bareDisc w := fun ⟨⟨k, hk⟩, _⟩ =>
  hc k (isHolomorphic_bareDisc_bent_iff.1 hk)

/-- **Signs.** For the almost complex structures with the parameter `c` the disc has the weight `1`
when `c < 1`, and `-1` when `c > 1`. -/
theorem exists_hasWeight_tamed (p₀ : OrientedFrameBundle (thickeningOrientation punctured)) :
    ∃ 𝔰 : SpinStructureB _ p₀, ∀ c : ℝ, 0 ≤ c → c ≠ 1 → ∀ {N : ℕ} (hN : 0 < N), HasWeight 𝔰
      (.copies (range torus) (isAlmostComplexStructure_tamed c) (isTamed_tamed c) hN) bareDisc
        (SignType.sign (1 - c)) := by
  obtain ⟨𝔰, h𝔰⟩ := exists_hasSign isTube_punctured p₀
  refine ⟨𝔰, fun c hc h1 N hN => ?_⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, (ε : ℤ) = SignType.sign (1 - c) := by
    rcases h1.lt_or_gt with h | h
    · exact ⟨1, by rw [sign_pos (sub_pos.2 h)]; rfl⟩
    · exact ⟨-1, by rw [sign_neg (sub_neg.2 h)]; rfl⟩
  have hs := h𝔰 c hc ε hε
  have hu : bareDisc.IsHolomorphic fun _ => tamed c := ⟨contMDiff_disc, fun p => by
    have h := ((BareCurves.hasSign_iff_hasSignFor _ _ _ _ _).1 hs).2.2.2.1 p
      (EuclideanSpace.single 1 1)
    rwa [show turn (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 1 by simp [turn]] at h⟩
  have hw : HasWeight 𝔰 (.copies (range torus) (isAlmostComplexStructure_tamed c) (isTamed_tamed c)
    hN) bareDisc (ε : ℤ) := hasWeight_of_branch_eq (fun _ _ _ => rfl) hu hs
  simpa [hε] using hw

/-- The disc has no weight for the perturbation `moving`, which is the complex structure of `ℂ³` at
the disc only. -/
theorem not_hasWeight_moving {p₀ : OrientedFrameBundle (thickeningOrientation punctured)}
    {𝔰 : SpinStructureB _ p₀} (w : ℚ) : ¬ HasWeight 𝔰 moving bareDisc w := by
  rintro ⟨-, J', ε, h1, ⟨O, hO, h0, h2⟩, -⟩
  obtain ⟨v, hv, p, hp⟩ := exists_branch_moving_ne (hO _ h0)
  obtain ⟨π, hπ⟩ := h2 v hv
  have hk : bareDisc.IsHolomorphic (moving.branch bareDisc ⟨0, moving.number_pos⟩) := by
    rw [funext (branch_moving_bareDisc _)]
    exact isHolomorphic_bareDisc 0
  have hx (y : ℂ × ℂ × ℂ) : 0 ∈ connectedComponent y :=
    PreconnectedSpace.connectedComponent_eq_univ y ▸ mem_univ _
  exact hp _ ((hπ _ hk p 0 (hx _)).trans (((h1 _ hk).1 Disc.middle 0 (hx _)).symm.trans
    (congrFun (branch_moving_bareDisc _ _) 0)))

/-- **One structure near the curve**: of two perturbations with the structure of `ℂ³` at the disc,
one gives it a weight.  The other gives none, as bare maps as close to the disc as wished have other
structures. -/
theorem exists_forall_not_hasWeight (p₀ : OrientedFrameBundle (thickeningOrientation punctured)) :
    ∃ (𝔰 : SpinStructureB _ p₀) (Λ Λ' : Perturbation symplectic (acs 0) (range torus)),
      (∀ k p, Λ.branch bareDisc k p = acs 0) ∧ (∀ k p, Λ'.branch bareDisc k p = acs 0) ∧
        (∃ w, HasWeight 𝔰 Λ bareDisc w) ∧ ∀ w, ¬ HasWeight 𝔰 Λ' bareDisc w := by
  obtain ⟨𝔰, h𝔰⟩ := exists_hasSign isTube_punctured p₀
  have hs : HasSign (acs 0) disc torus 𝔰 1 := tamed_zero ▸ h𝔰 0 le_rfl 1 (by simp)
  exact ⟨𝔰, .copies _ (isAlmostComplexStructure_acs 0) isTamed_acs_zero one_pos, moving,
    fun _ _ => rfl, branch_moving_bareDisc,
    ⟨_, hasWeight_of_branch_eq (fun _ _ _ => rfl) (isHolomorphic_bareDisc 0) hs⟩,
    not_hasWeight_moving⟩

/-- **The disc on the toric brane contributes `w z⁻¹ aⁿ` times its boundary.**  Here `n` is its
linking number with the brane, and `w` is the share of the branches that it solves. -/
theorem exists_hasTerm_toricDisc
    (p₀ : OrientedFrameBundle (thickeningOrientation punctured)) :
    ∃ 𝔰 : SpinStructureB _ p₀, ∀ n : ℤ,
      ∃ C : FourChain (acs 0) torus (thickeningOrientation punctured) (upward _),
        C.linkingNumber (isAlmostComplexStructure_acs 0) disc = n ∧
          ∀ {N : ℕ} (hN : 0 < N) (c : Fin N → ℝ), (∃ k, c k = 0) →
            HasTerm (.ofChain 𝔰 C) (bentBranches hN c) bareDisc (isAlmostComplexStructure_acs 0)
              (HahnSeries.single (-1) (LaurentPolynomial.C
                ((Finset.univ.filter fun k => c k = 0).card / N : ℚ) * LaurentPolynomial.T n) •
                  linkClass core) := by
  obtain ⟨𝔰, h𝔰⟩ := exists_hasSign isTube_punctured p₀
  have hs : HasSign (acs 0) disc torus 𝔰 1 := tamed_zero ▸ h𝔰 0 le_rfl 1 (by simp)
  refine ⟨𝔰, fun n => ?_⟩
  obtain ⟨C, hC, hn⟩ := exists_chain n
  obtain ⟨A, hA, -⟩ := existsUnique_hasClass bareDisc.continuous_toFun bareDisc.mapsTo_boundary
  refine ⟨C, hn, fun {N} hN c hc =>
    have hk := hc.imp fun _ => isHolomorphic_bareDisc_bent_iff.2
    ⟨⟨A, hk, hA⟩, injective_disc, hC, ((Finset.univ.filter fun k => c k = 0).card / N : ℚ), core,
      ⟨hk, fun k => bent (c k), 1, fun k hk => ⟨fun _ _ _ => rfl, ?_⟩,
        ⟨univ, fun _ _ _ => .of_forall fun _ _ => mem_univ _, mem_univ _,
          fun v _ => ⟨1, fun k _ p x _ => rfl⟩⟩, ?_⟩,
      isBoundaryLink_disc, ?_⟩⟩
  · exact (congrArg (HasSign · disc torus 𝔰 1) ((congrArg bent
      (isHolomorphic_bareDisc_bent_iff.1 hk)).trans bent_zero)).mpr hs
  · refine congrArg (fun m : ℤ => (m / N : ℚ)) (Eq.symm ?_)
    refine (finsum_cond_eq_sum_of_cond_iff (t := Finset.univ.filter fun k => c k = 0) _
      fun _ => isHolomorphic_bareDisc_bent_iff.trans (by simp)).trans ?_
    exact (Finset.sum_const (1 : ℤ)).trans (nsmul_one _)
  · exact congrArg₂ (fun (χ m : ℤ) => (HahnSeries.single (-χ) (LaurentPolynomial.C _ *
      LaurentPolynomial.T m) : Scalars) • linkClass core) eulerCharacteristic_surface.symm hn.symm

/-- **The branches near a solution are matched up to order**: a perturbation with two different
branches, which change places for all maps but the disc, is regular for the class of the disc. -/
theorem exists_isRegular_exchangedBranches
    (p₀ : OrientedFrameBundle (thickeningOrientation punctured)) :
    ∃ (𝔰 : SpinStructureB _ p₀) (B : Brane (acs 0) torus 𝔰)
      (Λ : Perturbation symplectic (acs 0) (range torus)) (k : Fin Λ.number)
      (J : ∀ x : ℂ × ℂ × ℂ, TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) x),
      J ≠ acs 0 ∧ (∀ p, Λ.branch bareDisc k p = acs 0) ∧
        (∀ v ≠ bareDisc, ∀ p, Λ.branch v k p = J) ∧
          ∀ A, bareDisc ∈ ofClass A → ∀ n ≤ 1,
            IsRegular B Λ (isAlmostComplexStructure_acs 0) (ofClass A) n := by
  classical
  obtain ⟨𝔰, h𝔰⟩ := exists_hasSign isTube_punctured p₀
  have hs : HasSign (acs 0) disc torus 𝔰 1 := tamed_zero ▸ h𝔰 0 le_rfl 1 (by simp)
  obtain ⟨J, hJ, ht, hne, hball, hJu⟩ := exists_ne_acs_zero
  obtain ⟨C, hC, -⟩ := exists_chain 0
  let Λ : Perturbation symplectic (acs 0) (range torus) :=
    .ofBranches (isAlmostComplexStructure_acs 0) isTamed_acs_zero two_pos (J' := ![acs 0, J])
      (Fin.forall_fin_two.2 ⟨isAlmostComplexStructure_acs 0, hJ⟩)
      (Fin.forall_fin_two.2 ⟨isTamed_acs_zero, ht⟩) (isCompact_closedBall (0, 0, 3) (1 / 2))
      disjoint_ball_torus (Fin.forall_fin_two.2 ⟨fun _ _ => rfl, hball⟩)
  let π (v : BareMap (range torus)) : Equiv.Perm (Fin Λ.number) :=
    if v = bareDisc then 1 else Equiv.swap (0 : Fin 2) (1 : Fin 2)
  -- the disc solves both branches, with the same sign
  have hs' : HasSign J disc torus 𝔰 1 := by
    have h := (BareCurves.hasSign_iff_hasSignFor _ _ _ _ _).1 hs
    refine (BareCurves.hasSign_iff_hasSignFor _ _ _ _ _).2 ⟨hJ, ⟨symplectic, ht,
      isLagrangianEmbedding_brane isTube_punctured⟩, h.2.2.1, h.2.2.2.congr ?_⟩
    refine eventually_nhdsSet_iff_forall.2 (forall_mem_range.2 fun p => ?_)
    exact eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds (disc_notMem_ball p))
      hball
  have hk (k : Fin 2) : bareDisc.IsHolomorphic fun _ => ![acs 0, J] k := by
    have h1 := isHolomorphic_bareDisc 0
    fin_cases k
    exacts [h1, ⟨h1.1, fun p =>
      (h1.2 p).trans (DFunLike.congr_fun (hball _ (disc_notMem_ball p)) _).symm⟩]
  have hw : HasWeight 𝔰 Λ bareDisc 1 := by
    refine ⟨⟨(0 : Fin 2), hk 0⟩, ![acs 0, J], 1, fun k _ => ⟨fun _ _ _ => rfl, ?_⟩,
      ⟨univ, fun _ _ _ => .of_forall fun _ _ => mem_univ _, mem_univ _,
        fun _ _ => ⟨1, fun _ _ _ _ _ => rfl⟩⟩, ?_⟩
    · exact Fin.forall_fin_two (p := fun k => HasSign (![acs 0, J] k) disc torus 𝔰 1).2 ⟨hs, hs'⟩ k
    · have h (k) : bareDisc.IsHolomorphic (Λ.branch bareDisc k) := hk k
      simp [h, finsum_eq_sum_of_fintype, (Nat.cast_ne_zero (R := ℚ)).2 Λ.number_pos.ne']
  have hw' := hasWeight_renumber hw π
  refine ⟨𝔰, .ofChain 𝔰 C, Λ.renumber π, (0 : Fin 2), J, hne,
    fun p => congrArg (fun π : Equiv.Perm (Fin 2) => ![acs 0, J] (π 0)) (if_pos rfl),
    fun v hv p => congrArg (fun π : Equiv.Perm (Fin 2) => ![acs 0, J] (π 0)) (if_neg hv),
    fun A hA n hn => ?_⟩
  have hsol (u) (hu : u ∈ solutions (Λ.renumber π) (ofClass A) n) : u.IsIsomorphic bareDisc := by
    obtain ⟨hA', ⟨_, ⟨k, hk⟩, -⟩, -⟩ := hu
    obtain ⟨l, hl⟩ : ∃ l : Fin 2, u.IsHolomorphic fun _ => ![acs 0, J] l := ⟨π u k, hk⟩
    fin_cases l
    exacts [FurtherProofs.OoguriVafa.isIsomorphic_bareDisc hl hA'
      (FurtherProofs.OoguriVafa.planeClass_of_bareDisc hA), hJu hl hA' hA]
  exact ⟨exists_isListOf_iff.2 ⟨{bareDisc}, finite_singleton _, fun v hv => ⟨_, rfl, hsol v hv⟩⟩,
    fun v hv => ⟨_, HasTerm.of_isIsomorphic ⟨⟨A, hw'.1, hA⟩, injective_disc, hC, 1, core, hw',
      isBoundaryLink_disc, rfl⟩ (hsol v hv)⟩⟩

/-- **Transversality is needed**: the disc has a contribution for some four-chains of the toric
brane and none for a chain that it touches, with the same vector field. -/
theorem exists_not_hasTerm_toricDisc
    (p₀ : OrientedFrameBundle (thickeningOrientation punctured)) :
    ∃ (𝔰 : SpinStructureB _ p₀)
      (C C' : FourChain (acs 0) torus (thickeningOrientation punctured) (upward _)),
      (∃ y, HasTerm (.ofChain 𝔰 C) (bentBranches one_pos 0) bareDisc
        (isAlmostComplexStructure_acs 0) y) ∧
      ∀ y, ¬ HasTerm (.ofChain 𝔰 C') (bentBranches one_pos 0) bareDisc
        (isAlmostComplexStructure_acs 0) y := by
  obtain ⟨𝔰, h⟩ := exists_hasTerm_toricDisc p₀
  obtain ⟨C, -, hC⟩ := h 0
  obtain ⟨C', hC'⟩ := exists_not_isTransverse_disc
  exact ⟨𝔰, C, C', ⟨_, hC one_pos 0 ⟨0, rfl⟩⟩, fun _ hy => hC' hy.2.2.1⟩

/-- The disc is the only solution of its class for the complex structure of `ℂ³`. -/
theorem isIsomorphic_bareDisc_of_mem_solutions {N : ℕ} {hN : 0 < N} {n : ℤ}
    {A : relativeHomology ℤ (univ : Set (ℂ × ℂ × ℂ)) (range torus) (subset_univ _) 2}
    (hA : bareDisc ∈ ofClass A) {u : BareMap (range torus)} (hu : u ∈ solutions (.copies _
      (isAlmostComplexStructure_acs 0) isTamed_acs_zero hN) (ofClass A) n) :
    u.IsIsomorphic bareDisc := by
  obtain ⟨hA', ⟨_, ⟨_, hk⟩, -⟩, -⟩ := hu
  exact FurtherProofs.OoguriVafa.isIsomorphic_bareDisc hk hA'
    (FurtherProofs.OoguriVafa.planeClass_of_bareDisc hA)

/-- **The complex structure of `ℂ³` is regular** for the class of the disc, if the disc
contributes. -/
theorem isRegular_toricDisc {p₀ : OrientedFrameBundle (thickeningOrientation punctured)}
    {𝔰 : SpinStructureB _ p₀} {B : Brane (acs 0) torus 𝔰} {N : ℕ} {hN : 0 < N}
    {y : CountSkein punctured} (hy : HasTerm B (.copies _ (isAlmostComplexStructure_acs 0)
      isTamed_acs_zero hN) bareDisc (isAlmostComplexStructure_acs 0) y)
    {A : relativeHomology ℤ (univ : Set (ℂ × ℂ × ℂ)) (range torus) (subset_univ _) 2}
    (hA : bareDisc ∈ ofClass A) (n : ℤ) : IsRegular B (.copies _ (isAlmostComplexStructure_acs 0)
      isTamed_acs_zero hN) (isAlmostComplexStructure_acs 0) (ofClass A) n :=
  ⟨exists_isListOf_iff.2 ⟨{bareDisc}, finite_singleton _, fun _ hv =>
    ⟨_, rfl, isIsomorphic_bareDisc_of_mem_solutions hA hv⟩⟩,
    fun _ hv => ⟨y, hy.of_isIsomorphic (isIsomorphic_bareDisc_of_mem_solutions hA hv)⟩⟩

/-- Branches that are not bent are the complex structure of `ℂ³`. -/
theorem bentBranches_zero {N : ℕ} (hN : 0 < N) : bentBranches hN 0 =
    .copies _ (isAlmostComplexStructure_acs 0) isTamed_acs_zero hN := by
  simp only [bentBranches, Perturbation.copies, Perturbation.ofBranches, Pi.zero_apply, bent_zero]

/-- The disc contributes for the complex structure of `ℂ³`. -/
theorem exists_hasTerm_copies (p₀ : OrientedFrameBundle (thickeningOrientation punctured)) :
    ∃ 𝔰 : SpinStructureB _ p₀, ∀ n : ℤ, ∃ B : Brane (acs 0) torus 𝔰,
      B.chain.linkingNumber (isAlmostComplexStructure_acs 0) disc = n ∧ ∀ {N : ℕ} (hN : 0 < N),
        HasTerm B (.copies _ (isAlmostComplexStructure_acs 0) isTamed_acs_zero hN) bareDisc
          (isAlmostComplexStructure_acs 0)
            ((HahnSeries.single (-1) (LaurentPolynomial.T n) : Scalars) • linkClass core) := by
  obtain ⟨𝔰, h⟩ := exists_hasTerm_toricDisc p₀
  refine ⟨𝔰, fun n => ?_⟩
  obtain ⟨C, hn, hC⟩ := h n
  refine ⟨.ofChain 𝔰 C, hn, fun {N} hN => ?_⟩
  have h1 := hC hN 0 ⟨⟨0, hN⟩, rfl⟩
  rw [bentBranches_zero] at h1
  simpa [hN.ne'] using h1

/-- **Regular perturbations depend on the four-chain**: the complex structure of `ℂ³` is regular for
the class of the disc with some four-chains of the toric brane, and not with one that the disc
touches. -/
theorem exists_not_isRegular_ofChain
    (p₀ : OrientedFrameBundle (thickeningOrientation punctured)) :
    ∃ (𝔰 : SpinStructureB _ p₀)
      (C C' : FourChain (acs 0) torus (thickeningOrientation punctured) (upward _)),
      ∀ A, bareDisc ∈ ofClass A → ∀ n ≤ 1,
        IsRegular (.ofChain 𝔰 C) (.copies _ (isAlmostComplexStructure_acs 0) isTamed_acs_zero
          one_pos) (isAlmostComplexStructure_acs 0) (ofClass A) n ∧
        ¬ IsRegular (.ofChain 𝔰 C') (.copies _ (isAlmostComplexStructure_acs 0) isTamed_acs_zero
          one_pos) (isAlmostComplexStructure_acs 0) (ofClass A) n := by
  obtain ⟨𝔰, C, C', ⟨y, hC⟩, hC'⟩ := exists_not_hasTerm_toricDisc p₀
  rw [bentBranches_zero] at hC
  refine ⟨𝔰, C, C', fun A hA n hn => ⟨isRegular_toricDisc hC hA n, fun hreg => ?_⟩⟩
  obtain ⟨y', hy'⟩ := hreg.2 bareDisc ⟨hA, ⟨A, ⟨⟨0, one_pos⟩, isHolomorphic_bareDisc 0⟩, hA⟩,
    hn.trans_eq eulerCharacteristic_surface.symm⟩
  rw [← bentBranches_zero] at hy'
  exact hC' y' hy'

/-- **Perturbations that vary near a solution are not regular**: of two perturbations with the
structure of `ℂ³` at the disc, one is regular for the class of the disc, and one is not. -/
theorem exists_not_isRegular (p₀ : OrientedFrameBundle (thickeningOrientation punctured)) :
    ∃ (𝔰 : SpinStructureB _ p₀) (B : Brane (acs 0) torus 𝔰)
      (Λ Λ' : Perturbation symplectic (acs 0) (range torus)),
      (∀ k p, Λ.branch bareDisc k p = acs 0) ∧ (∀ k p, Λ'.branch bareDisc k p = acs 0) ∧
        ∀ A, bareDisc ∈ ofClass A → ∀ n ≤ 1,
          IsRegular B Λ (isAlmostComplexStructure_acs 0) (ofClass A) n ∧
            ¬ IsRegular B Λ' (isAlmostComplexStructure_acs 0) (ofClass A) n := by
  obtain ⟨𝔰, h⟩ := exists_hasTerm_copies p₀
  obtain ⟨B, -, hB⟩ := h 0
  refine ⟨𝔰, B, _, moving, fun _ _ => rfl, branch_moving_bareDisc,
    fun A hA n hn => ⟨isRegular_toricDisc (hB one_pos) hA n, fun hreg => ?_⟩⟩
  have hk : bareDisc.IsHolomorphic (moving.branch bareDisc ⟨0, moving.number_pos⟩) := by
    rw [funext (branch_moving_bareDisc _)]
    exact isHolomorphic_bareDisc 0
  obtain ⟨-, -, -, -, w, -, hw, -⟩ := hreg.2 bareDisc
    ⟨hA, ⟨A, ⟨_, hk⟩, hA⟩, hn.trans_eq eulerCharacteristic_surface.symm⟩
  exact not_hasWeight_moving w hw

/-- **There is a count in the class of the disc** on a toric brane.  For the complex structure of
`ℂ³`, as a perturbation with `N` equal branches, it is what the disc contributes. -/
theorem exists_isCount_toricDisc (p₀ : OrientedFrameBundle (thickeningOrientation punctured)) :
    ∃ 𝔰 : SpinStructureB _ p₀, ∀ n : ℤ, ∃ B : Brane (acs 0) torus 𝔰,
      B.chain.linkingNumber (isAlmostComplexStructure_acs 0) disc = n ∧
      ∀ A, bareDisc ∈ ofClass A →
        ∃ f : Perturbation symplectic (acs 0) (range torus) → CompletedSkein punctured,
          IsCount B symplectic (isAlmostComplexStructure_acs 0) (ofClass A) f ∧
          ∀ {N : ℕ} (hN : 0 < N),
            f (.copies _ (isAlmostComplexStructure_acs 0) isTamed_acs_zero hN) = CompletedSkein.of
              ((HahnSeries.single (-1) (LaurentPolynomial.T n) : Scalars) • linkClass core) := by
  obtain ⟨𝔰, h⟩ := exists_hasTerm_copies p₀
  refine ⟨𝔰, fun n => ?_⟩
  obtain ⟨B, hn, hy⟩ := h n
  refine ⟨B, hn, fun A hA => ?_⟩
  obtain ⟨f, hf⟩ := exists_isCount (B := B) isMaslovZero_torus (Subset.refl (ofClass A)) fun m =>
    frequently_of_apply_copies (isRegular_toricDisc (hy one_pos) hA m)
  refine ⟨f, hf, fun {N} hN => completedSkein_ext 0 fun k => ?_⟩
  obtain ⟨-, d, g, hS, hg, h⟩ := hf
  obtain rfl := (existsUnique_hasClass bareDisc.continuous_toFun
    bareDisc.mapsTo_boundary).unique hA (hS hA)
  obtain ⟨h1, h2⟩ := apply_copies_of_eventually ((Germ.coe_eq.1 hg).and (h (1 - (0 + k))).2)
    (isAlmostComplexStructure_acs 0) isTamed_acs_zero hN
  obtain ⟨m, u, z, hu, hz, h2⟩ := h2 (isRegular_toricDisc (hy hN) hA _)
  rw [(hy hN).sum_eq hu hz ⟨hA, ⟨A, ⟨⟨0, hN⟩, isHolomorphic_bareDisc 0⟩, hA⟩,
    (by omega : 1 - (0 + (k : ℤ)) ≤ 1).trans_eq eulerCharacteristic_surface.symm⟩
      fun v hv => isIsomorphic_bareDisc_of_mem_solutions hA hv, sub_sub_cancel, ← h1] at h2
  exact h2

end ToricDisc

open SkeinsOnBranes.Flat in
/-- **Maslov class zero**: `ℝ³` in `ℂ³` has it, and the Lagrangian `S¹ × ℝ²` does not. -/
theorem isMaslovZero_flat : IsMaslovZero symplectic complexStructure space ∧
    symplectic.IsLagrangianEmbedding (𝓡 3) FlatPair.tube ∧
      ¬ IsMaslovZero symplectic complexStructure FlatPair.tube :=
  ⟨FlatPair.isMaslovZero_space, FlatPair.isLagrangianEmbedding_tube, FlatPair.not_isMaslovZero_tube⟩

open SkeinsOnBranes.Flat in
/-- **A complex line times a real one** is no Lagrangian, so it does not have Maslov class zero,
although each complex volume form vanishes on it. -/
theorem not_isMaslovZero_line : ¬ IsMaslovZero symplectic complexStructure
    fun m : thickening univ => (![m.1 0 + m.1 1 * Complex.I, m.1 2, 0] : Fin 3 → ℂ) := by
  rintro ⟨-, ⟨-, -, h⟩, -⟩
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℂ) := .pi ![Complex.ofRealCLM ∘L
    EuclideanSpace.proj 0 + (EuclideanSpace.proj 1).smulRight Complex.I,
      Complex.ofRealCLM ∘L EuclideanSpace.proj 2, 0]
  have hL : (fun m : thickening univ => (![m.1 0 + m.1 1 * Complex.I, m.1 2, 0] : Fin 3 → ℂ)) =
      L ∘ Subtype.val := funext fun m => funext fun k => by fin_cases k <;> simp [L]
  have m : thickening univ := Classical.arbitrary _
  have h1 (v : EuclideanSpace ℝ (Fin 3)) :
      mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (L ∘ Subtype.val : thickening univ → _) m v = L v := by
    rw [mfderiv_comp (I' := 𝓡 3) m L.differentiableAt.mdifferentiableAt
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero), mfderiv_opens_subtype_val,
      mfderiv_eq_fderiv, L.fderiv]
    rfl
  have h2 := h m (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
  rw [hL, h1, h1] at h2
  simpa [L, Fin.sum_univ_three] using (form_apply _ _).symm.trans h2

open SkeinsOnBranes.Flat in
/-- The skein-valued count of `ℝ³` in `ℂ³` is the empty link. -/
theorem isCount_flat {p₀ : Manifold.OrientedFrameBundle (thickeningOrientation univ)}
    {𝔰 : Manifold.SpinStructureB _ p₀} (B : Brane complexStructure space 𝔰)
    {x : CompletedSkein univ} :
    IsCount B symplectic isAlmostComplexStructure (ofClass 0) x ↔
      x = CompletedSkein.of (linkClass (Homfly.ClosedLink.empty univ)) := by
  have h : IsCount B symplectic isAlmostComplexStructure (ofClass 0)
      (CompletedSkein.of (linkClass (Homfly.ClosedLink.empty univ))) :=
    isCount_of_exact FlatPair.isSmoothForm_liouville FlatPair.extDeriv_liouville
      FlatPair.vanishesOn_range_space FlatPair.isMaslovZero_space (fun _ => FlatPair.form_mulI)
      (fun _ hu => hu) (u₀ := .empty _)
      (hasClass_zero (BareMap.empty _).continuous_toFun fun p => isEmptyElim p)
  exact ⟨fun hx => hx.unique h, fun hx => hx ▸ h⟩

open SkeinsOnBranes.Flat in
/-- Without the empty curve the skein-valued count of `ℝ³` in `ℂ³` is zero. -/
theorem isCount_flat_nonempty {p₀ : Manifold.OrientedFrameBundle (thickeningOrientation univ)}
    {𝔰 : Manifold.SpinStructureB _ p₀} (B : Brane complexStructure space 𝔰)
    {d : relativeHomology ℤ (univ : Set (Fin 3 → ℂ)) (range space) (subset_univ _) 2}
    {x : CompletedSkein univ} :
    IsCount B symplectic isAlmostComplexStructure
      {u | HasClass (range space) u.toFun d ∧ Nonempty u.carrier} x ↔ x = 0 := by
  have h : IsCount B symplectic isAlmostComplexStructure
      {u | HasClass (range space) u.toFun d ∧ Nonempty u.carrier} (0 : CompletedSkein univ) :=
    isCount_zero_of_exact FlatPair.isSmoothForm_liouville FlatPair.extDeriv_liouville
      FlatPair.vanishesOn_range_space FlatPair.isMaslovZero_space (fun _ => FlatPair.form_mulI)
      (fun _ hu => hu.1) fun _ hu => hu.2
  exact ⟨fun hx => hx.unique h, fun hx => hx ▸ h⟩

end

end SkeinCount
