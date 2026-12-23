/-
Tests of the skein-valued count of the bare curves of a class.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Count.Sanity
import Canon.Lemmas.BareCurves.Value.CurveSum
import Canon.Lemmas.FurtherProofs.OoguriVafa.Cylinder
import Canon.Lemmas.FurtherProofs.OoguriVafa.DiscCopies
import Canon.Lemmas.FurtherProofs.OoguriVafa.GenusSign
import Canon.Lemmas.FurtherProofs.OoguriVafa.PlaneDisc
import Canon.Lemmas.FurtherProofs.OoguriVafa.SphereTerm
import Canon.Lemmas.FurtherProofs.OoguriVafa.ToricCount
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Form
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Models.Count
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Plane
import Canon.FurtherProofs.OoguriVafa.BareCount

/-!
# Tests of the skein-valued count of the bare curves of a class

* `genusSign_of_mem_reduced`: curves without closed components have the sign `1`.
* `genusSign_eq_finprod`: the sign is a product over the closed components.
* `genusSign_of_boundary_eq_empty`, `genusSign_roundSphere`: the signs of closed curves.
* `hasBareWeight_iff_of_mem_reduced`, `hasBareWeight_iff_of_genus`: the weights of curves without
  closed components and of closed curves.
* `exists_hasBareWeight_toricDisc`: the weight of the disc on a toric brane.
* `hasTerm_iff_bareTerm`: the contribution of a curve without closed components is that of
  `SkeinCount.HasTerm`.
* `exists_bareTerm_toricDisc`: what the disc on a toric brane contributes.
* `IsBareCount.unique`: a perturbation has at most one count.
* `eq_of_forall_isBareCount`: the counts for small perturbations determine the series.
* `isBareCount_iff_of_forall_mem_reduced`, `isCount_iff_forall_isBareCount`: where curves have no
  closed components, the counts for small perturbations are the values of `SkeinCount.IsCount`.
* `copies_notMem_genericPerturbations`: a structure with holomorphic curves is not generic.
* `genericPerturbations_of_exact`, `isBareCount_iff_of_exact`: for an exact Lagrangian all small
  perturbations are generic, and count the empty link.
* `isBareCount_flat_iff`: so it is for `ℝ³` in `ℂ³`.
* `exists_isBareCount_cylinder`: the count depends on the class.
* `exists_isBareCount_toricDisc`: the disc on a toric brane counts `z⁻¹ aᵏ` times its boundary.
* `exists_forall_isBareCount_sphere`: in the resolved conifold the sphere counts `-z⁻² aⁿ`.
-/

namespace FurtherProofs.OoguriVafa

noncomputable section

open AlgebraicTopology Manifold Set SkeinCount
open scoped ContDiff

section Sign

variable {X : Type} [TopologicalSpace X] {L : Set X} {u : BareMap L}

/-- **A curve without closed components** has the sign `1`. -/
theorem genusSign_of_mem_reduced (hu : u ∈ BareMap.reduced L) : genusSign u = 1 :=
  BareCurves.genusSign_eq_one hu

/-- **The sign is a product**: a closed component of genus `g` has the sign `(-1) ^ (g - 1)`. -/
theorem genusSign_eq_finprod {g : ConnectedComponents u.carrier → ℤ}
    (hg : ∀ c, Disjoint (ConnectedComponents.mk ⁻¹' {c}) ((𝓡∂ 2).boundary u.carrier) →
      eulerCharacteristic ↥(ConnectedComponents.mk ⁻¹' {c}) = 2 - 2 * g c) :
    genusSign u = ∏ᶠ (c) (_ : Disjoint (ConnectedComponents.mk ⁻¹' {c})
      ((𝓡∂ 2).boundary u.carrier)), (-1) ^ (g c - 1) := by
  classical
  refine (BareCurves.genusSign_eq_finprod u).trans (finprod_congr fun c => ?_)
  have h : connectedComponent (Quotient.out c) = ConnectedComponents.mk ⁻¹' {c} :=
    connectedComponents_preimage_singleton.symm.trans
      (congrArg (fun c => ConnectedComponents.mk ⁻¹' {c}) (Quotient.out_eq c))
  rw [BareCurves.closedSign, h, finprod_eq_if]
  by_cases hc : Disjoint (ConnectedComponents.mk ⁻¹' {c}) ((𝓡∂ 2).boundary u.carrier)
  · rw [if_neg (not_nonempty_iff_eq_empty.2 hc.inter_eq), hg c hc, if_pos hc,
      show (2 - 2 * g c) / 2 = -(g c - 1) by omega, zpow_neg, Int.units_inv_eq_self]
  · rw [if_pos (not_disjoint_iff_nonempty_inter.1 hc), if_neg hc]

/-- **A closed curve of genus `g`** has the sign `(-1) ^ (g - 1)`. -/
theorem genusSign_of_boundary_eq_empty (hu : (𝓡∂ 2).boundary u.carrier = ∅) {g : ℤ}
    (hg : eulerCharacteristic u.carrier = 2 - 2 * g) : genusSign u = (-1) ^ (g - 1) := by
  have h : {p : u.carrier | Disjoint (connectedComponent p) ((𝓡∂ 2).boundary u.carrier)} = univ :=
    eq_univ_of_forall fun p => hu ▸ disjoint_empty _
  rw [genusSign, h, eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.univ _), hg,
    show (2 - 2 * g) / 2 = -(g - 1) by omega, zpow_neg, Int.units_inv_eq_self]

/-- **The unit sphere of `ℝ³`** in `ℂ³` has the sign `-1`. -/
theorem genusSign_roundSphere : genusSign roundSphere = -1 :=
  genusSign_of_boundary_eq_empty boundary_roundSphere (g := 0) eulerCharacteristic_roundSphere

end Sign

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {F : Set ℂ} [ConnectedSpace (thickening F)] {i : thickening F → X}
  {p₀ : OrientedFrameBundle (thickeningOrientation F)} {𝔰 : SpinStructureB _ p₀}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {u : BareMap (range i)} {w : ℚ}

section Weight

variable {Λ : Perturbation σ J (range i)}

/-- **A curve without closed components** has the weight of `SkeinCount.HasWeight`. -/
theorem hasBareWeight_iff_of_mem_reduced (hu : u ∈ BareMap.reduced (range i)) :
    HasBareWeight 𝔰 Λ u w ↔ HasWeight 𝔰 Λ u w := by
  simp [HasBareWeight, genusSign_of_mem_reduced hu]

/-- **A closed curve of genus `g`** has the weight of `SkeinCount.HasWeight` times the sign
`(-1) ^ (g - 1)`. -/
theorem hasBareWeight_iff_of_genus (hu : (𝓡∂ 2).boundary u.carrier = ∅) {g : ℤ}
    (hg : eulerCharacteristic u.carrier = 2 - 2 * g) :
    HasBareWeight 𝔰 Λ u w ↔ HasWeight 𝔰 Λ u ((-1) ^ (g - 1) * w) := by
  have h : ((genusSign u : ℤ) : ℚ) = (-1) ^ (g - 1) := by
    obtain ⟨k, hk | hk⟩ := Int.even_or_odd' (g - 1) <;>
      rw [genusSign_of_boundary_eq_empty hu hg, hk] <;> simp [zpow_add₀, zpow_add, zpow_mul]
  have h2 : (-1 : ℚ) ^ (g - 1) * (-1) ^ (g - 1) = 1 := by
    rw [← mul_zpow, neg_one_mul, neg_neg, one_zpow]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rwa [h, ← mul_assoc, h2, one_mul]
  · exact fun hw => ⟨_, hw, by rw [h, ← mul_assoc, h2, one_mul]⟩

/-- **A sphere** has the weight of `SkeinCount.HasWeight` with the opposite sign. -/
theorem hasBareWeight_iff_of_sphere (hu : (𝓡∂ 2).boundary u.carrier = ∅)
    (hχ : eulerCharacteristic u.carrier = 2) :
    HasBareWeight 𝔰 Λ u w ↔ HasWeight 𝔰 Λ u (-w) := by
  simpa using hasBareWeight_iff_of_genus (𝔰 := 𝔰) (Λ := Λ) (w := w) hu (g := 0) hχ

open ToricDisc in
/-- **The disc on the toric brane** has as its weight the share of the branches that it solves. -/
theorem exists_hasBareWeight_toricDisc
    (p₀ : OrientedFrameBundle (thickeningOrientation punctured)) :
    ∃ 𝔰 : SpinStructureB _ p₀, ∀ {N : ℕ} (hN : 0 < N) (c : Fin N → ℝ), (∃ k, c k = 0) →
      HasBareWeight 𝔰 (bentBranches hN c) bareDisc
        ((Finset.univ.filter fun k => c k = 0).card / N) := by
  obtain ⟨𝔰, h𝔰⟩ := exists_hasSign isTube_punctured p₀
  have hs : HasSign (acs 0) disc torus 𝔰 1 := tamed_zero ▸ h𝔰 0 le_rfl 1 (by simp)
  have hr : bareDisc ∈ BareMap.reduced _ := mem_reduced_of_isIsomorphic_bareDisc
    ⟨.refl _ _ _, BorderedRiemannSurface.isBiholomorphism_refl, rfl⟩
  refine ⟨𝔰, fun {N} hN c hc => (hasBareWeight_iff_of_mem_reduced hr).2
    ⟨hc.imp fun _ => isHolomorphic_bareDisc_bent_iff.2, fun k => bent (c k), 1,
      fun k hk => ⟨fun _ _ _ => rfl, ?_⟩, ⟨univ, fun _ _ _ => .of_forall fun _ _ => mem_univ _,
        mem_univ _, fun v _ => ⟨1, fun k _ p x _ => rfl⟩⟩, ?_⟩⟩
  · exact (congrArg (HasSign · disc torus 𝔰 1) ((congrArg bent
      (isHolomorphic_bareDisc_bent_iff.1 hk)).trans bent_zero)).mpr hs
  · refine congrArg (fun m : ℤ => (m / N : ℚ)) (Eq.symm ?_)
    refine (finsum_cond_eq_sum_of_cond_iff (t := Finset.univ.filter fun k => c k = 0) _
      fun _ => isHolomorphic_bareDisc_bent_iff.trans (by simp)).trans ?_
    exact (Finset.sum_const (1 : ℤ)).trans (nsmul_one _)

end Weight

variable {B : Brane J i 𝔰} {hJ : IsAlmostComplexStructure J}
  {A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2} {x x' : CompletedSkein F}
  {N N' n : ℤ} {ε : ℝ}

/-- **The contribution of a curve without closed components** is that of `SkeinCount.HasTerm`. -/
theorem hasTerm_iff_bareTerm {Λ : Perturbation σ J (range i)} (hu : u ∈ BareMap.reduced (range i))
    {y : CountSkein F} : HasTerm B Λ u hJ y ↔ Function.Injective u.toFun ∧
      B.chain.IsTransverse u.toFun ∧ ∃ (w : ℚ) (D : Homfly.ClosedLink F), HasBareWeight 𝔰 Λ u w ∧
        IsBoundaryLink i B.field u.toFun D ∧ y = bareTerm B hJ w u D := by
  simp only [hasBareWeight_iff_of_mem_reduced hu]
  obtain ⟨A, hA, -⟩ := existsUnique_hasClass u.continuous_toFun u.mapsTo_boundary
  exact ⟨fun h => h.2, fun h => ⟨⟨A, h.2.2.choose_spec.choose_spec.1.1, hA⟩, h⟩⟩

open ToricDisc in
/-- **The disc on the toric brane** contributes `w z⁻¹ aⁿ` times its boundary, for a four-chain with
the linking number `n`.  There is one for each `n`. -/
theorem exists_bareTerm_toricDisc (n : ℤ) :
    ∃ C : FourChain (acs 0) torus (thickeningOrientation punctured) (upward _),
      C.linkingNumber (isAlmostComplexStructure_acs 0) disc = n ∧
        ∀ (p₀ : OrientedFrameBundle (thickeningOrientation punctured)) (𝔰 : SpinStructureB _ p₀)
          (w : ℚ), bareTerm (.ofChain 𝔰 C) (isAlmostComplexStructure_acs 0) w bareDisc core =
            (HahnSeries.single (-1) (LaurentPolynomial.C w * LaurentPolynomial.T n) : Scalars) •
              linkClass core := by
  obtain ⟨C, -, rfl⟩ := exists_chain n
  refine ⟨C, rfl, fun p₀ 𝔰 w => ?_⟩
  have h : eulerCharacteristic bareDisc.carrier = 1 := eulerCharacteristic_surface
  simp only [bareTerm, h]
  rfl

/-- **A perturbation has at most one count**, modulo `z ^ (1 - n)`. -/
theorem IsBareCount.unique {Λ : genericPerturbations B σ hJ A n ε} (h : IsBareCount Λ N x)
    (h' : IsBareCount Λ N' x') : x.1 (1 - n) = x'.1 (1 - n) := by
  obtain ⟨-, ⟨y, hy⟩, h⟩ := h
  exact (h y hy).trans (h'.2.2 y hy).symm

/-- **The counts for small perturbations determine the series.** -/
theorem eq_of_forall_isBareCount (hσ : σ.IsTamed J)
    (h0 : ∀ n, ∀ ε > 0, Nonempty (genericPerturbations B σ hJ A n ε))
    (h : ∀ n, ∃ ε > 0, ∀ Λ : genericPerturbations B σ hJ A n ε, IsBareCount Λ N x)
    (h' : ∀ n, ∃ ε > 0, ∀ Λ : genericPerturbations B σ hJ A n ε, IsBareCount Λ N' x') :
    x = x' := by
  refine Subtype.ext (funext fun n => ?_)
  obtain ⟨ε, hε, h⟩ := h (1 - n)
  obtain ⟨ε', hε', h'⟩ := h' (1 - n)
  obtain ⟨Λ, hΛ, hreg⟩ := h0 (1 - n) _ (lt_min hε hε')
  have hle := (lt_min hε hε').le
  have h1 : IsBareCount ⟨Λ, hΛ, hreg⟩ N x := h ⟨Λ, hΛ.mono hσ hle (min_le_left _ _), hreg⟩
  have h2 : IsBareCount ⟨Λ, hΛ, hreg⟩ N' x' := h' ⟨Λ, hΛ.mono hσ hle (min_le_right _ _), hreg⟩
  have h3 := h1.unique h2
  rwa [sub_sub_cancel] at h3

omit [FiniteDimensional ℝ E] [ConnectedSpace (thickening F)] in
/-- The solutions of a class are those of `SkeinCount.solutions`. -/
theorem sep_eq_solutions {σ : SymplecticForm 𝓘(ℝ, E) X} (Λ : Perturbation σ J (range i)) (n : ℤ) :
    {u ∈ {u : BareMap (range i) | (∃ k, u.IsHolomorphic (Λ.branch u k)) ∧
      HasClass (range i) u.toFun A} | n ≤ eulerCharacteristic u.carrier} =
        solutions Λ (ofClass A) n :=
  Set.ext fun _ => ⟨fun ⟨hu, hn⟩ => ⟨hu.2, ⟨A, hu⟩, hn⟩,
    fun ⟨hA, ⟨_, hu, _⟩, hn⟩ => ⟨⟨hu, hA⟩, hn⟩⟩

/-- No solution has the Euler characteristic `N` or more. -/
theorem IsBareCount.solutions_eq_empty {Λ : genericPerturbations B σ hJ A n ε}
    (h : IsBareCount Λ N x) : solutions Λ.1 (ofClass A) N = ∅ := by
  rw [← sep_eq_solutions]
  exact eq_empty_of_forall_notMem fun u hu => (h.1 u hu.1).not_ge hu.2

/-- **Where curves have no closed components**, the count for a perturbation is the sum of the
contributions `SkeinCount.HasTerm`. -/
theorem isBareCount_iff_of_forall_mem_reduced {Λ : genericPerturbations B σ hJ A n ε}
    {M : ℤ → Set (BareMap (range i))} (hM : M = solutions Λ.1 (ofClass A))
    (hN : M N = ∅) (h : ∀ u ∈ M n, u ∈ BareMap.reduced (range i)) :
    IsBareCount Λ N x ↔ (∃ (m : ℕ) (u : Fin m → BareMap (range i)), IsListOf (M n) u) ∧
      ∀ (m : ℕ) (u : Fin m → BareMap (range i)) (y : Fin m → CountSkein F), IsListOf (M n) u →
        (∀ k, HasTerm B Λ.1 (u k) hJ (y k)) → x.1 (1 - n) = (∑ k, y k : CountSkein F) := by
  subst hM
  rw [← sep_eq_solutions] at hN
  have hN : ∀ u ∈ {u : BareMap (range i) | (∃ k, u.IsHolomorphic (Λ.1.branch u k)) ∧
      HasClass (range i) u.toFun A}, eulerCharacteristic u.carrier < N := fun u hu =>
    lt_of_not_ge fun h => eq_empty_iff_forall_notMem.1 hN u ⟨hu, h⟩
  simp only [IsBareCount, sep_eq_solutions]
  constructor
  · rintro ⟨-, ⟨_, m, u, _, _, hu, -⟩, hx⟩
    refine ⟨⟨m, u, hu⟩, fun m u y hu hy => ?_⟩
    choose _ _ w D hw hD hy using fun k => (hasTerm_iff_bareTerm (h _ (hu.1 k))).1 (hy k)
    exact hx _ ⟨m, u, w, D, hu, fun k => ⟨hw k, hD k⟩, Finset.sum_congr rfl fun k _ => hy k⟩
  · rintro ⟨⟨m, u, hu⟩, hx⟩
    choose y hy using fun k => Λ.2.2.2 (u k) (hu.1 k)
    choose _ _ w D hw hD hy using fun k => (hasTerm_iff_bareTerm (h _ (hu.1 k))).1 (hy k)
    refine ⟨hN, ⟨_, m, u, w, D, hu, fun k => ⟨hw k, hD k⟩, rfl⟩, ?_⟩
    rintro _ ⟨m, u, w, D, hu, hwD, rfl⟩
    choose y hy using fun k => Λ.2.2.2 (u k) (hu.1 k)
    exact hx m u _ hu fun k => (hasTerm_iff_bareTerm (h _ (hu.1 k))).2
      ⟨(hy k).2.1, (hy k).2.2.1, w k, D k, (hwD k).1, (hwD k).2, rfl⟩

/-- So for such classes the value of `SkeinCount.IsCount` at a small generic perturbation is the
count for this perturbation. -/
theorem isCount_iff_forall_isBareCount (hM : IsMaslovZero σ J i)
    {f : Perturbation σ J (range i) → CompletedSkein F} (hA : u ∈ ofClass A)
    (hg : ∀ n, ∃ᶠ Λ in smallPerturbations σ J (range i), IsRegular B Λ hJ (ofClass A) n)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (h : ∀ Λ : Perturbation σ J (range i), Λ.IsSmall ε₀ → ∀ (u : BareMap (range i)) k,
      u.IsHolomorphic (Λ.branch u k) → u ∈ ofClass A →
        u ∈ BareMap.reduced (range i) ∧ eulerCharacteristic u.carrier < N) :
    IsCount B σ hJ (ofClass A) f ↔
      ∀ n, ∃ ε > 0, ∀ Λ : genericPerturbations B σ hJ A n ε, IsBareCount Λ N (f Λ.1) := by
  have hmem {Λ : Perturbation σ J (range i)} {n : ℤ} {u : BareMap (range i)}
      (hΛ : Λ.IsSmall ε₀) (hu : u ∈ solutions Λ (ofClass A) n) :
      u ∈ BareMap.reduced (range i) ∧ eulerCharacteristic u.carrier < N := by
    obtain ⟨hA, ⟨_, ⟨k, hk⟩, -⟩, -⟩ := hu
    exact h Λ hΛ u k hk hA
  have h1 {n : ℤ} {ε : ℝ} (Λ : genericPerturbations B σ hJ A n ε) (hΛ : Λ.1.IsSmall ε₀) :
      IsBareCount Λ N (f Λ.1) ↔
        ∃ (m : ℕ) (u : Fin m → BareMap (range i)) (y : Fin m → CountSkein F),
          IsListOf (solutions Λ.1 (ofClass A) n) u ∧ (∀ k, HasTerm B Λ.1 (u k) hJ (y k)) ∧
            (f Λ.1).1 (1 - n) = (∑ k, y k : CountSkein F) := by
    refine (isBareCount_iff_of_forall_mem_reduced rfl
      (eq_empty_of_forall_notMem fun u hu => (hmem hΛ hu).2.not_ge hu.2.2)
      fun u hu => (hmem hΛ hu).1).trans ⟨fun ⟨⟨m, u, hu⟩, hx⟩ => ?_,
        fun ⟨m, u, y, hu, hy, hx⟩ => ⟨⟨m, u, hu⟩, fun m' u' y' hu' hy' =>
          hx.trans (by rw [sum_eq_of_isListOf hu hy hu' hy'])⟩⟩
    choose y hy using fun k => Λ.2.2.2 (u k) (hu.1 k)
    exact ⟨m, u, y, hu, hy, hx m u y hu hy⟩
  have h0 {ε : ℝ} (hε : 0 < ε) := lt_min hε hε₀
  constructor
  · rintro ⟨-, d, g, hS, hfg, hall⟩ n
    obtain rfl := (existsUnique_hasClass u.continuous_toFun u.mapsTo_boundary).unique hA (hS hA)
    obtain ⟨ε, hε, h3⟩ := hasBasis_smallPerturbations.eventually_iff.1
      ((hall n).2.and (Filter.Germ.coe_eq.1 hfg))
    refine ⟨_, h0 hε, fun Λ => ?_⟩
    obtain ⟨h4, h5⟩ := h3 (Λ.2.1.mono hM.1 (h0 hε).le (min_le_left _ _))
    exact (h1 Λ (Λ.2.1.mono hM.1 (h0 hε).le (min_le_right _ _))).2 (h5 ▸ h4 Λ.2.2)
  · refine fun h3 => ⟨hM, A, f, Subset.rfl, rfl, fun n => ⟨hg n, ?_⟩⟩
    obtain ⟨ε, hε, h3⟩ := h3 n
    refine hasBasis_smallPerturbations.eventually_iff.2 ⟨_, h0 hε, fun Λ hs hΛ => ?_⟩
    exact (h1 ⟨Λ, hs.mono hM.1 (h0 hε).le (min_le_left _ _), hΛ⟩
      (hs.mono hM.1 (h0 hε).le (min_le_right _ _))).1 (h3 _)

/-- **Curves that are counted twice** are not embedded.  So an almost complex structure with
holomorphic curves is not generic, and has to be perturbed. -/
theorem copies_notMem_genericPerturbations (hσ : σ.IsTamed J) [Nonempty u.carrier]
    (hu : u.IsHolomorphic fun _ => J) (hA : HasClass (range i) u.toFun A)
    (hn : n ≤ 2 * eulerCharacteristic u.carrier) {m : ℕ} (hm : 0 < m) :
    Perturbation.copies (range i) hJ hσ hm ∉ genericPerturbations B σ hJ (A + A) n ε := by
  intro h
  have hs : (u.sum u).IsHolomorphic fun _ => J := BareCurves.isHolomorphic_sum hu hu
  have hc : u.sum u ∈ ofClass (A + A) := hA.sumElim hA
  have hχ : n ≤ eulerCharacteristic (u.sum u).carrier := by
    rwa [BareCurves.eulerCharacteristic_sum, ← two_mul]
  obtain ⟨y, -, hy, -⟩ := h.2.2 (u.sum u) ⟨hc, ⟨A + A, ⟨⟨0, hm⟩, hs⟩, hc⟩, hχ⟩
  obtain ⟨p⟩ := ‹Nonempty u.carrier›
  exact Sum.inl_ne_inr (hy (a₁ := .inl p) (a₂ := .inr p) rfl)

section Exact

variable {θ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ} (hθ : IsSmoothForm 𝓘(ℝ, E) θ)
  (hσ : σ.toFun = Manifold.extDeriv 𝓘(ℝ, E) θ) (hL : VanishesOn θ (range i)) (ht : σ.IsTamed J)
  (hc : ∀ x v w, σ.toFun x ![J x v, J x w] = σ.toFun x ![v, w]) (hε : ε ^ 2 < 1)

include hθ hσ hL ht hc hε

/-- **For an exact Lagrangian all small perturbations are generic.** -/
theorem genericPerturbations_of_exact :
    genericPerturbations B σ hJ A n ε = {Λ : Perturbation σ J (range i) | Λ.IsSmall ε} := by
  refine Subset.antisymm (fun Λ h => h.1) fun Λ hΛ => ?_
  have h0 {u} (hu : u ∈ solutions Λ (ofClass A) n) : IsEmpty u.carrier := by
    obtain ⟨-, ⟨_, ⟨k, hk⟩, -⟩, -⟩ := hu
    exact isEmpty_of_isHolomorphic hθ hσ hL hJ ht hc hε (hΛ u k) hk
  refine ⟨hΛ, ?_, fun u hu => ?_⟩
  · rcases (solutions Λ (ofClass A) n).eq_empty_or_nonempty with h | ⟨v, hv⟩
    · exact ⟨0, Fin.elim0, fun k => k.elim0, fun u hu =>
        absurd hu (eq_empty_iff_forall_notMem.1 h u)⟩
    · have h1 {u} (hu : u ∈ solutions Λ (ofClass A) n) : u.IsIsomorphic v := by
        have := h0 hu
        have := h0 hv
        exact BareMap.isIsomorphic_of_isEmpty
      exact ⟨1, fun _ => v, fun _ => hv, fun u hu =>
        ⟨0, h1 hu, fun k _ => Subsingleton.elim k 0⟩⟩
  · have := h0 hu
    exact ⟨_, (hasTerm_iff_of_isEmpty hJ).2 rfl⟩

open Classical in
/-- **The count of an exact Lagrangian is the empty link**, for the class zero. -/
theorem isBareCount_iff_of_exact (Λ : genericPerturbations B σ hJ A n ε) :
    IsBareCount Λ N x ↔ (A = 0 → 0 < N) ∧ x.1 (1 - n) =
      (if A = 0 then linkClass (Homfly.ClosedLink.empty F) else 0 : CountSkein F) := by
  have h0 {u : BareMap (range i)} [IsEmpty u.carrier] :
      HasClass (range i) u.toFun A ↔ A = 0 := by
    have h1 := hasClass_zero (L := range i) u.continuous_toFun fun p => isEmptyElim p
    exact ⟨fun h => (existsUnique_hasClass u.continuous_toFun u.mapsTo_boundary).unique h h1,
      fun h => h ▸ h1⟩
  have hsol (n : ℤ) : solutions Λ.1 (ofClass A) n = {u | IsEmpty u.carrier ∧ A = 0 ∧ n ≤ 0} := by
    rw [← sep_eq_solutions]
    ext u
    refine ⟨fun ⟨⟨⟨k, hk⟩, h2⟩, h1⟩ => ?_, fun ⟨_, h2, h3⟩ => ?_⟩
    · have := isEmpty_of_isHolomorphic hθ hσ hL hJ ht hc hε (Λ.2.1 u k) hk
      exact ⟨this, h0.1 h2, h1.trans_eq eulerCharacteristic_of_isEmpty⟩
    · exact ⟨⟨⟨⟨0, Λ.1.number_pos⟩, isHolomorphic_of_isEmpty _⟩, h0.2 h2⟩,
        h3.trans_eq eulerCharacteristic_of_isEmpty.symm⟩
  have hred : ∀ u ∈ solutions Λ.1 (ofClass A) n, u ∈ BareMap.reduced (range i) := fun u hu => by
    have := ((hsol n).subset hu).1
    exact fun p => isEmptyElim p
  have hsum {m : ℕ} {u : Fin m → BareMap (range i)} {y : Fin m → CountSkein F}
      (hu : IsListOf {u | IsEmpty u.carrier ∧ A = 0 ∧ n ≤ 0} u)
      (hy : ∀ k, HasTerm B Λ.1 (u k) hJ (y k)) :
      ((∑ k, y k : CountSkein F) : CountSkein F ⧸ orderSubgroup F (1 - n)) =
        (if A = 0 then linkClass (Homfly.ClosedLink.empty F) else 0 : CountSkein F) := by
    by_cases h : A = 0 ∧ n ≤ 0
    · obtain ⟨k, -, hk⟩ := hu.2 (.empty _) ⟨inferInstance, h⟩
      have := (hu.1 k).1
      rw [Finset.sum_eq_single k (fun k' _ h' => (h' (hk k' (by
        have := (hu.1 k').1
        exact BareMap.isIsomorphic_of_isEmpty))).elim) fun h => (h (Finset.mem_univ k)).elim,
        if_pos h.1, (hasTerm_iff_of_isEmpty hJ).1 (hy k)]
    · rw [Finset.sum_eq_zero fun k _ => (h (hu.1 k).2).elim]
      split_ifs with hA
      · have h1 : linkClass (Homfly.ClosedLink.empty F) ∈ orderSubgroup F (1 - n) :=
          AddSubgroup.subset_closure ⟨.empty F, 1, fun k hk => by
            rw [HahnSeries.coeff_one, if_neg fun hk' => h ⟨hA, by omega⟩], (one_smul _ _).symm⟩
        exact ((QuotientAddGroup.eq_zero_iff _).2 h1).symm
      · rfl
  have hlist : ∃ (m : ℕ) (u : Fin m → BareMap (range i)),
      IsListOf {u | IsEmpty u.carrier ∧ A = 0 ∧ n ≤ 0} u := by
    by_cases h : A = 0 ∧ n ≤ 0
    · exact ⟨1, fun _ => .empty _, fun _ => ⟨inferInstance, h⟩, fun v ⟨hv, _⟩ =>
        ⟨0, BareMap.isIsomorphic_of_isEmpty, fun k _ => Subsingleton.elim k 0⟩⟩
    · exact ⟨0, Fin.elim0, fun k => k.elim0, fun v hv => (h hv.2).elim⟩
  have hN : solutions Λ.1 (ofClass A) N = ∅ ↔ (A = 0 → 0 < N) := by
    rw [hsol]
    exact ⟨fun h hA => lt_of_not_ge fun hN =>
      eq_empty_iff_forall_notMem.1 h (.empty _) ⟨inferInstance, hA, hN⟩, fun h =>
        eq_empty_of_forall_notMem fun u hu => hu.2.2.not_gt (h hu.2.1)⟩
  by_cases h : solutions Λ.1 (ofClass A) N = ∅
  · rw [isBareCount_iff_of_forall_mem_reduced rfl h hred, hsol]
    refine ⟨fun ⟨⟨m, u, hu⟩, hx⟩ => ⟨hN.1 h, ?_⟩, fun ⟨_, hx⟩ => ⟨hlist, fun m u y hu hy =>
      hx.trans (hsum hu hy).symm⟩⟩
    choose y hy using fun k => Λ.2.2.2 (u k) ((hsol n).superset (hu.1 k))
    exact (hx m u y hu hy).trans (hsum hu hy)
  · exact ⟨fun h' => (h h'.solutions_eq_empty).elim, fun h' => (h (hN.2 h'.1)).elim⟩

end Exact

open SkeinsOnBranes.Flat in
/-- **The count of `ℝ³` in `ℂ³` is the empty link.** -/
theorem isBareCount_flat_iff {p₀ : OrientedFrameBundle (thickeningOrientation univ)}
    {𝔰 : SpinStructureB _ p₀} {B : Brane complexStructure space 𝔰}
    (Λ : genericPerturbations B symplectic isAlmostComplexStructure 0 n (1 / 2))
    {x : CompletedSkein univ} : IsBareCount Λ N x ↔
      0 < N ∧ x.1 (1 - n) = (linkClass (Homfly.ClosedLink.empty univ) : CountSkein univ) := by
  simpa using isBareCount_iff_of_exact FlatPair.isSmoothForm_liouville FlatPair.extDeriv_liouville
    FlatPair.vanishesOn_range_space isTamed (fun _ => FlatPair.form_mulI) (by norm_num) Λ

open SkeinsOnBranes.Flat in
/-- **The count depends on the class.**  For the conormal of a cylinder, an exact Lagrangian in
`ℂ³`, there is a class `A ≠ 0`, and its count is zero; the class zero counts the empty link. -/
theorem exists_isBareCount_cylinder
    {p₀ : OrientedFrameBundle (thickeningOrientation Homfly.Annulus.region)}
    (𝔰 : SpinStructureB _ p₀) :
    ∃ (B : Brane complexStructure cylinder 𝔰)
      (A : relativeHomology ℤ (univ : Set (Fin 3 → ℂ)) (range cylinder) (subset_univ _) 2), A ≠ 0 ∧
      ∀ n, (∀ Λ : genericPerturbations B symplectic isAlmostComplexStructure A n (1 / 2),
          IsBareCount Λ 1 0) ∧
        ∀ Λ : genericPerturbations B symplectic isAlmostComplexStructure 0 n (1 / 2),
          IsBareCount Λ 1
            (CompletedSkein.of (linkClass (Homfly.ClosedLink.empty Homfly.Annulus.region))) := by
  obtain ⟨C⟩ := nonempty_fourChain_cylinder
  obtain ⟨A, hA⟩ := exists_class_cylinder_ne_zero
  have h {A n x} (Λ : genericPerturbations (.ofChain 𝔰 C) _ isAlmostComplexStructure A n (1 / 2)) :=
    isBareCount_iff_of_exact (N := 1) (x := x) isSmoothForm_baseForm extDeriv_baseForm
      vanishesOn_cylinder isTamed (fun _ => FlatPair.form_mulI) (by norm_num) Λ
  exact ⟨.ofChain 𝔰 C, A, hA, fun n => ⟨fun Λ => (h Λ).2 ⟨fun _ => one_pos, by rw [if_neg hA]; rfl⟩,
    fun Λ => (h Λ).2 ⟨fun _ => one_pos, by rw [if_pos rfl]; rfl⟩⟩⟩

open ToricDisc in
/-- **The disc on the toric brane** counts `z⁻¹ aᵏ` times its boundary.  The structure of `ℂ³` is
generic for the class `A` of the disc, and this is its count. -/
theorem exists_isBareCount_toricDisc (p₀ : OrientedFrameBundle (thickeningOrientation punctured)) :
    ∃ 𝔰 : SpinStructureB _ p₀, ∀ k : ℤ, ∃ (B : Brane (acs 0) torus 𝔰)
      (A : relativeHomology ℤ (univ : Set (ℂ × ℂ × ℂ)) (range torus) (subset_univ _) 2),
      HasClass (range torus) disc A ∧
      B.chain.linkingNumber (isAlmostComplexStructure_acs 0) disc = k ∧ ∀ n, ∀ ε > 0,
        ∃ Λ : genericPerturbations B symplectic (isAlmostComplexStructure_acs 0) A n ε,
          (∀ u k p, Λ.1.branch u k p = acs 0) ∧ ∀ N x, IsBareCount Λ N x ↔ 1 < N ∧ x.1 (1 - n) =
            ((HahnSeries.single (-1) (LaurentPolynomial.T k) : Scalars) • linkClass core :
              CountSkein punctured) := by
  obtain ⟨𝔰, h𝔰⟩ := exists_hasTerm_toricDisc p₀
  refine ⟨𝔰, fun k => ?_⟩
  obtain ⟨C, hn, hC⟩ := h𝔰 k
  obtain ⟨A, hA, -⟩ := existsUnique_hasClass bareDisc.continuous_toFun bareDisc.mapsTo_boundary
  let Λ : Perturbation symplectic (acs 0) (range torus) :=
    .copies (range torus) (isAlmostComplexStructure_acs 0) isTamed_acs_zero one_pos
  have h0 : bentBranches one_pos (fun _ => 0) = Λ := by
    simp only [Λ, bentBranches, Perturbation.copies, Perturbation.ofBranches, bent_zero]
  have hy : HasTerm (.ofChain 𝔰 C) Λ bareDisc (isAlmostComplexStructure_acs 0)
      ((HahnSeries.single (-1) (LaurentPolynomial.T k) : Scalars) • linkClass core) := by
    have h := hC one_pos (fun _ => 0) ⟨0, rfl⟩
    rw [h0] at h
    simpa using h
  have hsol (n : ℤ) : ∀ u ∈ solutions Λ (ofClass A) n,
      u.IsIsomorphic bareDisc ∧ n ≤ 1 := fun u hu => by
    have hχ := hu.2.2
    obtain ⟨hA', ⟨_, ⟨_, hk⟩, -⟩, -⟩ := hu
    obtain ⟨e, he⟩ := isIsomorphic_bareDisc hk hA'
      (planeClass_of_bareDisc (show bareDisc ∈ ofClass A from hA))
    exact ⟨⟨e, he⟩, hχ.trans_eq ((eulerCharacteristic_eq_of_homeomorph e.toHomeomorph).trans
      eulerCharacteristic_surface)⟩
  have hmem {n : ℤ} (hn : n ≤ 1) : bareDisc ∈ solutions Λ (ofClass A) n :=
    ⟨hA, ⟨A, ⟨⟨0, one_pos⟩, isHolomorphic_bareDisc 0⟩, hA⟩,
      hn.trans_eq eulerCharacteristic_surface.symm⟩
  have hreg (n : ℤ) : SkeinCount.IsRegular (.ofChain 𝔰 C) Λ (isAlmostComplexStructure_acs 0)
      (ofClass A) n := by
    refine ⟨?_, fun u hu => ⟨_, hy.of_isIsomorphic (hsol n u hu).1⟩⟩
    by_cases h1 : n ≤ 1
    · exact ⟨1, fun _ => bareDisc, fun _ => hmem h1, fun u hu =>
        ⟨0, (hsol n u hu).1, fun k _ => Subsingleton.elim k 0⟩⟩
    · exact ⟨0, Fin.elim0, fun k => k.elim0, fun u hu => (h1 (hsol n u hu).2).elim⟩
  refine ⟨.ofChain 𝔰 C, A, hA, hn, fun n ε _ => ⟨⟨Λ, Perturbation.isSmall_copies _ _ _ _ _, hreg n⟩,
    fun _ _ _ => rfl, fun N x => ?_⟩⟩
  have hsum {m : ℕ} {u : Fin m → BareMap (range torus)} {y : Fin m → CountSkein punctured}
      (hu : IsListOf (solutions Λ (ofClass A) n) u)
      (h : ∀ k, HasTerm (.ofChain 𝔰 C) Λ (u k) (isAlmostComplexStructure_acs 0) (y k)) :
      ((∑ k, y k : CountSkein punctured) : CountSkein punctured ⧸ orderSubgroup punctured (1 - n)) =
        ((HahnSeries.single (-1) (LaurentPolynomial.T k) : Scalars) • linkClass core :
          CountSkein punctured) := by
    by_cases hn : n ≤ 1
    · rw [hy.sum_eq hu h (hmem hn) fun u hu => (hsol n u hu).1]
    · rw [Finset.sum_eq_zero fun k _ => (hn (hsol n _ (hu.1 k)).2).elim]
      have h1 : ((HahnSeries.single (-1) (LaurentPolynomial.T k) : Scalars) • linkClass core :
          CountSkein punctured) ∈ orderSubgroup punctured (1 - n) := AddSubgroup.subset_closure
        ⟨core, _, fun j hj => HahnSeries.coeff_single_of_ne (by omega), rfl⟩
      exact ((QuotientAddGroup.eq_zero_iff _).2 h1).symm
  by_cases hN : 1 < N
  · refine (isBareCount_iff_of_forall_mem_reduced rfl (eq_empty_of_forall_notMem fun u hu =>
      (hsol N u hu).2.not_gt hN) fun u hu => mem_reduced_of_isIsomorphic_bareDisc
        (hsol n u hu).1).trans ⟨fun ⟨⟨m, u, hu⟩, h⟩ => ?_, fun ⟨_, hx⟩ => ⟨?_, fun m u y hu h =>
          hx.trans (hsum hu h).symm⟩⟩
    · choose y hy using fun k => (hreg n).2 (u k) (hu.1 k)
      exact ⟨hN, (h m u y hu hy).trans (hsum hu hy)⟩
    · by_cases hn : n ≤ 1
      · exact ⟨1, fun _ => bareDisc, fun _ => hmem hn, fun v hv =>
          ⟨0, (hsol n v hv).1, fun k _ => Subsingleton.elim k 0⟩⟩
      · exact ⟨0, Fin.elim0, fun k => k.elim0, fun v hv => (hn (hsol n v hv).2).elim⟩
  · exact ⟨fun h => (eq_empty_iff_forall_notMem.1 h.solutions_eq_empty _ (hmem (not_lt.1 hN))).elim,
      fun h => (hN h.1).elim⟩

open ConifoldProduct ConifoldTransition in
/-- **The sphere in the resolved conifold** counts `-z⁻² aⁿ`.  This is the count of its class `A`,
for a Lagrangian of a knot with which the zero section is the only curve of this class. -/
theorem exists_forall_isBareCount_sphere :
    ∃ (γ w : ℝ → EuclideanSpace ℝ (Fin 4)) (η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ)
      (σ : SymplecticForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℂ)) ConifoldProduct)
      (J : ∀ x : ConifoldProduct,
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℂ)) x →L[ℝ]
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℂ)) x)
      (hJ : IsConifoldStructure embed σ J) (i : thickening Homfly.Annulus.region → ConifoldProduct),
      IsResolvedConifold η embed σ ∧ IsKnotLagrangian η γ w (embed ∘ i) ∧
      ∀ (p₀ : OrientedFrameBundle (thickeningOrientation Homfly.Annulus.region))
        (𝔰 : SpinStructureB _ p₀) (B : Brane J i 𝔰)
        (d : relativeHomology ℤ (univ : Set ConifoldProduct) (range i) (subset_univ _) 2 →+ ℤ × ℤ),
        IsDegree embed i d → ∀ A ∈ d ⁻¹' {(0, 2)}, ∀ ε > 0,
        ∃ (Λ : genericPerturbations B σ hJ.toIsAlmostComplexStructure A 2 ε) (n : ℤ), ∀ N x,
          IsBareCount Λ N x → x.1 (-1) =
            (-((HahnSeries.single (-2) (LaurentPolynomial.T n) : Scalars) •
              linkClass (Homfly.ClosedLink.empty Homfly.Annulus.region)) : CountSkein _) := by
  obtain ⟨K, κ, c₀, ι, -, -, hc₀, hι, -⟩ := exists_isKnotLagrangian_family
  have hK := hι c₀ (right_mem_Ioc.2 hc₀)
  have he := isSmoothEmbedding_embed
  have hr := range_embed
  obtain ⟨σ, hσ⟩ := exists_symplecticForm_apply he hr hK.1
  obtain ⟨J, hJ, -, -, hJe⟩ := exists_complexStructure he hr hK.1 hσ
  have hX : IsResolvedConifold (fun x => ResolvedConifoldTest.coneForm + c₀ • κ x) embed σ :=
    ⟨hK.1, hK.2.1, he, hr, hσ⟩
  have h : IsComplexConifold embed J := ⟨hJ, he, hr, hJe⟩
  choose i hi using fun m => hr.ge (hK.mem m).1
  have hei : embed ∘ i = ι := funext hi
  refine ⟨_, _, _, σ, J, h.isConifoldStructure hX, i, hX, hei ▸ hK,
    fun p₀ 𝔰 B d hd A hA ε hε => ?_⟩
  obtain ⟨Λ, v, n, hΛ, hreg, hv, -, hb, hχ, -, -, -, w, D, hw, hD, hy⟩ :=
    exists_isListOf_sphere hc₀ hX h (fun c hc => hei ▸ hι c hc) B hd hε
  have hS : {u : BareMap (range i) | ∃ A', HasClass (range i) u.toFun A' ∧ d A' = (0, 2)} =
      ofClass A := by
    have hemb := (isSmoothEmbedding_of_isKnotLagrangian hX (hei ▸ hK)).1
    ext u
    refine ⟨fun ⟨A', hA', hd'⟩ => ?_, fun hu => ⟨A, hu, hA⟩⟩
    exact hd.injective (hA.trans hd'.symm) ▸ hA'
  rw [hS, ← sep_eq_solutions] at hv
  rw [hS] at hreg
  refine ⟨⟨Λ, hΛ, hreg⟩, n, fun N x hx => (hx.2.2 _ ⟨1, fun _ => v, fun _ => -w, fun _ => D, hv,
    fun _ => ⟨(hasBareWeight_iff_of_sphere hb hχ).2 (by rwa [neg_neg]), hD⟩, rfl⟩).trans
      (congrArg _ ?_)⟩
  rw [Finset.univ_unique, Finset.sum_singleton, hy, bareTerm, hχ]
  simp

end

end FurtherProofs.OoguriVafa
