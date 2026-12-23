/-
Tests for linking numbers and Alexander polynomials of links in integral homology 3-spheres.
-/
import Canon.FurtherTheorems.TorresFormula
import Canon.Alexander.Multivariable.Sanity
import Canon.Knot.LinkingNumber
import Canon.Lemmas.Alexander.FoxPolynomialCyclic
import Canon.Lemmas.Alexander.IntProdFreeGroup
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.HomologySphere.ThreeSphere
import Canon.Lemmas.Kirby.HopfComplement
import Canon.Lemmas.Kirby.HopfLinking
import Canon.Lemmas.Knot.ChainLinkGroup
import Canon.Lemmas.Knot.LinkFilling
import Canon.Lemmas.Knot.MeridianPair
import Canon.Lemmas.FurtherTheorems.TorresFormula.LinkHomology
import Canon.Lemmas.FurtherTheorems.TorresFormula.LinkingNumber

/-!
# Tests for links in integral homology 3-spheres
-/

namespace FurtherTheorems.TorresFormula

open scoped Manifold ContDiff
open Metric FundamentalGroup

section LinkingNumber

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ}

/-- Property. Every two different components of a link in an oriented integral homology sphere have
exactly one linking number, whatever tube and path it is read from. -/
theorem existsUnique_linkingNumber (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (o : Manifold.Orientation (𝓡 3) M) (L : Knot.Link (𝓡 3) M n) {i j : Fin n} (h : i ≠ j) :
    ∃! l : ℤ, IsLinkingNumber o L i j l :=
  existsUnique_isLinkingNumber hM o L h

/-- Link. In the 3-sphere with its standard orientation, this is the linking number given by the
integral of Gauss. -/
theorem isLinkingNumber_sphere_iff
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) {i j : Fin n} (h : i ≠ j)
    (l : ℤ) :
    IsLinkingNumber (Manifold.sphereOrientation 3) L i j l ↔ l = L.sphereLinkingNumber i j := by
  have hS := HomologySphere.isIntegralHomologySphere_unitSphere
  obtain ⟨T, hT⟩ := exists_tube_preservesOrientation L (Manifold.sphereOrientation 3)
  have : PathConnectedSpace ↥(Set.range (L i))ᶜ := L.pathConnectedSpace_compl_range_sphere i
  let δ : Path (Manifold3.linkingBase L h) (T.framingBase i) := PathConnectedSpace.somePath _ _
  have h1 : IsLinkingNumber (Manifold.sphereOrientation 3) L i j (L.sphereLinkingNumber i j) :=
    ⟨hS, h, T, δ, hT, T.abelianization_component_eq_meridian_zpow h
      ((Knot.Tube.preservesOrientation_sphere_iff T).1 hT i (0, 0)) (Manifold3.componentLoop L h)
      (T.meridianLoop i) δ (fun _ => rfl) (fun _ => rfl)⟩
  exact ⟨fun hl => (existsUnique_isLinkingNumber hS _ L h).unique hl h1, fun hl => hl ▸ h1⟩

/-- Link. For a link of `ℝ³`, moved to the 3-sphere, this is the linking number in `ℝ³`. -/
theorem isLinkingNumber_toSphere_iff (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    {i j : Fin n} (h : i ≠ j) (l : ℤ) :
    IsLinkingNumber (Manifold.sphereOrientation 3) L.toSphere i j l ↔ l = L.linkingNumber i j := by
  rw [isLinkingNumber_sphere_iff _ h, L.sphereLinkingNumber_toSphere]

/-- Property. In the 3-sphere the linking number is symmetric: either of the two components may be
removed. -/
theorem isLinkingNumber_sphere_comm
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (i j : Fin n) (l : ℤ) :
    IsLinkingNumber (Manifold.sphereOrientation 3) L i j l ↔
      IsLinkingNumber (Manifold.sphereOrientation 3) L j i l := by
  rcases eq_or_ne i j with rfl | h
  · rfl
  · rw [isLinkingNumber_sphere_iff L h, isLinkingNumber_sphere_iff L h.symm,
      L.sphereLinkingNumber_symm]

/-- Value. The two great circles `t ↦ (e^{it}, 0)` and `t ↦ (0, e^{it})` of the 3-sphere have
linking number `1`, and no other, for the standard orientation. -/
theorem isLinkingNumber_hopf_iff (l : ℤ) :
    IsLinkingNumber (Manifold.sphereOrientation 3) Kirby.complexHopf 0 1 l ↔ l = 1 := by
  rw [isLinkingNumber_sphere_iff _ zero_ne_one, Kirby.sphereLinkingNumber_complexHopf]

/-- Property. Reversing the orientation of the homology sphere changes the sign of the linking
number. -/
theorem isLinkingNumber_neg {o : Manifold.Orientation (𝓡 3) M} {L : Knot.Link (𝓡 3) M n}
    {i j : Fin n} {l : ℤ} (hl : IsLinkingNumber (-o) L i j l) : IsLinkingNumber o L i j (-l) := by
  obtain ⟨hM, h, T, γ, hT, hl⟩ := hl
  have := hM.2.1
  have := hM.2.2.2.2.1
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  have : PathConnectedSpace ↥(Set.range (L i))ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_compl_range i)
  let ε : Path (T.framingBase i) (T.conj.framingBase i) := PathConnectedSpace.somePath _ _
  refine ⟨hM, h, T.conj, γ.trans ε, fun i => T.preserves_comp_discConj i (hT i), ?_⟩
  rw [abelianizationCongr_mulEquivOfPath_trans, hl, map_zpow,
    abelianizationCongr_meridianHomology_conj, inv_zpow']

/-- Link. A link in an integral homology sphere is algebraically split exactly when all linking
numbers of its components are zero. -/
theorem isAlgebraicallySplit_iff (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (o : Manifold.Orientation (𝓡 3) M) (L : Knot.Link (𝓡 3) M n) :
    Manifold3.IsAlgebraicallySplit L ↔ ∀ i j : Fin n, i ≠ j → IsLinkingNumber o L i j 0 := by
  have := hM.2.1
  have := hM.2.2.1
  have := hM.2.2.2.2.1
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  obtain ⟨T, hT⟩ := exists_tube_preservesOrientation L o
  refine (and_iff_right hM).trans (forall₃_congr fun i j h => ?_)
  have : PathConnectedSpace ↥(Set.range (L i))ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_compl_range i)
  let γ : Path (Manifold3.linkingBase L h) (T.framingBase i) := PathConnectedSpace.somePath _ _
  refine ⟨fun h0 => ⟨hM, h, T, γ, hT, by rw [h0, map_one, zpow_zero]⟩, fun h0 => ?_⟩
  have h1 := h0.abelianizationCongr_linkingHomology h hT γ
  rw [zpow_zero] at h1
  exact EmbeddingLike.map_eq_one_iff.1 h1

/-- Value. In every oriented integral homology sphere a component of a link has linking number `1`
with its positive meridian `θ ↦ T i (0, e^{iθ})`. -/
theorem isLinkingNumber_meridianPair (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    {o : Manifold.Orientation (𝓡 3) M} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L}
    (hT : T.PreservesOrientation o) (i : Fin n) :
    IsLinkingNumber o (T.meridianPair i) 0 1 1 := by
  have := hM.2.1
  have := hM.2.2.1
  have := hM.2.2.2.2.1
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  obtain ⟨T', hT'⟩ := exists_tube_preservesOrientation (T.meridianPair i) o
  have : PathConnectedSpace ↥(Set.range (T.meridianPair i 0))ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 (T'.isPathConnected_compl_range 0)
  let A : Knot.Tube (L.component i) := T.componentTube i
  let B : Knot.Tube (L.component i) := T'.componentTube 0
  have hA : A.PreservesOrientation o := fun _ => hT i
  have hB : B.PreservesOrientation o := fun _ => hT' 0
  let ε : Path (Manifold3.linkingBase (T.meridianPair i) zero_ne_one) (A.framingBase 0) :=
    PathConnectedSpace.somePath _ _
  let γ : Path (A.framingBase 0) (B.framingBase 0) :=
    PathConnectedSpace.somePath (X := ↥(Set.range (T.meridianPair i 0))ᶜ) _ _
  have h1 := abelianizationCongr_eq (Manifold3.componentLoop (T.meridianPair i) zero_ne_one)
    (A.meridianLoop 0) (fun s => Subtype.ext (by
      change T i (0, Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I)) =
        T i (0, Complex.exp (2 * Real.pi * s * Complex.I))
      push_cast
      rfl)) ε
  have h2 := abelianizationCongr_meridianHomology_eq hB hA 0 γ
  exact ⟨hM, zero_ne_one, T', ε.trans γ, hT',
    (abelianizationCongr_mulEquivOfPath_trans ε γ _).trans
      ((congrArg _ h1).trans (h2.trans (zpow_one _).symm))⟩

end LinkingNumber

section AlexanderPolynomial

variable {n : ℕ}

/-- Property. Every link in an oriented integral homology sphere has an Alexander polynomial, and
the others are its products with units. -/
theorem exists_isAlexanderPolynomial_iff_associated {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (o : Manifold.Orientation (𝓡 3) M)
    (L : Knot.Link (𝓡 3) M n) : ∃ Δ, ∀ Δ', IsAlexanderPolynomial o L Δ' ↔ Associated Δ Δ' :=
  exists_forall_isAlexanderPolynomial_iff hM o L

/-- Link. In the 3-sphere with its standard orientation the positive meridians are the meridians of
the library. -/
theorem isMeridian_sphere_iff (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (i : Fin n) {x : L.complement} (g : FundamentalGroup L.complement x) :
    IsMeridian (Manifold.sphereOrientation 3) L i g ↔ L.IsMeridian i g :=
  Iff.rfl

/-- Link. For a link in the 3-sphere with its standard orientation, the Alexander polynomials are
the multivariable Alexander polynomials of the library with all variables inverted. -/
theorem isAlexanderPolynomial_sphere_iff
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    IsAlexanderPolynomial (Manifold.sphereOrientation 3) L Δ ↔
      L.IsMultivariableAlexanderPolynomial (AddMonoidAlgebra.mapDomain (fun s => -s) Δ) := by
  have := L.pathConnectedSpace_complement_sphere
  obtain ⟨x⟩ := (inferInstance : Nonempty L.complement)
  obtain ⟨ψ, hψ, hker, hmer⟩ := L.exists_monoidHom_meridian x
  rw [isAlexanderPolynomial_iff_isOrder HomologySphere.isIntegralHomologySphere_unitSphere ψ hψ hker
    hmer]
  refine ⟨fun h => ⟨x, ψ, hψ, hker, hmer, h⟩, fun h => ?_⟩
  have := AddMonoidAlgebra.isGCDMonoid_int_pi n
  obtain ⟨Δ₁, h₁⟩ := Module.exists_isOrder (R := AddMonoidAlgebra ℤ (Fin n → ℤ))
    (M := Alexander.MultiModule ψ hψ)
  exact h₁.of_associated (Knot.Link.IsMultivariableAlexanderPolynomial.associated_sphere
    ⟨x, ψ, hψ, hker, hmer, h₁⟩ h)

/-- Link. The source takes the first elementary ideal of the homology of the universal abelian
covering relative to the preimage of a point, which is presented by the Alexander matrix of a
presentation of the group.  For a link in the 3-sphere a greatest common divisor of this ideal, with
all variables inverted, is an Alexander polynomial. -/
theorem isAlexanderPolynomial_of_isFoxAlexanderPolynomial (hn : 0 < n)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (Δ : AddMonoidAlgebra ℤ (Fin n → ℤ))
    (h : L.IsFoxAlexanderPolynomial (AddMonoidAlgebra.mapDomain (fun s => -s) Δ)) :
    IsAlexanderPolynomial (Manifold.sphereOrientation 3) L Δ :=
  (isAlexanderPolynomial_sphere_iff L Δ).2 (h.isMultivariableAlexanderPolynomial_of_pos hn)

/-- Link. For a knot, a link with one component, every Alexander polynomial is an Alexander
polynomial of the complement of the knot, `t₁` being the variable of the Laurent polynomials in one
variable. -/
theorem isAlexanderPolynomial_complement {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1}
    {Δ : AddMonoidAlgebra ℤ (Fin 1 → ℤ)} (h : IsAlexanderPolynomial o K Δ) :
    Alexander.IsAlexanderPolynomial K.complement
      (AddMonoidAlgebra.mapDomainRingEquiv ℤ (AddEquiv.funUnique (Fin 1) ℤ) Δ) := by
  have := h.1.2.2.1
  have := h.1.2.2.2.2.1
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  obtain ⟨T, -⟩ := exists_tube_preservesOrientation K o
  have : PathConnectedSpace K.complement :=
    isPathConnected_iff_pathConnectedSpace.1 (Manifold3.isPathConnected_complement_of_tube T)
  obtain ⟨x⟩ := (inferInstance : Nonempty K.complement)
  obtain ⟨ψ, hψ, hker, hmer⟩ := exists_monoidHom_meridian h.1 o K x
  let ν : (Fin 1 → ℤ) ≃+ (Fin 1 → ℤ) := AddEquiv.neg _
  let α : (Fin 1 → ℤ) ≃+ ℤ := ν.trans (AddEquiv.funUnique (Fin 1) ℤ)
  let e : Multiplicative (Fin 1 → ℤ) ≃* Multiplicative ℤ := AddEquiv.toMultiplicative α
  refine ⟨inferInstance, x, e.toMonoidHom.comp ψ, e.surjective.comp hψ,
    (MonoidHom.ker_mulEquiv_comp ψ e).trans hker, ?_⟩
  have h1 := (Alexander.isOrder_multiModule_congr ψ hψ (e.toMonoidHom.comp ψ)
    (e.surjective.comp hψ) (MulEquiv.refl _) α (fun _ => rfl) _).2
    ((isAlexanderPolynomial_iff_isOrder h.1 ψ hψ hker hmer Δ).1 h)
  rwa [AddMonoidAlgebra.mapDomainRingEquiv_trans, RingEquiv.trans_apply,
    show AddMonoidAlgebra.mapDomainRingEquiv ℤ ν (AddMonoidAlgebra.mapDomain (fun s => -s) Δ) = Δ
      from (AddMonoidAlgebra.mapDomainRingEquiv ℤ ν).symm_apply_apply Δ] at h1

/-- Inverting all variables preserves the units. -/
theorem isUnit_mapDomain_neg_iff (p : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    IsUnit (AddMonoidAlgebra.mapDomain (fun s => -s) p) ↔ IsUnit p := by
  rw [← associated_one_iff_isUnit, associated_mapDomain_neg_iff, ← associated_one_iff_isUnit]
  rw [show AddMonoidAlgebra.mapDomain (fun s : Fin n → ℤ => -s) (1 : AddMonoidAlgebra ℤ _) = 1 from
    map_one (AddMonoidAlgebra.mapDomainRingEquiv ℤ (AddEquiv.neg (Fin n → ℤ)))]

/-- Value. The Alexander polynomials of the great circle `t ↦ (cos t, sin t, 0, 0)` of the 3-sphere
are the units. -/
theorem isAlexanderPolynomial_greatCircle_iff (Δ : AddMonoidAlgebra ℤ (Fin 1 → ℤ)) :
    IsAlexanderPolynomial (Manifold.sphereOrientation 3) Knot.SphereTube.greatCircle Δ ↔
      IsUnit Δ := by
  rw [isAlexanderPolynomial_sphere_iff,
    Knot.SphereTube.isMultivariableAlexanderPolynomial_greatCircle_iff, isUnit_mapDomain_neg_iff]

/-- Value. The Alexander polynomials of the trefoil, the torus knot `T(2, 3)` of the 3-sphere, are
the associates of `t² - t + 1`. -/
theorem isAlexanderPolynomial_trefoil_iff (h : Int.gcd 2 3 = 1)
    (Δ : AddMonoidAlgebra ℤ (Fin 1 → ℤ)) :
    IsAlexanderPolynomial (Manifold.sphereOrientation 3) (Knot.torusKnot 2 3 h) Δ ↔
      Associated Δ (AddMonoidAlgebra.single 2 1 - AddMonoidAlgebra.single 1 1 + 1) := by
  have h1 : AddMonoidAlgebra.mapDomain (fun s => -s) (AddMonoidAlgebra.single (fun _ => 2) 1 -
      AddMonoidAlgebra.single (fun _ => 1) 1 + 1 : AddMonoidAlgebra ℤ (Fin 1 → ℤ)) =
        AddMonoidAlgebra.single (-2) 1 *
          (AddMonoidAlgebra.single 2 1 - AddMonoidAlgebra.single 1 1 + 1) := by
    change AddMonoidAlgebra.mapDomainRingEquiv ℤ (AddEquiv.neg (Fin 1 → ℤ)) _ = _
    rw [map_add, map_sub, map_one, AddMonoidAlgebra.mapDomainRingEquiv_single,
      AddMonoidAlgebra.mapDomainRingEquiv_single, mul_add, mul_sub,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, mul_one, mul_one,
      neg_add_cancel, show (-2 + 1 : Fin 1 → ℤ) = -1 from rfl, AddMonoidAlgebra.one_def]
    exact sub_add_comm _ _ _
  have h2 : IsUnit (AddMonoidAlgebra.single (-2) 1 : AddMonoidAlgebra ℤ (Fin 1 → ℤ)) :=
    AddMonoidAlgebra.int_isUnit_iff.2 ⟨_, Or.inl rfl⟩
  rw [isAlexanderPolynomial_sphere_iff,
    Knot.Link.MultiSanity.isMultivariableAlexanderPolynomial_trefoil_iff,
    associated_mapDomain_neg_iff, h1, associated_isUnit_mul_right_iff h2]

/-- Value. The Alexander polynomials of the Hopf link, two great circles of the 3-sphere that are
linked once, are the units. -/
theorem isAlexanderPolynomial_hopf_iff (Δ : AddMonoidAlgebra ℤ (Fin 2 → ℤ)) :
    IsAlexanderPolynomial (Manifold.sphereOrientation 3) Kirby.complexHopf Δ ↔ IsUnit Δ := by
  have hc := Kirby.commutator_fundamentalGroup_complement_complexHopf
  rw [isAlexanderPolynomial_sphere_iff, ← isUnit_mapDomain_neg_iff]
  refine ⟨fun h => h.isUnit_of_commutator_eq_bot hc, fun hΔ => ?_⟩
  obtain ⟨Δ₀, hΔ₀⟩ := Kirby.complexHopf.exists_isMultivariableAlexanderPolynomial
  exact hΔ₀.of_associated
    (associated_of_dvd_dvd (hΔ₀.isUnit_of_commutator_eq_bot hc).dvd hΔ.dvd)

/-- Value. The Alexander polynomials of the chain of three circles in the 3-sphere, a great circle
numbered `0` and two circles that are each linked once with it and not with each other, are the
associates of `t₀ - 1`: the variable is that of the middle circle. -/
theorem isAlexanderPolynomial_chain_iff (Δ : AddMonoidAlgebra ℤ (Fin 3 → ℤ)) :
    IsAlexanderPolynomial (Manifold.sphereOrientation 3) Knot.ChainLink.chainLink Δ ↔
      Associated Δ (AddMonoidAlgebra.single (Pi.single 0 1) 1 - 1) := by
  obtain ⟨e, he⟩ := Knot.ChainLink.exists_mulEquiv
  obtain ⟨ψ, hψ, hker, hmer⟩ :=
    Knot.ChainLink.chainLink.exists_monoidHom_meridian Knot.ChainLink.base
  have hΔ := Alexander.isOrder_multiModule_iff_single_sub_one e ψ hψ hker 0 fun j hj =>
    Knot.Link.toAdd_apply_eq_zero_of_map_complementInclusion_eq_one ψ hker hmer (he j hj)
  have := Knot.ChainLink.chainLink.pathConnectedSpace_complement_sphere
  rw [isAlexanderPolynomial_iff_isOrder HomologySphere.isIntegralHomologySphere_unitSphere ψ hψ hker
    hmer, hΔ, associated_mapDomain_neg_iff]
  have h := associated_mapDomain_neg_single_sub_one (Pi.single 0 1 : Fin 3 → ℤ)
  exact ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩

/-- Non-example. Neither `0` nor `t₁ - 1`, for the variable of one of the outer circles, is an
Alexander polynomial of the chain of three circles. -/
theorem not_isAlexanderPolynomial_chain :
    ¬ IsAlexanderPolynomial (Manifold.sphereOrientation 3) Knot.ChainLink.chainLink 0 ∧
      ¬ IsAlexanderPolynomial (Manifold.sphereOrientation 3) Knot.ChainLink.chainLink
        (AddMonoidAlgebra.single (Pi.single 1 1) 1 - 1) := by
  simp only [isAlexanderPolynomial_chain_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := (associated_zero_iff_eq_zero _).1 h.symm
    have h'' := congrArg (fun p => p.coeff (Pi.single (0 : Fin 3) 1)) h'
    simp [AddMonoidAlgebra.one_def] at h''
  · have h' := h.map (AddMonoidAlgebra.mapDomainRingHom ℤ
      (Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 1))
    have h1 : Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 1 (Pi.single 1 1) = 1 := by simp
    have h0 : Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 1 (Pi.single 0 1) = 0 := by simp
    rw [map_sub, map_sub, map_one, AddMonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.mapDomain_single, h1, h0, AddMonoidAlgebra.one_def, sub_self,
      associated_zero_iff_eq_zero, sub_eq_zero] at h'
    exact one_ne_zero (AddMonoidAlgebra.single_left_injective one_ne_zero h')

end AlexanderPolynomial

end FurtherTheorems.TorresFormula
