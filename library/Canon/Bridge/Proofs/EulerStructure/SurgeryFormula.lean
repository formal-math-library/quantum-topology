/-
The maximal abelian torsion of a surgery at the Euler structure of a charge.
-/
import Canon.Bridge.Proofs.EulerStructure.TorsionIndependence.ExistsUnique
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianExists

/-!
# The surgery formula for the maximal abelian torsion

Let a framed link in space present `M` by surgery, let `k` be a charge of the field `u` and let
`μ j` be the classes of the meridians in `H₁(M)`, all of infinite order.  In every component of
`Q(H₁(M))` no `μ j` is sent to one, so there the torsion is known through a character: it is the
monomial of the charge times the Alexander–Conway function over the product of the `μ j - 1`.
So the torsion of `u` times `∏ (μ j - 1)` is, with one sign and with no shift left open, the
image of that function times the monomial, once a multiplier `D` makes it a Laurent polynomial.

* `SmoothEulerStructure.exists_mul_eq_of_hasCharge`: the formula.
-/

open CategoryTheory AlgebraicTopology Topology Set Complex
open scoped Manifold ContDiff Real

noncomputable section

universe u

namespace GroupRing

/-- A homomorphism on the group ring evaluates the image of a Laurent polynomial. -/
theorem map_toMultiplicative_mapDomain {A ι : Type*} [AddCommGroup A] [Fintype ι] {K : Type*}
    [CommRing K] (φ : MonoidAlgebra ℤ (Multiplicative A) →+* K) (μ : ι → A) (z : ι → Kˣ)
    (hz : ∀ i, φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (μ i))) = z i)
    (P : AddMonoidAlgebra ℤ (ι → ℤ)) :
    φ (AddMonoidAlgebra.toMultiplicative ℤ A
        (AddMonoidAlgebra.mapDomain (fun v => ∑ i, v i • μ i) P)) =
      P.coeff.sum fun v c => (c : K) * ((∏ i, z i ^ v i : Kˣ) : K) := by
  let χ : Multiplicative A →* Kˣ := (φ.toMonoidHom.comp (MonoidAlgebra.of ℤ _)).toHomUnits
  have hχ : ∀ i, χ (Multiplicative.ofAdd (μ i)) = z i := fun i => Units.ext (hz i)
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add P P' hP hP' =>
    rw [AddMonoidAlgebra.mapDomain_add, map_add, map_add, hP, hP', AddMonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (by simp) (by intros; push_cast; ring)]
  | single v c =>
    rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.toMultiplicative_single,
      AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp), ← mul_one c,
      ← smul_eq_mul c (1 : ℤ), ← MonoidAlgebra.smul_single, map_zsmul, zsmul_eq_mul, smul_eq_mul,
      mul_one]
    congr 1
    show (χ (Multiplicative.ofAdd (∑ i, v i • μ i)) : K) = _
    rw [ofAdd_sum, map_prod]
    simp [hχ, ofAdd_zsmul]

end GroupRing

namespace SmoothEulerStructure

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- **The surgery formula for the maximal abelian torsion.**  On a presentation of `M` by a
framed link with a charge `k` of the field `u` and meridians `μ j` of infinite order, if `D`
times the monomial of the charge times the Alexander–Conway function is the Laurent polynomial
`Q`, then the torsion of `u` times `D ∏ (μ j - 1)` is `± Q`, read at the meridians. -/
theorem exists_mul_eq_of_hasCharge (o : Manifold.Orientation (𝓡 3) M)
    (w : AlgebraicTopology.HomologyOrientation M) (X : Canon.ClosedOrientedManifold 3)
    [ConnectedSpace X.carrier] (e : X.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)
    (he : Canon.IsOrientationPreserving X.orientation o.toOther e)
    (L : Canon.SpatialFramedLink)
    (τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
    (ψ : Canon.SphereThree → X.carrier) (σ : Fin L.numComponents → ℝ × ℂ → X.carrier)
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber) (u : ∀ x : M, TangentSpace (𝓡 3) x)
    (hu : IsRelativeVectorField (𝓡 3) u) (k : Fin L.numComponents → ℤ)
    (hk : L.toLink.HasCharge X.orientation τ ψ σ (pullField e u hu) k)
    (μ : Fin L.numComponents → ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (hμ : ∀ i (γ : C(Circle, ↥L.toLink.imageᶜ)) (γ' : C(Circle, X.carrier)),
      Canon.IsMeridianLoop (Canon.standardOrientation 3) L.toLink.image (L.curve i) Set.univ γ →
      (∀ z, γ' z = ψ (Canon.toSphereThree (γ z))) →
        μ i = Hurewicz.loopClass (ULift.moduleEquiv : ULift.{u} ℤ ≃ₗ[ℤ] ℤ) _ (Additive.ofMul
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
            (FundamentalGroup.circleLoop (ContinuousMap.comp ⟨e, e.continuous⟩ γ'))))))
    (hμtor : ∀ i, ¬ IsOfFinAddOrder (μ i))
    {fA : (Fin L.numComponents → ℂ) → ℂ} (hfA : L.toLink.IsAlexanderConwayFunction fA)
    (D Q : AddMonoidAlgebra ℤ (Fin L.numComponents → ℤ))
    (hQ : ∀ s : Fin L.numComponents → ℂ, (∀ j, exp (2 * s j) ≠ 1) →
      (D.coeff.sum fun v c => (c : ℂ) * exp (2 * ∑ j, (v j : ℂ) * s j)) *
          ((∏ j, exp ((k j : ℂ) * s j)) * fA s) =
        Q.coeff.sum fun v c => (c : ℂ) * exp (2 * ∑ j, (v j : ℂ) * s j)) :
    ∃ ν : ℤˣ, ∀ q, IsMaximalAbelianTorsion (𝓡 3) (mk u hu) w q →
      q * algebraMap _ _ (AddMonoidAlgebra.toMultiplicative ℤ _
            (AddMonoidAlgebra.mapDomain (fun v => ∑ j, v j • μ j) D) *
          ∏ j, (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (μ j)) - 1)) =
        algebraMap _ _ ((ν : ℤ) • AddMonoidAlgebra.toMultiplicative ℤ _
          (AddMonoidAlgebra.mapDomain (fun v => ∑ j, v j • μ j) Q)) := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨ωM, hωM, S₀, cw₀, fin₀, E₀, hE₀⟩ := CGP.exists_canonicalData o (mk u hu)
  -- the two homology orientations differ by one sign
  obtain ⟨ν₀, hν₀⟩ : ∃ ν₀ : ℤˣ, ∀ (φ : MonoidAlgebra ℤ (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) →+* ℂ) t,
      Topology.CWComplex.IsEulerTorsion φ E₀ w t →
        Topology.CWComplex.IsEulerTorsion φ E₀ ωM ((ν₀ : ℤ) * t) := by
    obtain ⟨k₀, hS, hk₀⟩ := Topology.CWComplex.IsEulerTorsion.exists_gradedBasis (X := M)
      (cw := cw₀) (fin := fin₀)
    have hsign : w = ωM ∨ w = -ωM := by
      rcases AlgebraicTopology.HomologyOrientation.isPositive_or_isPositive_neg hS hk₀ w with
          h | h <;>
        rcases AlgebraicTopology.HomologyOrientation.isPositive_or_isPositive_neg hS hk₀ ωM with
          h' | h'
      · exact Or.inl (h.unique h')
      · exact Or.inr (h.unique h')
      · exact Or.inr ((neg_neg w).symm.trans (congrArg Neg.neg (h.unique h')))
      · exact Or.inl (neg_injective (h.unique h'))
    rcases hsign with rfl | rfl
    · exact ⟨1, fun φ t ht => by simpa using ht⟩
    · exact ⟨-1, fun φ t ht => by simpa using Topology.CWComplex.IsEulerTorsion.neg_iff.1 ht⟩
  refine ⟨ν₀ * (-1) ^ L.sigmaPos, fun q hq => ?_⟩
  have hcomp : Topology.CWComplex.IsMaximalAbelianTorsion E₀ w q := hq.2 S₀ cw₀ fin₀ E₀ hE₀
  have hfg : AddGroup.FG (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) :=
    Topology.CWComplex.homology_one_fg (X := M)
  have := AddCommGroup.countable_of_fg _ hfg
  have : Countable (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) :=
    Multiplicative.ofAdd.surjective.countable
  refine (GroupRing.bijective_residues (Multiplicative
    (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))).1 (funext fun 𝔪 => ?_)
  let := Ideal.Quotient.field 𝔪.asIdeal
  have := GroupRing.countable_fractionRing (Multiplicative
    (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))
  have := GroupRing.charZero_residueField 𝔪
  have : Countable (FractionRing (MonoidAlgebra ℤ (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))) ⧸ 𝔪.asIdeal) :=
    Ideal.Quotient.mk_surjective.countable
  obtain ⟨ι⟩ := CurveField.Descent.nonempty_ringHom_complex (FractionRing (MonoidAlgebra ℤ
    (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))) ⧸ 𝔪.asIdeal)
  refine ι.injective ?_
  -- the character of the component
  let φ := ι.comp ((Ideal.Quotient.mk 𝔪.asIdeal).comp (algebraMap (MonoidAlgebra ℤ
    (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))) (FractionRing _)))
  have hne : ∀ j, φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (μ j))) ≠ 1 := fun j h1 => by
    have hnzd := GroupRing.of_sub_one_mem_nonZeroDivisors (R := ℤ)
      (g := Multiplicative.ofAdd (μ j)) fun h => hμtor j (isOfFinAddOrder_ofMul_iff.2 h)
    refine ((IsLocalization.map_units (FractionRing (MonoidAlgebra ℤ (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)))))
      (⟨_, hnzd⟩ : nonZeroDivisors _)).map (ι.comp (Ideal.Quotient.mk 𝔪.asIdeal))).ne_zero ?_
    exact (map_sub φ _ _).trans (by rw [h1, map_one, sub_self])
  have hn : L.numComponents ≠ 0 := hfA.1.1
  obtain ⟨wc, hwc⟩ := CGP.classCharacter_surjective (M := M)
    ((φ.toMonoidHom.comp (MonoidAlgebra.of ℤ _)).toHomUnits)
  have hφ : (MonoidAlgebra.lift ℤ ℂ _
      ((Units.coeHom ℂ).comp (CGP.classCharacter wc))).toRingHom = φ := by
    refine MonoidAlgebra.ringHom_ext' (RingHom.ext_int _ _) (MonoidHom.ext fun g => ?_)
    rw [hwc]
    exact MonoidAlgebra.lift_of _ _
  have hwc0 : wc ≠ 0 := by
    rintro rfl
    refine hne ⟨0, Nat.pos_of_ne_zero hn⟩ ?_
    rw [← hφ]
    refine (MonoidAlgebra.lift_of _ _).trans ?_
    show ((CGP.classCharacter.expPi (Multiplicative.ofAdd
      (singularCohomologyB.kronecker ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 0 _)) : ℂˣ) : ℂ) = 1
    rw [map_zero, LinearMap.zero_apply, ofAdd_zero, map_one, Units.val_one]
  obtain ⟨c, hc₀, hc⟩ := CGP.exists_loopClass e hwc0
  obtain ⟨x⟩ := (ConnectedSpace.toNonempty : Nonempty X.carrier)
  obtain ⟨cwN, finN, K, E, η, hK, hη, ht⟩ :=
    hE₀.exists_torsion_reading (cw := cw₀) (fin := fin₀) o ωM hωM X e he u hu rfl wc c hc x
  -- the lifts
  choose γ hγ using fun i => hk.1.tubes.exists_isMeridianLoop i
  let γ' : Fin L.numComponents → C(Circle, X.carrier) := fun i =>
    (Canon.SpatialFramedLink.exteriorInSpace hk.1).comp (γ i)
  choose a ha using fun i => QuotientAddGroup.mk_surjective (c (Canon.loopHomologyClass (γ' i)))
  have hlift : L.IsMeridianLift ψ c a := Canon.SpatialFramedLink.isMeridianLift_of_apply hk.1 hγ ha
  have hz : ∀ j, φ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (μ j))) = exp (π * I * a j) :=
    fun j => by
      rw [hμ j (γ j) (γ' j) (hγ j) fun z => rfl, ← hφ]
      refine (MonoidAlgebra.lift_of _ _).trans ?_
      refine (congrArg (fun v => ((CGP.classCharacter.expPi (Multiplicative.ofAdd v) : ℂˣ) : ℂ))
        ((Canon.kronecker_loopClass wc _).trans ((hc (γ' j)).symm.trans (ha j).symm))).trans ?_
      rfl
  have ha' : ∀ i, ∀ j : ℤ, a i ≠ 2 * j := fun i j hij => hne i (by
    rw [hz, hij, show (π : ℂ) * I * (2 * j) = j * (2 * π * I) by ring, exp_int_mul,
      exp_two_pi_mul_I, one_zpow])
  have hval := hlift.isTuraevTorsion_of_hasCharge K hK hη x hc₀ hτ hk ha' hfA
  -- the value of the torsion
  have hqφ := hν₀ _ _ (Topology.CWComplex.IsEulerTorsion.map (cw := cw₀) (fin := fin₀)
    (hcomp 𝔪) ι)
  obtain ⟨t₀, -, huniq⟩ := Topology.CWComplex.IsEulerTorsion.existsUnique (cw := cw₀)
    (fin := fin₀) φ E₀ ωM
  have hqt := (huniq _ hqφ).trans (huniq _ (hφ ▸ (ht _).2 hval)).symm
  let s : Fin L.numComponents → ℂ := fun j => π * I * a j / 2
  have hs : ∀ j, exp (2 * s j) = exp (π * I * a j) := fun j => congrArg exp (by ring)
  have heval : ∀ P : AddMonoidAlgebra ℤ (Fin L.numComponents → ℤ),
      φ (AddMonoidAlgebra.toMultiplicative ℤ _
        (AddMonoidAlgebra.mapDomain (fun v => ∑ j, v j • μ j) P)) =
      P.coeff.sum fun v c => (c : ℂ) * exp (2 * ∑ j, (v j : ℂ) * s j) := fun P => by
    rw [GroupRing.map_toMultiplicative_mapDomain φ μ
      (fun j => Units.mk0 (exp (π * I * a j)) (exp_ne_zero _)) hz P]
    refine Finsupp.sum_congr fun v _ => congrArg _ ?_
    rw [Units.coe_prod, Finset.mul_sum, exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Units.val_zpow_eq_zpow_val, Units.val_mk0, ← exp_int_mul]
    exact congrArg exp (by simp only [s]; ring)
  have hQs := hQ s fun j h => hne j (by rw [hz, ← hs, h])
  have hk2 : ∀ j, exp ((k j : ℂ) * (π * I * a j / 2)) = exp ((k j : ℂ) * s j) := fun j => rfl
  have hν : ((ν₀ : ℤ) : ℂ) * ((ν₀ : ℤ) : ℂ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hden : (∏ j, (exp (π * I * a j) - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => sub_ne_zero.2 fun h => hne j (by rw [hz, h])
  simp only [map_mul]
  show ι (Ideal.Quotient.mk 𝔪.asIdeal q) * (φ _ * φ _) = φ _
  rw [map_prod, map_zsmul, heval D, heval Q, zsmul_eq_mul, ← hQs]
  simp only [map_sub, map_one, hz]
  have hq' : ι (Ideal.Quotient.mk 𝔪.asIdeal q) = ((ν₀ : ℤ) : ℂ) * ((-1) ^ L.sigmaPos *
      ((∏ j, exp ((k j : ℂ) * s j)) / ∏ j, (exp (π * I * a j) - 1)) * fA s) := by
    rw [← Finset.prod_div_distrib, ← hqt, ← mul_assoc, hν, one_mul]
  rw [hq', Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  push_cast
  field_simp

end SmoothEulerStructure
