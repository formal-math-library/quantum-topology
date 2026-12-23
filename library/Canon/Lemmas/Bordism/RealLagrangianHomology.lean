/-
Lagrangian subspaces of the first real homology of a closed oriented surface.
-/
import Canon.Lemmas.Bordism.CrossingForm
import Canon.Lemmas.Checks.BordismB.HomologyLagrangian

/-!
# Lagrangian subspaces of the first real homology

Sources give a closed oriented surface `S` a Lagrangian subspace of `H₁(S; ℝ)`, for the intersection
form, which counts the crossings of closed curves with signs.  The extended and the decorated
surfaces of the library carry a Lagrangian subspace of `H¹(S; ℝ)` instead, for the cup product.
Poincaré duality is a bijection between the two kinds of subspaces.

## Main definitions

* `BordismB.ClosedOrientedManifold.IsRealIntersectionForm S Q`: the bilinear form `Q` on the first
  real homology of `S` counts the crossings of closed curves.

## Main results

* `BordismB.ClosedOrientedManifold.existsUnique_isRealIntersectionForm`: there is exactly one.
* `BordismB.ClosedOrientedManifold.bijOn_isLagrangianB`: Poincaré duality is a bijection from the
  Lagrangian subspaces of the first cohomology to those of the first homology.
-/

open AlgebraicTopology Checks Goldman FurtherTheorems Set SingularHomology
open scoped Manifold ContDiff

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X]

/-- The real class of an integral cohomology class takes on the real class of an integral homology
class the same value. -/
theorem kronecker_intClassMap_homologyChangeCoeff {n : ℕ} (a : singularCohomologyB ℤ X ℤ n)
    (x : (singularChainComplexB ℤ X).homology n) :
    singularCohomologyB.kronecker ℝ X ℝ n (intClassMap X n a)
        (homologyChangeCoeff (Int.castRingHom ℝ) X n x) =
      (singularCohomologyB.kronecker ℤ X ℤ n a x : ℝ) := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨z, hz, rfl⟩ := exists_cycleClass ℤ n x
  rw [homologyChangeCoeff_cycleClass _ _ hz, intClassMap_mk]
  refine (singularCohomologyB.kronecker_mk_cycleClass ℝ _ _
    (hz.map_addMonoidHom _ fun _ => singularChainComplexB.changeCoeff_d _)).trans ?_
  refine Eq.trans ?_ (congrArg Int.cast (singularCohomologyB.kronecker_mk_cycleClass ℤ φ z hz)).symm
  have key : (singularChainEval ℝ n (intCochain φ.1)).toAddMonoidHom.comp
      (singularChainComplexB.changeCoeff (Int.castRingHom ℝ) X n) =
      (Int.castAddHom ℝ).comp (singularChainEval ℤ n φ.1).toAddMonoidHom :=
    singularChainComplexB.addMonoidHom_ext fun r s => by
      simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, map_smul,
        singularChainComplexB.changeCoeff_smul, singularChainComplexB.changeCoeff_ofSimplex]
      simp [singularChainComplexB.ofSimplex_eq_singularSimplexChain,
        singularChainEval_singularSimplexChain]
  exact congrArg (fun k => k z) key

/-- The real class of an integral class of the first homology. -/
def integralH1.toReal : integralH1 X →+ HomologyOne X :=
  homologyChangeCoeff (Int.castRingHom ℝ) X 1

end AlgebraicTopology

namespace BordismB.ClosedOrientedManifold

variable (S : ClosedOrientedManifold 2)

/-- The bilinear form `Q` on the first real homology of the closed oriented surface `S` is the
**intersection form**: its value on the classes of two immersed closed curves which cross
transversally is the sum of the signs of the crossings. -/
def IsRealIntersectionForm (Q : LinearMap.BilinForm ℝ (HomologyOne S.carrier)) : Prop :=
  ∀ α β : C^∞⟮𝓡 1, Circle; 𝓡 2, S.carrier⟯, (∀ t, circleVelocity α t ≠ 0) →
    (∀ t, circleVelocity β t ≠ 0) →
    (∀ s t, α s = β t → LinearIndependent ℝ ![circleVelocity α s, circleVelocity β t]) →
    Q (integralH1.toReal (loopHomologyClass (.mk (loopFrom α 1))))
        (integralH1.toReal (loopHomologyClass (.mk (loopFrom β 1)))) =
      ((∑ᶠ st : {st : Circle × Circle // α st.1 = β st.2},
        intersectionSign S.orientation α β st.1.1 st.1.2 : ℤ) : ℝ)

/-- The real classes of the integral classes span the first real cohomology of a surface. -/
theorem span_range_intClassMap_one :
    Submodule.span ℝ (range (intClassMap S.carrier 1)) = ⊤ := by
  obtain ⟨n, hn⟩ := exists_isHomologyFinite_of_compactSpace (𝓡 2) S.carrier
  exact span_range_intClassMap (m := 0) (hn.1 1)

variable {S} {D : singularCohomologyB ℝ S.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne S.carrier}
  {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.carrier ℝ 1)}

/-- The real cup product pairing of the real classes of two integral classes is the integral one. -/
theorem IsCupPairing.apply_intClassMap_one (hβ : S.IsCupPairing (p := 1) (q := 1) ℝ β)
    {κ : LinearMap.BilinForm ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}
    (hκ : S.IsCupPairing (p := 1) (q := 1) ℤ κ) (a b : singularCohomologyB ℤ S.carrier ℤ 1) :
    β (intClassMap S.carrier 1 a) (intClassMap S.carrier 1 b) = (κ a b : ℝ) := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq b
  obtain ⟨z, hz, hγ⟩ := hκ
  rw [intClassMap_mk, intClassMap_mk, IsCupPairing.apply_mk_mk (k := 1) hβ hz, hγ,
    ← linearCombination_intCochain]
  exact congrArg (fun θ => Finsupp.linearCombination ℤ θ z) (cochainCup_intCochain φ.1 ψ.1)

/-- Poincaré duality with real coefficients extends the one with integral coefficients. -/
theorem _root_.Checks.IsDuality.apply_intClassMap (hD : IsDuality S D)
    {b : singularCohomologyB ℤ S.carrier ℤ 1} {y : integralH1 S.carrier}
    (hb : S.IsPoincareDual (q := 1) (p := 1) b y) :
    D (intClassMap S.carrier 1 b) = integralH1.toReal y := by
  obtain ⟨β, hβ, hD⟩ := hD
  obtain ⟨κ, hκ⟩ := FarTopology.ConformalBlocks.CurveGlueing.exists_isCupPairing_one ℤ S
  refine HomologyOne.ext (DFunLike.congr_fun (f :=
    (singularCohomologyB.kronecker ℝ S.carrier ℝ 1).flip _) (g :=
    (singularCohomologyB.kronecker ℝ S.carrier ℝ 1).flip _)
    (LinearMap.ext_on_range S.span_range_intClassMap_one fun a => ?_))
  rw [LinearMap.flip_apply, LinearMap.flip_apply, hD, hβ.apply_intClassMap_one hκ,
    hκ.apply_eq_kronecker_of_isPoincareDual a hb]
  exact (kronecker_intClassMap_homologyChangeCoeff a y).symm

/-- On real classes of integral classes, the intersection form on the first homology is the integral
intersection pairing. -/
theorem homologyForm_toReal (hD : IsDuality S D) (hβ : S.IsCupPairing (p := 1) (q := 1) ℝ β)
    {φ : LinearMap.BilinForm ℤ (integralH1 S.carrier)} (hφ : S.IsIntersectionPairing φ)
    (x y : integralH1 S.carrier) :
    homologyForm D β (integralH1.toReal x) (integralH1.toReal y) = (φ x y : ℝ) := by
  obtain ⟨κ, hκ⟩ := FarTopology.ConformalBlocks.CurveGlueing.exists_isCupPairing_one ℤ S
  obtain ⟨a, ha⟩ := S.bijective_poincareDualMap_one.2 x
  obtain ⟨b, hb⟩ := S.bijective_poincareDualMap_one.2 y
  have ha := isPoincareDual_iff_poincareDualMap_eq.2 ha
  have hb := isPoincareDual_iff_poincareDualMap_eq.2 hb
  rw [← hD.apply_intClassMap ha, ← hD.apply_intClassMap hb, homologyForm_apply,
    hβ.apply_intClassMap_one hκ, hφ.apply_of_isPoincareDual hκ ha hb]

variable (S) in
/-- The classes of closed curves span the first real homology of a surface. -/
theorem span_range_toReal_loopHomologyClass :
    Submodule.span ℝ (range fun p : Σ x : S.carrier, Path.Homotopic.Quotient x x =>
      integralH1.toReal (loopHomologyClass p.2)) = ⊤ := by
  have : LocallyPathConnectedSpace S.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have key : ∀ y : integralH1 S.carrier, integralH1.toReal y ∈ Submodule.span ℝ
      (range fun p : Σ x : S.carrier, Path.Homotopic.Quotient x x =>
        integralH1.toReal (loopHomologyClass p.2)) := fun y => by
    have hy : y ∈ Submodule.span ℤ (range
        fun p : Σ x : S.carrier, Path.Homotopic.Quotient x x => loopHomologyClass p.2) := by
      rw [span_loopHomologyClass_eq_top]
      trivial
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨p, rfl⟩ := hy
      exact Submodule.subset_span ⟨p, rfl⟩
    | zero => exact (map_zero (integralH1.toReal (X := S.carrier))).symm ▸ zero_mem _
    | add y z _ _ hy hz => exact (map_add integralH1.toReal y z).symm ▸ add_mem hy hz
    | smul n y _ hy =>
      exact ((congrArg integralH1.toReal (int_smul_eq_zsmul _ n y)).trans
        (map_zsmul integralH1.toReal n y)).symm ▸ zsmul_mem hy n
  obtain ⟨D, hD, -⟩ := existsUnique_isDuality S
  rw [eq_top_iff, ← LinearMap.range_eq_top.2 D.surjective, LinearMap.range_eq_map,
    ← span_range_intClassMap_one, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
  exact (hD.apply_intClassMap (isPoincareDual_poincareDualMap (q := 1) b)).symm ▸ key _

/-- **The intersection form of the first real homology** is the cup product pairing of the Poincaré
duals. -/
theorem isRealIntersectionForm_iff (hD : IsDuality S D)
    (hβ : S.IsCupPairing (p := 1) (q := 1) ℝ β)
    {Q : LinearMap.BilinForm ℝ (HomologyOne S.carrier)} :
    S.IsRealIntersectionForm Q ↔ Q = homologyForm D β := by
  obtain ⟨φ, hφ, -⟩ := S.existsUnique_isIntersectionPairing
  constructor
  · intro hQ
    have hspan := S.span_range_toReal_loopHomologyClass
    refine LinearMap.ext_on_range hspan fun p => LinearMap.ext_on_range hspan fun q => ?_
    obtain ⟨α, γ, h, hα, hγ⟩ :=
      exists_isGenericPair S.orientation (freeClassOf p.2) (freeClassOf q.2)
    rw [← loopHomologyClass_eq_of_freeClassOf_eq ((freeClassOf_loopFrom α 1).trans hα),
      ← loopHomologyClass_eq_of_freeClassOf_eq ((freeClassOf_loopFrom γ 1).trans hγ),
      hQ α γ h.1 h.2.1 h.areTransverse, ← hφ.apply_loopHomologyClass h.2.1 h.areTransverse]
    exact (homologyForm_toReal hD hβ hφ _ _).symm
  · rintro rfl α γ - hγ h
    rw [← hφ.apply_loopHomologyClass hγ h]
    exact homologyForm_toReal hD hβ hφ _ _

variable (S) in
/-- A closed oriented surface has exactly one intersection form on its first real homology. -/
theorem existsUnique_isRealIntersectionForm : ∃! Q, S.IsRealIntersectionForm Q := by
  obtain ⟨D, hD, -⟩ := existsUnique_isDuality S
  obtain ⟨β, hβ, -⟩ := id hD
  exact ⟨_, (isRealIntersectionForm_iff hD hβ).2 rfl,
    fun Q hQ => (isRealIntersectionForm_iff hD hβ).1 hQ⟩

/-- **Lagrangian subspaces in cohomology and in homology**: Poincaré duality is a bijection from the
Lagrangian subspaces of the first real cohomology of a closed oriented surface to the subspaces of
its first real homology which are Lagrangian for the intersection form. -/
theorem bijOn_isLagrangianB (hD : IsDuality S D)
    {Q : LinearMap.BilinForm ℝ (HomologyOne S.carrier)} (hQ : S.IsRealIntersectionForm Q) :
    BijOn (Submodule.map D.toLinearMap) {L | S.IsLagrangianB L} {V | Q.IsLagrangianB V} := by
  obtain ⟨β, hβ, -⟩ := id hD
  obtain rfl := (isRealIntersectionForm_iff hD hβ).1 hQ
  refine ⟨fun L hL => (isLagrangianB_iff_map hβ L).1 hL,
    (Submodule.map_injective_of_injective D.injective).injOn, fun V hV => ?_⟩
  have h := Submodule.map_comap_eq_of_surjective (f := D.toLinearMap) D.surjective V
  exact ⟨V.comap D.toLinearMap, (isLagrangianB_iff_map hβ _).2 (h.symm ▸ hV), h⟩

end BordismB.ClosedOrientedManifold
