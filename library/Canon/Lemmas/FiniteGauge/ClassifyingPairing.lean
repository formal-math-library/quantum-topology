/-
The pull-back of a class of a group cocycle along a classifying map, on the fundamental class.
-/
import Canon.Lemmas.Bordism.FundamentalClass
import Canon.Lemmas.FiniteGauge.ActionAngle
import Canon.Lemmas.FiniteGauge.CharClassNaturality
import Canon.Lemmas.FiniteGauge.ClassifyingMap
import Canon.Lemmas.FiniteGauge.LowDegreeAction
import Canon.Lemmas.FiniteGauge.TwistedBaseChange
import Canon.Lemmas.FiniteGauge.UniversalBundle
import Canon.Lemmas.Manifold.SphereTriangulation

/-!
# Classes of group cocycles pulled back along classifying maps

Let `φ` be the singular cocycle on the base of a bundle `E` given by a group cocycle `ω` and
chosen points in the fibres.  Along a map of bundles `P → E` over a closed oriented triangulated
manifold its pull-back pairs with the fundamental class to the logarithm of the exponentiated
action of `P` (`FiniteGauge.PrincipalBundleB.toCircle_kronecker_map`).  Over the circle every
value of a homomorphism occurs
(`FiniteGauge.PrincipalBundleB.exists_kronecker_map_circle_eq`), so that `1 / 3` does
(`FiniteGauge.PrincipalBundleB.exists_kronecker_map_eq_third`).
-/

open AlgebraicTopology groupCohomology

namespace FiniteGauge

namespace PrincipalBundleB

variable {Γ : Type} [Group Γ] {B : Type} [TopologicalSpace B]

/-- For the class of a group cocycle, the exponential of the value on the fundamental class of
the pull-back along a map of bundles is the exponentiated action. -/
theorem toCircle_kronecker_map {m : ℕ} {X : BordismB.ClosedOrientedManifold m}
    (P : PrincipalBundleB Γ X.carrier) (E : PrincipalBundleB Γ B) (S : ∀ b, E.proj ⁻¹' {b})
    (f : C(X.carrier, B)) (F : C(P.TotalSpace, E.TotalSpace))
    (hF : ∀ (g : Γᵐᵒᵖ) q, F (g • q) = g • F q) (hf : ∀ q, E.proj (F q) = f (P.proj q))
    (ω : (Fin m → Γ) → UnitAddCircle)
    (hω : IsMulCocycleOf (1 : Γ →* MulAut (Multiplicative UnitAddCircle))
      fun g => Multiplicative.ofAdd (ω g))
    (φ : singularCocyclesB ℤ B UnitAddCircle m)
    (hφ : ∀ σ, (φ : singularCochain B UnitAddCircle m) σ =
      ω fun i => E.transport S (SingularSimplex.vertexPath σ i.castSucc i.succ))
    {T : TriangulationB X.carrier} (o : T.Orientation m)
    (ho : Manifold.IsFundamentalCycle X.orientation
      (∑ s : T.Simplex m, Finsupp.single s.toSSet ((o.sign s : ℤˣ) : ℤ))) :
    (singularCohomologyB.kronecker ℤ X.carrier UnitAddCircle m
        (singularCohomologyB.map ℤ UnitAddCircle m f (Submodule.Quotient.mk φ))
          X.fundamentalClass).toCircle =
      P.action (fun g => (ω g).toCircle) (isMulCocycleOf_toCircle hω) o := by
  obtain ⟨S', hS'⟩ := exists_section_map E P f hF hf S
  have hc := transportCochain_eq_singularCochainMap E P f F.continuous hF hf S S' hS'
    (fun g => Multiplicative.ofAdd (ω g))
  have key : singularCohomologyB.kronecker ℤ X.carrier UnitAddCircle m
        (singularCohomologyB.map ℤ UnitAddCircle m f (Submodule.Quotient.mk φ))
          X.fundamentalClass =
      ∑ s : T.Simplex m, ((o.sign s : ℤˣ) : ℤ) •
        ω fun i => P.transport S' (SingularSimplex.vertexPath s.toSSet i.castSucc i.succ) := by
    rw [singularCohomologyB.map_mk, X.kronecker_mk_fundamentalClass _ ho, coe_singularCocycleMap,
      map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finsupp.linearCombination_single]
    have h1 := congrArg (fun c => Multiplicative.toAdd (Additive.toMul (c s.toSSet))) hc
    exact congrArg _ ((hφ _).trans h1.symm)
  have h2 := P.symm_action_toCircle_eq_kronecker o hω
  rw [P.charClass_eq_mk hω S', TriangulationB.kronecker_mk_fundamentalClass] at h2
  rw [key, ← AddCircle.homeomorphCircle_apply one_ne_zero, ← Homeomorph.eq_symm_apply, h2]
  rfl

/-- Over the circle, every value `χ g` of a homomorphism from a finite group to `ℝ / ℤ` is the
pairing with the fundamental class of a class on the base of a contractible bundle pulled back
along a classifying map. -/
theorem exists_kronecker_map_circle_eq [Finite Γ] (E : PrincipalBundleB Γ B)
    [ContractibleSpace E.TotalSpace] (χ : Γ →* Multiplicative UnitAddCircle) (g : Γ) :
    ∃ (X : BordismB.ClosedOrientedManifold 1) (P : PrincipalBundleB Γ X.carrier)
      (α : singularCohomologyB ℤ B UnitAddCircle 1) (f : C(X.carrier, B))
      (F : C(P.TotalSpace, E.TotalSpace)),
      (∀ (a : Γᵐᵒᵖ) q, F (a • q) = a • F q) ∧ (∀ q, E.proj (F q) = f (P.proj q)) ∧
        singularCohomologyB.kronecker ℤ X.carrier UnitAddCircle 1
          (singularCohomologyB.map ℤ UnitAddCircle 1 f α) X.fundamentalClass =
          Multiplicative.toAdd (χ g) := by
  obtain ⟨S⟩ : Nonempty (∀ b, E.proj ⁻¹' {b}) := ⟨fun b =>
    ⟨(E.isQuotientCoveringMap.surjective b).choose,
      (E.isQuotientCoveringMap.surjective b).choose_spec⟩⟩
  obtain ⟨Q, hQ⟩ := exists_action_simplexBoundary_eq (AddCircle.toCircleHom.comp χ) g
  let φ' := Manifold.simplexBoundaryHomeomorphSphere 1
  let P := Q.mapHomeomorph φ'
  have hP : P.action (fun x : Fin 1 → Γ => (AddCircle.toCircleHom.comp χ) (x 0))
      (isMulCocycleOf_monoidHom _) (Manifold.sphereTriangulationOrientation 1) =
        (AddCircle.toCircleHom.comp χ) g := by
    refine Eq.trans ?_ hQ
    unfold Manifold.sphereTriangulationOrientation action charNumber
    refine (congrArg (fun μ => Additive.toMul (singularCohomologyB.kronecker ℤ _ (Additive Circle) 1
      (P.charClass _) μ)) (TriangulationB.fundamentalClass_mapHomeomorph _ _ φ')).trans ?_
    exact congrArg Additive.toMul
      (kronecker_charClass_mapHomeomorph φ' Q (isMulCocycleOf_monoidHom _) _)
  let X₀ : BordismB.ClosedOrientedManifold 1 :=
    ⟨Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Manifold.sphereOrientation 1⟩
  obtain ⟨f, F, hF, hf⟩ := exists_classifyingMap (Y := X₀.carrier) P E
  have hφ : (fun σ => Multiplicative.toAdd
      (χ (E.transport S (SingularSimplex.vertexPath σ (0 : Fin 1).castSucc (0 : Fin 1).succ)))) ∈
      singularCocyclesB ℤ B UnitAddCircle 1 := by
    have h := E.transportCochain_mem_singularCocycles S (isMulCocycleOf_monoidHom χ)
    exact h
  have h := toCircle_kronecker_map (X := X₀) P E S f F hF hf
    (fun x : Fin 1 → Γ => Multiplicative.toAdd (χ (x 0))) (isMulCocycleOf_monoidHom χ) ⟨_, hφ⟩
    (fun _ => rfl) (Manifold.sphereTriangulationOrientation 1)
    (Manifold.isFundamentalCycle_sphereTriangulation 1)
  refine ⟨X₀, P, Submodule.Quotient.mk ⟨_, hφ⟩, f, F, hF, hf,
    AddCircle.injective_toCircle one_ne_zero ?_⟩
  exact h.trans hP

/-- For the cyclic group of order three there are a bundle over the circle and a class on the
base of a universal bundle which, pulled back along a classifying map, takes the value `1 / 3`
on the fundamental class. -/
theorem exists_kronecker_map_eq_third :
    ∃ (X : BordismB.ClosedOrientedManifold 1)
      (P : PrincipalBundleB (Multiplicative (ZMod 3)) X.carrier) (B : Type) (_ : TopologicalSpace B)
      (E : PrincipalBundleB (Multiplicative (ZMod 3)) B) (_ : ContractibleSpace E.TotalSpace)
      (α : singularCohomologyB ℤ B UnitAddCircle 1) (f : C(X.carrier, B))
      (F : C(P.TotalSpace, E.TotalSpace)),
      (∀ (a : (Multiplicative (ZMod 3))ᵐᵒᵖ) q, F (a • q) = a • F q) ∧
        (∀ q, E.proj (F q) = f (P.proj q)) ∧
        singularCohomologyB.kronecker ℤ X.carrier UnitAddCircle 1
          (singularCohomologyB.map ℤ UnitAddCircle 1 f α) X.fundamentalClass =
          ZMod.toAddCircle (1 : ZMod 3) := by
  obtain ⟨B, _, E, hE⟩ := exists_contractibleSpace_totalSpace (Multiplicative (ZMod 3))
  obtain ⟨X, P, α, f, F, hF, hf, h⟩ := exists_kronecker_map_circle_eq E
    (ZMod.toAddCircle (N := 3)).toMultiplicative (Multiplicative.ofAdd (1 : ZMod 3))
  exact ⟨X, P, B, _, E, hE, α, f, F, hF, hf, h⟩

end PrincipalBundleB

end FiniteGauge
