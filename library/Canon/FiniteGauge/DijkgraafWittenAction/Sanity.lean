/-
Tests for the Dijkgraaf–Witten action.
-/
import Canon.FiniteGauge.DijkgraafWittenAction
import Canon.Lemmas.Bordism.FundamentalClass
import Canon.Lemmas.FiniteGauge.ClassifyingPairing
import Canon.Lemmas.FiniteGauge.UniversalBundle
import Canon.Lemmas.SingularCohomology.Chains

/-!
# Tests for `FiniteGauge.PrincipalBundleB.dijkgraafWittenAction`

* Every group has a universal bundle, and any two classifying maps of a bundle are homotopic.
  The action is `α(F̄_*[X]) = ⟨F̄^*α, [X]⟩` for every classifying map `F̄`; it is thereby a
  function of the isomorphism class of the bundle.
* For a closed manifold only the class counts: the action is the value of any representing
  cocycle on the image of any fundamental cycle.
* It is additive in `α`, changes sign with the orientation, and vanishes on bundles with a
  section and on all bundles over simply connected manifolds.
* For the class on `B` of a group cocycle and an oriented triangulation of `X`, its exponential
  `e^{2πiS}` is the exponentiated action, the product over the simplices; the value `1 / 3`
  occurs on the circle.
-/

namespace FiniteGauge

open CategoryTheory AlgebraicTopology FiniteGauge.PrincipalBundleB
open scoped Manifold

variable {Γ : Type} [Group Γ] {d : ℕ} {X : BordismB.ClosedOrientedManifold (d + 1)}
  {B : Type} [TopologicalSpace B]

/-- Every group has a universal bundle. -/
theorem exists_universalBundle (Γ : Type) [Group Γ] :
    ∃ (B : Type) (_ : TopologicalSpace B) (E : PrincipalBundleB Γ B),
      ContractibleSpace E.TotalSpace :=
  exists_contractibleSpace_totalSpace Γ

/-- **The action does not depend on the classifying map**: for every equivariant map `F` to the
universal bundle it is the value on `[X]` of the pull-back of `α` along the induced map. -/
theorem dijkgraafWittenAction_eq_kronecker_map (P : PrincipalBundleB Γ X.carrier)
    (E : PrincipalBundleB Γ B) [ContractibleSpace E.TotalSpace]
    (α : singularCohomologyB ℤ B UnitAddCircle (d + 1)) (f : C(X.carrier, B))
    (F : C(P.TotalSpace, E.TotalSpace)) (hF : ∀ (g : Γᵐᵒᵖ) q, F (g • q) = g • F q)
    (hf : ∀ q, E.proj (F q) = f (P.proj q)) :
    P.dijkgraafWittenAction E α =
      singularCohomologyB.kronecker ℤ X.carrier UnitAddCircle (d + 1)
        (singularCohomologyB.map ℤ UnitAddCircle (d + 1) f α) X.fundamentalClass := by
  obtain ⟨F₀, hF₀, hf₀⟩ := (P.classifyingMap E).2
  rw [singularCohomologyB.map_eq_of_homotopic ℤ UnitAddCircle (d + 1)
    (homotopic_of_classifyingMap P E hF hf hF₀ hf₀)]
  exact (singularCohomologyB.kronecker_map ℤ _ α X.fundamentalClass).symm

/-- The action as the pairing of `α` with the image `F̄_*[X]`, for every classifying map. -/
theorem dijkgraafWittenAction_eq_pushforward (P : PrincipalBundleB Γ X.carrier)
    (E : PrincipalBundleB Γ B) [ContractibleSpace E.TotalSpace]
    (α : singularCohomologyB ℤ B UnitAddCircle (d + 1)) (f : C(X.carrier, B))
    (F : C(P.TotalSpace, E.TotalSpace)) (hF : ∀ (g : Γᵐᵒᵖ) q, F (g • q) = g • F q)
    (hf : ∀ q, E.proj (F q) = f (P.proj q)) :
    P.dijkgraafWittenAction E α = singularCohomologyB.kronecker ℤ B UnitAddCircle (d + 1) α
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (d + 1)).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)).hom X.fundamentalClass) :=
  (dijkgraafWittenAction_eq_kronecker_map P E α f F hF hf).trans
    (singularCohomologyB.kronecker_map ℤ f α X.fundamentalClass)

/-- **The action is a function of the class of the bundle.** -/
theorem dijkgraafWittenAction_eq_of_iso {P Q : PrincipalBundleB Γ X.carrier} (e : P ≅ Q)
    (E : PrincipalBundleB Γ B) [ContractibleSpace E.TotalSpace]
    (α : singularCohomologyB ℤ B UnitAddCircle (d + 1)) :
    P.dijkgraafWittenAction E α = Q.dijkgraafWittenAction E α := by
  obtain ⟨f, F, hF, hf⟩ := Q.exists_classifyingMap E
  rw [dijkgraafWittenAction_eq_kronecker_map Q E α f F hF hf,
    dijkgraafWittenAction_eq_kronecker_map P E α f
      (F.comp ⟨e.hom.toFun, e.hom.continuous_toFun⟩)
      (fun g q => (congrArg F (e.hom.map_smul' g q)).trans (hF g _))
      (fun q => (hf _).trans (congrArg f (e.hom.proj_toFun q)))]

/-- The action is additive in the class. -/
theorem dijkgraafWittenAction_add (P : PrincipalBundleB Γ X.carrier) (E : PrincipalBundleB Γ B)
    [ContractibleSpace E.TotalSpace] (α β : singularCohomologyB ℤ B UnitAddCircle (d + 1)) :
    P.dijkgraafWittenAction E (α + β) =
      P.dijkgraafWittenAction E α + P.dijkgraafWittenAction E β := by
  unfold PrincipalBundleB.dijkgraafWittenAction
  rw [map_add, LinearMap.add_apply]

/-- Reversing the orientation of the manifold changes the sign of the action. -/
theorem dijkgraafWittenAction_reverse (P : PrincipalBundleB Γ X.carrier)
    (E : PrincipalBundleB Γ B) [ContractibleSpace E.TotalSpace]
    (α : singularCohomologyB ℤ B UnitAddCircle (d + 1)) :
    @dijkgraafWittenAction Γ _ d X.reverse P B _ E _ α = -P.dijkgraafWittenAction E α := by
  obtain ⟨f, F, hF, hf⟩ := P.exists_classifyingMap E
  rw [dijkgraafWittenAction_eq_kronecker_map P E α f F hF hf]
  refine (dijkgraafWittenAction_eq_kronecker_map (X := X.reverse) P E α f F hF hf).trans ?_
  exact (congrArg (singularCohomologyB.kronecker ℤ X.carrier UnitAddCircle (d + 1)
    (singularCohomologyB.map ℤ UnitAddCircle (d + 1) f α)) X.fundamentalClass_reverse).trans
      (map_neg _ _)

/-- **Only the class counts on a closed manifold**: for every cocycle `φ` that represents the
class, every classifying map `f` and every fundamental cycle `z`, the action is the value of
`φ` on the image of `z`. -/
theorem dijkgraafWittenAction_mk (P : PrincipalBundleB Γ X.carrier) (E : PrincipalBundleB Γ B)
    [ContractibleSpace E.TotalSpace] (φ : singularCocyclesB ℤ B UnitAddCircle (d + 1))
    (f : C(X.carrier, B)) (F : C(P.TotalSpace, E.TotalSpace))
    (hF : ∀ (g : Γᵐᵒᵖ) q, F (g • q) = g • F q) (hf : ∀ q, E.proj (F q) = f (P.proj q))
    (z : singularChain X.carrier (d + 1)) (hz : Manifold.IsFundamentalCycle X.orientation z) :
    P.dijkgraafWittenAction E (Submodule.Quotient.mk φ) =
      Finsupp.linearCombination ℤ
        (singularCochainMap ℤ UnitAddCircle (d + 1) f (φ : singularCochain B UnitAddCircle (d + 1)))
        z := by
  refine (dijkgraafWittenAction_eq_kronecker_map P E _ f F hF hf).trans ?_
  rw [singularCohomologyB.map_mk, X.kronecker_mk_fundamentalClass _ hz, coe_singularCocycleMap]

/-- A bundle with a continuous section, that is a trivial bundle, has the action `0`. -/
theorem dijkgraafWittenAction_of_continuous_section (P : PrincipalBundleB Γ X.carrier)
    (s : C(X.carrier, P.TotalSpace)) (hs : ∀ x, P.proj (s x) = x) (E : PrincipalBundleB Γ B)
    [ContractibleSpace E.TotalSpace] (α : singularCohomologyB ℤ B UnitAddCircle (d + 1)) :
    P.dijkgraafWittenAction E α = 0 := by
  obtain ⟨f, F, hF, hf⟩ := P.exists_classifyingMap E
  have hfac : f = (⟨E.proj, E.isQuotientCoveringMap.toIsQuotientMap.continuous⟩ :
      C(E.TotalSpace, B)).comp (F.comp s) :=
    ContinuousMap.ext fun x => (congrArg f (hs x).symm).trans (hf (s x)).symm
  have := subsingleton_singularCohomology_of_contractibleSpace ℤ E.TotalSpace UnitAddCircle
    (Nat.succ_ne_zero d)
  rw [dijkgraafWittenAction_eq_kronecker_map P E α f F hF hf, hfac,
    singularCohomologyB.map_comp, LinearMap.comp_apply,
    Subsingleton.elim (singularCohomologyB.map ℤ UnitAddCircle (d + 1)
      (⟨E.proj, E.isQuotientCoveringMap.toIsQuotientMap.continuous⟩ : C(E.TotalSpace, B)) α) 0,
    map_zero, map_zero, LinearMap.zero_apply]

/-- Over a simply connected manifold, such as a sphere of dimension at least two, every bundle
has the action `0`. -/
theorem dijkgraafWittenAction_of_simplyConnectedSpace [SimplyConnectedSpace X.carrier]
    (P : PrincipalBundleB Γ X.carrier) (E : PrincipalBundleB Γ B)
    [ContractibleSpace E.TotalSpace] (α : singularCohomologyB ℤ B UnitAddCircle (d + 1)) :
    P.dijkgraafWittenAction E α = 0 := by
  have : LocallyPathConnectedSpace X.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (d + 1))) X.carrier
  obtain ⟨x⟩ := (inferInstance : Nonempty X.carrier)
  obtain ⟨e, he⟩ := P.isQuotientCoveringMap.surjective x
  obtain ⟨s, ⟨-, hs⟩, -⟩ := P.isQuotientCoveringMap.isCoveringMap.existsUnique_continuousMap_lifts
    (ContinuousMap.id X.carrier) x e he
  exact dijkgraafWittenAction_of_continuous_section P s (congrFun hs) E α

section GroupCocycle

open groupCohomology

/-- **The exponentiated action.**  Let `ω` be a group cocycle with values in `ℝ / ℤ`, `φ` its
cocycle on `B`, whose value on a singular simplex is `ω` at the transports of `E` along the
edges `01`, `12`, …, and `o` an oriented triangulation whose chain is a fundamental cycle of
`X`.  Then `e^{2πi S_X(P)}` for the class of `φ` is the product over the simplices that is the
exponentiated action of `P`. -/
theorem toCircle_dijkgraafWittenAction (P : PrincipalBundleB Γ X.carrier)
    (E : PrincipalBundleB Γ B) [ContractibleSpace E.TotalSpace] (S : ∀ b, E.proj ⁻¹' {b})
    (ω : (Fin (d + 1) → Γ) → UnitAddCircle)
    (hω : IsMulCocycleOf (1 : Γ →* MulAut (Multiplicative UnitAddCircle))
      fun g => Multiplicative.ofAdd (ω g))
    (φ : singularCocyclesB ℤ B UnitAddCircle (d + 1))
    (hφ : ∀ σ, (φ : singularCochain B UnitAddCircle (d + 1)) σ =
      ω fun i => E.transport S (SingularSimplex.vertexPath σ i.castSucc i.succ))
    {T : TriangulationB X.carrier} (o : T.Orientation (d + 1))
    (ho : Manifold.IsFundamentalCycle X.orientation
      (∑ s : T.Simplex (d + 1), Finsupp.single s.toSSet ((o.sign s : ℤˣ) : ℤ))) :
    (P.dijkgraafWittenAction E (Submodule.Quotient.mk φ)).toCircle =
      P.action (fun g => (ω g).toCircle) (isMulCocycleOf_toCircle hω) o := by
  obtain ⟨f, F, hF, hf⟩ := P.exists_classifyingMap E
  exact (congrArg AddCircle.toCircle
    (dijkgraafWittenAction_eq_kronecker_map P E _ f F hF hf)).trans
      (toCircle_kronecker_map P E S f F hF hf ω hω φ hφ o ho)

/-- **Values on the circle**: every value `χ g` of a homomorphism from a finite group to `ℝ / ℤ`
is the action of some bundle over the circle, for every universal bundle. -/
theorem exists_dijkgraafWittenAction_circle_eq [Finite Γ] (E : PrincipalBundleB Γ B)
    [ContractibleSpace E.TotalSpace] (χ : Γ →* Multiplicative UnitAddCircle) (g : Γ) :
    ∃ (X : BordismB.ClosedOrientedManifold 1) (P : PrincipalBundleB Γ X.carrier)
      (α : singularCohomologyB ℤ B UnitAddCircle 1),
      P.dijkgraafWittenAction E α = Multiplicative.toAdd (χ g) := by
  obtain ⟨X, P, α, f, F, hF, hf, h⟩ := exists_kronecker_map_circle_eq E χ g
  exact ⟨X, P, α, (dijkgraafWittenAction_eq_kronecker_map P E α f F hF hf).trans h⟩

/-- **A value that is neither `0` nor its own negative**: on the circle, for the cyclic group of
order three, some bundle has the action `1 / 3`. -/
theorem exists_dijkgraafWittenAction_eq_third :
    ∃ (X : BordismB.ClosedOrientedManifold 1)
      (P : PrincipalBundleB (Multiplicative (ZMod 3)) X.carrier) (B : Type) (_ : TopologicalSpace B)
      (E : PrincipalBundleB (Multiplicative (ZMod 3)) B) (_ : ContractibleSpace E.TotalSpace)
      (α : singularCohomologyB ℤ B UnitAddCircle 1),
      P.dijkgraafWittenAction E α = ((1 / 3 : ℝ) : UnitAddCircle) ∧
        P.dijkgraafWittenAction E α ≠ 0 ∧
        P.dijkgraafWittenAction E α ≠ -P.dijkgraafWittenAction E α := by
  obtain ⟨B, _, E, hE⟩ := exists_contractibleSpace_totalSpace (Multiplicative (ZMod 3))
  obtain ⟨X, P, α, h⟩ := exists_dijkgraafWittenAction_circle_eq E
    (ZMod.toAddCircle (N := 3)).toMultiplicative (Multiplicative.ofAdd (1 : ZMod 3))
  have h' : P.dijkgraafWittenAction E α = ZMod.toAddCircle (1 : ZMod 3) := h
  refine ⟨X, P, B, _, E, hE, α, ?_, ?_, ?_⟩
  · exact h'.trans LensThreeOne.toAddCircle_one
  · exact fun h0 => LensThreeOne.toAddCircle_one_ne_zero (h'.symm.trans h0)
  · exact fun h0 => LensThreeOne.toAddCircle_one_ne_neg (h'.symm.trans (h0.trans (congrArg Neg.neg h')))

end GroupCocycle

end FiniteGauge
