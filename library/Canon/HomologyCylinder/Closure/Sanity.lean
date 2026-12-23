/-
Tests for the closure of a homology cylinder and the Massey products on it.
-/
import Canon.AlgebraicTopology.CapProduct.Sanity
import Canon.AlgebraicTopology.CupProduct.Sanity
import Canon.AlgebraicTopology.MasseyProduct.Sanity
import Canon.Lemmas.HomologyCylinder.ClosureHomology
import Canon.Lemmas.HomologyCylinder.ClosureLocal
import Canon.Lemmas.HomologyCylinder.CylinderChains
import Canon.Lemmas.HomologyCylinder.DiscExample
import Canon.Lemmas.HomologyCylinder.HoledTorusExample
import Canon.Lemmas.HomologyCylinder.JohnsonFiltration
import Canon.HomologyCylinder.NilpotentAut
import Canon.Lemmas.HomologyCylinder.MappingCylinder
import Canon.Lemmas.HomologyCylinder.MasseyThreefold
import Canon.Lemmas.HomologyCylinder.MasseyTwofold
import Canon.Lemmas.HomologyCylinder.TrivialCylinder
import Canon.Lemmas.SingularCohomology.KroneckerOne
import Canon.Lemmas.SingularCohomology.LoopKronecker

/-!
# Tests for the closure of a homology cylinder

* `Closure`: the points `i₊ x`, `i₋ x` and no others are identified (`toClosure_eq_iff_ends`,
  `toClosure_plus_injective`, `toClosure_eq_of_interior`); the closure is a closed manifold of
  dimension three (`isClosedManifold_three_closure`); for a mapping cylinder it is a filled
  mapping torus (`exists_filledMappingTorus`), and for the trivial one it retracts onto the
  surface (`exists_retraction_trivial`).
* `closurePlus`: it is induced by either end (`closurePlus_eq_map_minus`), is always onto and is
  bijective on the first Johnson term, as for the trivial cylinder over the holed torus, where it
  is not zero (`surjective_closurePlus`, `bijective_closurePlus`, `map_retraction_closurePlus`,
  `exists_nonzero_example`).
* `IsClosureClass`: there is exactly one class, no proper multiple of it is one, in particular
  zero is none, it is not the class of the opposite orientation, and it is the class of the image
  of a fundamental chain (`existsUnique_class`, `zsmul_class_iff`, `not_isClosureClass_zero`,
  `exists_class_not_reversed`, `class_eq_image_of_chain`).
* `masseySet`: for one class it is the kernel of `closurePlus`, and empty unless the class
  vanishes there (`mem_masseySet_one_iff`); for none the kernel (`mem_masseySet_zero_iff`); for
  two it is the cap dual of the cup product in the given order (`mem_masseySet_two_iff_cup`),
  one element on the first Johnson term, zero when a factor is zero
  (`masseySet_two_subsingleton`, `closurePlus_eq_zero_of_two`), additive in a factor and
  alternating (`add_mem_masseySet_two`, `neg_mem_masseySet_two_swap`); zero classes have zero in
  their product (`zero_mem_masseySet_of_zero`, `exists_masseySet_example`); on the first Johnson
  term the product of two classes is read off the first Johnson homomorphism, with its sign
  (`intersection_masseySet_two_johnson`); in genus one some product of three classes has a
  non-zero element and none that is zero (`exists_masseySet_ne_zero`).
-/

noncomputable section

namespace HomologyCylinder.ClosureTests

open CategoryTheory AlgebraicTopology TopManifold Set
open scoped commutatorElement

variable {g : ℕ} {S : Surface.OneBoundary g}

/-! ### The closure -/

/-- The two copies of a point of the surface are identified. -/
theorem toClosure_plus_eq_minus (M : HomologyCylinder S) (x : S.carrier) :
    M.toClosure (M.plus x) = M.toClosure (M.minus x) :=
  Quot.sound ⟨x, rfl, rfl⟩

/-- Besides equal points only the two copies of one point are identified. -/
theorem toClosure_eq_iff_ends (M : HomologyCylinder S) (a b : M.carrier) :
    M.toClosure a = M.toClosure b ↔ a = b ∨
      ∃ x, (a = M.plus x ∧ b = M.minus x) ∨ (b = M.plus x ∧ a = M.minus x) :=
  toClosure_eq_iff

/-- The surface goes injectively into the closure. -/
theorem toClosure_plus_injective (M : HomologyCylinder S) :
    Function.Injective (M.toClosure.comp M.plus) :=
  M.injective_toClosure_comp_plus

/-- Nothing is identified with an interior point. -/
theorem toClosure_eq_of_interior (M : HomologyCylinder S) {a b : M.carrier}
    (ha : a ∉ manifoldBoundary 3 M.carrier) (h : M.toClosure a = M.toClosure b) : b = a :=
  M.eq_of_toClosure_eq ha h

/-- The closure is a closed manifold of dimension three. -/
theorem isClosedManifold_three_closure (M : HomologyCylinder S) : IsClosedManifold 3 M.Closure :=
  M.isClosedManifold_closure

/-- The closure of a mapping cylinder is the image of `Σ × [0, 1]` under a map with
`(φ x, 1) ↦ (x, 0)` that collapses the segments over the boundary circle and identifies nothing
else in the interior. -/
theorem exists_filledMappingTorus (φ : S.homeoGroup) (M : HomologyCylinder S)
    (hM : IsMappingCylinder φ M) :
    ∃ p : C(S.carrier × unitInterval, M.Closure), Function.Surjective p ∧
      (∀ x, p ((φ : S.carrier ≃ₜ S.carrier) x, 1) = p (x, 0)) ∧
      (∀ x ∈ S.boundary, ∀ s, p (x, s) = p (x, 0)) ∧
      ∀ x y : S.carrier, ∀ s t : unitInterval, x ∉ S.boundary → s ≠ 0 → s ≠ 1 →
        p (x, s) = p (y, t) → x = y ∧ s = t := by
  obtain ⟨q, hs, hq, hp, hm⟩ := hM
  refine ⟨M.toClosure.comp q, M.toClosure_surjective.comp hs, fun x => ?_, fun x hx s => ?_,
    fun x y s t hx h0 h1 h => ?_⟩
  · change M.toClosure (q _) = M.toClosure (q _)
    rw [← hp, ← hm]
    exact toClosure_plus_eq_minus M x
  · exact congrArg M.toClosure ((hq x x s 0).2 ⟨rfl, Or.inr hx⟩)
  · have hend : ∀ z, q (x, s) ≠ M.plus z ∧ q (x, s) ≠ M.minus z := fun z => by
      rw [hp, hm]
      exact ⟨fun e => ((hq _ _ _ _).1 e).2.elim h1 hx, fun e => ((hq _ _ _ _).1 e).2.elim h0 hx⟩
    rcases toClosure_eq_iff.1 h with e | ⟨z, ⟨e, -⟩ | ⟨-, e⟩⟩
    · exact ⟨((hq _ _ _ _).1 e).1, ((hq _ _ _ _).1 e).2.resolve_right hx⟩
    · exact absurd e (hend z).1
    · exact absurd e (hend z).2

/-- The closure of the trivial cylinder retracts onto the surface. -/
theorem exists_retraction_trivial (M : HomologyCylinder S) (hM : IsMappingCylinder 1 M) :
    ∃ r : C(M.Closure, S.carrier), r.comp (M.toClosure.comp M.plus) = ContinuousMap.id _ := by
  obtain ⟨r, hr⟩ := exists_projection_of_isMappingCylinder_one M hM
  refine ⟨⟨Quot.lift r ?_, continuous_quot_lift _ r.continuous⟩,
    ContinuousMap.ext fun x => (hr x).1⟩
  rintro a b ⟨x, rfl, rfl⟩
  exact (hr x).1.trans (hr x).2.symm

/-- The disc with the ball as cylinder: a closure of dimension three. -/
theorem exists_disc_example : ∃ (S : Surface.OneBoundary 0) (M : HomologyCylinder S),
    IsClosedManifold 3 M.Closure ∧ Nonempty M.Closure := by
  obtain ⟨S, M, -⟩ := Disc.exists_cylinder
  exact ⟨S, M, M.isClosedManifold_closure, ⟨M.toClosure (M.plus S.basepoint)⟩⟩

/-! ### The map on the first homology -/

/-- The bottom end induces the same map. -/
theorem closurePlus_eq_map_minus (M : HomologyCylinder S)
    (h : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier)) :
    M.closurePlus h = (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (M.toClosure.comp M.minus))).hom h := by
  rw [M.toClosure_comp_minus]
  rfl

/-- Every class of the closure comes from the surface. -/
theorem surjective_closurePlus (M : HomologyCylinder S) : Function.Surjective M.closurePlus :=
  M.closurePlus_surjective

/-- On `H[2]` the first homology of the closure is that of the surface. -/
theorem bijective_closurePlus (M : HomologyCylinder S) (h1 : M.InJohnsonTerm 2) :
    Function.Bijective M.closurePlus :=
  M.closurePlus_bijective h1

/-- On the trivial cylinder the retraction gives a left inverse. -/
theorem map_retraction_closurePlus (M : HomologyCylinder S) (hM : IsMappingCylinder 1 M) :
    ∃ r : C(M.Closure, S.carrier), ∀ h, (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom r)).hom (M.closurePlus h) = h := by
  obtain ⟨r, hr⟩ := exists_retraction_trivial M hM
  refine ⟨r, fun h => ?_⟩
  let F := ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ)))
  have e : F.map (TopCat.ofHom (M.toClosure.comp M.plus)) ≫ F.map (TopCat.ofHom r) = 𝟙 _ := by
    rw [← Functor.map_comp, ← TopCat.ofHom_comp, hr, TopCat.ofHom_id, CategoryTheory.Functor.map_id]
  exact congrArg (fun φ => ModuleCat.Hom.hom φ h) e

/-- The trivial cylinder is in every term of the Johnson filtration. -/
theorem inJohnsonTerm_of_trivial (M : HomologyCylinder S) (hM : IsMappingCylinder 1 M) (k : ℕ) :
    M.InJohnsonTerm k := by
  have h : M.piPlus = M.piMinus := by
    rw [piPlus_eq_piMinus_comp_piMap hM]
    refine MonoidHom.ext fun γ => congrArg M.piMinus ?_
    induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
    exact (S.loopMap_mk 1 γ).trans (congrArg _ (congrArg _ (Path.ext rfl)))
  simp only [InJohnsonTerm, h]

/-- An example of genus one in `H[2]` where the map is bijective and not zero. -/
theorem exists_nonzero_example : ∃ (S : Surface.OneBoundary 1) (M : HomologyCylinder S),
    M.InJohnsonTerm 2 ∧ Function.Bijective M.closurePlus ∧ ∃ h, M.closurePlus h ≠ 0 := by
  obtain ⟨S, f, hf⟩ := HoledTorus.exists_oneBoundary
  obtain ⟨M, hM⟩ := exists_isMappingCylinder (1 : S.homeoGroup)
  have h1 := inJohnsonTerm_of_trivial M hM 2
  obtain ⟨γ, hγ⟩ := hf (Multiplicative.ofAdd 1)
  refine ⟨S, M, h1, M.closurePlus_bijective h1, S.homologyClass γ, fun h0 => ?_⟩
  have hS : S.homologyClass γ = 0 := (M.closurePlus_bijective h1).1 (h0.trans (map_zero _).symm)
  have := Surface.IsOfType.pathConnectedSpace S.isOfType
  have h2 : f γ = 1 :=
    Abelianization.commutator_subset_ker f ((Hurewicz.loopClass_eq_zero_iff _ _ _).1 hS)
  exact absurd (congrArg Multiplicative.toAdd (hγ.symm.trans h2)) one_ne_zero

/-! ### The fundamental class -/

/-- The class exists and is unique. -/
theorem existsUnique_class (M : HomologyCylinder S) : ∃! w, M.IsClosureClass w :=
  M.existsUnique_isClosureClass

/-- A multiple of the class is a class only for the factor one. -/
theorem zsmul_class_iff (M : HomologyCylinder S)
    {w : (singularHomologyB ℤ 3).obj (TopCat.of M.Closure)} (hw : M.IsClosureClass w) (c : ℤ) :
    M.IsClosureClass (c • w) ↔ c = 1 := by
  refine ⟨fun hc => ?_, fun hc => by rwa [hc, one_zsmul]⟩
  have e := ((congrArg _ (map_zsmul _ c w)).trans (map_zsmul _ c _)).symm.trans hc
  have h0 := M.eq_zero_of_smul_map_fundamentalClass (c - 1) (by
    rw [sub_zsmul, one_zsmul, ← sub_eq_add_neg, sub_eq_zero]
    exact (congrArg (c • ·) hw.symm).trans e)
  omega

/-- Zero is never the class. -/
theorem not_isClosureClass_zero (M : HomologyCylinder S) : ¬ M.IsClosureClass 0 := by
  intro h
  have e := ((congrArg _ (map_zero _)).trans (map_zero _)).symm.trans h
  exact one_ne_zero (M.eq_zero_of_smul_map_fundamentalClass 1 ((one_zsmul _).trans e.symm))

/-- The class does not give the opposite orientation. -/
theorem exists_class_not_reversed (M : HomologyCylinder S) : ∃ w, M.IsClosureClass w ∧
    ¬ (relativeHomology.fromAbsolute ℤ univ (M.toClosure '' manifoldBoundary 3 M.carrier)
        (subset_univ _) 3).hom ((HomologicalComplex.homologyMap (singularChainMap ℤ
          (⟨fun x => ⟨x, mem_univ x⟩, by fun_prop⟩ : C(M.Closure, (univ : Set M.Closure)))) 3).hom
            w) =
      -(relativeHomology.map ℤ M.toClosure (subset_univ _) (subset_univ _) (mapsTo_univ _ _)
        (mapsTo_image _ _) 3).hom M.fundamentalClass := by
  obtain ⟨w, hw, -⟩ := M.existsUnique_isClosureClass
  refine ⟨w, hw, fun h => two_ne_zero (M.eq_zero_of_smul_map_fundamentalClass 2 ?_)⟩
  rw [IsClosureClass] at hw
  rw [hw] at h
  rw [two_zsmul]
  exact eq_neg_iff_add_eq_zero.1 h

/-- The class is that of the image of a fundamental chain of the cylinder. -/
theorem class_eq_image_of_chain (M : HomologyCylinder S) {μ : singularChain S.carrier 2}
    {z : singularChain M.carrier 3}
    (hz : singularChainBoundary M.carrier 3 z =
      singularChainPush 2 M.plus μ - singularChainPush 2 M.minus μ)
    (hzc : relChainClass (manifoldBoundary 3 M.carrier) 3 z = M.fundamentalClass)
    {w : (singularHomologyB ℤ 3).obj (TopCat.of M.Closure)} (hw : M.IsClosureClass w) :
    w = cycleClass ℤ (singularChainComplexB ℤ M.Closure) 3
      ((singularChainLinearEquivFinsupp ℤ M.Closure 3).symm
        (singularChainPush 3 M.toClosure z)) :=
  (M.cycleClass_eq_of_isClosureClass hz hzc hw).2

/-! ### Massey products -/

/-- Every homomorphism on the first homology of a path connected space is the pairing
with a class. -/
theorem exists_kronecker_eq {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (x : X)
    (ψ : (singularHomologyB ℤ 1).obj (TopCat.of X) →+ ℤ) :
    ∃ U, ∀ h, singularCohomologyB.kronecker ℤ X ℤ 1 U h = ψ h := by
  let L := Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) x
  refine ⟨(singularCohomologyOneEquivHom ℤ X ℤ x).symm (ψ.comp L),
    fun h => ?_⟩
  obtain ⟨γ, rfl⟩ := Hurewicz.loopClass_surjective (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) x h
  induction γ using Additive.rec with | ofMul γ =>
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  obtain ⟨φ, hφ⟩ := Submodule.Quotient.mk_surjective _
    ((singularCohomologyOneEquivHom ℤ X ℤ x).symm (ψ.comp L))
  have e := DFunLike.congr_fun ((singularCohomologyOneEquivHom ℤ X ℤ x).apply_symm_apply
    (ψ.comp L))
    (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))
  rw [← hφ, singularCohomologyOneEquivHom_mk] at e
  obtain ⟨z, hz, hk⟩ := singularCohomologyB.kronecker_mk_ofPath ℤ φ γ
  rw [← hφ]
  refine Eq.trans (congrArg _ ?_) (hk.trans e)
  apply (ModuleCat.mono_iff_injective ((singularChainComplexB ℤ X).homologyι 1)).1 inferInstance
  refine (Hurewicz.homologyι_loopClass_mk (R := ℤ) (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
    (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) γ).trans ?_
  have e3 := congrArg (fun f => f.hom z) ((singularChainComplexB ℤ X).homology_π_ι 1)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e3
  refine Eq.trans ?_ e3.symm
  rw [hz, show Hurewicz.pathSimplex γ = SingularSimplex.ofPath γ from
    Hurewicz.pathSimplex_eq_ofPath γ]
  rfl

/-- For no class the set is the kernel of the map into the closure. -/
theorem mem_masseySet_zero_iff (M : HomologyCylinder S)
    (u : Fin 0 → ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] ℤ))
    (a : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier)) :
    a ∈ M.masseySet u ↔ M.closurePlus a = 0 := by
  obtain ⟨w, hw, -⟩ := M.existsUnique_isClosureClass
  constructor
  · rintro ⟨U, m, w', -, hm, -, hc⟩
    rw [(MasseyProductSanity.isMasseyProduct_iff_of_lt_two (by norm_num) U m).1 hm] at hc
    exact CapProductSanity.isCapProduct_zero_left_iff.1 hc
  · intro ha
    exact ⟨0, 0, w, fun i => i.elim0,
      (MasseyProductSanity.isMasseyProduct_iff_of_lt_two (by norm_num) 0 0).2 rfl, hw,
      CapProductSanity.isCapProduct_zero_left_iff.2 ha⟩

/-- For one class the set is that kernel when the class vanishes on it, and empty otherwise. -/
theorem mem_masseySet_one_iff (M : HomologyCylinder S)
    (u : Fin 1 → ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] ℤ))
    (a : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier)) :
    a ∈ M.masseySet u ↔ M.closurePlus a = 0 ∧ ∀ h, M.closurePlus h = 0 → u 0 h = 0 := by
  constructor
  · rintro ⟨U, m, w, hU, hm, -, hc⟩
    rw [(MasseyProductSanity.isMasseyProduct_iff_of_lt_two (by norm_num) U m).1 hm] at hc
    exact ⟨CapProductSanity.isCapProduct_zero_left_iff.1 hc,
      fun h hh => by rw [← hU 0 h, hh, map_zero]⟩
  · rintro ⟨ha, hker⟩
    obtain ⟨w, hw, -⟩ := M.existsUnique_isClosureClass
    have := M.pathConnectedSpace_closure
    choose v hv using M.closurePlus_surjective
    have hu : ∀ x y, M.closurePlus x = y → u 0 x = u 0 (v y) := fun x y h => by
      rw [← sub_eq_zero, ← map_sub]
      exact hker _ (by rw [map_sub, hv, h, sub_self])
    obtain ⟨U, hU⟩ := exists_kronecker_eq (M.toClosure (M.plus S.basepoint))
      (AddMonoidHom.mk' (fun y => u 0 (v y)) fun y z =>
        ((hu (v y + v z) (y + z)
          ((map_add _ _ _).trans (congrArg₂ (· + ·) (hv y) (hv z)))).symm.trans (map_add _ _ _)))
    refine ⟨fun _ => U, 0, w, fun i h => ?_,
      (MasseyProductSanity.isMasseyProduct_iff_of_lt_two (by norm_num) _ 0).2 rfl, hw,
      CapProductSanity.isCapProduct_zero_left_iff.2 ha⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact (hU _).trans (hu h _ rfl).symm

/-- Two classes of degree one with the same values on the image of the surface agree. -/
theorem eq_of_kronecker_closurePlus_eq (M : HomologyCylinder S)
    {U V : singularCohomologyB ℤ M.Closure ℤ 1}
    (h : ∀ x, singularCohomologyB.kronecker ℤ M.Closure ℤ 1 U (M.closurePlus x) =
      singularCohomologyB.kronecker ℤ M.Closure ℤ 1 V (M.closurePlus x)) : U = V := by
  refine singularCohomologyB.kronecker_one_injective ℤ M.Closure ℤ (LinearMap.ext fun y => ?_)
  obtain ⟨x, rfl⟩ := M.closurePlus_surjective y
  exact h x

/-- For two classes on the first Johnson term the set has at most one element. -/
theorem masseySet_two_subsingleton (M : HomologyCylinder S) (h1 : M.InJohnsonTerm 2)
    (u : Fin 2 → ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] ℤ)) :
    (M.masseySet u).Subsingleton := by
  rintro a ⟨U, m, w, hU, hm, hw, hc⟩ b ⟨V, m', w', hV, hm', hw', hc'⟩
  obtain rfl : U = V := funext fun i =>
    eq_of_kronecker_closurePlus_eq M fun x => (hU i x).trans (hV i x).symm
  obtain rfl := M.existsUnique_isClosureClass.unique hw hw'
  rw [(MasseyProductSanity.isMasseyProduct_two_iff U m).1 hm] at hc
  rw [(MasseyProductSanity.isMasseyProduct_two_iff U m').1 hm'] at hc'
  exact (M.closurePlus_bijective h1).1 (CapProductSanity.eq_of_isCapProduct hc hc')

/-- A product of two classes with first class zero is zero. -/
theorem closurePlus_eq_zero_of_two (M : HomologyCylinder S)
    {u : Fin 2 → ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] ℤ)} (h0 : u 0 = 0)
    {a : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier)} (ha : a ∈ M.masseySet u) :
    M.closurePlus a = 0 := by
  obtain ⟨U, m, w, hU, hm, -, hc⟩ := ha
  have hU0 : U 0 = 0 := eq_of_kronecker_closurePlus_eq M fun x => by
    rw [hU, h0, map_zero]
    rfl
  rw [(MasseyProductSanity.isMasseyProduct_two_iff U m).1 hm, hU0, map_zero,
    LinearMap.zero_apply] at hc
  exact CapProductSanity.isCapProduct_zero_left_iff.1 hc

/-- The product of two classes is additive in the first. -/
theorem add_mem_masseySet_two (M : HomologyCylinder S)
    {u u' v : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] ℤ}
    {a b : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier)}
    (ha : a ∈ M.masseySet ![u, v]) (hb : b ∈ M.masseySet ![u', v]) :
    a + b ∈ M.masseySet ![u + u', v] := by
  obtain ⟨U, m, w, hU, hm, hw, hc⟩ := ha
  obtain ⟨V, m', w', hV, hm', hw', hc'⟩ := hb
  obtain rfl := M.existsUnique_isClosureClass.unique hw hw'
  have h1 : U 1 = V 1 := eq_of_kronecker_closurePlus_eq M fun x => (hU 1 x).trans (hV 1 x).symm
  refine ⟨![U 0 + V 0, U 1], m + m', w, Fin.forall_fin_two.2 ⟨fun h => ?_, fun h => hU 1 h⟩, ?_,
    hw, ?_⟩
  · simpa using congrArg₂ (· + ·) (hU 0 h) (hV 0 h)
  · rw [MasseyProductSanity.isMasseyProduct_two_iff] at hm hm' ⊢
    simp [hm, hm', h1]
  · rw [map_add]
    exact CapProductSanity.isCapProduct_add_left hc hc'

/-- Exchanging the two classes changes the sign. -/
theorem neg_mem_masseySet_two_swap (M : HomologyCylinder S)
    {u v : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] ℤ}
    {a : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier)} (ha : a ∈ M.masseySet ![u, v]) :
    -a ∈ M.masseySet ![v, u] := by
  obtain ⟨U, m, w, hU, hm, hw, hc⟩ := ha
  refine ⟨![U 1, U 0], -m, w, Fin.forall_fin_two.2 ⟨fun h => hU 1 h, fun h => hU 0 h⟩, ?_, hw, ?_⟩
  · rw [MasseyProductSanity.isMasseyProduct_two_iff] at hm ⊢
    rw [hm]
    simp [CupProductSanity.cup_anticomm_one (U 1) (U 0)]
  · obtain ⟨y, hy⟩ := (CapProductSanity.existsUnique_isCapProduct (-m) w).exists
    have h0 := CapProductSanity.isCapProduct_add_left hc hy
    rw [add_neg_cancel, CapProductSanity.isCapProduct_zero_left_iff] at h0
    rw [map_neg, show -M.closurePlus a = y from neg_eq_of_add_eq_zero_right h0]
    exact hy

/-- The order and the sign of two classes: with `U` and `V` the classes of `H¹(M̂; ℤ)` that
restrict to `u` and `v`, an element lies in `⟨u, v⟩` exactly when its image is the cap product of
`U ∪ V`, in this order, with the fundamental class. -/
theorem mem_masseySet_two_iff_cup (M : HomologyCylinder S)
    {u v : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] ℤ}
    {U V : singularCohomologyB ℤ M.Closure ℤ 1}
    (hU : ∀ h, singularCohomologyB.kronecker ℤ M.Closure ℤ 1 U (M.closurePlus h) = u h)
    (hV : ∀ h, singularCohomologyB.kronecker ℤ M.Closure ℤ 1 V (M.closurePlus h) = v h)
    {w : (singularHomologyB ℤ (1 + 2)).obj (TopCat.of M.Closure)} (hw : M.IsClosureClass w)
    (a : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier)) :
    a ∈ M.masseySet ![u, v] ↔
      IsCapProduct (p := 1) (q := 2) (cupProductB (LinearMap.mul ℤ ℤ) U V) w
        (M.closurePlus a) := by
  refine ⟨?_, fun hc => ⟨![U, V], _, w, Fin.forall_fin_two.2 ⟨fun h => hU h, fun h => hV h⟩,
    (MasseyProductSanity.isMasseyProduct_two_iff _ _).2 rfl, hw, hc⟩⟩
  rintro ⟨W, m, w', hW, hm, hw', hc⟩
  obtain rfl := M.existsUnique_isClosureClass.unique hw hw'
  obtain rfl : W 0 = U := eq_of_kronecker_closurePlus_eq M fun x => (hW 0 x).trans (hU x).symm
  obtain rfl : W 1 = V := eq_of_kronecker_closurePlus_eq M fun x => (hW 1 x).trans (hV x).symm
  rwa [(MasseyProductSanity.isMasseyProduct_two_iff W m).1 hm] at hc

/-- Zero classes of any number have zero in their product. -/
theorem zero_mem_masseySet_of_zero (M : HomologyCylinder S) (n : ℕ) :
    (0 : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier)) ∈
      M.masseySet (0 : Fin n → ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] ℤ)) := by
  obtain ⟨w, hw, -⟩ := M.existsUnique_isClosureClass
  refine ⟨0, 0, w, fun i h => by simp, ⟨0, fun i => ⟨0, rfl, rfl⟩, fun i j _ _ _ => ?_, 0, ?_, rfl⟩,
    hw, CapProductSanity.isCapProduct_zero_left_iff.2 (map_zero _)⟩
  · simp
  · simp

/-- Genus one: two zero classes have zero, and no other class, in their product. -/
theorem exists_masseySet_example : ∃ (S : Surface.OneBoundary 1) (M : HomologyCylinder S),
    M.masseySet (0 : Fin 2 → ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] ℤ)) =
      {0} ∧ ∃ h : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier), h ≠ 0 := by
  obtain ⟨S, M, h1, hb, h, hh⟩ := exists_nonzero_example
  refine ⟨S, M, eq_singleton_iff_unique_mem.2 ⟨zero_mem_masseySet_of_zero M 2, fun a ha =>
    (masseySet_two_subsingleton M h1 _) ha (zero_mem_masseySet_of_zero M 2)⟩, h, fun h0 => hh ?_⟩
  rw [h0, map_zero]

/-- If the first Johnson homomorphism takes `c` to the class of `[x, y]`, the intersection number
of an element of `⟨u, v⟩` with `c` is `u y * v x - u x * v y`. -/
theorem intersection_masseySet_two_johnson (M : HomologyCylinder S) (h1 : M.InJohnsonTerm 2)
    {ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))}
    (hω : S.IsIntersectionForm ω)
    {τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
      Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) 1)}
    (hτ : S.IsJohnsonHom 1 (M.nilpotentAut (1 + 2)) τ)
    {u v : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] ℤ}
    {a : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier)} (ha : a ∈ M.masseySet ![u, v])
    {c x y : FundamentalGroup S.carrier S.basepoint}
    (hc : (τ (S.homologyClass c)).toMul.1 = QuotientGroup.mk ⁅x, y⁆) :
    ω a (S.homologyClass c) = u (S.homologyClass y) * v (S.homologyClass x) -
      u (S.homologyClass x) * v (S.homologyClass y) :=
  M.intersection_masseySet_two h1 hω ((Surface.OneBoundary.isJohnsonHom_iff_pair
    (fun q => M.piMinus_nilpotentAut (1 + 2) q)
    (M.bijective_piPlus_piMinus S.nonempty_freeGroupBasis.some.repr.symm
      S.subsingleton_homology_two (1 + 1)).2.1).1 hτ) ha hc

/-- Genus one: for a cylinder in `H[3]` some three classes have a product with
elements, all of them non-zero, with intersection number one with one fixed class. -/
theorem exists_masseySet_ne_zero : ∃ (S : Surface.OneBoundary 1) (M : HomologyCylinder S)
    (ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier)))
    (u : Fin 3 → ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ] ℤ))
    (a c : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier)),
    M.InJohnsonTerm 3 ∧ S.IsIntersectionForm ω ∧ a ∈ M.masseySet u ∧ a ≠ 0 ∧ ω a c = 1 ∧
      (0 : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier)) ∉ M.masseySet u := by
  obtain ⟨S, M, ω, u, c, hM, hω, ⟨a, ha⟩, h⟩ := exists_masseySet_three_eq_one
  exact ⟨S, M, ω, u, a, c, hM, hω, ha, fun h0 => by simpa [h0] using h a ha, h a ha,
    fun hz => by simpa using h 0 hz⟩

end HomologyCylinder.ClosureTests

end
