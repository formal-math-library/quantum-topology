/-
Proof that the Johnson homomorphism is the Massey invariant of the closure.
-/
import Canon.Lemmas.Export.LocalDegreeAbsolute
import Canon.Lemmas.HomologyCylinder.JohnsonFiltration
import Canon.Lemmas.FurtherTheorems.TreeLevel.ClosureQuotient
import Canon.Lemmas.FurtherTheorems.TreeLevel.CycleImage
import Canon.Lemmas.FurtherTheorems.TreeLevel.MagnusLie
import Canon.Lemmas.FurtherTheorems.TreeLevel.Proofs.Coordinates
import Canon.FurtherTheorems.TreeLevel.Statements

/-!
# The Johnson homomorphism is the Massey invariant of the closure

## Main results

* `FurtherTheorems.TreeLevel.exists_johnsonHom_eq_masseyInvariant_proved`
-/

open AlgebraicTopology CategoryTheory TopManifold HomologyCylinder

namespace FurtherTheorems.TreeLevel

/-- The Hurewicz homomorphism is the homology class of loops. -/
theorem hurewicz_eq_loopClass {Z : Type} [TopologicalSpace Z] {z : Z} (y : FundamentalGroup Z z) :
    hurewicz z (.ofMul y) =
      Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) z (.ofMul y) :=
  loopHomologyClass_eq_loopClass _

variable {g : ℕ} {S : Surface.OneBoundary g} {k : ℕ} {N : HomologyCylinder S}

/-- The mapping cylinder of a mapping class in the term `k` of the Johnson filtration. -/
theorem inJohnsonTerm_of_isMappingCylinder {φ : S.homeoGroup} (hφ : S.InJohnsonTerm k φ)
    (hN : IsMappingCylinder φ N) : N.InJohnsonTerm (k + 1) := by
  refine QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun x => ?_)
  refine (congrArg QuotientGroup.mk
    (DFunLike.congr_fun (piPlus_eq_piMinus_comp_piMap hN) x)).trans ?_
  exact congrArg (QuotientGroup.map _ _ N.piMinus (Group.lowerCentralSeries_le_comap _ k))
    (DFunLike.congr_fun hφ (QuotientGroup.mk x))

/-- A mapping cylinder acts on the nilpotent quotients as the mapping class does. -/
theorem nilpotentAut_eq_of_isMappingCylinder
    {σ : MulAut (FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (k + 1))}
    {φ : S.homeoGroup} (hN : IsMappingCylinder φ N)
    (hσ : ∀ x, σ (QuotientGroup.mk x) =
      QuotientGroup.mk ((S.piMap (QuotientGroup.mk φ)).1 x)) : N.nilpotentAut (k + 2) = σ := by
  refine N.nilpotentAut_eq fun y => ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  refine (congrArg (QuotientGroup.map _ _ N.piMinus
    (Group.lowerCentralSeries_le_comap _ (k + 1))) (hσ x)).trans ?_
  exact (congrArg QuotientGroup.mk
    (DFunLike.congr_fun (piPlus_eq_piMinus_comp_piMap hN) x)).symm

/-- The classes on the closure dual to a free basis of the group of the surface. -/
theorem exists_dualClasses (h1 : N.InJohnsonTerm 2) {X : Type} [DecidableEq X]
    (b : FreeGroupBasis X (FundamentalGroup S.carrier S.basepoint)) :
    ∃ U : X → singularCohomologyB ℤ N.Closure ℤ 1, ∀ x y,
      singularCohomologyB.kronecker ℤ N.Closure ℤ 1 (U x)
        (N.closurePlus (S.homologyClass (b y))) = if y = x then 1 else 0 := by
  let e := LinearEquiv.ofBijective (S.basisClass b) (Surface.OneBoundary.basisClass_bijective b)
  choose U hU using fun x => (existsUnique_kronecker_closurePlus h1
    ((Finsupp.lapply x).comp e.symm.toLinearMap)).exists
  refine ⟨U, fun x y => (hU x _).trans ?_⟩
  rw [← Surface.OneBoundary.basisClass_single b y]
  exact (congrArg (fun v : X →₀ ℤ => v x) (e.symm_apply_apply (Finsupp.single y 1))).trans
    (by simp [Finsupp.single_apply])

/-- **Poincaré duality on the surface and the inclusion** identify the first homology of the surface
with the first cohomology of the closure. -/
theorem exists_dualEquiv (h1 : N.InJohnsonTerm 2)
    {ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier))}
    (hω : S.IsIntersectionForm ω) :
    ∃ D : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) ≃ₗ[ℤ]
        singularCohomologyB ℤ N.Closure ℤ 1,
      ∀ a h, singularCohomologyB.kronecker ℤ N.Closure ℤ 1 (D a) (N.closurePlus h) = ω h a := by
  choose D hD hD' using fun a => existsUnique_kronecker_closurePlus h1 (ω.flip a)
  have hω' := JohnsonMassey.bijective_flip_of_isIntersectionForm hω
  let L : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →ₗ[ℤ]
      singularCohomologyB ℤ N.Closure ℤ 1 :=
    { toFun := D
      map_add' := fun a a' => (hD' _ _ fun h => by
        rw [map_add, LinearMap.add_apply, hD, hD, map_add, LinearMap.add_apply]).symm
      map_smul' := fun n a => (hD' _ _ fun h => by
        rw [RingHom.id_apply, LinearMap.map_smul, LinearMap.smul_apply, hD, LinearMap.map_smul,
          LinearMap.smul_apply]).symm }
  refine ⟨LinearEquiv.ofBijective L ⟨fun a a' h => hω'.1 (LinearMap.ext fun c => ?_), fun u => ?_⟩,
    hD⟩
  · rw [← hD, ← hD]
    exact congrArg (fun v => singularCohomologyB.kronecker ℤ N.Closure ℤ 1 v (N.closurePlus c)) h
  · obtain ⟨a, ha⟩ := hω'.2 ((singularCohomologyB.kronecker ℤ N.Closure ℤ 1 u).comp N.closurePlus)
    exact ⟨a, (hD' a u fun h => (LinearMap.congr_fun ha h).symm).symm⟩

/-- The closure class is the fundamental class for an orientation of the closure. -/
theorem exists_isFundamentalClass {w : (singularHomologyB ℤ 3).obj (TopCat.of N.Closure)}
    (hw : N.IsClosureClass w) : ∃ o, Export.Manifold.IsFundamentalClass (n := 3) o w := by
  have e := fun y : N.Closure => relativeHomology.fromAbsolute_comp_map_id ℤ
    (Set.subset_univ (Set.univ : Set N.Closure)ᶜ) (Set.subset_univ ({y}ᶜ : Set N.Closure))
    (Set.mapsTo_univ _ _)
    (fun _ hz => Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 (Set.mem_univ y)) hz) 3
  have e' := fun y => congrArg (fun φ => φ.hom ((HomologicalComplex.homologyMap
    (singularChainMap ℤ (Export.intoUniv N.Closure)) 3).hom w)) (e y)
  refine ⟨⟨fun y => ⟨_, hw.span_restrict_eq_top y⟩, fun y => ⟨Set.univ, isOpen_univ,
    Set.mem_univ y, (Export.toAlong 3 N.Closure).hom w, fun y _ => ?_, fun y _ => e' y⟩⟩,
    fun _ => rfl⟩
  exact (congrArg (fun v => Submodule.span ℤ {v}) (e' y)).trans (hw.span_restrict_eq_top y)

/-- **The Johnson homomorphism is the Massey invariant of the closure.**

Route: the published proof compares the Johnson homomorphism with the Massey invariant through
Hopf's theorem and a diagram of Gysin maps, and writes the coefficients of the invariant as Massey
products (after Dwyer).  Departures: here the coefficients of both are compared with the same Massey
products, those of the Johnson homomorphism by the Leibniz rule on the cylinder and Poincaré duality
(`repr_johnson_eq_neg_sum`, `repr_johnson_eq_neg_kronecker`), those of the invariant by labels of
the edges of the closure (`isLowerCentralImage_of_repr_eq`); and the map from the group `π` of the
surface to the group of the closure is bijective modulo `π_n` by `bijective_map_closure`, as the
path transport of the cylinder with values in `π / π_n` descends to the closure.  The Magnus
expansion of an element of `π_n` starts with its Lie element by `component_magnusHom_eq`. -/
theorem exists_johnsonHom_eq_masseyInvariant_proved {g : ℕ} (S : Surface.OneBoundary g) {k : ℕ}
    (hk : 1 ≤ k) (N : HomologyCylinder S)
    (σ : MulAut (FundamentalGroup S.carrier S.basepoint ⧸
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (k + 1)))
    (hσ : (∃ φ : S.homeoGroup, S.InJohnsonTerm k φ ∧ IsMappingCylinder φ N ∧
        ∀ x, σ (QuotientGroup.mk x) = QuotientGroup.mk ((S.piMap (QuotientGroup.mk φ)).1 x)) ∨
      N.InJohnsonTerm (k + 1) ∧ σ = N.nilpotentAut (k + 2)) :
    ∃ (w : (singularHomologyB ℤ 3).obj (TopCat.of N.Closure))
      (D : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) ≃ₗ[ℤ]
        singularCohomologyB ℤ N.Closure ℤ 1)
      (τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
        Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k))
      (μ : singularCohomologyB ℤ N.Closure ℤ 1 →+
        Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k)),
      IsClosedManifold 3 N.Closure ∧ N.IsClosureClass w ∧ IsClosureDuality N D ∧
      S.IsJohnsonHom k σ⁻¹ τ ∧
      (∀ (x : N.Closure)
        (p : FundamentalGroup S.carrier S.basepoint →* FundamentalGroup N.Closure x),
        (∀ y, hurewicz x (.ofMul (p y)) = N.closurePlus (hurewicz S.basepoint (.ofMul y))) →
          IsMasseyInvariant p k w μ) ∧
      (∀ a, τ a = μ (D a)) ∧
      ∀ b : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup S.carrier S.basepoint),
        ∃ (u : Fin (2 * g) → singularCohomologyB ℤ N.Closure ℤ 1)
          (m : (Fin (k + 1) → Fin (2 * g)) → singularCohomologyB ℤ N.Closure ℤ 2),
          (∀ i j, singularCohomologyB.kronecker ℤ N.Closure ℤ 1 (u i)
            (N.closurePlus (hurewicz S.basepoint (.ofMul (b j)))) = if i = j then 1 else 0) ∧
          (∀ I m', IsMasseyProduct (fun r => u (I r)) m' ↔ m' = m I) ∧
          ∀ a f, (τ a).toMul.1 = QuotientGroup.mk f →
            GradedCompletion.component (FreeAlgebra.gradedPart ℤ (Fin (2 * g))) (k + 1)
                (FreeGroup.magnusHom (2 * g) (b.repr f)) =
              ∑ i, ∑ I : Fin (k + 1) → Fin (2 * g),
                (singularCohomologyB.kronecker ℤ N.Closure ℤ 1 (D a)
                    (N.closurePlus (hurewicz S.basepoint (.ofMul (b i)))) *
                  singularCohomologyB.kronecker ℤ N.Closure ℤ 3
                    (cupProductB (LinearMap.mul ℤ ℤ) (p := 1) (q := 2) (u i) (m I)) w) •
                  (List.ofFn fun r => FreeAlgebra.ι ℤ (I r)).prod := by
  have hN : N.InJohnsonTerm (k + 1) ∧ σ = N.nilpotentAut (k + 2) := by
    rcases hσ with ⟨φ, hφ, hN, hσ⟩ | h
    · exact ⟨inJohnsonTerm_of_isMappingCylinder hφ hN,
        (nilpotentAut_eq_of_isMappingCylinder hN hσ).symm⟩
    · exact h
  obtain ⟨hN, rfl⟩ := hN
  classical
  have h1 : N.InJohnsonTerm 2 := Group.map_lowerCentralQuotient_eq_of_le hk hN
  have := N.pathConnectedSpace_closure
  obtain ⟨w, hw, -⟩ := N.existsUnique_isClosureClass
  obtain ⟨ω, hω, -⟩ := S.exists_isIntersectionForm_bijective
  obtain ⟨b₀⟩ := S.nonempty_freeGroupBasis
  have hbij := fun k => N.bijective_piPlus_piMinus b₀.repr.symm S.subsingleton_homology_two k
  obtain ⟨τ, hτ⟩ := Surface.OneBoundary.exists_isJohnsonPair (hbij k).2.1 (hbij (k + 1)).2 hN.symm
  obtain ⟨D, hD⟩ := exists_dualEquiv h1 hω
  have hcl : ∀ y, hurewicz S.basepoint (.ofMul y) = S.homologyClass y := hurewicz_eq_loopClass
  have hcoef : ∀ {X : Type} (b : FreeGroupBasis X (FundamentalGroup S.carrier S.basepoint))
      {Φ : Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k) ≃+
        FreeLieAlgebra.gradedPart ℤ X (k + 1)} (a) (I : Fin (k + 1) → X),
      (FreeAlgebra.basisFreeMonoid ℤ X).repr (FreeLieAlgebra.toFreeAlgebra ℤ X (Φ (τ (-a))))
          (FreeMonoid.ofList (List.ofFn I)) =
        -(FreeAlgebra.basisFreeMonoid ℤ X).repr (FreeLieAlgebra.toFreeAlgebra ℤ X (Φ (τ a)))
          (FreeMonoid.ofList (List.ofFn I)) := fun b Φ a I => by
    rw [map_neg, map_neg, NegMemClass.coe_neg, map_neg, map_neg, Finsupp.neg_apply]
  refine ⟨w, D, τ.comp (-AddMonoidHom.id _),
    (τ.comp (-AddMonoidHom.id _)).comp D.symm.toLinearMap.toAddMonoidHom,
    N.isClosedManifold_closure, hw, ⟨ω, hω, hD⟩,
    (Surface.OneBoundary.isJohnsonHom_iff_pair (N.piPlus_nilpotentAut_inv (k + 2))
      (hbij (k + 1)).1.1).2 (hτ.swap hk), fun x p hp => ?_,
    fun a => congrArg (τ.comp (-AddMonoidHom.id _)) (D.symm_apply_apply a).symm, fun b => ?_⟩
  · have hp' : ∀ y, Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) x (.ofMul (p y)) =
        N.closurePlus (S.homologyClass y) := fun y => by
      rw [← hurewicz_eq_loopClass, hp, hcl]
    obtain ⟨Φ, hΦ, -⟩ := b₀.exists_isLieClassEquiv k
    obtain ⟨U, hU⟩ := exists_dualClasses h1 b₀
    choose m hm _ using fun I : Fin (k + 1) → Fin (2 * g) =>
      JohnsonMassey.existsUnique_isMasseyProduct hk hN fun r => U (I r)
    refine ⟨N.isClosedManifold_closure, inferInstance, exists_isFundamentalClass hw,
      b₀.isFreeGroup, hk, bijective_map_closure N hN hp', fun u => ?_⟩
    obtain ⟨α, hα⟩ := Submodule.Quotient.mk_surjective _ u
    obtain ⟨c, hc⟩ := (ModuleCat.epi_iff_surjective _).1
      (inferInstance : Epi ((singularChainComplexB ℤ N.Closure).homologyπ 3)) w
    refine ⟨_, ⟨α, c, hα, hc, rfl⟩, isLowerCentralImage_of_repr_eq b₀ hk
      (bijective_map_closure N hN hp') hΦ (fun i j => by rw [hp', hU]) hm ⟨α, c, hα, hc, rfl⟩
      fun I => (hcoef b₀ (D.symm u) I).trans ?_⟩
    rw [repr_johnson_eq_neg_kronecker b₀ h1 hω hk hτ hΦ hU (hm I) hw (u := u)
      fun h => by rw [← hD (D.symm u) h, D.apply_symm_apply], neg_neg]
  · obtain ⟨Φ, hΦ, -⟩ := b.exists_isLieClassEquiv k
    obtain ⟨U, hU⟩ := exists_dualClasses h1 b
    choose m hm hm' using fun I : Fin (k + 1) → Fin (2 * g) =>
      JohnsonMassey.existsUnique_isMasseyProduct hk hN fun r => U (I r)
    refine ⟨U, m, fun i j => by rw [hcl, hU]; exact if_congr eq_comm rfl rfl,
      fun I m' => ⟨hm' I m', fun h => h ▸ hm I⟩, fun a f hf => ?_⟩
    rw [component_magnusHom_eq hΦ hf, JohnsonMassey.eq_sum_repr_smul_prod
      (FreeLieAlgebra.toFreeAlgebra_mem_gradedPart (Φ _).2), Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← Finset.sum_smul]
    refine congrArg (· • _) ((hcoef b a I).trans ?_)
    rw [repr_johnson_eq_neg_sum b h1 hω hk hτ hΦ hU (hm I) hw a, neg_neg]
    exact Finset.sum_congr rfl fun i _ => by rw [hcl, hD]

end FurtherTheorems.TreeLevel
