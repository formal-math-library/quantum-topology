/-
Infinitesimal translations of a thickened torsor by functions with values in the Lie algebra.
-/
import Canon.ClassicalLanglands.TorsorBundle
import Canon.Lemmas.ClassicalLanglands.BunG.Automorphism.AdjointSection
import Canon.Lemmas.ClassicalLanglands.BunG.Automorphism.DualNumbers
import Canon.Lemmas.ClassicalLanglands.BunG.Automorphism.Translation
import Canon.Lemmas.AffineGroup.TorsorLifting.AdjointRows

/-!
# Infinitesimal points on a trivial thickening of a torsor

Let `E` be a torsor under `G = Spec H` and `T` a torsor whose total space is `E × Spec k[ε]`
compatibly with the actions.  A point of `G` on `T` that is `1` on `E` is `1 + ε z` for a unique
function `z` on `E` with values in `Lie G`, and it is covariant for conjugation exactly when `z`
is a section of the adjoint bundle.

## Main definitions

* `ClassicalLanglands.IsTrivialThickening`: the hypothesis on `T`.
* `ClassicalLanglands.liePoint`: the point `1 + ε z`.

## Main results

* `ClassicalLanglands.liePoint_add`
* `ClassicalLanglands.IsTrivialThickening.covariant_liePoint_iff`
* `ClassicalLanglands.IsTrivialThickening.existsUnique_liePoint`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct
open WithConv HopfAlgebra
open scoped MonObj

namespace ClassicalLanglands

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

variable {X : Over (Spec (CommRingCat.of k))} (E : SchemeTorsor ((Spec (CommRingCat.of H)).asOver
    (Spec (CommRingCat.of k))) X)

/-- The functions on the total space as its global functions. -/
def totalFunctions : totalSections X.hom E.proj.left ⊤ →ₐ[k] globalFunctions E.tot :=
  SchemeTorsor.functionsMap (P := E) (𝟙 E.tot)

/-- Pullback of functions on the total space along a map. -/
theorem globalMap_totalFunctions {T : Over (Spec (CommRingCat.of k))} (g : T ⟶ E.tot)
    (a : totalSections X.hom E.proj.left ⊤) :
    globalMap g (totalFunctions E a) = SchemeTorsor.functionsMap g a :=
  overMap_overMap (hg := (Category.id_comp _).trans (Over.w E.proj)) (Category.comp_id g.left) a

/-- The functions on the total space are its global functions. -/
theorem bijective_totalFunctions : Function.Bijective (totalFunctions E) := by
  have hid : (𝟙 E.tot.left) ≫ (𝟙 E.tot.left) = 𝟙 E.tot.left := Category.id_comp _
  refine Function.bijective_iff_has_inverse.2 ⟨overMap (z := E.tot.hom)
    (z' := E.proj.left ≫ X.hom) (W := ⊤) (W' := E.proj.left ⁻¹ᵁ ⊤) (𝟙 E.tot.left)
    (by rw [Category.id_comp, Over.w E.proj]) le_top, fun a ↦ ?_, fun a ↦ ?_⟩
  · exact (overMap_overMap (hg := (Category.id_comp _).trans (Over.w E.proj))
      (hg' := (Category.id_comp _).trans (Over.w E.proj).symm)
      (hg'' := Category.id_comp _) (e'' := le_rfl) hid a).trans (overMap_id a)
  · exact (overMap_overMap (hg := (Category.id_comp _).trans (Over.w E.proj).symm)
      (hg' := (Category.id_comp _).trans (Over.w E.proj))
      (hg'' := Category.id_comp _) (e'' := le_rfl) hid a).trans (overMap_id a)

/-- The identification of the two products `E × G` is over `k`. -/
theorem congrHom_comp_hom :
    (Limits.pullback.congrHom (Over.w E.proj)
        (rfl : Spec.map (CommRingCat.ofHom (algebraMap k H)) = _)).hom ≫
            (E.tot ⊗ ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))).hom =
      Limits.pullback.fst (E.proj.left ≫ X.hom) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ≫
        E.proj.left ≫ X.hom :=
  (Limits.pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((Category.id_comp _).trans (Over.w E.proj).symm)))

/-- The functions on `E × G` in the form used for associated bundles. -/
def productComparison :
    globalFunctions (E.tot ⊗ ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) →ₐ[k]
        productSections (H := H) X.hom E.proj.left ⊤ :=
  overMap (Limits.pullback.congrHom (Over.w E.proj) rfl).hom (congrHom_comp_hom E) le_top

/-- The comparison loses nothing. -/
theorem injective_productComparison : Function.Injective (productComparison E) := by
  refine Function.LeftInverse.injective (g := overMap
    (Limits.pullback.congrHom (Over.w E.proj) rfl).inv (W' := ⊤) ?_ le_top) fun a ↦ ?_
  · exact (Iso.inv_comp_eq _).2 (congrHom_comp_hom E).symm
  · exact (overMap_overMap (hg'' := Category.id_comp _) (e'' := le_rfl)
      (Limits.pullback.congrHom (Over.w E.proj) rfl).inv_hom_id a).trans (overMap_id a)

/-- The comparison and the projection. -/
theorem productComparison_fst (a : totalSections X.hom E.proj.left ⊤) :
    productComparison E (globalMap (fst E.tot ((Spec (CommRingCat.of H)).asOver (Spec
        (CommRingCat.of k)))) (totalFunctions E a)) =
      projMap (H := H) X.hom E.proj.left ⊤ a := by
  rw [globalMap_totalFunctions]
  exact overMap_overMap ((Limits.pullback.lift_fst _ _ _).trans (Category.comp_id _)) a

/-- The comparison and the action. -/
theorem productComparison_act (a : totalSections X.hom E.proj.left ⊤) :
    productComparison E (globalMap E.act (totalFunctions E a)) =
      actMap X.hom E.proj.left E.schemeAct E.schemeAct_proj ⊤ a := by
  rw [globalMap_totalFunctions]
  exact overMap_overMap rfl a

/-- The comparison and the group coordinate. -/
theorem productComparison_snd (x : H) :
    productComparison E (globalMap (snd E.tot ((Spec (CommRingCat.of H)).asOver (Spec
        (CommRingCat.of k)))) (toSpecSections H x)) =
      groupMap X.hom E.proj.left ⊤ x := by
  refine (congrArg (productComparison E) ?_).trans
    (overMap_overMap (hg := Limits.pullback.condition.symm) (e := le_top)
      (hg'' := Limits.pullback.condition.symm)
      ((Limits.pullback.lift_snd _ _ _).trans (Category.comp_id _)) (toSpecSections H x))
  rfl

variable [Algebra.FiniteType k H] {Y : Over (Spec (CommRingCat.of k))} {T :
    SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}

/-- `T` is the trivial thickening `E × Spec k[ε]`, by the equivariant map `ρ` and the invariant map
`τ`, with closed fibre `i`. -/
structure IsTrivialThickening (ρ : T.tot ⟶ E.tot) (τ : T.tot ⟶ squareZeroBase k k)
    (i : E.tot ⟶ T.tot) : Prop where
  /-- The retraction is equivariant. -/
  act_retraction : T.act ≫ ρ = lift (fst _ _ ≫ ρ) (snd _ _) ≫ E.act
  /-- The parameter is invariant. -/
  act_parameter : T.act ≫ τ = fst _ _ ≫ τ
  /-- The total space is the product. -/
  isIso_lift : IsIso (lift ρ τ)
  /-- The closed fibre is a section of the retraction. -/
  incl_retraction : i ≫ ρ = 𝟙 E.tot
  /-- The parameter vanishes on the closed fibre. -/
  epsilon_incl : globalMap i (epsilonFunction τ) = 0

variable {E}

/-- The form of a function with values in the Lie algebra has the Leibniz rule at the unit. -/
theorem sectionForm_mul {A : Type*} [AddCommGroup A] [Module k A]
    (z : A ⊗[k] adjointComodule k H) (a b : H) :
    sectionForm z (a * b) = Coalgebra.counit (R := k) a • sectionForm z b +
      Coalgebra.counit (R := k) b • sectionForm z a :=
  SchemeTorsor.evalTensor_mul (TensorProduct.comm k A (PointDerivation k H) z) a b

/-- The algebra map `f ↦ f(1) + ε z(f)` of a function `z` with values in the Lie algebra. -/
def liePointHom (ρ : T.tot ⟶ E.tot) (τ : T.tot ⟶ squareZeroBase k k)
    (z : totalSections X.hom E.proj.left ⊤ ⊗[k] adjointComodule k H) :
    H →ₐ[k] globalFunctions T.tot :=
  AlgHom.ofLinearMap
    (Algebra.linearMap k _ ∘ₗ Coalgebra.counit + LinearMap.mulLeft k (epsilonFunction τ) ∘ₗ
      (SchemeTorsor.functionsMap ρ).toLinearMap ∘ₗ sectionForm z)
    (by
      have h := sectionForm_mul z 1 1
      simp only [mul_one, Bialgebra.counit_one, one_smul] at h
      simp [Bialgebra.counit_one, left_eq_add.mp h])
    (fun a b ↦ by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, Algebra.linearMap_apply,
        LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, sectionForm_mul z a b,
        map_add, map_smul, Bialgebra.counit_mul, map_mul, mul_add]
      simp only [Algebra.smul_def]
      linear_combination (-(SchemeTorsor.functionsMap ρ (sectionForm z a) *
        SchemeTorsor.functionsMap ρ (sectionForm z b))) * epsilonFunction_mul_self τ)

/-- The values of the point of `z`. -/
theorem liePointHom_apply (ρ : T.tot ⟶ E.tot) (τ : T.tot ⟶ squareZeroBase k k)
    (z : totalSections X.hom E.proj.left ⊤ ⊗[k] adjointComodule k H) (x : H) :
    liePointHom ρ τ z x = algebraMap k _ (Coalgebra.counit x) +
      epsilonFunction τ * SchemeTorsor.functionsMap ρ (sectionForm z x) :=
  rfl

/-- The point `1 + ε z`. -/
def liePoint (ρ : T.tot ⟶ E.tot) (τ : T.tot ⟶ squareZeroBase k k)
    (z : totalSections X.hom E.proj.left ⊤ ⊗[k] adjointComodule k H) :
        T.tot ⟶ ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) :=
  globalPointsEquiv T.tot (toConv (liePointHom ρ τ z))

/-- The infinitesimal translation of a section is the point of its function. -/
theorem infinitesimalTranslation_eq_liePoint (ρ : T.tot ⟶ E.tot)
    (τ : T.tot ⟶ squareZeroBase k k) (s : Γ(E.adjointBundle, ⊤))
    (hε : epsilonFunction τ * epsilonFunction τ = 0) :
    SchemeTorsor.infinitesimalTranslation ρ (epsilonFunction τ) hε s =
      liePoint ρ τ (E.sectionFunction s) := by
  refine Over.OverMorphism.ext ?_
  refine congrArg (fun φ : H →ₐ[k] globalFunctions T.tot ↦
    T.tot.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ.toRingHom)) (AlgHom.ext fun x ↦ ?_)
  exact congrArg (algebraMap k _ (Coalgebra.counit x) + epsilonFunction τ * ·)
    (LinearMap.congr_fun (sectionForm_rTensor (SchemeTorsor.functionsMap ρ).toLinearMap
      (E.sectionFunction s)) x)

/-- The point of a sum is the product of the points. -/
theorem liePoint_add (ρ : T.tot ⟶ E.tot) (τ : T.tot ⟶ squareZeroBase k k)
    (z z' : totalSections X.hom E.proj.left ⊤ ⊗[k] adjointComodule k H) :
    liePoint ρ τ (z + z') = liePoint ρ τ z * liePoint ρ τ z' := by
  simp only [liePoint, ← map_mul]
  refine congrArg _ (WithConv.ofConv_injective (AlgHom.ext fun x ↦ ?_))
  rw [AlgHom.convMul_apply]
  let L₁ : H ⊗[k] H →ₗ[k] H :=
    (TensorProduct.rid k H).toLinearMap ∘ₗ (Coalgebra.counit (R := k)).lTensor H
  let L₂ : H ⊗[k] H →ₗ[k] H :=
    (TensorProduct.lid k H).toLinearMap ∘ₗ (Coalgebra.counit (R := k)).rTensor H
  have key : ∀ w : H ⊗[k] H, Algebra.TensorProduct.lift (liePointHom ρ τ z) (liePointHom ρ τ z')
      (fun _ _ ↦ Commute.all _ _) w = algebraMap k _ (Coalgebra.counit (L₂ w)) +
        epsilonFunction τ * (SchemeTorsor.functionsMap ρ (sectionForm z (L₁ w)) +
          SchemeTorsor.functionsMap ρ (sectionForm z' (L₂ w))) := by
    intro w
    induction w with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy', mul_add]; abel
    | tmul a b =>
      have hL₁ : L₁ (a ⊗ₜ b) = Coalgebra.counit (R := k) b • a := by simp [L₁]
      have hL₂ : L₂ (a ⊗ₜ b) = Coalgebra.counit (R := k) a • b := by simp [L₂]
      rw [Algebra.TensorProduct.lift_tmul, liePointHom_apply, liePointHom_apply, hL₁, hL₂]
      simp only [map_smul]
      simp only [smul_eq_mul, map_mul, Algebra.smul_def]
      linear_combination (SchemeTorsor.functionsMap ρ (sectionForm z a) *
        SchemeTorsor.functionsMap ρ (sectionForm z' b)) * epsilonFunction_mul_self τ
  refine Eq.trans ?_ (key _).symm
  rw [show L₁ (Coalgebra.comul x) = x by simp [L₁], show L₂ (Coalgebra.comul x) = x by simp [L₂],
    liePointHom_apply, map_add, LinearMap.add_apply, map_add]

namespace IsTrivialThickening

variable {ρ : T.tot ⟶ E.tot} {τ : T.tot ⟶ squareZeroBase k k} {i : E.tot ⟶ T.tot}
  (h : IsTrivialThickening E ρ τ i)
include h

/-- The point of `z` is the unit on the closed fibre. -/
theorem comp_liePoint (z : totalSections X.hom E.proj.left ⊤ ⊗[k] adjointComodule k H) :
    i ≫ liePoint ρ τ z = 1 := by
  rw [liePoint, comp_globalPointsEquiv, ← map_one (globalPointsEquiv (H := H) E.tot)]
  refine congrArg _ (WithConv.ofConv_injective (AlgHom.ext fun x ↦ ?_))
  simp [liePointHom_apply, h.epsilon_incl]

omit [Algebra.FiniteType k H] in
/-- The product of `T` and `G` is the thickening of that of `E` and `G`. -/
theorem isIso_lift_prod :
    IsIso (lift (lift (fst T.tot ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) ≫
        ρ) (snd T.tot ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))) (fst T.tot
            ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) ≫ τ)) := by
  have := h.isIso_lift
  refine ⟨lift (lift (fst _ _ ≫ fst E.tot ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of
      k)))) (snd _ _) ≫ CategoryTheory.inv (lift ρ τ))
    (fst _ _ ≫ snd E.tot ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))), ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · simp only [comp_lift, lift_fst, Category.id_comp]
      rw [← Category.assoc, comp_lift, lift_fst_assoc, lift_fst, lift_snd,
        show lift (fst T.tot ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) ≫
            ρ) (fst T.tot ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) ≫ τ) =
                fst T.tot ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) ≫
                    lift ρ τ from
          (comp_lift _ _ _).symm]
      simp
    · simp
  · apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, lift_fst, lift_fst_assoc, Category.id_comp]
        rw [show CategoryTheory.inv (lift ρ τ) ≫ ρ = fst _ _ by simp [IsIso.inv_comp_eq], lift_fst]
      · simp
    · simp only [Category.assoc, lift_snd, lift_fst_assoc, Category.id_comp]
      rw [show CategoryTheory.inv (lift ρ τ) ≫ τ = snd _ _ by simp [IsIso.inv_comp_eq], lift_snd]

variable [CompactSpace E.tot.left] [QuasiSeparatedSpace E.tot.left]

omit [Algebra.FiniteType k H] in
/-- Multiplying the pullback of a function by `ε` loses nothing. -/
theorem eq_of_mul_functionsMap_eq {a b : totalSections X.hom E.proj.left ⊤}
    (hab : epsilonFunction τ * SchemeTorsor.functionsMap ρ a =
      epsilonFunction τ * SchemeTorsor.functionsMap ρ b) : a = b := by
  have := h.isIso_lift
  exact (bijective_totalFunctions E).1 (eq_of_epsilonFunction_mul_eq ρ τ
    (by rwa [globalMap_totalFunctions, globalMap_totalFunctions]))

omit [Algebra.FiniteType k H] in
/-- An algebra map that is the counit on the closed fibre is `f ↦ f(1) + ε δ(f)` for a pointed
derivation `δ`. -/
theorem exists_pointedDerivation (g : WithConv (H →ₐ[k] globalFunctions T.tot))
    (hγ : ∀ x, globalMap i (g.ofConv x) = algebraMap k _ (Coalgebra.counit x)) :
    ∃ δ : H →ₗ[k] totalSections X.hom E.proj.left ⊤,
      RightComodule.IsAlgebraCoaction.IsPointedDerivation δ ∧
        ∀ x, g.ofConv x = algebraMap k _ (Coalgebra.counit x) +
          epsilonFunction τ * SchemeTorsor.functionsMap ρ (δ x) := by
  have := h.isIso_lift
  have hi : ∀ x, globalMap i (g.ofConv x) = algebraMap k _ (Coalgebra.counit x) := fun x ↦ by
    exact hγ x
  have hiρ : ∀ a, globalMap i (globalMap ρ a) = a := fun a ↦ by
    rw [← globalMap_comp, h.incl_retraction, globalMap_id]
  choose p hp using fun x ↦ (bijective_dualNumberExpansion ρ τ).2 (g.ofConv x)
  have hp₁ : ∀ x, (p x).1 = algebraMap k _ (Coalgebra.counit x) := fun x ↦ by
    have := hi x
    rwa [← hp, dualNumberExpansion, map_add, map_mul, h.epsilon_incl, zero_mul, add_zero,
      hiρ] at this
  let ψ := LinearEquiv.ofBijective (totalFunctions E).toLinearMap (bijective_totalFunctions E)
  have hval : ∀ x, g.ofConv x = algebraMap k _ (Coalgebra.counit x) +
      epsilonFunction τ * SchemeTorsor.functionsMap ρ (ψ.symm (p x).2) := fun x ↦ by
    rw [← hp x, dualNumberExpansion, hp₁, AlgHom.commutes, ← globalMap_totalFunctions]
    exact congrArg _ (congrArg _ (congrArg _ (ψ.apply_symm_apply _).symm))
  have huniq : ∀ {a b : totalSections X.hom E.proj.left ⊤},
      epsilonFunction τ * SchemeTorsor.functionsMap ρ a =
        epsilonFunction τ * SchemeTorsor.functionsMap ρ b → a = b := h.eq_of_mul_functionsMap_eq
  let δ : H →ₗ[k] totalSections X.hom E.proj.left ⊤ :=
    { toFun := fun x ↦ ψ.symm (p x).2
      map_add' := fun x y ↦ huniq (by
        have := hval (x + y)
        rw [map_add, hval, hval] at this
        simp only [map_add] at this
        rw [map_add]
        linear_combination -this)
      map_smul' := fun c x ↦ huniq (by
        have := hval (c • x)
        rw [map_smul, hval, map_smul] at this
        simp only [smul_eq_mul, map_mul, Algebra.smul_def] at this
        simp only [RingHom.id_apply, map_smul]
        simp only [Algebra.smul_def]
        linear_combination -this) }
  have hδ : RightComodule.IsAlgebraCoaction.IsPointedDerivation δ := fun x y ↦ huniq (by
    have := hval (x * y)
    rw [map_mul, hval, hval, Bialgebra.counit_mul, map_mul] at this
    simp only [δ, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul]
    simp only [Algebra.smul_def]
    linear_combination -this + (SchemeTorsor.functionsMap ρ (ψ.symm (p x).2) *
      SchemeTorsor.functionsMap ρ (ψ.symm (p y).2)) * epsilonFunction_mul_self τ)
  exact ⟨δ, hδ, hval⟩

/-- A point that is the unit on the closed fibre is the point of exactly one function with values
in the Lie algebra. -/
theorem existsUnique_liePoint (γ : T.tot ⟶ ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of
    k)))) (hγ : i ≫ γ = 1) :
    ∃! z, liePoint ρ τ z = γ := by
  classical
  obtain ⟨g, rfl⟩ := (globalPointsEquiv (H := H) T.tot).surjective γ
  rw [comp_globalPointsEquiv, ← map_one (globalPointsEquiv (H := H) E.tot)] at hγ
  obtain ⟨δ, hδ, hval⟩ := h.exists_pointedDerivation g fun x ↦ by
    have := congrArg (fun u : WithConv (H →ₐ[k] globalFunctions E.tot) ↦ u.ofConv x)
      ((globalPointsEquiv (H := H) E.tot).injective hγ)
    simpa using this
  let b := Module.finBasis k (PointDerivation k H)
  obtain ⟨v, hv, -⟩ := RightComodule.exists_formOfRow_eq b hδ
  have hz : sectionForm (∑ j, v j ⊗ₜ[k] (b j : adjointComodule k H)) = δ := by
    refine LinearMap.ext fun x ↦ ?_
    rw [map_sum, LinearMap.sum_apply, ← hv, RightComodule.formOfRow_apply]
    rfl
  refine ⟨∑ j, v j ⊗ₜ[k] (b j : adjointComodule k H), ?_, fun z' hz' ↦ ?_⟩
  · refine congrArg (globalPointsEquiv (H := H) T.tot)
      (WithConv.ofConv_injective (AlgHom.ext fun x ↦ ?_))
    rw [ofConv_toConv, liePointHom_apply, hz, hval]
  · refine sectionForm_injective ?_
    rw [hz]
    refine LinearMap.ext fun x ↦ h.eq_of_mul_functionsMap_eq ?_
    have := congrArg (fun u : WithConv (H →ₐ[k] globalFunctions T.tot) ↦ u.ofConv x)
      ((globalPointsEquiv (H := H) T.tot).injective hz')
    simp only [liePointHom_apply] at this
    rw [hval] at this
    exact add_left_cancel this

variable [CompactSpace (E.tot ⊗ ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))).left]
    [QuasiSeparatedSpace (E.tot ⊗ ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of
        k)))).left]

omit [CompactSpace E.tot.left] [QuasiSeparatedSpace E.tot.left] in
/-- The point of `z` is covariant for conjugation exactly when `z` is a section of the adjoint
bundle. -/
theorem covariant_liePoint_iff (z : totalSections X.hom E.proj.left ⊤ ⊗[k] adjointComodule k H) :
    fst T.tot ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) ≫ liePoint ρ τ z =
        snd T.tot ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) * (T.act ≫
            liePoint ρ τ z) * (snd T.tot ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of
                k))))⁻¹ ↔
      z ∈ equivariantSections X.hom E.proj.left E.schemeAct E.schemeAct_proj
        (adjointComodule k H) ⊤ := by
  set π₁ := lift (fst T.tot ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) ≫
      ρ) (snd T.tot ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
  set ε' := epsilonFunction (fst T.tot ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))
      ≫ τ)
  set J := (globalMap (snd T.tot ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))).comp
      (toSpecSections (k := k) H)
  set gA := (globalMap T.act).comp (liePointHom ρ τ z)
  set δ := sectionForm z
  have hε₁ : globalMap (fst T.tot ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
      (epsilonFunction τ) = ε' := globalMap_epsilonFunction _ _
  have hε₂ : globalMap T.act (epsilonFunction τ) = ε' := by
    rw [globalMap_epsilonFunction, h.act_parameter]
  have hfst : ∀ a, globalMap (fst T.tot ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of
      k)))) (SchemeTorsor.functionsMap ρ a) =
      globalMap π₁ (globalMap (fst E.tot ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of
          k)))) (totalFunctions E a)) := fun a ↦ by
    rw [← globalMap_totalFunctions, ← globalMap_comp, ← globalMap_comp, lift_fst]
  have hact : ∀ a, globalMap T.act (SchemeTorsor.functionsMap ρ a) =
      globalMap π₁ (globalMap E.act (totalFunctions E a)) := fun a ↦ by
    rw [← globalMap_totalFunctions, ← globalMap_comp, ← globalMap_comp, h.act_retraction]
  have hsnd : ∀ x, J x = globalMap π₁ (globalMap (snd E.tot ((Spec (CommRingCat.of H)).asOver (Spec
      (CommRingCat.of k)))) (toSpecSections H x)) := fun x ↦ by
    refine Eq.trans ?_ (globalMap_comp π₁ (snd E.tot ((Spec (CommRingCat.of H)).asOver (Spec
        (CommRingCat.of k)))) (toSpecSections H x))
    rw [lift_snd]
    rfl
  -- The right-hand side is the composite with conjugation.
  have hR : snd T.tot ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) * (T.act ≫
      liePoint ρ τ z) * (snd T.tot ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))⁻¹ =
      globalPointsEquiv _ (toConv ((Algebra.TensorProduct.lift gA J fun _ _ ↦ Commute.all _ _).comp
        (conjugationAlgHom k H))) := by
    have hl : (Algebra.TensorProduct.lift gA J fun _ _ ↦ Commute.all _ _).comp
        (Algebra.TensorProduct.includeLeft (R := k)) = gA := AlgHom.ext fun x ↦ by simp
    have hr : (Algebra.TensorProduct.lift gA J fun _ _ ↦ Commute.all _ _).comp
        (Algebra.TensorProduct.includeRight (R := k)) = J := AlgHom.ext fun x ↦ by simp
    have e := congrArg Units.val (comp_conjugationAlgHom
      (Algebra.TensorProduct.lift gA J fun _ _ ↦ Commute.all _ _))
    rw [hl, hr, Points.val_ofAlgHom] at e
    have hJ : globalPointsEquiv (H := H) _ (toConv J) =
        snd T.tot ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) := by
      rw [← comp_globalPointsEquiv (snd T.tot ((Spec (CommRingCat.of H)).asOver (Spec
          (CommRingCat.of k)))) (toConv (toSpecSections H)),
        globalPointsEquiv_toSpecSections, Category.comp_id]
    have hA : globalPointsEquiv (H := H) _ (toConv gA) = T.act ≫ liePoint ρ τ z :=
      (comp_globalPointsEquiv _ _).symm
    rw [e, Units.val_mul, Units.val_mul, map_mul, map_mul, Points.val_ofAlgHom,
      Points.val_ofAlgHom, hJ, hA]
    refine congrArg _ ?_
    refine (eq_inv_of_mul_eq_one_left ?_).symm
    rw [← hJ, ← map_mul, ← Points.val_ofAlgHom, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      map_one]
  have hL : fst T.tot ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) ≫
      liePoint ρ τ z =
      globalPointsEquiv _ (toConv ((globalMap (fst T.tot ((Spec (CommRingCat.of H)).asOver (Spec
          (CommRingCat.of k))))).comp (liePointHom ρ τ z))) :=
    comp_globalPointsEquiv _ _
  let L : H ⊗[k] H →ₗ[k] globalFunctions (E.tot ⊗ ((Spec (CommRingCat.of H)).asOver (Spec
      (CommRingCat.of k)))) :=
    LinearMap.mul' k _ ∘ₗ TensorProduct.map
      ((globalMap E.act).toLinearMap ∘ₗ (totalFunctions E).toLinearMap ∘ₗ δ)
      ((globalMap (snd E.tot ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of
          k))))).toLinearMap ∘ₗ (toSpecSections H).toLinearMap)
  have hΦ : ∀ w : H ⊗[k] H, Algebra.TensorProduct.lift gA J (fun _ _ ↦ Commute.all _ _) w =
      J (TensorProduct.lid k H ((Coalgebra.counit (R := k)).rTensor H w)) +
        ε' * globalMap π₁ (L w) := fun w ↦ by
    induction w with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy', mul_add]; abel
    | tmul a b =>
      rw [Algebra.TensorProduct.lift_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
        map_smul, Algebra.smul_def]
      simp only [gA, AlgHom.comp_apply, liePointHom_apply, map_add, map_mul, AlgHom.commutes,
        hε₂, hact, hsnd, L, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
        AlgHom.toLinearMap_apply]
      rw [add_mul, mul_assoc]
      rfl
  have hcounit : ∀ x, J (TensorProduct.lid k H
      ((Coalgebra.counit (R := k)).rTensor H (conjugationAlgHom k H x))) =
        algebraMap k _ (Coalgebra.counit x) := fun x ↦ by
    have hm : ∀ w : H ⊗[k] H, TensorProduct.lid k H ((Coalgebra.counit (R := k)).rTensor H w) =
        Algebra.TensorProduct.lid k H
          (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k H) w) := fun w ↦ by
      induction w with
      | zero => simp
      | tmul a b => simp
      | add y y' hy hy' => simp only [map_add, hy, hy']
    rw [hm, counitLeft_conjugationAlgHom, AlgHom.commutes]
  have hκ : ∀ x, productComparison E (L (conjugationAlgHom k H x)) =
      actPairing X.hom E.proj.left E.schemeAct E.schemeAct_proj ⊤ δ (conjugationAlgHom k H x) :=
    fun x ↦ by
      induction conjugationAlgHom k H x with
      | zero => simp
      | add y y' hy hy' => simp only [map_add, hy, hy']
      | tmul a b =>
        simp only [L, actPairing, LinearMap.comp_apply, TensorProduct.map_tmul,
          LinearMap.mul'_apply, AlgHom.toLinearMap_apply, map_mul, productComparison_act]
        exact congrArg (_ * ·) (productComparison_snd E b)
  have := h.isIso_lift_prod
  rw [hR, hL, (globalPointsEquiv _).apply_eq_iff_eq, mem_equivariantSections_adjoint_iff]
  refine ⟨fun he x ↦ ?_, fun hz ↦ WithConv.ofConv_injective (AlgHom.ext fun x ↦ ?_)⟩
  · have hx := congrArg (fun u : WithConv (H →ₐ[k] globalFunctions (T.tot ⊗ ((Spec (CommRingCat.of
        H)).asOver (Spec (CommRingCat.of k))))) ↦ u.ofConv x) he
    simp only [AlgHom.comp_apply, hΦ, hcounit, liePointHom_apply, map_add, map_mul,
      AlgHom.commutes, hε₁, hfst] at hx
    rw [← hκ x, ← productComparison_fst]
    exact congrArg _ (eq_of_epsilonFunction_mul_eq π₁ (fst T.tot ((Spec (CommRingCat.of H)).asOver
        (Spec (CommRingCat.of k))) ≫ τ) (add_left_cancel hx))
  · simp only [AlgHom.comp_apply, hΦ, hcounit, liePointHom_apply, map_add, map_mul,
      AlgHom.commutes, hε₁, hfst]
    refine congrArg (fun a ↦ algebraMap k _ (Coalgebra.counit x) + ε' * globalMap π₁ a) ?_
    exact injective_productComparison E ((productComparison_fst E _).trans
      ((hz x).trans (hκ x).symm))

end IsTrivialThickening

end ClassicalLanglands
