import Canon.Lemmas.ClassicalLanglands.Connection.TangentTranslate
import Canon.Lemmas.ClassicalLanglands.VectorField.Frame
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.RingTheory.Ideal.Cotangent

/-!
# Infinitesimal translations on a local ring

Let `A` be a group scheme over `k` and `z` a point of `A × T`. Translating the point
`Spec 𝒪_z → A × T` by a tangent vector at the identity gives a derivation of `𝒪_z`. If `A` is
locally of finite type over a field, `T` is the spectrum of a field `K` and `z` is `K`-rational,
these derivations detect the cotangent space at `z`.

## Main results

* `ClassicalLanglands.exists_derivation_tangentTranslate`: the derivation.
* `ClassicalLanglands.exists_tangent_detecting`: the cotangent space is detected.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  TopologicalSpace DerivedGeometry TrivSqZeroExt

open scoped DualNumber

/-- The dual numbers of a local ring are local. -/
theorem DualNumber.isLocalRing_of_isLocalRing (R : Type*) [CommRing R] [IsLocalRing R] :
    IsLocalRing R[ε] :=
  .of_nonunits_add fun a b ha hb => by
    simp only [mem_nonunits_iff, TrivSqZeroExt.isUnit_iff_isUnit_fst] at ha hb ⊢
    rw [TrivSqZeroExt.fst_add]
    exact IsLocalRing.nonunits_add ha hb

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) (z : X.left)

/-- The local ring at a point, as an algebra over the base. -/
def stalkRing : CommAlgCat.{u} k :=
  letI := (Spec.preimage (X.left.fromSpecStalk z ≫ X.hom)).hom.toAlgebra
  CommAlgCat.of k (X.left.presheaf.stalk z)

instance : IsLocalRing (stalkRing X z) :=
  inferInstanceAs (IsLocalRing (X.left.presheaf.stalk z))

/-- The point with values in the local ring. -/
def stalkPoint : (algSpec (CommRingCat.of k)).obj (op (stalkRing X z)) ⟶ X :=
  Over.homMk (X.left.fromSpecStalk z) (Spec.map_preimage _).symm

variable {X z}

/-- A point with values in a local algebra centred at `z` comes from the local ring. -/
theorem exists_stalkPoint_factor {S : CommAlgCat.{u} k} [IsLocalRing S]
    (f : (algSpec (CommRingCat.of k)).obj (op S) ⟶ X)
    (hf : f.left (IsLocalRing.closedPoint S) = z) :
    ∃ φ : stalkRing X z →ₐ[k] S, IsLocalHom φ.toRingHom ∧ specMap φ ≫ stalkPoint X z = f := by
  let f' : Spec (CommRingCat.of S) ⟶ X.left := f.left
  obtain ⟨φ, hφloc, hφ⟩ : ∃ φ : X.left.presheaf.stalk z ⟶ CommRingCat.of S,
      IsLocalHom φ.hom ∧ Spec.map φ ≫ X.left.fromSpecStalk z = f' := by
    subst hf
    exact ⟨Scheme.stalkClosedPointTo f', Scheme.isLocalHom_stalkClosedPointTo' (R := S) f',
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk f'⟩
  have hcomm : CommRingCat.ofHom (algebraMap k (stalkRing X z)) ≫ φ =
      CommRingCat.ofHom (algebraMap k S) := Spec.map_injective <| by
    refine Eq.trans ?_ (Over.w f)
    rw [Spec.map_comp]
    change Spec.map φ ≫ Spec.map (Spec.preimage (X.left.fromSpecStalk z ≫ X.hom)) = f' ≫ X.hom
    rw [Spec.map_preimage, ← Category.assoc, hφ]
  refine ⟨{ φ.hom with commutes' := fun r => ConcreteCategory.congr_hom hcomm r }, hφloc,
    Over.OverMorphism.ext ?_⟩
  exact hφ

/-- Local maps out of the local ring are determined by the points they give. -/
theorem stalkPoint_hom_ext {S : CommAlgCat.{u} k} [IsLocalRing S]
    (φ ψ : stalkRing X z →ₐ[k] S) [hφ : IsLocalHom φ.toRingHom] [hψ : IsLocalHom ψ.toRingHom]
    (h : specMap φ ≫ stalkPoint X z = specMap ψ ≫ stalkPoint X z) : φ = ψ := by
  have h' := (SpecToEquivOfLocalRing X.left (CommRingCat.of S)).symm.injective
    (a₁ := ⟨z, CommRingCat.ofHom φ.toRingHom, hφ⟩) (a₂ := ⟨z, CommRingCat.ofHom ψ.toRingHom, hψ⟩)
    (congrArg CommaMorphism.left h)
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Subtype.mk.injEq] at h'
  exact AlgHom.ext fun r => ConcreteCategory.congr_hom h' r

/-- Maps of spectra determine maps of algebras. -/
theorem specMap_injective {B C : Type u} [CommRing B] [Algebra k B] [CommRing C] [Algebra k C] :
    Function.Injective (specMap (k := k) (B := B) (C := C)) := fun _ _ h =>
  congrArg (fun f => f.unop.hom) (algSpec.fullyFaithful.map_injective h)

variable {A T : Over (Spec (CommRingCat.of k))} [GrpObj A] {z : (A ⊗ T).left}

/-- The point with values in the local ring at `z`, constant along `ε`, translated by a tangent
vector scaled by `ε`. -/
abbrev stalkTranslate (z : (A ⊗ T).left) (v : TangentVector k A) :
    (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (stalkRing (A ⊗ T) z)[ε])) ⟶ A ⊗ T :=
  tangentTranslate (specMap (dualNumberMap (Algebra.ofId k (stalkRing (A ⊗ T) z)))) v
    (specMap (inlAlgHom k (stalkRing (A ⊗ T) z) (stalkRing (A ⊗ T) z)) ≫ stalkPoint (A ⊗ T) z)

/-- Without `ε` the translated point is the point. -/
theorem specMap_fst_stalkTranslate (z : (A ⊗ T).left) (v : TangentVector k A) :
    specMap (fstHom k (stalkRing (A ⊗ T) z) (stalkRing (A ⊗ T) z)) ≫ stalkTranslate z v =
      stalkPoint (A ⊗ T) z := by
  let R := stalkRing (A ⊗ T) z
  have e₁ : specMap (fstHom k R R) ≫ specMap (inlAlgHom k R R) = 𝟙 _ := by
    rw [← specMap_comp]
    exact (algSpec (CommRingCat.of k)).map_id _
  have e₂ : specMap (fstHom k R R) ≫ specMap (dualNumberMap (Algebra.ofId k R)) ≫ v.1 = 1 := by
    rw [← Category.assoc, ← specMap_comp]
    exact specMap_comp_tangent_of_eps_eq_zero v _ (by simp [dualNumberMap])
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [stalkTranslate, tangentTranslate, Category.assoc, lift_fst, MonObj.comp_mul, e₂,
      _root_.mul_one, ← Category.assoc, ← Category.assoc, e₁, Category.id_comp]
  · rw [stalkTranslate, tangentTranslate, Category.assoc, lift_snd, ← Category.assoc,
      ← Category.assoc, e₁, Category.id_comp]

/-- The translated point is centred at `z`. -/
theorem stalkTranslate_closedPoint (z : (A ⊗ T).left) (v : TangentVector k A)
    [IsLocalRing (stalkRing (A ⊗ T) z)[ε]] :
    (stalkTranslate z v).left (IsLocalRing.closedPoint (stalkRing (A ⊗ T) z)[ε]) = z := by
  let R := stalkRing (A ⊗ T) z
  have hloc : IsLocalHom (CommRingCat.ofHom (fstHom k R R).toRingHom).hom :=
    ⟨fun a ha => TrivSqZeroExt.isUnit_iff_isUnit_fst.2 ha⟩
  have h := congrArg (fun f => f.left (IsLocalRing.closedPoint R))
    (specMap_fst_stalkTranslate z v)
  change (stalkTranslate z v).left
    (Spec.map (CommRingCat.ofHom (fstHom k R R).toRingHom) (IsLocalRing.closedPoint R)) =
      (A ⊗ T).left.fromSpecStalk z (IsLocalRing.closedPoint R) at h
  rw [Spec_closedPoint] at h
  exact h.trans Scheme.fromSpecStalk_closedPoint

/-- Translating by a tangent vector is a derivation of the local ring. -/
theorem exists_derivation_tangentTranslate (z : (A ⊗ T).left) (v : TangentVector k A) :
    ∃ D : Derivation k (stalkRing (A ⊗ T) z) (stalkRing (A ⊗ T) z),
      specMap (derivationLift (A := stalkRing (A ⊗ T) z) D) ≫ stalkPoint (A ⊗ T) z =
        stalkTranslate z v := by
  let R := stalkRing (A ⊗ T) z
  have := DualNumber.isLocalRing_of_isLocalRing R
  obtain ⟨φ, hφ, hφe⟩ := exists_stalkPoint_factor (z := z) (S := CommAlgCat.of k R[ε])
    (stalkTranslate z v) (stalkTranslate_closedPoint z v)
  have hfst : (fstHom k R R).comp φ = AlgHom.id k R := by
    have : IsLocalHom ((fstHom k R R).comp φ).toRingHom := ⟨fun a ha => hφ.map_nonunit a
      (TrivSqZeroExt.isUnit_iff_isUnit_fst.2 ha)⟩
    have : IsLocalHom (AlgHom.id k R).toRingHom := ⟨fun a ha => ha⟩
    refine stalkPoint_hom_ext (S := CommAlgCat.of k R) _ _ ?_
    rw [specMap_comp, Category.assoc, hφe, specMap_fst_stalkTranslate]
    exact ((congrArg (· ≫ stalkPoint (A ⊗ T) z)
      ((algSpec (CommRingCat.of k)).map_id _)).trans (Category.id_comp _)).symm
  have hfst' : ∀ r, (φ r).fst = algebraMap R R r := fun r => DFunLike.congr_fun hfst r
  refine ⟨derivationOfLift (A := R) φ hfst', ?_⟩
  rw [show derivationLift (A := R) (derivationOfLift (A := R) φ hfst') = φ from
    AlgHom.ext fun r => TrivSqZeroExt.ext (by simp [derivationLift, hfst']; rfl)
      (by simp [derivationLift, derivationOfLift]), hφe]

end ClassicalLanglands

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {A : Over (Spec (CommRingCat.of k))}
  [GrpObj A]

set_option maxHeartbeats 2000000 in
-- morphisms into a product are slow to unify
/-- At a rational point finitely many translations detect the cotangent space. -/
theorem exists_tangent_detecting [LocallyOfFiniteType A.hom]
    {z : (A ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))).left}
    (s : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶
      A ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)))
    (hs : s ≫ snd _ _ = 𝟙 _) (hz : s.left (IsLocalRing.closedPoint K) = z) :
    ∃ (n : ℕ) (v : Fin n → TangentVector k A),
      ∀ D : Fin n → Derivation k (stalkRing (A ⊗ (algSpec (CommRingCat.of k)).obj
            (op (CommAlgCat.of k K))) z)
          (stalkRing (A ⊗ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))) z),
        (∀ i, specMap (derivationLift (A := stalkRing (A ⊗ (algSpec (CommRingCat.of k)).obj
            (op (CommAlgCat.of k K))) z) (D i)) ≫ stalkPoint _ z = stalkTranslate z (v i)) →
        ∀ x ∈ IsLocalRing.maximalIdeal (stalkRing (A ⊗ (algSpec (CommRingCat.of k)).obj
            (op (CommAlgCat.of k K))) z),
          (∀ i, D i x ∈ IsLocalRing.maximalIdeal _) → x ∈ IsLocalRing.maximalIdeal _ ^ 2 := by
  classical
  let T := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K))
  let R := stalkRing (A ⊗ T) z
  let p := stalkPoint (A ⊗ T) z
  obtain ⟨U₀, hU₀, ε₀, n, hb, hε⟩ := exists_cotangentChart (G := A)
  let := ε₀.toRingHom.toAlgebra
  obtain ⟨b⟩ := hb
  have : IsScalarTower k Γ(A.left, U₀) k := IsScalarTower.of_algebraMap_eq' ε₀.comp_algebraMap.symm
  let j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k Γ(A.left, U₀))) ⟶ A :=
    affineChart hU₀
  have : IsOpenImmersion j₀.left := isOpenImmersion_affineChart hU₀
  have h₀ : chartPoint k Γ(A.left, U₀) j₀ = 1 := hε
  let v := fun i => tangentOfDerivation j₀ h₀ (cotangentCoord b i)
  refine ⟨n, v, fun D hD x hx hDx => ?_⟩
  -- a chart around the first coordinate, and the two projections on the local ring
  obtain ⟨U, hU, hzU, -⟩ := exists_isAffineOpen_mem_and_subset
    (show (fst A T).left z ∈ (⊤ : A.left.Opens) from trivial)
  let B := chartRing A U
  let j : (algSpec (CommRingCat.of k)).obj (op B) ⟶ A := affineChart hU
  have : IsOpenImmersion j.left := isOpenImmersion_affineChart hU
  obtain ⟨φU, hφU⟩ := exists_affineChart_factor hU (p ≫ fst A T) fun y => by
    have hy : (A ⊗ T).left.fromSpecStalk z y ∈ {q | q ⤳ z} := by
      rw [← Scheme.range_fromSpecStalk]
      exact ⟨y, rfl⟩
    exact (Specializes.map hy (fst A T).left.continuous).mem_open U.2 hzU
  obtain ⟨c, hc⟩ := (algSpec.fullyFaithful.map_bijective _ _).2 (p ≫ snd A T)
  obtain ⟨π, hπloc, hπ⟩ := exists_stalkPoint_factor (z := z) (S := CommAlgCat.of k K) s hz
  have hπc : π.comp c.unop.hom = AlgHom.id k K := by
    refine specMap_injective ?_
    rw [specMap_comp]
    change specMap π ≫ (algSpec (CommRingCat.of k)).map c = _
    rw [hc, ← Category.assoc, hπ, hs]
    exact ((algSpec (CommRingCat.of k)).map_id _).symm
  -- the derivations on functions from `A` and from `K`
  have hDU : ∀ i b', D i (φU.hom b') = φU.hom (invariantDerivation j (v i) b') := by
    intro i
    obtain ⟨Φ, hΦ, hΦe⟩ := point_mul_tangentPoint (v i) j ((inlAlgHom k R R).comp φU.hom)
      (dualNumberMap (Algebra.ofId k R))
    have key : specMap ((derivationLift (A := R) (D i)).comp φU.hom) ≫ j = specMap Φ ≫ j := by
      rw [hΦe, specMap_comp, specMap_comp, Category.assoc, Category.assoc,
        show specMap φU.hom ≫ j = p ≫ fst A T from hφU, ← Category.assoc, hD i,
        stalkTranslate, tangentTranslate, lift_fst, Category.assoc]
    intro b'
    have e := congrArg (fun f => (f b').snd) (specMap_injective
      (Over.OverMorphism.ext ((cancel_mono j.left).1 (congrArg CommaMorphism.left key))))
    change ((derivationLift (A := R) (D i)) (φU.hom b')).snd = (Φ b').snd at e
    simpa [derivationLift, hΦ, dualNumberMap] using e
  have hDc : ∀ i a, D i (c.unop.hom a) = 0 := by
    intro i a
    have key : specMap ((derivationLift (A := R) (D i)).comp c.unop.hom) =
        specMap ((inlAlgHom k R R).comp c.unop.hom) := by
      rw [specMap_comp, specMap_comp]
      change specMap (derivationLift (A := R) (D i)) ≫ (algSpec (CommRingCat.of k)).map c =
        specMap (inlAlgHom k R R) ≫ (algSpec (CommRingCat.of k)).map c
      rw [hc, ← Category.assoc, hD i, stalkTranslate, tangentTranslate, lift_snd, Category.assoc]
    have e := congrArg (fun f => (f a).snd) (specMap_injective key)
    change ((derivationLift (A := R) (D i)) (c.unop.hom a)).snd =
      (inl (c.unop.hom a) : R[ε]).snd at e
    simpa [derivationLift] using e
  by_contra hx2
  -- a derivation at the point not killing `x`
  let κ := IsLocalRing.ResidueField R
  have hx0 : (IsLocalRing.maximalIdeal R).toCotangent ⟨x, hx⟩ ≠ 0 := fun h =>
    hx2 ((Ideal.toCotangent_eq_zero _ _).1 h)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual κ (IsLocalRing.CotangentSpace R),
      ℓ ((IsLocalRing.maximalIdeal R).toCotangent ⟨x, hx⟩) ≠ 0 := by
    by_contra! h
    exact hx0 ((Module.forall_dual_apply_eq_zero_iff κ _).1 h)
  let πκ : κ →+* K := IsLocalRing.ResidueField.lift π.toRingHom
  have hπκ : ∀ r, πκ (IsLocalRing.residue R r) = π r := fun _ => rfl
  have hmem : ∀ r, r - c.unop.hom (π r) ∈ IsLocalRing.maximalIdeal R := fun r hr => by
    have h0 : π (r - c.unop.hom (π r)) = 0 := by
      rw [map_sub, show π (c.unop.hom (π r)) = π r from DFunLike.congr_fun hπc (π r), sub_self]
    exact (hr.map π).ne_zero h0
  let coord : R → K := fun r =>
    πκ (ℓ ((IsLocalRing.maximalIdeal R).toCotangent ⟨r - c.unop.hom (π r), hmem r⟩))
  have hcoord_smul : ∀ (r : R) (a : IsLocalRing.maximalIdeal R),
      πκ (ℓ ((IsLocalRing.maximalIdeal R).toCotangent (r • a))) =
        π r * πκ (ℓ ((IsLocalRing.maximalIdeal R).toCotangent a)) := fun r a => by
    rw [map_smul, ← algebraMap_smul κ r, map_smul, smul_eq_mul, map_mul,
      IsLocalRing.ResidueField.algebraMap_eq, hπκ]
  have hcoord_add : ∀ r r', coord (r + r') = coord r + coord r' := fun r r' => by
    simp only [coord, ← map_add]
    congr 3
    exact Subtype.ext (by simp only [map_add, AddMemClass.mk_add_mk]; ring)
  have hcoord_mul : ∀ r r', coord (r * r') = π r * coord r' + π r' * coord r := fun r r' => by
    simp only [coord]
    have e : (⟨r * r' - c.unop.hom (π (r * r')), hmem _⟩ : IsLocalRing.maximalIdeal R) =
        c.unop.hom (π r) • ⟨r' - c.unop.hom (π r'), hmem r'⟩ +
          r' • ⟨r - c.unop.hom (π r), hmem r⟩ :=
      Subtype.ext (by simp only [map_mul, SetLike.mk_smul_mk, smul_eq_mul, AddMemClass.mk_add_mk]; ring)
    rw [e, map_add, map_add, map_add, hcoord_smul, hcoord_smul]
    rw [show π (c.unop.hom (π r)) = π r from DFunLike.congr_fun hπc (π r)]
  let : Algebra R K := π.toRingHom.toAlgebra
  have : IsScalarTower k R K := IsScalarTower.of_algebraMap_eq' π.comp_algebraMap.symm
  have hconst : ∀ a, coord (c.unop.hom a) = 0 := fun a => by
    have h0 : (⟨c.unop.hom a - c.unop.hom (π (c.unop.hom a)), hmem _⟩ :
        IsLocalRing.maximalIdeal R) = 0 :=
      Subtype.ext (sub_eq_zero.2 (congrArg _ (DFunLike.congr_fun hπc a).symm))
    simp only [coord, h0, map_zero]
  let δ : Derivation k R K := Derivation.mk'
    { toFun := coord
      map_add' := hcoord_add
      map_smul' := fun t r => by
        have ht : algebraMap k R t = c.unop.hom (algebraMap k K t) := (c.unop.hom.commutes t).symm
        rw [Algebra.smul_def, hcoord_mul, ht, hconst, mul_zero, add_zero, ← ht, π.commutes,
          RingHom.id_apply, Algebra.smul_def] }
    fun r r' => hcoord_mul r r'
  -- its restriction to the chart is a combination of the invariant derivations
  let : Algebra B K := (π.comp φU.hom).toRingHom.toAlgebra
  let : Algebra B R := φU.hom.toRingHom.toAlgebra
  have : IsScalarTower k B K := IsScalarTower.of_algebraMap_eq' (π.comp φU.hom).comp_algebraMap.symm
  let δU : Derivation k B K := Derivation.mk' (δ.toLinearMap.comp φU.hom.toLinearMap) fun r r' => by
    change δ (φU.hom (r * r')) = π (φU.hom r) * δ (φU.hom r') + π (φU.hom r') * δ (φU.hom r)
    rw [map_mul]
    exact hcoord_mul _ _
  let : Module Bᵐᵒᵖ K := Module.compHom K (RingEquiv.toOpposite B).symm.toRingHom
  have : IsCentralScalar B K := ⟨fun _ _ => rfl⟩
  let φ₀ : Γ(A.left, U₀) →ₐ[k] B :=
    (Algebra.ofId k B).comp (IsScalarTower.toAlgHom k Γ(A.left, U₀) k)
  let : Algebra Γ(A.left, U₀) B := φ₀.toRingHom.toAlgebra
  have : IsScalarTower k Γ(A.left, U₀) B := IsScalarTower.of_algebraMap_eq' φ₀.comp_algebraMap.symm
  have : IsScalarTower Γ(A.left, U₀) k B := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨m, hm⟩ := (invariantDerivation_sum_bijective b j j₀ h₀ K).2 δU
  let Δ : Derivation k R K := ∑ i, m i • (Algebra.linearMap R K).compDer (D i)
  have hΔ : ∀ r, Δ r = ∑ i, m i * π (D i r) := fun r => by
    rw [derivation_sum_apply]
    exact Finset.sum_congr rfl fun i _ => rfl
  have := DualNumber.isLocalRing_of_isLocalRing K
  have hloc : ∀ d : Derivation k R K, IsLocalHom (derivationLift (A := K) d).toRingHom := fun d =>
    ⟨fun a ha => hπloc.map_nonunit a (by
      have h' := TrivSqZeroExt.isUnit_iff_isUnit_fst.1 ha
      simpa [derivationLift, RingHom.algebraMap_toAlgebra] using h')⟩
  have hδΔ : derivationLift (A := K) δ = derivationLift (A := K) Δ := by
    have := hloc δ
    have := hloc Δ
    refine stalkPoint_hom_ext (S := CommAlgCat.of k K[ε]) _ _ (CartesianMonoidalCategory.hom_ext _ _
      ?_ ?_)
    · rw [Category.assoc, Category.assoc, ← show specMap φU.hom ≫ j = p ≫ fst A T from hφU,
        ← Category.assoc, ← Category.assoc, ← specMap_comp, ← specMap_comp]
      congr 2
      refine AlgHom.ext fun b' => TrivSqZeroExt.ext (by simp [derivationLift]) ?_
      have e := DFunLike.congr_fun hm b'
      rw [derivation_sum_apply] at e
      simp only [AlgHom.comp_apply, derivationLift]
      simp only [snd_add, snd_inl, snd_inr, zero_add, AlgHom.coe_mk, RingHom.coe_mk,
        MonoidHom.coe_mk, OneHom.coe_mk]
      refine e.symm.trans ?_
      rw [hΔ]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hDU]
      exact mul_comm _ _
    · rw [Category.assoc, Category.assoc, ← show (algSpec (CommRingCat.of k)).map c = p ≫ snd A T
        from hc]
      change specMap _ ≫ specMap c.unop.hom = specMap _ ≫ specMap c.unop.hom
      rw [← specMap_comp, ← specMap_comp]
      congr 1
      refine AlgHom.ext fun a => TrivSqZeroExt.ext (by simp [derivationLift]) ?_
      have h1 : δ (c.unop.hom a) = 0 := hconst a
      simp [derivationLift, h1, hΔ, hDc]
  have hzero : δ x = 0 := by
    have e := congrArg TrivSqZeroExt.snd (DFunLike.congr_fun hδΔ x)
    have hsnd : ∀ d : Derivation k R K, ((derivationLift (A := K) d) x).snd = d x := fun d => by
      change (inl (algebraMap R K x) + inr (d x) : K[ε]).snd = _
      rw [snd_add, snd_inl, snd_inr, zero_add]
    have e' : δ x = Δ x := (hsnd δ).symm.trans (e.trans (hsnd Δ))
    rw [e', hΔ]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _
      ((hπκ _).symm.trans ((congrArg πκ ((IsLocalRing.residue_eq_zero_iff _).2 (hDx i))).trans
        (map_zero πκ)))
  refine hℓ (πκ.injective ?_)
  have hπx : π x = 0 :=
    (hπκ _).symm.trans ((congrArg πκ ((IsLocalRing.residue_eq_zero_iff _).2 hx)).trans (map_zero πκ))
  rw [map_zero]
  refine Eq.trans ?_ hzero
  change _ = coord x
  simp only [coord, hπx, map_zero, sub_zero]

end ClassicalLanglands

end
