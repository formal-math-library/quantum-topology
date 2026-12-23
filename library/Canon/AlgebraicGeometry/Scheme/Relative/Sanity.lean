import Canon.AlgebraicGeometry.Scheme.Relative
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

universe u

open CategoryTheory Limits TopologicalSpace Topology AlgebraicGeometry IsLocalRing

noncomputable section

namespace RelativeSanity

/-- Over an algebraically closed field `K`, the `K`-points of a locally finite type `K`-scheme are
in bijection with its closed points. -/
theorem closedPoints_equiv_rationalPoints {K : Type u} [Field K] [IsAlgClosed K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [LocallyOfFiniteType f] :
    Nonempty ({p : Spec (.of K) ⟶ X // p ≫ f = 𝟙 _} ≃ closedPoints X) :=
  ⟨pointEquivClosedPoint f⟩

/-- The structure morphism of `^σX` hits exactly the `σ^*`-preimage of the image of `X`. -/
theorem range_twist_hom {R : Type u} [CommRing R] (σ : R ≃+* R) (X : Over (Spec (.of R))) :
    Set.range ((Scheme.twist σ).obj X).hom =
      Spec.map (CommRingCat.ofHom (σ : R →+* R)) ⁻¹' Set.range X.hom :=
  Scheme.Pullback.range_snd X.hom _

/-- `^σX` and `X` are isomorphic as abstract schemes. -/
theorem twist_left_iso {R : Type u} [CommRing R] (σ : R ≃+* R) (X : Over (Spec (.of R))) :
    Nonempty (((Scheme.twist σ).obj X).left ≅ X.left) := by
  have : IsIso (CommRingCat.ofHom (σ : R →+* R)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr σ.bijective
  exact ⟨@asIso _ _ _ _ _
    (pullback_fst_iso_of_right_iso X.hom (Spec.map (CommRingCat.ofHom (σ : R →+* R))))⟩

/-- Twisting by the identity automorphism does nothing. -/
theorem twist_refl (R : Type u) [CommRing R] :
    Nonempty (Scheme.twist (RingEquiv.refl R) ≅ 𝟭 _) := by
  have h : Spec.map (CommRingCat.ofHom ((RingEquiv.refl R : R →+* R))) = 𝟙 _ :=
    Spec.map_eq_id.mpr (by ext; rfl)
  have key : ∀ g : Spec (.of R) ⟶ Spec (.of R), g = 𝟙 _ → Nonempty (Over.pullback g ≅ 𝟭 _) := by
    rintro g rfl
    exact ⟨Over.pullbackId⟩
  exact key _ h

/-- A `K`-rational point (a section of the structure morphism) lands on a point of degree `1`. -/
theorem pointDegree_of_section {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))
    (p : Spec (.of K) ⟶ X) (hp : p ≫ f = 𝟙 _) :
    Scheme.pointDegree f (p (closedPoint K)) = 1 := by
  have hψ : Spec.map (X.descResidueField (Scheme.stalkClosedPointTo p)) ≫
      X.fromSpecResidueField (p (closedPoint K)) = p :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K X p
  have hcomp : Spec.preimage (X.fromSpecResidueField (p (closedPoint K)) ≫ f) ≫
      X.descResidueField (Scheme.stalkClosedPointTo p) = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, ← Category.assoc, hψ, hp, Spec.map_id]
  let _ : Algebra K (X.residueField (p (closedPoint K))) :=
    (Spec.preimage (X.fromSpecResidueField (p (closedPoint K)) ≫ f)).hom.toAlgebra
  have hbij : Function.Bijective (algebraMap K (X.residueField (p (closedPoint K)))) := by
    refine ⟨RingHom.injective _, fun a ↦ ⟨(X.descResidueField (Scheme.stalkClosedPointTo p)).hom a,
      (X.descResidueField (Scheme.stalkClosedPointTo p)).hom.injective ?_⟩⟩
    have := congrArg (fun g ↦ g.hom ((X.descResidueField (Scheme.stalkClosedPointTo p)).hom a))
      hcomp
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_id,
      RingHom.id_apply] at this
    exact this
  change Module.finrank K (X.residueField (p (closedPoint K))) = 1
  rw [← (AlgEquiv.ofBijective (Algebra.ofId K _) hbij).toLinearEquiv.finrank_eq,
    Module.finrank_self]

/-- A point of degree `1` is the image of a `K`-rational point (a section of the structure
morphism). Neither closedness of `x` nor finite type is needed. -/
theorem exists_section_of_pointDegree_eq_one {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) (x : X) (h1 : Scheme.pointDegree f x = 1) :
    ∃ p : Spec (.of K) ⟶ X, p ≫ f = 𝟙 _ ∧ p (closedPoint K) = x := by
  set φ := Spec.preimage (X.fromSpecResidueField x ≫ f) with hφ
  let _ : Algebra K (X.residueField x) := φ.hom.toAlgebra
  have h1' : Module.finrank K (X.residueField x) = 1 := h1
  have hsurj : Function.Surjective (algebraMap K (X.residueField x)) := by
    have := Subalgebra.bot_eq_top_of_finrank_eq_one h1'
    intro a
    have ha : a ∈ (⊥ : Subalgebra K (X.residueField x)) := this ▸ Algebra.mem_top
    exact Algebra.mem_bot.mp ha
  have hbij : Function.Bijective φ.hom := ⟨φ.hom.injective, hsurj⟩
  have : IsIso φ := (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  refine ⟨inv (Spec.map φ) ≫ X.fromSpecResidueField x, ?_, ?_⟩
  · have hmap : Spec.map φ = X.fromSpecResidueField x ≫ f := Spec.map_preimage _
    rw [Category.assoc, ← hmap, IsIso.inv_hom_id]
  · exact Scheme.fromSpecResidueField_apply x _

/-- The point of `Spec L`, as a `K`-scheme, has degree `[L : K]`. -/
theorem pointDegree_spec {K L : Type u} [Field K] [Field L] [Algebra K L] (x : Spec (.of L)) :
    Scheme.pointDegree (Spec.map (CommRingCat.ofHom (algebraMap K L))) x =
      Module.finrank K L := by
  have : x.asIdeal.IsPrime := x.isPrime
  have key : Spec.preimage ((Spec (.of L)).fromSpecResidueField x ≫
        Spec.map (CommRingCat.ofHom (algebraMap K L))) =
      CommRingCat.ofHom (algebraMap K L) ≫
        CommRingCat.ofHom (algebraMap (CommRingCat.of L) x.asIdeal.ResidueField) ≫
          (Scheme.Spec.residueFieldIso (.of L) x).inv := by
    apply Spec.map_injective
    simp only [Spec.map_preimage, Spec.map_comp, Category.assoc]
    exact (Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField_assoc ..).symm
  let _ : Algebra K ((Spec (.of L)).residueField x) :=
    (Spec.preimage ((Spec (.of L)).fromSpecResidueField x ≫
      Spec.map (CommRingCat.ofHom (algebraMap K L)))).hom.toAlgebra
  let e : L ≃+* (Spec (.of L)).residueField x :=
    (@Ideal.algEquivResidueFieldOfField L _ x.asIdeal x.isPrime).toRingEquiv.trans
      (Scheme.Spec.residueFieldIso (.of L) x).symm.commRingCatIsoToRingEquiv
  let e' : L ≃ₐ[K] (Spec (.of L)).residueField x := AlgEquiv.ofRingEquiv (f := e) fun r ↦ by
    change _ = (Spec.preimage ((Spec (.of L)).fromSpecResidueField x ≫
      Spec.map (CommRingCat.ofHom (algebraMap K L)))).hom r
    rw [key]
    rfl
  change Module.finrank K ((Spec (.of L)).residueField x) = _
  exact e'.toLinearEquiv.finrank_eq.symm

/-- The point of `Spec ℂ`, as an `ℝ`-scheme, has degree `2`. -/
theorem pointDegree_spec_complex (x : Spec (.of ℂ)) :
    Scheme.pointDegree (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) x = 2 := by
  rw [pointDegree_spec, Complex.finrank_real_complex]

/-- Agreement with Mathlib: for `f : X ⟶ Spec K`, `[κ(x) : K] = [κ(x) : κ(f x)]`, Mathlib's
`Scheme.Hom.residueDegree`, since `K → κ(f x)` is an isomorphism. -/
theorem pointDegree_eq_residueDegree {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) (x : X) : Scheme.pointDegree f x = f.residueDegree x := by
  set ψ := Spec.preimage ((Spec (.of K)).fromSpecResidueField (f x)) with hψ
  have hone : Scheme.pointDegree (𝟙 (Spec (.of K))) (f x) = 1 := by
    have h := pointDegree_spec (K := K) (L := K) (f x)
    rw [Module.finrank_self] at h
    convert h
    rw [Algebra.algebraMap_self]
    exact (Spec.map_id _).symm
  have hψ' : Spec.preimage ((Spec (.of K)).fromSpecResidueField (f x) ≫ 𝟙 _) = ψ := by
    rw [Category.comp_id]
  have hcomp : Spec.preimage (X.fromSpecResidueField x ≫ f) = ψ ≫ f.residueFieldMap x := by
    apply Spec.map_injective
    rw [Spec.map_preimage, Spec.map_comp, hψ, Spec.map_preimage,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  let _ : Algebra K ((Spec (.of K)).residueField (f x)) := ψ.hom.toAlgebra
  let _ : Algebra ((Spec (.of K)).residueField (f x)) (X.residueField x) :=
    (f.residueFieldMap x).hom.toAlgebra
  let _ : Algebra K (X.residueField x) :=
    (Spec.preimage (X.fromSpecResidueField x ≫ f)).hom.toAlgebra
  have : IsScalarTower K ((Spec (.of K)).residueField (f x)) (X.residueField x) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      change (Spec.preimage (X.fromSpecResidueField x ≫ f)).hom r = _
      rw [hcomp]
      rfl
  have h1 : Module.finrank K ((Spec (.of K)).residueField (f x)) = 1 := by
    rw [← hone]
    unfold Scheme.pointDegree
    rw [hψ']
  change Module.finrank K (X.residueField x) =
    Module.finrank ((Spec (.of K)).residueField (f x)) (X.residueField x)
  rw [← Module.finrank_mul_finrank K ((Spec (.of K)).residueField (f x)) (X.residueField x), h1,
    one_mul]

/-- The spectrum of a local ring is a local scheme. -/
theorem isLocal_spec (R : CommRingCat.{u}) [IsLocalRing R] : (Spec R).IsLocal := by
  refine ⟨closedPoint R, ?_, fun y ↦ specializes_iff_mem_closure.mp (specializes_closedPoint y)⟩
  ext x
  constructor
  · intro hx
    have h : closedPoint R ∈ closure ({x} : Set (Spec R)) :=
      specializes_iff_mem_closure.mp (specializes_closedPoint x)
    exact (Set.mem_singleton_iff.mp ((mem_closedPoints_iff.mp hx).closure_subset h)).symm
  · intro hx
    have hx' : x = closedPoint R := hx
    subst hx'
    exact isClosed_singleton_closedPoint R

/-- The empty scheme `Spec 0` is not local. -/
theorem not_isLocal_spec_punit : ¬ (Spec (.of PUnit.{u + 1})).IsLocal := by
  rintro ⟨x, -⟩
  exact IsEmpty.false (α := PrimeSpectrum PUnit.{u + 1}) x

/-- The dimension at a point is never `−∞`: every open neighbourhood is nonempty. -/
theorem topologicalKrullDimAt_nonneg {X : Type*} [TopologicalSpace X] (x : X) :
    0 ≤ topologicalKrullDimAt X x := by
  refine le_iInf₂ fun U hx ↦ ?_
  have : Nonempty (IrreducibleCloseds U) :=
    ⟨⟨closure {⟨x, hx⟩}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
  exact Order.krullDim_nonneg

/-- At an isolated point (`{x}` open) the dimension is `0`, whatever the dimension of `X`. -/
theorem topologicalKrullDimAt_eq_zero_of_isOpen {X : Type*} [TopologicalSpace X] {x : X}
    (h : IsOpen ({x} : Set X)) : topologicalKrullDimAt X x = 0 := by
  refine le_antisymm ((iInf₂_le (⟨{x}, h⟩ : Opens X) (Set.mem_singleton x)).trans ?_)
    (topologicalKrullDimAt_nonneg x)
  have : Subsingleton (⟨{x}, h⟩ : Opens X) :=
    ⟨fun a b ↦ Subtype.ext ((a.2 : (a : X) = x).trans (b.2 : (b : X) = x).symm)⟩
  have : Subsingleton (IrreducibleCloseds (⟨{x}, h⟩ : Opens X)) :=
    ⟨fun s t ↦ IrreducibleCloseds.ext
      (s.isIrreducible.nonempty.eq_univ.trans t.isIrreducible.nonempty.eq_univ.symm)⟩
  exact Order.krullDim_nonpos_of_subsingleton

/-- A proper generisation `y ⤳ x` (with `x ̸⤳ y`) forces `dim_x X ≥ 1`. -/
theorem one_le_topologicalKrullDimAt {X : Type*} [TopologicalSpace X] {x y : X} (hyx : y ⤳ x)
    (hxy : ¬ x ⤳ y) : 1 ≤ topologicalKrullDimAt X x := by
  refine le_iInf₂ fun U hx ↦ ?_
  have hy : y ∈ U := hyx.mem_open U.isOpen hx
  have hs : (⟨y, hy⟩ : U) ⤳ ⟨x, hx⟩ := IsInducing.subtypeVal.specializes_iff.mp hyx
  have hs' : ¬ (⟨x, hx⟩ : U) ⤳ ⟨y, hy⟩ := fun h ↦ hxy (h.map continuous_subtype_val)
  change (1 : WithBot ℕ∞) ≤ Order.krullDim (IrreducibleCloseds U)
  rw [Order.one_le_krullDim_iff]
  refine ⟨⟨closure {⟨x, hx⟩}, isIrreducible_singleton.closure, isClosed_closure⟩,
    ⟨closure {⟨y, hy⟩}, isIrreducible_singleton.closure, isClosed_closure⟩,
    lt_of_le_of_ne (SetLike.coe_subset_coe.mp hs.closure_subset) fun heq ↦ hs' ?_⟩
  have hc : closure ({⟨x, hx⟩} : Set U) = closure {⟨y, hy⟩} :=
    congrArg IrreducibleCloseds.carrier heq
  rw [specializes_iff_mem_closure, hc]
  exact subset_closure (Set.mem_singleton _)

/-- In the Sierpiński space, `True ⤳ False` and not conversely. -/
theorem sierpinski_specializes : True ⤳ False ∧ ¬ False ⤳ True :=
  ⟨specializes_iff_nhds.mpr (by simp),
    fun h ↦ by simpa using h.mem_open isOpen_singleton_true (Set.mem_singleton True)⟩

/-- In the Sierpiński space the dimension is `0` at the open point and `≥ 1` at the closed one. -/
theorem sierpinski_topologicalKrullDimAt :
    topologicalKrullDimAt Prop True = 0 ∧ 1 ≤ topologicalKrullDimAt Prop False :=
  ⟨topologicalKrullDimAt_eq_zero_of_isOpen isOpen_singleton_true,
    one_le_topologicalKrullDimAt sierpinski_specializes.1 sierpinski_specializes.2⟩

/-- An injective map has relative dimension `0` everywhere (its fibres are points). -/
theorem relKrullDimAt_eq_zero_of_injective {X S : Type*} [TopologicalSpace X]
    [TopologicalSpace S] (f : C(X, S)) (hf : Function.Injective f) (x : X) :
    f.relKrullDimAt x = 0 := by
  have : Subsingleton (f ⁻¹' {f x}) :=
    ⟨fun a b ↦ Subtype.ext (hf ((a.2 : f a = f x).trans (b.2 : f b = f x).symm))⟩
  have hopen : ∀ s : Set (f ⁻¹' {f x}), IsOpen s := fun s ↦ by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact isOpen_empty
    · rw [hs.eq_univ]
      exact isOpen_univ
  exact topologicalKrullDimAt_eq_zero_of_isOpen (hopen _)

/-- A proper generisation `y ⤳ x` inside the fibre through `x` forces `dim_x f ≥ 1`. -/
theorem one_le_relKrullDimAt {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]
    (f : C(X, S)) {x y : X} (hyx : y ⤳ x) (hxy : ¬ x ⤳ y) (hf : f y = f x) :
    1 ≤ f.relKrullDimAt x :=
  one_le_topologicalKrullDimAt (x := (⟨x, rfl⟩ : f ⁻¹' {f x})) (y := ⟨y, hf⟩)
    (IsInducing.subtypeVal.specializes_iff.mp hyx) fun h ↦ hxy (h.map continuous_subtype_val)

/-- The constant map from the Sierpiński space to a point has relative dimension `≥ 1` at the
closed point, while the identity has relative dimension `0` there. -/
theorem sierpinski_relKrullDimAt :
    1 ≤ (ContinuousMap.const Prop ()).relKrullDimAt False ∧
      (ContinuousMap.id Prop).relKrullDimAt False = 0 :=
  ⟨one_le_relKrullDimAt _ sierpinski_specializes.1 sierpinski_specializes.2 rfl,
    relKrullDimAt_eq_zero_of_injective _ Function.injective_id False⟩

end RelativeSanity
