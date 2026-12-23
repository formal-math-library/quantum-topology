import Canon.AlgebraicGeometry.IndScheme.Placid.Opers
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.AdicCompletion.Completeness

universe u

open CategoryTheory Limits Opposite TensorProduct

noncomputable section

namespace AlgebraicGeometry

section Disc

variable {k : Type u} [CommRing k]

/-- The closed point `x` is not a point of the punctured curve `X* = X − {x}`.
Catalogue: rt-con-disc-point-curve. -/
theorem Scheme.not_mem_puncturedAt (X : Scheme.{u}) (x : X) (hx : IsClosed ({x} : Set X)) :
    x ∉ X.puncturedAt x hx :=
  fun h => (h : x ∈ ({x}ᶜ : Set X)) (Set.mem_singleton x)

/-- Every point other than `x` lies on the punctured curve `X* = X − {x}`.
Catalogue: rt-con-disc-point-curve. -/
theorem Scheme.mem_puncturedAt_of_ne (X : Scheme.{u}) (x : X) (hx : IsClosed ({x} : Set X))
    {y : X} (hy : y ≠ x) : y ∈ X.puncturedAt x hx :=
  (show y ∈ ({x}ᶜ : Set X) from hy)

/-- In `F̂ ⊗̂ R` every non-zero-divisor of `O` (e.g. a uniformizer `t`) becomes a unit.
Catalogue: rt-con-disc-point-curve. -/
theorem isUnit_completedTensorPunctured (O : Type u) [CommRing O] [IsLocalRing O] [Algebra k O]
    (R : Type u) [CommRing R] [Algebra k R] {s : O} (hs : s ∈ nonZeroDivisors O) :
    IsUnit (algebraMap (completedTensor k O R) (completedTensorPunctured k O R)
      (algebraMap O (completedTensor k O R) s)) :=
  IsLocalization.map_units (completedTensorPunctured k O R)
    (⟨_, Submonoid.mem_map_of_mem _ hs⟩ : (nonZeroDivisors O).map (algebraMap O _))

/-- Degenerate case (a generic point, `𝔪 = 0`): for `O` a field, the canonical map
`O ⊗_k R → Ô ⊗̂ R` is bijective, so `Ô ⊗̂ R ≃+* O ⊗_k R`.
Catalogue: rt-con-disc-point-curve. -/
theorem completedTensor_ringEquiv_of_field (O : Type u) [Field O] [Algebra k O] (R : Type u)
    [CommRing R] [Algebra k R] :
    Function.Bijective (algebraMap (O ⊗[k] R) (completedTensor k O R)) ∧
      Nonempty (completedTensor k O R ≃+* O ⊗[k] R) := by
  have key : ∀ (T : Type u) [CommRing T] (I : Ideal T), I = ⊥ →
      Function.Bijective (AdicCompletion.of I T) := by
    rintro T _ I rfl
    exact AdicCompletion.of_bijective_iff.2 inferInstance
  have hb : Function.Bijective (algebraMap (O ⊗[k] R) (completedTensor k O R)) :=
    key _ _ (by rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.map_bot])
  exact ⟨hb, ⟨(RingEquiv.ofBijective _ hb).symm⟩⟩

/-- For `O` a discrete valuation ring with uniformizer `t`, `F̂ ⊗̂ R = (Ô ⊗̂ R)[1/t]`.
Catalogue: rt-con-disc-point-curve. -/
theorem completedTensorPunctured_isLocalization_away (O : Type u) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra k O] (R : Type u) [CommRing R] [Algebra k R] {t : O}
    (ht : Irreducible t) :
    IsLocalization.Away (algebraMap O (completedTensor k O R) t)
      (completedTensorPunctured k O R) := by
  refine (IsLocalization.iff_of_le_of_exists_dvd _ ((nonZeroDivisors O).map
    (algebraMap O (completedTensor k O R))) ?_ ?_).2 inferInstance
  · rw [Submonoid.powers_le]
    exact Submonoid.mem_map_of_mem _
      (mem_nonZeroDivisors_of_ne_zero ht.ne_zero)
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨n, v, hv⟩ :=
      IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero hs) ht
    refine ⟨_, ⟨n, rfl⟩, algebraMap O _ (↑v⁻¹ : O), ?_⟩
    change algebraMap O (completedTensor k O R) t ^ n = _
    rw [← map_mul, ← map_pow, hv, mul_comm (v : O), mul_assoc, Units.mul_inv, mul_one]

/-- For `O` a Noetherian local `k`-algebra, `Ô ⊗̂ R` is complete for the `𝔪·(O ⊗_k R)`-adic
topology (false without the completion, e.g. for `O = k[x]_(x)`, `R = k`).
Catalogue: rt-con-disc-point-curve. -/
theorem isAdicComplete_completedTensor (O : Type u) [CommRing O] [IsLocalRing O]
    [IsNoetherianRing O] [Algebra k O] (R : Type u) [CommRing R] [Algebra k R] :
    IsAdicComplete ((IsLocalRing.maximalIdeal O).map
      (Algebra.TensorProduct.includeLeft : O →ₐ[k] O ⊗[k] R)) (completedTensor k O R) :=
  AdicCompletion.isAdicComplete
    (Ideal.FG.map (IsNoetherian.noetherian (IsLocalRing.maximalIdeal O)) _)

/-- At a point with Noetherian stalk, `O_x` is `𝔪`-adically complete.
Catalogue: rt-con-disc-point-curve. -/
theorem Scheme.isAdicComplete_completeLocalRing (X : Scheme.{u}) (x : X)
    [IsNoetherianRing (X.presheaf.stalk x)] :
    IsAdicComplete (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) (X.completeLocalRing x) :=
  AdicCompletion.isAdicComplete (IsNoetherian.noetherian _)

/-- Every non-zero-divisor of `O_x` becomes a unit in `F_x` (false for `F_x := O_x`).
Catalogue: rt-con-disc-point-curve. -/
theorem Scheme.isUnit_algebraMap_completeLocalField (X : Scheme.{u}) (x : X) :
    ∀ s ∈ nonZeroDivisors (X.completeLocalRing x),
      IsUnit (algebraMap (X.completeLocalRing x) (X.completeLocalField x) s) :=
  fun s hs => IsLocalization.map_units (X.completeLocalField x) ⟨s, hs⟩

/-- When `O_x` is a domain, `F_x` is a field (false for `F_x := O_x` at a DVR point).
Catalogue: rt-con-disc-point-curve. -/
theorem Scheme.isField_completeLocalField (X : Scheme.{u}) (x : X)
    [IsDomain (X.completeLocalRing x)] : IsField (X.completeLocalField x) :=
  Field.toIsField _

variable {X : Scheme.{u}} (π : X ⟶ Spec (.of k)) (R : Type u) [CommRing R] [Algebra k R]
  (y : Spec (.of R) ⟶ X) (hy : y ≫ π = Spec.map (CommRingCat.ofHom (algebraMap k R)))

/-- The graph `Γ_y` is a section of `X_R → Spec R` whose `X`-component is `y`.
Catalogue: rt-con-disc-point-curve. -/
theorem Scheme.graph_fst_snd :
    Scheme.graph π R y hy ≫ pullback.fst _ _ = y ∧ Scheme.graph π R y hy ≫ pullback.snd _ _ = 𝟙 _ :=
  ⟨pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

/-- On a reduced affine test scheme `T`, a point of `Γ̂_y` factors through the graph `Γ_y`.
Catalogue: rt-con-disc-point-curve. -/
theorem Scheme.formalGraph_mem_range {T : AffineScheme.{u}} (hT : IsReduced T.obj)
    (z : (Scheme.affinePoints.obj
      (pullback π (Spec.map (CommRingCat.ofHom (algebraMap k R))))).obj (op T))
    (hz : z ∈ (Scheme.formalGraph π R y hy).obj (op T)) :
    z ∈ Set.range ((Scheme.affinePoints.map (Scheme.graph π R y hy)).app (op T)) := by
  have := hz (𝟙 T) hT
  simpa only [op_id, Functor.map_id_apply] using this

end Disc

section IndPlacid

/-- The initial prestack `∅`, with no points over any affine test scheme. -/
abbrev opersEmptyPrestack : AffineScheme.{u}ᵒᵖ ⥤ Type u := (Functor.const _).obj PEmpty

/-- The initial prestack is not an ind-scheme: an ind-presentation has a non-empty index category,
and every scheme has a point over the empty affine scheme.
Catalogue: rt-con-locally-almost-finite-presentation-ind-placidness-factorizat. -/
theorem not_isIndScheme_emptyPrestack : ¬ IsIndScheme opersEmptyPrestack.{u} := by
  rintro ⟨P⟩
  obtain ⟨i⟩ := IsFiltered.nonempty (C := P.I)
  let T : AffineScheme.{u} := AffineScheme.Spec.obj (op (CommRingCat.of PUnit))
  have : IsEmpty T.obj := inferInstanceAs (IsEmpty (Spec (.of PUnit)))
  exact ((P.ι.app i).app (op T) ((@isInitialOfIsEmpty T.obj this).to (P.X.obj i))).elim

/-- A one-object diagram isomorphic to the constant one at `Y` has colimit `Y`. -/
def isColimitOfPUnit {C : Type*} [Category C] {F : Discrete PUnit.{u + 1} ⥤ C} {Y : C}
    (e : F ≅ (Functor.const _).obj Y) : IsColimit (Cocone.mk Y e.hom) where
  desc s := e.inv.app ⟨⟨⟩⟩ ≫ s.ι.app ⟨⟨⟩⟩
  fac s j := by rcases j with ⟨⟨⟩⟩; exact e.hom_inv_id_app_assoc _ _
  uniq s m hm := by rw [← hm ⟨⟨⟩⟩]; exact (e.inv_hom_id_app_assoc _ _).symm

/-- The one-object limit presentation of `T` over `Discrete PUnit`. -/
def isLimitConstPUnit {C : Type*} [Category C] (Y : C) :
    IsLimit (Cone.mk Y ((Functor.const (Discrete PUnit.{u + 1})).map (𝟙 Y) :
      (Functor.const _).obj Y ⟶ (Functor.const (Discrete PUnit.{u + 1})).obj Y)) where
  lift s := s.π.app ⟨⟨⟩⟩
  fac s j := by rcases j with ⟨⟨⟩⟩; exact Category.comp_id _
  uniq s m hm := by rw [← hm ⟨⟨⟩⟩]; exact (Category.comp_id m).symm

/-- Admitting case: an affine `S`-scheme of finite type, with the one-object diagram, is a
(GLC II) placid affine `S`-scheme.
Catalogue: rt-con-locally-almost-finite-presentation-ind-placidness-factorizat. -/
theorem Prestack.isFlatPlacid_of_locallyOfFiniteType {S T : Scheme.{u}} [IsAffine T] (p : T ⟶ S)
    [LocallyOfFiniteType p] : Prestack.IsFlatPlacid p :=
  ⟨Discrete PUnit, inferInstance, inferInstance, (Functor.const _).obj T,
    (Functor.const _).map p, _, isLimitConstPUnit T, Iso.refl _,
    fun _ => ⟨inferInstanceAs (IsAffine T), inferInstanceAs (LocallyOfFiniteType p), by
      simp only [Iso.refl_inv, Functor.const_map_app, Category.id_comp]⟩,
    fun _ _ _ => inferInstanceAs (Flat (𝟙 T))⟩

/-- A (GLC II) placid affine `S`-scheme is affine: it is a limit of affine schemes.
Catalogue: rt-con-locally-almost-finite-presentation-ind-placidness-factorizat. -/
theorem Prestack.IsFlatPlacid.isAffine {S T : Scheme.{u}} {p : T ⟶ S}
    (h : Prestack.IsFlatPlacid p) : IsAffine T := by
  obtain ⟨A, _, _, U, q, c, hc, e, hU, -⟩ := h
  have : ∀ a, IsAffine (U.obj a) := fun a => (hU a).1
  have : IsAffine c.pt := Scheme.isAffine_of_isLimit _ hc
  exact .of_isIso e.inv

/-- The one-object ind-presentation of (the prestack of) a scheme. -/
def indPresentationSelf (T : Scheme.{u}) :
    IndPresentation Scheme.affinePoints (Scheme.affinePoints.obj T) where
  I := Discrete PUnit
  X := (Functor.const _).obj T
  isClosedEmbedding_map _ _ _ := by
    change AffineScheme.IsClosedEmbedding (Scheme.affinePoints.map (𝟙 T))
    rw [CategoryTheory.Functor.map_id]
    refine ⟨Functor.relativelyRepresentable.of_isIso _ _, fun a b g fst snd h => ?_⟩
    have := h.isIso_snd_of_isIso
    have := isIso_of_fully_faithful yoneda snd
    change IsClosedImmersion (AffineScheme.forgetToScheme.map snd)
    infer_instance
  ι := (Functor.constComp _ T Scheme.affinePoints).hom
  isColimit := isColimitOfPUnit _

/-- Admitting case: the prestack of an affine `S`-scheme of finite type is ind-placid over `S`.
Catalogue: rt-con-locally-almost-finite-presentation-ind-placidness-factorizat. -/
theorem Prestack.isIndPlacid_of_locallyOfFiniteType {S T : Scheme.{u}} [IsAffine T] (p : T ⟶ S)
    [LocallyOfFiniteType p] : Prestack.IsIndPlacid (Scheme.affinePoints.map p) :=
  ⟨⟨indPresentationSelf T, fun _ => inferInstanceAs (IsAffine T)⟩, Discrete PUnit, inferInstance,
    inferInstance, (Functor.const _).obj T, (Functor.constComp _ T Scheme.affinePoints).hom,
    ⟨isColimitOfPUnit _⟩,
    fun _ => ⟨p, Prestack.isFlatPlacid_of_locallyOfFiniteType p, (Category.id_comp _).symm⟩,
    fun _ _ _ => inferInstanceAs (LocallyOfFinitePresentation (𝟙 T))⟩

/-- Degenerate case: the initial prestack is not ind-placid over any `S`.
Catalogue: rt-con-locally-almost-finite-presentation-ind-placidness-factorizat. -/
theorem Prestack.not_isIndPlacid_emptyPrestack {S : Scheme.{u}}
    (q : opersEmptyPrestack.{u} ⟶ Scheme.affinePoints.obj S) : ¬ Prestack.IsIndPlacid q :=
  fun h => not_isIndScheme_emptyPrestack (h.1.elim fun P _ => ⟨P⟩)

/-- An ind-placid prestack is an ind-affine ind-scheme.
Catalogue: rt-con-locally-almost-finite-presentation-ind-placidness-factorizat. -/
theorem Prestack.IsIndPlacid.isIndAffine {S : Scheme.{u}} {Y : AffineScheme.{u}ᵒᵖ ⥤ Type u}
    {q : Y ⟶ Scheme.affinePoints.obj S} (h : Prestack.IsIndPlacid q) : IsIndAffine Y :=
  h.1

end IndPlacid

section Free

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {A : Type u}
  [CommRing A] [Algebra k A] {ρA : A →ₐ[k] A ⊗[k] H}

/-- A free object is, as an `A`-module, `A ⊗_k V` for a finite-dimensional `V`.
Catalogue: rt-def-subcategory-coh-gm-fr-free-objects. -/
theorem EquivariantCoherentModule.IsFree.exists_equiv {E : EquivariantCoherentModule k H ρA}
    (h : EquivariantCoherentModule.IsFree E) :
    ∃ V : Submodule k E.M, FiniteDimensional k V ∧ Nonempty (A ⊗[k] V ≃ₗ[A] E.M) := by
  obtain ⟨V, hV, -, hbij⟩ := h
  let φ : A ⊗[k] V →ₗ[A] E.M :=
    { toFun := TensorProduct.lift ((Algebra.lsmul k k E.M (A := A)).toLinearMap.compl₂ V.subtype)
      map_add' := map_add _
      map_smul' := fun a x => by
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul b v => simp [TensorProduct.smul_tmul']
        | add x y hx hy => simp only [smul_add, map_add, hx, hy, RingHom.id_apply] }
  exact ⟨V, hV, ⟨LinearEquiv.ofBijective φ hbij⟩⟩

/-- Free objects have free underlying `A`-modules.
Catalogue: rt-def-subcategory-coh-gm-fr-free-objects. -/
theorem EquivariantCoherentModule.IsFree.moduleFree {E : EquivariantCoherentModule k H ρA}
    (h : EquivariantCoherentModule.IsFree E) : Module.Free A E.M := by
  obtain ⟨V, -, ⟨e⟩⟩ := h.exists_equiv
  exact Module.Free.of_equiv e

/-- The `A`-rank of a free object `V ⊗ O` is `dim_k V`.
Catalogue: rt-def-subcategory-coh-gm-fr-free-objects. -/
theorem EquivariantCoherentModule.IsFree.finrank_eq [Nontrivial A]
    {E : EquivariantCoherentModule k H ρA} (h : EquivariantCoherentModule.IsFree E) :
    ∃ V : Submodule k E.M, Module.finrank A E.M = Module.finrank k V := by
  obtain ⟨V, -, ⟨e⟩⟩ := h.exists_equiv
  exact ⟨V, e.finrank_eq.symm.trans (Module.finrank_baseChange)⟩

/-- `N ⊗ P` is zero when `N` is. -/
theorem subsingleton_tensorProduct_left (R N P : Type*) [CommRing R] [AddCommGroup N]
    [Module R N] [AddCommGroup P] [Module R P] [Subsingleton N] :
    Subsingleton (N ⊗[R] P) := by
  refine ⟨fun a b => ?_⟩
  have h : ∀ z : N ⊗[R] P, z = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul m p => rw [Subsingleton.elim m 0, TensorProduct.zero_tmul]
    | add x y hx hy => rw [hx, hy, add_zero]
  rw [h a, h b]

/-- `N ⊗ P` is zero when `P` is. -/
theorem subsingleton_tensorProduct_right (R N P : Type*) [CommRing R] [AddCommGroup N]
    [Module R N] [AddCommGroup P] [Module R P] [Subsingleton P] :
    Subsingleton (N ⊗[R] P) := by
  refine ⟨fun a b => ?_⟩
  have h : ∀ z : N ⊗[R] P, z = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul n p => rw [Subsingleton.elim p 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  rw [h a, h b]

variable (ρA) in
/-- The zero object of `Coh^K(Spec A)`. -/
def EquivariantCoherentModule.zero : EquivariantCoherentModule k H ρA where
  M := PUnit.{u + 1}
  coact := 0
  coassoc := by
    have := subsingleton_tensorProduct_left k PUnit.{u + 1} (H ⊗[k] H)
    exact LinearMap.ext fun _ => Subsingleton.elim _ _
  counit := LinearMap.ext fun _ => Subsingleton.elim _ _
  coact_smul _ _ := by
    have := subsingleton_tensorProduct_left k PUnit.{u + 1} H
    exact Subsingleton.elim _ _

/-- Degenerate case: the zero object is free, on the sub-comodule `V = 0`.
Catalogue: rt-def-subcategory-coh-gm-fr-free-objects. -/
theorem EquivariantCoherentModule.isFree_zero :
    EquivariantCoherentModule.IsFree (EquivariantCoherentModule.zero ρA) := by
  have : Subsingleton (EquivariantCoherentModule.zero ρA).M :=
    inferInstanceAs (Subsingleton PUnit)
  have := subsingleton_tensorProduct_left k (EquivariantCoherentModule.zero ρA).M H
  refine ⟨⊥, inferInstance, fun _ _ => ⟨0, Subsingleton.elim _ _⟩, ?_, ?_⟩
  · have := subsingleton_tensorProduct_right k A (⊥ : Submodule k (zero ρA).M)
    exact fun a b _ => Subsingleton.elim a b
  · exact fun _ => ⟨0, Subsingleton.elim _ _⟩

end Free

section NotFree

variable {k : Type u} [Field k]

/-- `k` as a module over `k × k` through the first projection. -/
local instance fstModule : Module (k × k) k := Module.compHom k (RingHom.fst k k)

local instance fstTower : IsScalarTower k (k × k) k :=
  ⟨fun c a m => show (c • a).1 * m = c * (a.1 * m) by
    simp only [Prod.smul_fst, smul_eq_mul, mul_assoc]⟩

/-- The skyscraper `k = (k × k)/(0 × k)` on `Spec (k × k)` (two points), equivariant for the
trivial group `Spec k`. -/
def EquivariantCoherentModule.skyscraper :
    EquivariantCoherentModule k k (Algebra.TensorProduct.rid k k (k × k)).symm.toAlgHom where
  M := k
  coact := (TensorProduct.rid k k).symm.toLinearMap
  coassoc := by ext; simp
  counit := by ext; simp
  coact_smul a m := by simp [TensorProduct.homTensorHomMap_apply]
  finite := Module.Finite.of_restrictScalars_finite k (k × k) k

/-- A non-free object: the skyscraper at one of the two points of `Spec (k × k)` has
`k`-dimension `1`, while any `A ⊗ V` has even `k`-dimension.
Catalogue: rt-def-subcategory-coh-gm-fr-free-objects. -/
theorem EquivariantCoherentModule.not_isFree_skyscraper :
    ¬ EquivariantCoherentModule.IsFree (EquivariantCoherentModule.skyscraper (k := k)) := by
  rintro ⟨V, hV, -, hbij⟩
  have h := (LinearEquiv.ofBijective _ hbij).finrank_eq
  have h1 : Module.finrank k (EquivariantCoherentModule.skyscraper (k := k)).M = 1 :=
    Module.finrank_self k
  rw [h1, Module.finrank_tensorProduct, Module.finrank_prod, Module.finrank_self] at h
  omega

end NotFree

section GmLine

open LaurentPolynomial Polynomial

variable (k : Type*) [Field k]

/-- The gmDilation coaction `k[X] → k[X] ⊗ k[T, T⁻¹]`, `X ↦ X ⊗ T`, of `𝔾_m` on `𝔸¹`. -/
def gmDilation : k[X] →ₐ[k] k[X] ⊗[k] k[T;T⁻¹] :=
  Polynomial.aeval (Polynomial.X ⊗ₜ[k] (T 1 : k[T;T⁻¹]))

variable {k}

theorem gmDilation_monomial (j : ℕ) (c : k) :
    gmDilation k (monomial j c) = monomial j c ⊗ₜ[k] (T j : k[T;T⁻¹]) := by
  rw [gmDilation, aeval_monomial, Algebra.TensorProduct.algebraMap_apply,
    Algebra.TensorProduct.tmul_pow, T_pow, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    Polynomial.algebraMap_eq, C_mul_X_pow_eq_monomial]

/-- The coaction of `O(n)`: `p ↦ ρA(p) · (1 ⊗ Tⁿ)`. -/
def gmTwistCoact (n : ℤ) : k[X] →ₗ[k] k[X] ⊗[k] k[T;T⁻¹] :=
  LinearMap.mulRight k (1 ⊗ₜ[k] (T n : k[T;T⁻¹])) ∘ₗ (gmDilation k).toLinearMap

theorem gmTwistCoact_monomial (n : ℤ) (j : ℕ) (c : k) :
    gmTwistCoact n (monomial j c) = monomial j c ⊗ₜ[k] (T (j + n) : k[T;T⁻¹]) := by
  rw [gmTwistCoact, LinearMap.comp_apply, AlgHom.toLinearMap_apply, gmDilation_monomial,
    LinearMap.mulRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← T_add]

theorem gmTwistCoact_smul (n : ℤ) (a m : k[X]) :
    gmTwistCoact n (a • m) = homTensorHomMap (σ₁₂ := RingHom.id k) (M := k[X]) (N := k[T;T⁻¹])
      (M₂ := k[X]) (N₂ := k[T;T⁻¹])
      (TensorProduct.map (Algebra.lsmul k k k[X]).toLinearMap (LinearMap.mul k k[T;T⁻¹])
        (gmDilation k a)) (gmTwistCoact n m) := by
  have key : ∀ x y : k[X] ⊗[k] k[T;T⁻¹], homTensorHomMap (σ₁₂ := RingHom.id k) (M := k[X])
      (N := k[T;T⁻¹]) (M₂ := k[X]) (N₂ := k[T;T⁻¹])
      (TensorProduct.map (Algebra.lsmul k k k[X]).toLinearMap (LinearMap.mul k k[T;T⁻¹]) x) y =
      x * y := by
    intro x y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', add_mul]
    | tmul a h =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' => simp only [map_add, hy, hy', mul_add]
      | tmul b h' => simp
  rw [key, gmTwistCoact, LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply, smul_eq_mul, map_mul, LinearMap.mulRight_apply,
    LinearMap.mulRight_apply, mul_assoc]

/-- The `𝔾_m`-equivariant line bundle `O(n)` on `𝔸¹` (gmDilation action): the free rank-one
`k[X]`-module with coaction `c Xʲ ↦ c Xʲ ⊗ T^{j+n}`. -/
def gmLineBundle (n : ℤ) :
    EquivariantCoherentModule k k[T;T⁻¹] (gmDilation k) where
  M := k[X]
  coact := gmTwistCoact n
  coassoc := by
    apply Polynomial.lhom_ext'
    intro j
    ext
    simp [gmTwistCoact_monomial]
  counit := by
    apply Polynomial.lhom_ext'
    intro j
    ext
    simp [gmTwistCoact_monomial]
  coact_smul := gmTwistCoact_smul n

/-- Admitting case: `O(n)` is free, on the sub-comodule `V = k · 1` of constants.
Catalogue: rt-def-subcategory-coh-gm-fr-free-objects. -/
theorem gmLineBundle_isFree (n : ℤ) :
    EquivariantCoherentModule.IsFree (gmLineBundle (k := k) n) := by
  let f := Algebra.linearMap k k[X]
  have hf : Function.Injective f := (algebraMap k k[X]).injective
  let e : LinearMap.range f ≃ₗ[k] k := (LinearEquiv.ofInjective f hf).symm
  refine ⟨LinearMap.range f, LinearEquiv.finiteDimensional e.symm, ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩
    refine ⟨⟨f c, c, rfl⟩ ⊗ₜ (T n : k[T;T⁻¹]), ?_⟩
    change f c ⊗ₜ[k] (T n : k[T;T⁻¹]) = gmTwistCoact n (f c)
    rw [Algebra.linearMap_apply, Polynomial.algebraMap_eq, ← Polynomial.monomial_zero_left,
      gmTwistCoact_monomial, Nat.cast_zero, zero_add]
  · let g : k[X] ⊗[k] LinearMap.range f ≃ₗ[k] k[X] :=
      (TensorProduct.congr (LinearEquiv.refl k k[X]) e).trans (TensorProduct.rid k k[X])
    change Function.Bijective (TensorProduct.lift
      ((Algebra.lsmul k k k[X] (A := k[X])).toLinearMap.compl₂ (LinearMap.range f).subtype))
    convert g.bijective using 2
    funext x
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a v =>
      obtain ⟨c, rfl⟩ := (LinearEquiv.ofInjective f hf).surjective v
      have h1 : g (a ⊗ₜ (LinearEquiv.ofInjective f hf) c) = c • a := by
        simp only [g, e, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
          LinearEquiv.refl_apply, LinearEquiv.symm_apply_apply, TensorProduct.rid_tmul]
      rw [h1]
      change a * f c = c • a
      rw [Algebra.linearMap_apply, Algebra.smul_def, mul_comm]

variable (k) in
/-- Multiplication by the coordinate `X` on `k[X]`, as a `k[X]`-linear map. -/
def gmXMul : k[X] →ₗ[k[X]] k[X] := (Polynomial.X : k[X]) • LinearMap.id

/-- Multiplication by the coordinate `X`, an equivariant map `O(n+1) → O(n)` of `𝔾_m`-equivariant
line bundles on `𝔸¹`. -/
def gmLineMulX (n : ℤ) :
    EquivariantCoherentModule.Hom (gmLineBundle (k := k) (n + 1))
      (gmLineBundle n) where
  toLinearMap := gmXMul k
  comm m := by
    have h : ((gmXMul k).restrictScalars k).rTensor k[T;T⁻¹] ∘ₗ gmTwistCoact (n + 1) =
        gmTwistCoact n ∘ₗ (gmXMul k).restrictScalars k := by
      apply Polynomial.lhom_ext'
      intro j
      ext
      simp only [LinearMap.comp_apply, gmTwistCoact_monomial, LinearMap.rTensor_tmul,
        gmXMul, LinearMap.restrictScalars_apply, LinearMap.smul_apply, LinearMap.id_apply,
        smul_eq_mul, X_mul_monomial]
      congr 2
      push_cast
      ring
    exact congrArg (· m) h

/-- An object of `Coh^{𝔾_m}(𝔸¹)` over `ℚ`: the twisted line bundle `O(1)` on the line with the
gmDilation action of `𝔾_m = Spec ℚ[T, T⁻¹]` — Bezrukavnikov–Finkelberg's `Coh^{Ǧ×𝔾_m}(ǧ*)` for
`Ǧ = 𝔾_m` (`ǧ* = 𝔸¹`, trivial coadjoint action), `O(1) = χ ⊗ O`, `χ` the weight-one character. -/
def gmLineBundleOneRat :
    EquivariantCoherentModule ℚ ℚ[T;T⁻¹] (gmDilation ℚ) :=
  gmLineBundle 1

/-- A morphism of `Coh^{𝔾_m}(𝔸¹)` over `ℚ`: multiplication by the coordinate `X`,
`O(1) → O(0)`, the inclusion of the ideal sheaf of the origin twisted to be equivariant. -/
def gmLineMulXRat :
    EquivariantCoherentModule.Hom (gmLineBundle (k := ℚ) 1) (gmLineBundle 0) :=
  gmLineMulX 0

end GmLine

end AlgebraicGeometry
