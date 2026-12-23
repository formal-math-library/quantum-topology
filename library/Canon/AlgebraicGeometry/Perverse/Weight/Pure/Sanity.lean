import Canon.AlgebraicGeometry.Perverse.Weight.Basic.Sanity
import Canon.AlgebraicGeometry.Perverse.Weight.Pure
import Canon.Lemmas.ComplementaryLemmas.AdicSheaves.ConstantStalk
import Canon.Lemmas.MasbaumReid.PadicLift
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.NumberTheory.Padics.Hensel

namespace WeightPureSanity

universe u

open CategoryTheory Limits Polynomial Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open WeightBasicSanity ComplementaryLemmas ComplementaryLemmas.AdicSheaves

/-- The characteristic polynomial of an endomorphism of the zero space is `1`. -/
theorem charpoly_eq_one_of_subsingleton {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Subsingleton V] (f : Module.End K V) : f.charpoly = 1 :=
  eq_one_of_monic_natDegree_zero f.charpoly_monic
    (by rw [LinearMap.charpoly_natDegree, Module.finrank_zero_of_subsingleton])

/-- On a line, the characteristic polynomial of `a · id` is `X - a`. -/
theorem charpoly_smul_id_of_finrank_eq_one {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] (hV : Module.finrank K V = 1) (a : K) :
    (a • LinearMap.id : Module.End K V).charpoly = X - C a := by
  have hm := LinearMap.charpoly_monic (a • LinearMap.id : Module.End K V)
  have hd : (a • LinearMap.id : Module.End K V).charpoly.natDegree = 1 := by
    rw [LinearMap.charpoly_natDegree, hV]
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hr : (a • LinearMap.id : Module.End K V).charpoly.IsRoot a :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly _ a).1
      (Module.End.hasEigenvalue_of_hasEigenvector
        (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 (by simp), hv⟩))
  rw [hm.eq_X_add_C hd] at hr ⊢
  have h0 : (a • LinearMap.id : Module.End K V).charpoly.coeff 0 = -a := by
    simp only [IsRoot.def, eval_add, eval_X, eval_C] at hr
    linear_combination hr
  rw [h0, map_neg, sub_eq_add_neg]

/-- A rational number is pure of weight `w` relative to `q` exactly if `|a| = q^{w/2}`. -/
theorem isWeilNumber_ratCast_iff {K : Type*} [Field K] [CharZero K] {q : ℕ} {w : ℤ} {a : ℚ} :
    IsWeilNumber q w (a : K) ↔ |(a : ℝ)| = (q : ℝ) ^ ((w : ℝ) / 2) := by
  have h (z : ℂ) : aeval z (minpoly ℚ (a : K)) = 0 ↔ z = a := by
    rw [← eq_ratCast (algebraMap ℚ K) a, minpoly.eq_X_sub_C K a, map_sub, aeval_X, aeval_C,
      eq_ratCast, sub_eq_zero]
  have h' : ‖((a : ℚ) : ℂ)‖ = |(a : ℝ)| := by
    rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨fun H => h'.symm.trans (H.2 _ ((h _).2 rfl)), fun H => ⟨?_, fun z hz => ?_⟩⟩
  · rw [← eq_ratCast (algebraMap ℚ K) a]
    exact isAlgebraic_algebraMap a
  · rw [(h z).1 hz, h', H]

/-- `1/3` is not an algebraic integer. -/
theorem not_isIntegral_algebraMap_third (L : Type*) [Field L] [CharZero L] :
    ¬ IsIntegral ℤ (algebraMap ℚ L (1 / 3)) := by
  intro h
  have h' : IsIntegral ℤ (1 / 3 : ℚ) :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ L) (algebraMap ℚ L).injective).1 h
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h'
  have h3 : ((3 * y : ℤ) : ℚ) = 1 := by
    push_cast
    rw [← eq_intCast (algebraMap ℤ ℚ) y, hy]
    norm_num
  have : 3 * y = 1 := by exact_mod_cast h3
  omega

/-- A linear map intertwining two endomorphisms intertwines every polynomial in them. -/
theorem comp_aeval_of_comp_eq {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {T : Module.End K V} {S : Module.End K W} (p : V →ₗ[K] W)
    (h : p ∘ₗ T = S ∘ₗ p) (P : K[X]) : p ∘ₗ aeval T P = aeval S P ∘ₗ p := by
  have hpow : ∀ n : ℕ, p ∘ₗ (T ^ n) = (S ^ n) ∘ₗ p := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc, h, LinearMap.comp_assoc]
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hP, hQ]
  | monomial n a =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.comp_smul, LinearMap.smul_comp, hpow]

/-- On a short exact sequence `0 → V₁ → V → V₂ → 0` of finite-dimensional spaces with compatible
endomorphisms, every eigenvalue (in any field extension) of the middle one is an eigenvalue of
an outer one. -/
theorem mem_aroots_of_exact {K V₁ V V₂ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V] [Module K V] [AddCommGroup V₂] [Module K V₂] [Module.Finite K V₁]
    [Module.Finite K V] [Module.Finite K V₂] {T₁ : Module.End K V₁} {T : Module.End K V}
    {T₂ : Module.End K V₂} (i : V₁ →ₗ[K] V) (p : V →ₗ[K] V₂) (hex : Function.Exact i p)
    (h₁ : i ∘ₗ T₁ = T ∘ₗ i) (h₂ : p ∘ₗ T = T₂ ∘ₗ p) (L : Type*) [Field L] [Algebra K L]
    {α : L} (hα : α ∈ T.charpoly.aroots L) :
    α ∈ T₁.charpoly.aroots L ∨ α ∈ T₂.charpoly.aroots L := by
  have hzero : aeval T (T₁.charpoly * T₂.charpoly) = 0 := by
    ext v
    rw [map_mul, Module.End.mul_apply]
    have hv : p (aeval T T₂.charpoly v) = 0 := by
      have := congrArg (fun f => f v) (comp_aeval_of_comp_eq p h₂ T₂.charpoly)
      simp only [LinearMap.comp_apply] at this
      rw [this, LinearMap.aeval_self_charpoly, LinearMap.zero_apply]
    obtain ⟨w, hw⟩ := (hex _).1 hv
    have := congrArg (fun f => f w) (comp_aeval_of_comp_eq i h₁ T₁.charpoly)
    simp only [LinearMap.comp_apply] at this
    rw [← hw, ← this, LinearMap.aeval_self_charpoly, LinearMap.zero_apply, map_zero,
      LinearMap.zero_apply]
  have hroot : Module.End.HasEigenvalue (T.baseChange L) α := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, LinearMap.charpoly_baseChange,
      IsRoot.def, eval_map, ← aeval_def]
    exact ((mem_aroots'.1 hα).2)
  obtain ⟨x, hx⟩ := hroot.exists_hasEigenvector
  have hP := Module.End.aeval_apply_of_hasEigenvector
    (p := (T₁.charpoly * T₂.charpoly).map (algebraMap K L)) hx
  have hb : aeval (T.baseChange L) ((T₁.charpoly * T₂.charpoly).map (algebraMap K L)) =
      (aeval T (T₁.charpoly * T₂.charpoly)).baseChange L := by
    induction T₁.charpoly * T₂.charpoly using Polynomial.induction_on' with
    | add P Q hP hQ => rw [Polynomial.map_add, map_add, map_add, hP, hQ, LinearMap.baseChange_add]
    | monomial n a =>
      simp only [Polynomial.map_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, LinearMap.baseChange_smul, LinearMap.baseChange_pow,
        smul_one_smul]
  rw [hb, hzero, LinearMap.baseChange_zero, LinearMap.zero_apply, eq_comm, smul_eq_zero] at hP
  have h0 : aeval α (T₁.charpoly * T₂.charpoly) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    exact hP.resolve_right hx.2
  rw [map_mul, mul_eq_zero] at h0
  rcases h0 with h0 | h0
  · exact Or.inl (mem_aroots'.2 ⟨(T₁.charpoly_monic.map _).ne_zero, h0⟩)
  · exact Or.inr (mem_aroots'.2 ⟨(T₂.charpoly_monic.map _).ne_zero, h0⟩)

/-- `2` is not `3^{w/2}` for any integer `w` (`4` is not a power of `3`). -/
theorem rpow_three_ne_two (w : ℤ) : (3 : ℝ) ^ ((w : ℝ) / 2) ≠ 2 := by
  intro h
  have h4 : (3 : ℝ) ^ (w : ℝ) = 4 := by
    rw [show (w : ℝ) = (w : ℝ) / 2 * 2 by ring, Real.rpow_mul (by norm_num), h]
    norm_num
  rw [Real.rpow_intCast] at h4
  rcases w with k | k
  · rw [Int.ofNat_eq_natCast, zpow_natCast] at h4
    have h4' : 3 ^ k = 4 := by exact_mod_cast h4
    rcases k with _ | k
    · norm_num at h4'
    · have := dvd_pow_self 3 (Nat.succ_ne_zero k)
      rw [h4'] at this
      norm_num at this
  · rw [zpow_negSucc] at h4
    have : (1 : ℝ) ≤ 3 ^ (k + 1) := one_le_pow₀ (by norm_num)
    have : ((3 : ℝ) ^ (k + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
    linarith

/-- On an invariant subspace an endomorphism has no eigenvalues but its own. -/
theorem mem_aroots_of_injective {K V₁ V : Type*} [Field K] [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V] [Module K V] [Module.Finite K V₁] [Module.Finite K V] {T₁ : Module.End K V₁}
    {T : Module.End K V} (i : V₁ →ₗ[K] V) (hi : Function.Injective i) (h : i ∘ₗ T₁ = T ∘ₗ i)
    (L : Type*) [Field L] [Algebra K L] {α : L} (hα : α ∈ T₁.charpoly.aroots L) :
    α ∈ T.charpoly.aroots L := by
  have hroot : Module.End.HasEigenvalue (T₁.baseChange L) α := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, LinearMap.charpoly_baseChange,
      IsRoot.def, eval_map, ← aeval_def]
    exact (mem_aroots'.1 hα).2
  obtain ⟨x, hx⟩ := hroot.exists_hasEigenvector
  have hi' : Function.Injective (i.baseChange L) :=
    Module.Flat.lTensor_preserves_injective_linearMap i hi
  have h' : T.baseChange L (i.baseChange L x) = α • i.baseChange L x := by
    rw [← map_smul, ← hx.apply_eq_smul, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
      ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, h]
  refine mem_aroots'.2 ⟨(T.charpoly_monic.map _).ne_zero, ?_⟩
  rw [aeval_def, ← eval_map, ← LinearMap.charpoly_baseChange, ← IsRoot.def,
    ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  exact Module.End.hasEigenvalue_of_hasEigenvector (Module.End.hasEigenvector_iff.2
    ⟨Module.End.mem_eigenspace_iff.2 h', fun h0 => hx.2 (hi' (by rw [h0, map_zero]))⟩)

section Iterate

variable {α : Type*} {f : α → α}

/-- Iterated maps are natural. -/
theorem iterateMap_comp {C : Type*} [Category* C] {F G : α → C} {t : ∀ x, F (f x) ⟶ F x}
    {s : ∀ x, G (f x) ⟶ G x} (p : ∀ x, F x ⟶ G x) (h : ∀ x, t x ≫ p x = p (f x) ≫ s x)
    (n : ℕ) (x : α) : iterateMap t n x ≫ p x = p (f^[n] x) ≫ iterateMap s n x := by
  induction n generalizing x with
  | zero => exact (Category.id_comp _).trans (Category.comp_id _).symm
  | succ n ih =>
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h x)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (ih (f x))).trans (Category.assoc _ _ _))

/-- So are they at a periodic point. -/
theorem iterateMap_naturality {C : Type*} [Category* C] {F G : α → C} {t : ∀ x, F (f x) ⟶ F x}
    {s : ∀ x, G (f x) ⟶ G x} (p : ∀ x, F x ⟶ G x) (h : ∀ x, t x ≫ p x = p (f x) ≫ s x)
    (n : ℕ) (x : α) (hx : f^[n] x = x) :
    (eqToHom (congrArg F hx.symm) ≫ iterateMap t n x) ≫ p x =
      p x ≫ eqToHom (congrArg G hx.symm) ≫ iterateMap s n x := by
  rw [Category.assoc, iterateMap_comp p h, ← Category.assoc, ← Category.assoc,
    eqToHom_naturality p hx.symm]

/-- Multiples of identifications are composed by multiplying the scalars. -/
theorem smul_eqToHom_comp {E : Type u} [Field E] {A B C : ModuleCat.{u} E} (h : A = B) (h' : B = C)
    (c d : E) : (c • eqToHom h) ≫ (d • eqToHom h') = (c * d) • eqToHom (h.trans h') := by
  subst h h'
  simp [smul_smul, mul_comm]

variable {E : Type u} [Field E] {F : α → ModuleCat.{u} E} {t : ∀ x, F (f x) ⟶ F x} {c : E}
  (hf : ∀ x, f x = x) (h : ∀ x, t x = c • eqToHom (congrArg F (hf x)))

include h

/-- If the maps are one scalar, the iterated maps are its powers. -/
theorem iterateMap_of_scalar (n : ℕ) (x : α) (hx : f^[n] x = x) :
    iterateMap t n x = c ^ n • eqToHom (congrArg F hx) := by
  induction n generalizing x with
  | zero => exact (one_smul E _).symm.trans (congrArg (· • _) (pow_zero c).symm)
  | succ n ih =>
    have hx' : f^[n] (f x) = f x := (hx.trans (hf x).symm)
    rw [pow_succ]
    exact (congrArg₂ (· ≫ ·) (ih (f x) hx') (h x)).trans (smul_eqToHom_comp _ _ _ _)

/-- So are they at a periodic point. -/
theorem hom_iterateMap_of_scalar (n : ℕ) (x : α) (hx : f^[n] x = x) :
    (eqToHom (congrArg F hx.symm) ≫ iterateMap t n x).hom = c ^ n • LinearMap.id := by
  rw [iterateMap_of_scalar hf h n x hx, Linear.comp_smul, eqToHom_trans, eqToHom_refl,
    ModuleCat.hom_smul, ModuleCat.hom_id]

end Iterate

section Stalks

variable {X : Scheme.{u}} {R : Type u} [CommRing R]

/-- The identity does not move geometric points. -/
theorem map_id_geometricPoint (x : X.GeometricPoint) : x.map (𝟙 X) = x :=
  congrArg (GeometricPoint.mk x.field) (Category.comp_id x.hom)

set_option backward.isDefEq.respectTransparency.types false in
/-- Base change along the identity is the first projection. -/
theorem pullbackIdIso_hom_app_left (U : X.Etale) :
    ((pullbackIdIso X).hom.app U).left = pullback.fst U.hom (𝟙 X) := by
  have h := Adjunction.rightAdjointUniq_hom_app_counit
    (MorphismProperty.Over.mapPullbackAdj (P := @AlgebraicGeometry.Etale) (Q := ⊤) (𝟙 X)
      (MorphismProperty.id_mem _ X) trivial)
    (Adjunction.id.ofNatIsoLeft
      (MorphismProperty.Over.mapId (P := @AlgebraicGeometry.Etale) ⊤ X).symm) U
  have h' := congrArg (fun f => f.left) h
  simp at h'
  exact h'

/-- Germs at equal points. -/
theorem toPresheafFiber_eqToHom {Ω : Type u} [Field Ω] [IsSepClosed Ω] {x y : Spec (.of Ω) ⟶ X}
    (h : x = y) (U : X.Etale) (u : (pointSmallEtale x).fiber.obj U)
    (P : X.Etaleᵒᵖ ⥤ ModuleCat.{u} R) :
    (pointSmallEtale x).toPresheafFiber U u P ≫ eqToHom (by rw [h]) =
      (pointSmallEtale y).toPresheafFiber U (Over.homMk u.left ((Over.w u).trans h)) P := by
  subst h
  exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
/-- For `φ = 𝟙` the map `(φ_* P)_{φ(x)} → P_x` is the identification of the stalks. -/
theorem directImageStalkMap_id (x : X.GeometricPoint) (P : X.Etaleᵒᵖ ⥤ ModuleCat.{u} R) :
    (pointSmallEtale (x.map (𝟙 X)).hom).presheafFiber.map
        ((directImageIdIso X (ModuleCat.{u} R)).inv.app P) ≫
      (𝟙 X : X ⟶ X).directImageStalkMap _ x P = eqToHom (by
        rw [show (x.map (𝟙 X)).hom = x.hom from Category.comp_id x.hom]; rfl) := by
  apply GrothendieckTopology.Point.presheafFiber_hom_ext
  intro U u
  rw [GrothendieckTopology.Point.toPresheafFiber_naturality_assoc]
  refine (congrArg (_ ≫ ·)
    (GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc _ _ _ _ _)).trans ?_
  refine Eq.trans ?_ (toPresheafFiber_eqToHom (Category.comp_id x.hom) U u P).symm
  refine ((pointSmallEtale x.hom).toPresheafFiber_w ((pullbackIdIso X).hom.app U) _ P).trans ?_
  refine congrArg (fun v => (pointSmallEtale x.hom).toPresheafFiber U v P) ?_
  apply Over.OverMorphism.ext
  change pullback.lift u.left x.hom (Over.w u) ≫ ((pullbackIdIso X).hom.app U).left = u.left
  rw [pullbackIdIso_hom_app_left]
  exact pullback.lift_fst _ _ _

variable (E : Type u) [Field E] [CharZero E] [Algebra R E] (ℓ : ℕ) [NeZero ℓ]

omit [CharZero E] in
/-- A map of stalks of systems that identifies the stalks on all levels identifies the stalks. -/
theorem map_eq_eqToHom {x y : X.GeometricPoint} (h : x = y) (S : ℕᵒᵖ ⥤ X.Etaleᵒᵖ ⥤ ModuleCat.{u} R)
    (α : S ⋙ (pointSmallEtale x.hom).presheafFiber ⟶ S ⋙ (pointSmallEtale y.hom).presheafFiber)
    (hα : ∀ n, α.app n = eqToHom (by rw [h])) :
    (lim ⋙ ModuleCat.extendScalars (algebraMap R E)).map α =
      eqToHom (congrArg (fun z => (levelStalk E z).obj S) h) := by
  subst h
  rw [show α = 𝟙 _ from NatTrans.ext (funext hα)]
  exact CategoryTheory.Functor.map_id _ _

omit [CharZero E] in
/-- For `φ = 𝟙` the map of stalks `(φ_* F)_{φ(x)} → F_x` of a system is their identification. -/
theorem levelFrobenius_id (x : X.GeometricPoint) (S : ℕᵒᵖ ⥤ X.Etaleᵒᵖ ⥤ ModuleCat.{u} R) :
    (levelStalk E (x.map (𝟙 X))).map (Functor.whiskerLeft S (directImageIdIso X _).inv) ≫
      (levelFrobenius E (𝟙 X) x).app S =
    eqToHom (congrArg (fun z => (levelStalk E z).obj S) (map_id_geometricPoint x)) := by
  refine ((lim ⋙ ModuleCat.extendScalars (algebraMap R E)).map_comp _ _).symm.trans ?_
  exact map_eq_eqToHom E (map_id_geometricPoint x) S _ fun n => directImageStalkMap_id x (S.obj n)

/-- An identification with the identity functor before isogeny. -/
theorem mapIsogeniesIdIso_inv_app {C : Type*} [Category* C] [Preadditive C] (F : C ⥤ C)
    [F.Additive] (e : F ≅ 𝟭 C) (ℓ : ℕ) (A : C) :
    (mapIsogeniesIdIso F e ℓ).inv.app ((MorphismProperty.isogenies C ℓ).Q.obj A) =
      (MorphismProperty.isogenies C ℓ).Q.map (e.inv.app A) := by
  have h : (MorphismProperty.isogenies C ℓ).Q ⋙ mapIsogenies F ℓ =
      F ⋙ (MorphismProperty.isogenies C ℓ).Q := Localization.Construction.fac _ _
  let : Localization.Lifting (MorphismProperty.isogenies C ℓ).Q (MorphismProperty.isogenies C ℓ)
      (F ⋙ (MorphismProperty.isogenies C ℓ).Q) (mapIsogenies F ℓ) := ⟨eqToIso h⟩
  refine (Localization.liftNatTrans_app _ _ _ _ _ _ _ A).trans ((Category.id_comp _).trans ?_)
  refine (congrArg (_ ≫ ·) (eqToHom_app h.symm A)).trans ((Category.comp_id _).trans ?_)
  exact Category.id_comp _

omit [CharZero E] in
open ChangeOfRings in
/-- Scalars of the ring act on the stalk of a system as scalars of the field. -/
theorem levelStalk_map_smul (x : X.GeometricPoint) {S T : ℕᵒᵖ ⥤ X.Etaleᵒᵖ ⥤ ModuleCat.{u} R}
    (r : R) (f : S ⟶ T) :
    (levelStalk E x).map (r • f) =
      algebraMap R E r • (levelStalk E x).map f := by
  have h₁ {P Q : X.Etaleᵒᵖ ⥤ ModuleCat.{u} R} (g : P ⟶ Q) :
      (pointSmallEtale x.hom).presheafFiber.map (r • g) =
        r • (pointSmallEtale x.hom).presheafFiber.map g := by
    apply GrothendieckTopology.Point.presheafFiber_hom_ext
    intro U y
    simp [NatTrans.app_smul]
  have h₂ {P Q : ℕᵒᵖ ⥤ ModuleCat.{u} R} (g : P ⟶ Q) : lim.map (r • g) = r • lim.map g := by
    apply limit.hom_ext
    intro n
    simp [NatTrans.app_smul]
  have h₃ {P Q : ModuleCat.{u} R} (g : P ⟶ Q) :
      (ModuleCat.extendScalars (algebraMap R E)).map (r • g) =
        algebraMap R E r • (ModuleCat.extendScalars (algebraMap R E)).map g := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro m
    exact (TensorProduct.smul_tmul (R := R) (R' := R) (M := (ModuleCat.restrictScalars
      (algebraMap R E)).obj (ModuleCat.of E E)) r (1 : E) (g m)).symm
  refine Eq.trans ?_ (h₃ _)
  refine congrArg (ModuleCat.extendScalars (algebraMap R E)).map (Eq.trans ?_ (h₂ _))
  refine congrArg lim.map (NatTrans.ext (funext fun n => ?_))
  exact h₁ (f.app n)

/-- Scalars of the ring act on the stalk of a system up to isogeny as scalars of the field. -/
theorem systemStalk_map_systemScalar (x : X.GeometricPoint) (r : R) (T : EtaleSystem X R ℓ) :
    (systemStalk E ℓ x).map ((systemScalar X ℓ r).app T) = algebraMap R E r • 𝟙 _ := by
  obtain ⟨S, rfl⟩ := (Localization.Construction.objEquiv _).surjective T
  exact (congrArg (systemStalk E ℓ x).map (systemScalar_app ℓ r S)).trans
    ((systemStalk_map E ℓ x (r • 𝟙 S)).trans ((levelStalk_map_smul E _ r (𝟙 S)).trans
      (congrArg (algebraMap R E r • ·) ((levelStalk E x).map_id S))))

/-- For `φ = 𝟙` the map of stalks `(φ_* F)_{φ(x)} → F_x` up to isogeny is their identification. -/
theorem systemFrobenius_id (x : X.GeometricPoint) (T : EtaleSystem X R ℓ) :
    (systemStalk E ℓ (x.map (𝟙 X))).map ((systemDirectImageIdIso X R ℓ).inv.app T) ≫
      (systemFrobenius E ℓ (𝟙 X) x).app T =
    eqToHom (congrArg (fun z => (systemStalk E ℓ z).obj T) (map_id_geometricPoint x)) := by
  obtain ⟨S, rfl⟩ := (Localization.Construction.objEquiv _).surjective T
  have : ((Functor.whiskeringRight ℕᵒᵖ _ _).obj
    ((𝟙 X : X ⟶ X).etaleDirectImage (ModuleCat.{u} R))).Additive := ⟨rfl⟩
  have h₁ : (systemStalk E ℓ (x.map (𝟙 X))).map ((systemDirectImageIdIso X R ℓ).inv.app
      ((MorphismProperty.isogenies _ ℓ).Q.obj S)) =
      (levelStalk E (x.map (𝟙 X))).map (Functor.whiskerLeft S (directImageIdIso X _).inv) :=
    (congrArg (systemStalk E ℓ (x.map (𝟙 X))).map (mapIsogeniesIdIso_inv_app _
      ((Functor.whiskeringRight _ _ _).mapIso (directImageIdIso X _)) ℓ S)).trans
        (systemStalk_map E ℓ (x.map (𝟙 X)) (Functor.whiskerLeft S (directImageIdIso X _).inv))
  have h₂ : (systemFrobenius E ℓ (𝟙 X) x).app ((MorphismProperty.isogenies _ ℓ).Q.obj S) =
      (levelFrobenius E (𝟙 X) x).app S := Localization.Construction.NatTransExtension.app_eq _ _
  exact (congrArg₂ (· ≫ ·) h₁ h₂).trans (levelFrobenius_id E x S)

variable {E ℓ} {φ : X ⟶ X} {I : Ideal R}

section Naturality

variable {F G : StrictWeilSheaf φ I ℓ} (f : F ⟶ G)

/-- The Frobenius between stalks is natural. -/
theorem frobeniusStalkMap_naturality (x : X.GeometricPoint) :
    F.frobeniusStalkMap E x ≫ StrictWeilSheaf.stalkMap E f x =
      StrictWeilSheaf.stalkMap E f (x.map φ) ≫ G.frobeniusStalkMap E x := by
  have h := congrArg (systemStalk E ℓ (x.map φ)).map f.comm
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at h
  have h' := (systemFrobenius E ℓ φ x).naturality ((toEtaleSystem I ℓ).map f.hom)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h'.symm).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _))

/-- `Fr^n` commutes with the maps of stalks. -/
theorem frobeniusPow_naturality (n : ℕ) (x : X.GeometricPoint)
    (hx : (GeometricPoint.map φ)^[n] x = x) :
    (StrictWeilSheaf.stalkMap E f x).hom ∘ₗ F.frobeniusPow E n x hx =
      G.frobeniusPow E n x hx ∘ₗ (StrictWeilSheaf.stalkMap E f x).hom := by
  have h := iterateMap_naturality (F := F.stalk E) (G := G.stalk E) (t := F.frobeniusStalkMap E)
    (s := G.frobeniusStalkMap E) (StrictWeilSheaf.stalkMap E f) (frobeniusStalkMap_naturality f) n x
    hx
  rw [StrictWeilSheaf.frobeniusPow, StrictWeilSheaf.frobeniusPow, ← ModuleCat.hom_comp, h,
    ModuleCat.hom_comp]

end Naturality

section Scalar

variable {F : EConstructibleSheaf X I ℓ} {a : F ≅ F} {r : R}
  (h : (toEtaleSystem I ℓ).map a.hom = (systemScalar X ℓ r).app ((toEtaleSystem I ℓ).obj F))

include h

/-- A scalar as automorphism acts on the stalks as this scalar. -/
theorem systemStalk_map_of_scalar (x : X.GeometricPoint) :
    (systemStalk E ℓ x).map ((toEtaleSystem I ℓ).map a.hom) =
      algebraMap R E r • 𝟙 ((systemStalk E ℓ x).obj ((toEtaleSystem I ℓ).obj F)) :=
  (congrArg (systemStalk E ℓ x).map h).trans (systemStalk_map_systemScalar E ℓ _ r _)

/-- For `φ = 𝟙` and a scalar as Frobenius, the Frobenius between stalks is this scalar. -/
theorem frobeniusStalkMap_of_scalar (x : X.GeometricPoint) :
    (weilSheafOfAut F a).frobeniusStalkMap E x = algebraMap R E r •
      eqToHom (congrArg ((weilSheafOfAut F a).stalk E) (map_id_geometricPoint x)) := by
  have h₁ : (weilSheafOfAut F a).frobeniusStalkMap E x = (systemStalk E ℓ (x.map (𝟙 X))).map
      ((toEtaleSystem I ℓ).map a.hom ≫
        (systemDirectImageIdIso X R ℓ).inv.app ((toEtaleSystem I ℓ).obj F)) ≫
      (systemFrobenius E ℓ (𝟙 X) x).app ((toEtaleSystem I ℓ).obj F) := rfl
  have h₂ : (weilSheafOfAut F a).frobeniusStalkMap E x =
      algebraMap R E r • eqToHom (congrArg (fun z => (systemStalk E ℓ z).obj
        ((toEtaleSystem I ℓ).obj F)) (map_id_geometricPoint x)) := by
    rw [← systemFrobenius_id E ℓ x ((toEtaleSystem I ℓ).obj F), h₁, CategoryTheory.Functor.map_comp,
      systemStalk_map_of_scalar h, Category.assoc, Linear.smul_comp]
    congr 1
  exact h₂

end Scalar

/-- For `φ = 𝟙` and a scalar as Frobenius, `Fr^n` is its `n`-th power on every stalk. -/
theorem frobeniusPow_of_scalar {F : EConstructibleSheaf X I ℓ} {a : F ≅ F} {r : R}
    (h : (toEtaleSystem I ℓ).map a.hom = (systemScalar X ℓ r).app ((toEtaleSystem I ℓ).obj F))
    (n : ℕ) (x : X.GeometricPoint) (hx : (GeometricPoint.map (𝟙 X))^[n] x = x) :
    (weilSheafOfAut F a).frobeniusPow E n x hx = algebraMap R E r ^ n • LinearMap.id :=
  hom_iterateMap_of_scalar map_id_geometricPoint (frobeniusStalkMap_of_scalar h) n x hx

end Stalks

section Mixed

variable {X : Scheme.{u}} {φ : X ⟶ X} {R : Type u} [CommRing R] {I : Ideal R} {ℓ : ℕ} [NeZero ℓ]
  {E : Type u} [Field E] [CharZero E] [Algebra R E] {W : StrictWeilSheaf φ I ℓ}

/-- Every eigenvalue of `Fr^n` of a mixed sheaf at a point of `X₀(F_{q^n})` is a Weil number of
some integer weight relative to `q^n`, and the stalk there is finite-dimensional.
Catalogue: rt-def-mixed-sheaf. -/
theorem exists_isWeilNumber_of_isMixed {q : ℕ} (hW : W.IsMixed E q) {n : ℕ} (hn : 0 < n)
    (x : X.GeometricPoint) (hx : (GeometricPoint.map φ)^[n] x = x) :
    ∃ _ : Module.Finite E (W.stalk E x),
      ∀ α ∈ (W.frobeniusPow E n x hx).charpoly.aroots (AlgebraicClosure E),
        ∃ w : ℤ, IsWeilNumber (q ^ n) w α := by
  induction hW with
  | of_isPunctuallyPure w h =>
    obtain ⟨hf, hα⟩ := h n x hx hn
    exact ⟨hf, fun α h => ⟨w, hα α h⟩⟩
  | @extension A W B f g _ hex hsurj w _ hB ih =>
    obtain ⟨hfA, hαA⟩ := ih
    obtain ⟨hfB, hαB⟩ := hB n x hx hn
    have hfin : Module.Finite E (W.stalk E x) :=
      Module.Finite.of_exact (f := (StrictWeilSheaf.stalkMap E f x).hom)
        (g := (StrictWeilSheaf.stalkMap E g x).hom) (hex x) (hsurj x)
    refine ⟨hfin, fun α hα => ?_⟩
    rcases mem_aroots_of_exact (T₁ := A.frobeniusPow E n x hx) (T := W.frobeniusPow E n x hx)
      (T₂ := B.frobeniusPow E n x hx) (StrictWeilSheaf.stalkMap E f x).hom
      (StrictWeilSheaf.stalkMap E g x).hom (hex x) (frobeniusPow_naturality f n x hx)
      (frobeniusPow_naturality g n x hx) _ hα with h | h
    exacts [hαA α h, ⟨w, hαB α h⟩]

variable (hW : ∀ x, Subsingleton (W.stalk E x)) (q : ℕ)

include hW

/-- Degenerate: the zero sheaf is punctually pure of every weight.
Catalogue: rt-def-punctually-pure-sheaf. -/
theorem isPunctuallyPure_of_subsingleton (w : ℤ) : W.IsPunctuallyPure E q w := by
  intro n x hx _
  have := hW x
  exact ⟨inferInstance, fun α hα => by simp [charpoly_eq_one_of_subsingleton] at hα⟩

/-- Degenerate: the zero sheaf is mixed.
Catalogue: rt-def-mixed-sheaf. -/
theorem isMixed_of_subsingleton : W.IsMixed E q :=
  .of_isPunctuallyPure 0 (isPunctuallyPure_of_subsingleton hW q 0)

/-- Degenerate: the zero sheaf has no weights.
Catalogue: rt-def-mixed-sheaf. -/
theorem weights_eq_empty_of_subsingleton : W.weights E q = ∅ := by
  ext w
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨n, x, hx, _, _, α, hα, _⟩
  have := hW x
  simp [charpoly_eq_one_of_subsingleton] at hα

omit q

/-- Degenerate: the zero sheaf is integral.
Catalogue: rt-def-integral-sheaf. -/
theorem isIntegral_of_subsingleton : W.IsIntegral E := by
  intro n x hx _
  have := hW x
  exact ⟨inferInstance, fun α hα => by simp [charpoly_eq_one_of_subsingleton] at hα⟩

end Mixed

section Examples

variable (X : Scheme.{0}) (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [CharZero E] [Algebra ℤ_[ℓ] E]

instance : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩

/-- For a scheme over itself (`φ = 𝟙`) a finitely generated `ℤ_ℓ`-module with an automorphism gives
a constant `ℓ`-adic sheaf with this automorphism as Frobenius. -/
noncomputable def constantWeilSheaf (M : FGModuleCat.{0} ℤ_[ℓ]) (a : M ≅ M) :
    StrictWeilSheaf (𝟙 X) (IsLocalRing.maximalIdeal ℤ_[ℓ]) ℓ :=
  weilSheafOfAut ((MorphismProperty.isogenies _ ℓ).Q.obj ((constantAdicSheaf X _).obj M))
    ((MorphismProperty.isogenies _ ℓ).Q.mapIso ((constantAdicSheaf X _).mapIso a))

/-- The sheaf `ℤ_ℓ` with a unit as Frobenius is of this kind. -/
theorem unitWeilSheaf_eq (u : ℤ_[ℓ]ˣ) : unitWeilSheaf X ℓ u =
    constantWeilSheaf X ℓ (.of ℤ_[ℓ] ℤ_[ℓ]) (LinearEquiv.smulOfUnit u).toFGModuleCatIso := rfl

variable {X ℓ} {M N : FGModuleCat.{0} ℤ_[ℓ]} {a : M ≅ M} {b : N ≅ N} (f : M ⟶ N)
  (h : a.hom ≫ f = f ≫ b.hom)

/-- Linear maps that commute with the automorphisms give maps of these Weil sheaves. -/
noncomputable def constantWeilSheafMap :
    constantWeilSheaf X ℓ M a ⟶ constantWeilSheaf X ℓ N b where
  hom := (MorphismProperty.isogenies _ ℓ).Q.map ((constantAdicSheaf X _).map f)
  comm := by
    let T := constantAdicSheaf X (IsLocalRing.maximalIdeal ℤ_[ℓ]) ⋙ MorphismProperty.Q _ ⋙
      toEtaleSystem (IsLocalRing.maximalIdeal ℤ_[ℓ]) ℓ
    have h' : T.map a.hom ≫ T.map f = T.map f ≫ T.map b.hom := by
      rw [← T.map_comp, h, T.map_comp]
    have hn := (systemDirectImageIdIso X ℤ_[ℓ] ℓ).inv.naturality (T.map f)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hn.symm).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h').trans (Category.assoc _ _ _))

/-- The systems of presheaves of adic sheaves. -/
noncomputable abbrev toSystems (X : Scheme.{0}) (ℓ : ℕ) [Fact ℓ.Prime] :=
  ObjectProperty.ι (Scheme.constructibleAdicSystems X (IsLocalRing.maximalIdeal ℤ_[ℓ])) ⋙
    (Functor.whiskeringRight _ _ _).obj (sheafToPresheaf X.smallEtaleTopology _)

instance : (toSystems X ℓ).Additive := ⟨rfl⟩

/-- The stalk functor on constant sheaves. -/
noncomputable def constantStalk (x : X.GeometricPoint) : FGModuleCat.{0} ℤ_[ℓ] ⥤ ModuleCat.{0} E :=
  constantAdicSheaf X (IsLocalRing.maximalIdeal ℤ_[ℓ]) ⋙ toSystems X ℓ ⋙ levelStalk E x

instance (x : X.GeometricPoint) : (constantStalk (ℓ := ℓ) E x).Additive :=
  inferInstanceAs (_ ⋙ _ ⋙ _).Additive

theorem stalkMap_constantWeilSheafMap (x : X.GeometricPoint) :
    StrictWeilSheaf.stalkMap E (constantWeilSheafMap f h) x = (constantStalk E x).map f :=
  (congrArg (systemStalk E ℓ x).map (ComplementaryLemmas.mapIsogenies_map (toSystems X ℓ) _)).trans
    (systemStalk_map E ℓ x _)

variable (X ℓ) in
/-- The stalks of the sheaf `ℤ_ℓ` with a unit as Frobenius are one-dimensional. -/
noncomputable def stalkIso (u : ℤ_[ℓ]ˣ) (x : X.GeometricPoint) :
    (unitWeilSheaf X ℓ u).stalk E x ≅ ModuleCat.of E E :=
  have : IsAdicComplete (IsLocalRing.maximalIdeal ℤ_[ℓ]) (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]) :=
    inferInstanceAs (IsAdicComplete _ ℤ_[ℓ])
  (ModuleCat.extendScalars (algebraMap ℤ_[ℓ] E)).mapIso (lim.mapIso (Functor.isoWhiskerLeft
    ((quotientSystem (IsLocalRing.maximalIdeal ℤ_[ℓ])).obj (.of ℤ_[ℓ] ℤ_[ℓ]))
      (constantSheafStalkIso x.hom)) ≪≫ limit.isoLimitCone ⟨_, isLimitQuotientCone _ _⟩) ≪≫
    extendScalarsUnitIso E

variable (u : ℤ_[ℓ]ˣ) (x : X.GeometricPoint)

instance : Module.Finite E ((unitWeilSheaf X ℓ u).stalk E x) :=
  Module.Finite.equiv (stalkIso X ℓ E u x).toLinearEquiv.symm

theorem finrank_stalk : Module.finrank E ((unitWeilSheaf X ℓ u).stalk E x) = 1 :=
  (stalkIso X ℓ E u x).toLinearEquiv.finrank_eq.trans (Module.finrank_self E)

variable {x} (n : ℕ) (hx : (GeometricPoint.map (𝟙 X))^[n] x = x)

/-- The characteristic polynomial of `Fr^n` for `ℤ_ℓ` with Frobenius `u` is `X - uⁿ`. -/
theorem charpoly_frobeniusPow : ((unitWeilSheaf X ℓ u).frobeniusPow E n x hx).charpoly =
    Polynomial.X - C (algebraMap ℤ_[ℓ] E u ^ n) := by
  rw [← charpoly_smul_id_of_finrank_eq_one (finrank_stalk E u x)]
  exact congrArg LinearMap.charpoly (frobeniusPow_of_scalar
    (toEtaleSystem_map_unitAut X ℓ u) n x hx)

variable {n} {w : ℤ} {q : ℕ}

/-- The eigenvalues of `Fr^n` for `ℤ_ℓ` with Frobenius `u`: `uⁿ`, once. -/
theorem aroots_frobeniusPow :
    ((unitWeilSheaf X ℓ u).frobeniusPow E n x hx).charpoly.aroots (AlgebraicClosure E) =
      {algebraMap E _ (algebraMap ℤ_[ℓ] E u ^ n)} := by
  rw [charpoly_frobeniusPow, aroots_X_sub_C]

end Examples

section Tate

instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- A natural number prime to `5` as a unit of the `5`-adic integers. -/
noncomputable def natUnit (m : ℕ) (h : ¬ 5 ∣ m) : ℤ_[5]ˣ :=
  IsUnit.unit (a := (m : ℤ_[5])) (by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.Prime.coprime_iff_not_dvd Fact.out).2 h)

/-- The sheaf `ℚ_5` on `Spec 𝔽₃` with Frobenius `u`. On `Spec F̄₃` the endomorphism `φ` is the
identity. -/
noncomputable abbrev pointSheaf (u : ℤ_[5]ˣ) :
    StrictWeilSheaf (𝟙 specFbarThree) (IsLocalRing.maximalIdeal ℤ_[5]) 5 :=
  unitWeilSheaf specFbarThree 5 u

/-- The Tate twist `ℚ_5(-k)` on `Spec 𝔽₃`, with Frobenius `3ᵏ`. -/
noncomputable abbrev tateSheaf (k : ℤ) :
    StrictWeilSheaf (𝟙 specFbarThree) (IsLocalRing.maximalIdeal ℤ_[5]) 5 :=
  pointSheaf (natUnit 3 (by norm_num) ^ k)

/-- The geometric point `id : Spec F̄₃ ⟶ Spec F̄₃`. -/
noncomputable abbrev basePoint : specFbarThree.GeometricPoint :=
  ⟨AlgebraicClosure (ZMod 3), 𝟙 specFbarThree⟩

theorem iterate_basePoint : (GeometricPoint.map (𝟙 specFbarThree))^[1] basePoint = basePoint :=
  map_id_geometricPoint _

theorem algebraMap_natUnit_zpow (k : ℤ) : algebraMap ℤ_[5] ℚ_[5]
    ((natUnit 3 (by norm_num) ^ k : ℤ_[5]ˣ) : ℤ_[5]) = (((3 : ℚ) ^ k : ℚ) : ℚ_[5]) := by
  have h : algebraMap ℤ_[5] ℚ_[5] ((natUnit 3 (by norm_num) : ℤ_[5]ˣ) : ℤ_[5]) = 3 :=
    (map_natCast (algebraMap ℤ_[5] ℚ_[5]) 3).trans (by norm_num)
  have h' := congrArg Units.val (map_zpow (Units.map (algebraMap ℤ_[5] ℚ_[5]).toMonoidHom)
    (natUnit 3 (by norm_num)) k)
  rw [Units.val_zpow_eq_zpow_val] at h'
  refine h'.trans ?_
  rw [show ((Units.map (algebraMap ℤ_[5] ℚ_[5]).toMonoidHom) (natUnit 3 (by norm_num)) : ℚ_[5]) = 3
    from h]
  push_cast
  rfl

/-- The eigenvalues of `Fr^n` on `ℚ_5(-k)`. -/
theorem aroots_tateSheaf (k : ℤ) {n : ℕ} {x : specFbarThree.GeometricPoint}
    (hx : (GeometricPoint.map (𝟙 specFbarThree))^[n] x = x) :
    ((tateSheaf k).frobeniusPow ℚ_[5] n x hx).charpoly.aroots (AlgebraicClosure ℚ_[5]) =
      {((((3 : ℚ) ^ k) ^ n : ℚ) : AlgebraicClosure ℚ_[5])} := by
  rw [aroots_frobeniusPow, algebraMap_natUnit_zpow, ← Rat.cast_pow, map_ratCast]

/-- `3^{kn}` is pure of weight `w` relative to `3ⁿ` exactly for `w = 2k`. -/
theorem isWeilNumber_three_zpow {K : Type*} [Field K] [CharZero K] {k w : ℤ} {n : ℕ} (hn : 0 < n) :
    IsWeilNumber (3 ^ n) w ((((3 : ℚ) ^ k) ^ n : ℚ) : K) ↔ w = 2 * k := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  rw [isWeilNumber_ratCast_iff]
  have h₁ : |((((3 : ℚ) ^ k) ^ n : ℚ) : ℝ)| = (3 : ℝ) ^ ((k : ℝ) * n) := by
    push_cast
    rw [abs_of_pos (by positivity), Real.rpow_mul h3.le, Real.rpow_intCast, Real.rpow_natCast]
  have h₂ : ((3 ^ n : ℕ) : ℝ) ^ ((w : ℝ) / 2) = (3 : ℝ) ^ ((n : ℝ) * (w / 2)) := by
    rw [Real.rpow_mul h3.le, Real.rpow_natCast]
    push_cast
    rfl
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [h₁, h₂, Real.rpow_right_inj h3 (by norm_num), mul_comm (k : ℝ), mul_right_inj' hn',
    eq_div_iff two_ne_zero]
  constructor
  · intro h
    have : k * 2 = w := by exact_mod_cast h
    omega
  · rintro rfl
    push_cast
    ring

/-- `ℚ_5(-k)` on `Spec 𝔽₃` is punctually pure of weight `2k` and of no other.
Catalogue: rt-def-punctually-pure-sheaf. -/
theorem isPunctuallyPure_tateSheaf_iff {k w : ℤ} :
    (tateSheaf k).IsPunctuallyPure ℚ_[5] 3 w ↔ w = 2 * k := by
  constructor
  · intro h
    obtain ⟨_, hα⟩ := h 1 basePoint iterate_basePoint one_pos
    exact (isWeilNumber_three_zpow one_pos).1
      (hα _ (by rw [aroots_tateSheaf]; exact Multiset.mem_singleton_self _))
  · intro h n x hx hn
    refine ⟨inferInstance, fun α hα => ?_⟩
    rw [aroots_tateSheaf, Multiset.mem_singleton] at hα
    exact hα ▸ (isWeilNumber_three_zpow hn).2 h

/-- The only weight of `ℚ_5(-k)` on `Spec 𝔽₃` is `2k`.
Catalogue: rt-def-mixed-sheaf. -/
theorem weights_tateSheaf (k : ℤ) : (tateSheaf k).weights ℚ_[5] 3 = {2 * k} := by
  ext w
  constructor
  · rintro ⟨n, x, hx, hn, _, α, hα, h⟩
    rw [aroots_tateSheaf, Multiset.mem_singleton] at hα
    exact (isWeilNumber_three_zpow hn).1 (hα ▸ h)
  · intro h
    exact ⟨1, basePoint, iterate_basePoint, one_pos, inferInstance, _,
      by rw [aroots_tateSheaf]; exact Multiset.mem_singleton_self _,
      (isWeilNumber_three_zpow one_pos).2 h⟩

/-- Non-instance: the sheaf with Frobenius `2` on `Spec 𝔽₃` is not mixed relative to `q = 3`: `2` is
a Weil number of no integer weight.
Catalogue: rt-def-mixed-sheaf. -/
theorem not_isMixed_pointSheaf_two : ¬ (pointSheaf (natUnit 2 (by norm_num))).IsMixed ℚ_[5] 3 := by
  intro h
  obtain ⟨_, hα⟩ := exists_isWeilNumber_of_isMixed h one_pos basePoint iterate_basePoint
  have h2 : algebraMap ℤ_[5] ℚ_[5] ((natUnit 2 (by norm_num) : ℤ_[5]ˣ) : ℤ_[5]) =
      ((2 : ℚ) : ℚ_[5]) :=
    (map_natCast (algebraMap ℤ_[5] ℚ_[5]) 2).trans (by norm_num)
  obtain ⟨w, hw⟩ := hα ((2 : ℚ) : AlgebraicClosure ℚ_[5]) (by
    rw [aroots_frobeniusPow, h2, pow_one, map_ratCast]
    exact Multiset.mem_singleton_self _)
  have h3 := isWeilNumber_ratCast_iff.1 hw
  refine rpow_three_ne_two w ?_
  norm_num at h3
  exact h3.symm

/-- The coefficients of the characteristic polynomial of `Fr^n` on `ℚ_5(-k)` are rational. -/
theorem exists_coeff_tateSheaf (k : ℤ) {n : ℕ} {x : specFbarThree.GeometricPoint}
    (hx : (GeometricPoint.map (𝟙 specFbarThree))^[n] x = x) (i : ℕ) :
    ∃ a : ℚ, ((tateSheaf k).frobeniusPow ℚ_[5] n x hx).charpoly.coeff i = a := by
  rw [charpoly_frobeniusPow, algebraMap_natUnit_zpow]
  have h := coeff_map (algebraMap ℚ ℚ_[5]) (p := Polynomial.X - C (((3 : ℚ) ^ k) ^ n)) i
  rw [Polynomial.map_sub, map_X, map_C, map_pow, eq_ratCast, eq_ratCast] at h
  exact ⟨_, h⟩

/-- `ℚ_5(-k)` is `ι`-real for every `ι`.
Catalogue: rt-def-iota-real-lisse-sheaf. -/
theorem isIotaReal_tateSheaf (k : ℤ) (ι : ℚ_[5] →+* ℂ) : (tateSheaf k).IsIotaReal ℚ_[5] ι := by
  refine fun n x hx _ => ⟨inferInstance, fun i => ?_⟩
  obtain ⟨a, ha⟩ := exists_coeff_tateSheaf k hx i
  rw [ha, map_ratCast]
  exact Complex.ratCast_im a

/-- `ℚ_5(-k)` is totally real.
Catalogue: rt-def-totally-real-sheaf. -/
theorem isTotallyReal_tateSheaf (k : ℤ) : (tateSheaf k).IsTotallyReal ℚ_[5] := by
  refine fun n x hx _ => ⟨inferInstance, fun i => ?_⟩
  obtain ⟨a, ha⟩ := exists_coeff_tateSheaf k hx i
  rw [ha, ← eq_ratCast (algebraMap ℚ ℚ_[5])]
  refine ⟨isAlgebraic_algebraMap a, fun β hβ => ?_⟩
  rw [minpoly.eq_X_sub_C ℚ_[5] a, map_sub, aeval_X, aeval_C, eq_ratCast, sub_eq_zero] at hβ
  rw [hβ]
  exact Complex.ratCast_im a

/-- There is a square root of `-1` in the `5`-adic integers. -/
theorem exists_sq_eq_neg_one : ∃ u : ℤ_[5]ˣ, (u : ℤ_[5]) ^ 2 = -1 := by
  have h5 : ‖(5 : ℤ_[5])‖ = 5⁻¹ := PadicInt.norm_p (p := 5)
  have h4 : ‖(4 : ℤ_[5])‖ = 1 :=
    PadicInt.norm_natCast_eq_one_iff.2 (by norm_num : Nat.Coprime 5 4)
  obtain ⟨z, hz, -⟩ := hensels_lemma (p := 5) (F := (Polynomial.X ^ 2 + 1 : ℤ[X])) (a := 2) (by
    have h₁ : aeval (2 : ℤ_[5]) (Polynomial.X ^ 2 + 1 : ℤ[X]) = 5 := by simp; norm_num
    have h₂ : aeval (2 : ℤ_[5]) (derivative (Polynomial.X ^ 2 + 1 : ℤ[X])) = 4 := by
      simp; rw [map_ofNat]; norm_num
    rw [h₁, h₂, h5, h4]
    norm_num)
  have hz' : z ^ 2 = -1 := by
    rw [map_add, map_pow, aeval_X, map_one] at hz
    exact eq_neg_of_add_eq_zero_left hz
  exact ⟨⟨z, -z, by linear_combination -hz', by linear_combination -hz'⟩, hz'⟩

/-- The constant coefficient is then no real number under any embedding. -/
theorem im_coeff_pointSheaf {u : ℤ_[5]ˣ} (hu : (u : ℤ_[5]) ^ 2 = -1) (ι : ℚ_[5] →+* ℂ) :
    (ι (((pointSheaf u).frobeniusPow ℚ_[5] 1 basePoint iterate_basePoint).charpoly.coeff 0)).im ≠
      0 := by
  rw [charpoly_frobeniusPow, coeff_sub, coeff_X_zero, coeff_C_zero, pow_one, zero_sub]
  intro h
  have h' : ι (-algebraMap ℤ_[5] ℚ_[5] u) ^ 2 = -1 := by
    rw [← map_pow, neg_sq, ← map_pow, hu, map_neg, map_neg, map_one, map_one]
  have h'' := congrArg Complex.re h'
  rw [sq, Complex.mul_re, h, Complex.neg_re, Complex.one_re] at h''
  nlinarith [mul_self_nonneg (ι (-algebraMap ℤ_[5] ℚ_[5] u)).re]

/-- Non-instance: with a square root of `-1` as Frobenius the sheaf is `ι`-real for no `ι`.
Catalogue: rt-def-iota-real-lisse-sheaf. -/
theorem not_isIotaReal_pointSheaf {u : ℤ_[5]ˣ} (hu : (u : ℤ_[5]) ^ 2 = -1) (ι : ℚ_[5] →+* ℂ) :
    ¬ (pointSheaf u).IsIotaReal ℚ_[5] ι := fun h =>
  im_coeff_pointSheaf hu ι ((h 1 basePoint iterate_basePoint one_pos).choose_spec 0)

/-- Non-instance: nor is it totally real.
Catalogue: rt-def-totally-real-sheaf. -/
theorem not_isTotallyReal_pointSheaf {u : ℤ_[5]ˣ} (hu : (u : ℤ_[5]) ^ 2 = -1) :
    ¬ (pointSheaf u).IsTotallyReal ℚ_[5] := fun h => by
  obtain ⟨ι⟩ := MasbaumReid.nonempty_padic_ringHom_complex 5
  obtain ⟨_, hc⟩ := h 1 basePoint iterate_basePoint one_pos
  refine im_coeff_pointSheaf hu ι ((hc 0).2 _ ?_)
  exact (aeval_algHom_apply ι.toRatAlgHom _ _).trans (by rw [minpoly.aeval, map_zero])

/-- `ℚ_5(-k)` is integral exactly for `k ≥ 0`.
Catalogue: rt-def-integral-sheaf. -/
theorem isIntegral_tateSheaf_iff (k : ℤ) : (tateSheaf k).IsIntegral ℚ_[5] ↔ 0 ≤ k := by
  constructor
  · intro h
    obtain ⟨_, hα⟩ := h 1 basePoint iterate_basePoint one_pos
    have h' := hα _ (by rw [aroots_tateSheaf]; exact Multiset.mem_singleton_self _)
    rw [pow_one, ← eq_ratCast (algebraMap ℚ _)] at h'
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algHom_iff
      (IsScalarTower.toAlgHom ℤ ℚ (AlgebraicClosure ℚ_[5])) (algebraMap ℚ _).injective).1 h')
    by_contra! hk
    rw [eq_intCast] at hy
    have h₁ : (3 : ℚ) ^ k < 1 := zpow_lt_one_of_neg₀ (by norm_num) hk
    have h₂ : (0 : ℚ) < 3 ^ k := by positivity
    rw [← hy] at h₁ h₂
    have h₃ : y < 1 := by exact_mod_cast h₁
    have h₄ : 0 < y := by exact_mod_cast h₂
    omega
  · intro hk n x hx _
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    refine ⟨inferInstance, fun α hα => ?_⟩
    rw [aroots_tateSheaf, Multiset.mem_singleton] at hα
    subst hα
    have h := isIntegral_algebraMap (R := ℤ) (A := AlgebraicClosure ℚ_[5]) (x := (3 ^ m) ^ n)
    simpa using h

end Tate

section Zero

variable (X : Scheme.{0}) (ℓ : ℕ) [Fact ℓ.Prime]

/-- The zero sheaf. -/
noncomputable abbrev zeroSheaf : StrictWeilSheaf (𝟙 X) (IsLocalRing.maximalIdeal ℤ_[ℓ]) ℓ :=
  constantWeilSheaf X ℓ (.of ℤ_[ℓ] PUnit) (Iso.refl _)

/-- Its stalks are zero. -/
theorem subsingleton_stalk_zeroSheaf (E : Type) [Field E] [CharZero E] [Algebra ℤ_[ℓ] E]
    (x : X.GeometricPoint) : Subsingleton ((zeroSheaf X ℓ).stalk E x) := by
  have h : 𝟙 ((constantStalk E x).obj (.of ℤ_[ℓ] PUnit)) = 0 := by
    rw [← CategoryTheory.Functor.map_id, show 𝟙 (FGModuleCat.of ℤ_[ℓ] PUnit) = 0 from rfl,
      Functor.map_zero]
  refine ⟨fun a b => ?_⟩
  exact (congrArg (fun f => f.hom a) h).trans (congrArg (fun f => f.hom b) h).symm

end Zero

section Sum

variable {X : Scheme.{0}} {ℓ : ℕ} [Fact ℓ.Prime] (E : Type) [Field E] [CharZero E]
  [Algebra ℤ_[ℓ] E]

/-- The sheaf `ℤ_ℓ` with a unit as Frobenius, as a constant sheaf. -/
noncomputable abbrev lineSheaf (X : Scheme.{0}) (u : ℤ_[ℓ]ˣ) :
    StrictWeilSheaf (𝟙 X) (IsLocalRing.maximalIdeal ℤ_[ℓ]) ℓ :=
  constantWeilSheaf X ℓ (.of ℤ_[ℓ] ℤ_[ℓ]) (LinearEquiv.smulOfUnit u).toFGModuleCatIso

instance (u : ℤ_[ℓ]ˣ) (x : X.GeometricPoint) : Module.Finite E ((lineSheaf X u).stalk E x) :=
  inferInstanceAs (Module.Finite E ((unitWeilSheaf X ℓ u).stalk E x))

/-- The sum of two such sheaves. -/
noncomputable abbrev sumSheaf (X : Scheme.{0}) (u v : ℤ_[ℓ]ˣ) :
    StrictWeilSheaf (𝟙 X) (IsLocalRing.maximalIdeal ℤ_[ℓ]) ℓ :=
  constantWeilSheaf X ℓ (.of ℤ_[ℓ] (ℤ_[ℓ] × ℤ_[ℓ]))
    ((LinearEquiv.smulOfUnit u).prodCongr (LinearEquiv.smulOfUnit v)).toFGModuleCatIso

/-- The inclusion of the first summand. -/
noncomputable def sumInl (X : Scheme.{0}) (u v : ℤ_[ℓ]ˣ) : lineSheaf X u ⟶ sumSheaf X u v :=
  constantWeilSheafMap (FGModuleCat.ofHom (LinearMap.inl ℤ_[ℓ] ℤ_[ℓ] ℤ_[ℓ])) 
    (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun _ =>
      Prod.ext rfl (smul_zero v).symm)))

/-- The inclusion of the second summand. -/
noncomputable def sumInr (X : Scheme.{0}) (u v : ℤ_[ℓ]ˣ) : lineSheaf X v ⟶ sumSheaf X u v :=
  constantWeilSheafMap (FGModuleCat.ofHom (LinearMap.inr ℤ_[ℓ] ℤ_[ℓ] ℤ_[ℓ])) 
    (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun _ =>
      Prod.ext (smul_zero u).symm rfl)))

/-- The projection to the second summand. -/
noncomputable def sumSnd (X : Scheme.{0}) (u v : ℤ_[ℓ]ˣ) : sumSheaf X u v ⟶ lineSheaf X v :=
  constantWeilSheafMap (FGModuleCat.ofHom (LinearMap.snd ℤ_[ℓ] ℤ_[ℓ] ℤ_[ℓ])) 
    (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))

omit [CharZero E] in
/-- An additive functor to vector spaces is exact on split sequences. -/
theorem exact_map_of_split {C : Type*} [Category* C] [Preadditive C] (F : C ⥤ ModuleCat.{0} E)
    [F.Additive] {A B D : C} {i : A ⟶ B} {p : B ⟶ D} {r : B ⟶ A} {s : D ⟶ B} (hi : i ≫ r = 𝟙 A)
    (hp : s ≫ p = 𝟙 D) (hz : i ≫ p = 0) (h : r ≫ i + p ≫ s = 𝟙 B) :
    Function.Injective (F.map i) ∧ Function.Exact (F.map i) (F.map p) ∧
      Function.Surjective (F.map p) := by
  have hi' (x) : F.map r (F.map i x) = x := by
    rw [← ModuleCat.comp_apply, ← F.map_comp, hi, F.map_id]; rfl
  have hp' (x) : F.map p (F.map s x) = x := by
    rw [← ModuleCat.comp_apply, ← F.map_comp, hp, F.map_id]; rfl
  have hz' (x) : F.map p (F.map i x) = 0 := by
    rw [← ModuleCat.comp_apply, ← F.map_comp, hz, F.map_zero]; rfl
  have h' (x) : F.map i (F.map r x) + F.map s (F.map p x) = x := by
    have := congrArg (fun t => (F.map t) x) h
    rw [F.map_add, F.map_comp, F.map_comp, F.map_id] at this
    exact this
  refine ⟨Function.LeftInverse.injective hi', fun x => ⟨fun hx => ⟨F.map r x, ?_⟩, ?_⟩,
    Function.RightInverse.surjective hp'⟩
  · have := h' x
    rwa [hx, map_zero, add_zero] at this
  · rintro ⟨y, rfl⟩
    exact hz' y

variable {E} {u v : ℤ_[ℓ]ˣ}

/-- The sum is an extension. -/
theorem exact_sum (x : X.GeometricPoint) :
    Function.Injective (StrictWeilSheaf.stalkMap E (sumInl X u v) x) ∧
      Function.Exact (StrictWeilSheaf.stalkMap E (sumInl X u v) x)
        (StrictWeilSheaf.stalkMap E (sumSnd X u v) x) ∧
      Function.Surjective (StrictWeilSheaf.stalkMap E (sumSnd X u v) x) := by
  rw [sumInl, sumSnd, stalkMap_constantWeilSheafMap, stalkMap_constantWeilSheafMap]
  exact exact_map_of_split E (constantStalk E x)
    (r := FGModuleCat.ofHom (LinearMap.fst ℤ_[ℓ] ℤ_[ℓ] ℤ_[ℓ]))
    (s := FGModuleCat.ofHom (LinearMap.inr ℤ_[ℓ] ℤ_[ℓ] ℤ_[ℓ])) rfl rfl rfl
    (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun y =>
      Prod.ext (add_zero _) (zero_add _))))

/-- The second inclusion is injective on stalks, too. -/
theorem injective_sumInr (x : X.GeometricPoint) :
    Function.Injective (StrictWeilSheaf.stalkMap E (sumInr X u v) x) := by
  rw [sumInr, stalkMap_constantWeilSheafMap]
  exact (exact_map_of_split E (constantStalk E x)
    (r := FGModuleCat.ofHom (LinearMap.snd ℤ_[ℓ] ℤ_[ℓ] ℤ_[ℓ]))
    (p := FGModuleCat.ofHom (LinearMap.fst ℤ_[ℓ] ℤ_[ℓ] ℤ_[ℓ]))
    (s := FGModuleCat.ofHom (LinearMap.inl ℤ_[ℓ] ℤ_[ℓ] ℤ_[ℓ])) rfl rfl rfl
    (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun y =>
      Prod.ext (zero_add _) (add_zero _))))).1

/-- The sum of two punctually pure sheaves is mixed.
Catalogue: rt-def-mixed-sheaf. -/
theorem isMixed_sumSheaf {q : ℕ} {w w' : ℤ} (hu : (unitWeilSheaf X ℓ u).IsPunctuallyPure E q w)
    (hv : (unitWeilSheaf X ℓ v).IsPunctuallyPure E q w') : (sumSheaf X u v).IsMixed E q :=
  .extension (sumInl X u v) (sumSnd X u v) (fun x => (exact_sum x).1) (fun x => (exact_sum x).2.1)
    (fun x => (exact_sum x).2.2) w' (.of_isPunctuallyPure w hu) hv

end Sum

/-- The eigenvalue `3ᵏ` of `Fr`. -/
theorem mem_aroots_lineSheaf (k : ℤ) : ((((3 : ℚ) ^ k) ^ 1 : ℚ) : AlgebraicClosure ℚ_[5]) ∈
    ((lineSheaf specFbarThree (natUnit 3 (by norm_num) ^ k)).frobeniusPow ℚ_[5] 1 basePoint
      iterate_basePoint).charpoly.aroots (AlgebraicClosure ℚ_[5]) := by
  have h := Multiset.mem_singleton_self ((((3 : ℚ) ^ k) ^ 1 : ℚ) : AlgebraicClosure ℚ_[5])
  rw [← aroots_tateSheaf k iterate_basePoint] at h
  exact h

/-- `ℚ_5 ⊕ ℚ_5(-1)` on `Spec 𝔽₃` is mixed, but punctually pure of no weight.
Catalogue: rt-def-mixed-sheaf. -/
theorem isMixed_sum_tateSheaf :
    (sumSheaf specFbarThree (natUnit 3 (by norm_num) ^ (0 : ℤ))
      (natUnit 3 (by norm_num) ^ (1 : ℤ))).IsMixed ℚ_[5] 3 ∧
    ∀ w, ¬ (sumSheaf specFbarThree (natUnit 3 (by norm_num) ^ (0 : ℤ))
      (natUnit 3 (by norm_num) ^ (1 : ℤ))).IsPunctuallyPure ℚ_[5] 3 w := by
  refine ⟨isMixed_sumSheaf (isPunctuallyPure_tateSheaf_iff.2 rfl)
    (isPunctuallyPure_tateSheaf_iff.2 rfl), fun w h => ?_⟩
  obtain ⟨_, hα⟩ := h 1 basePoint iterate_basePoint one_pos
  have h₀ := hα _ (mem_aroots_of_injective _ (exact_sum basePoint).1
    (frobeniusPow_naturality _ 1 basePoint iterate_basePoint) _ (mem_aroots_lineSheaf 0))
  have h₁ := hα _ (mem_aroots_of_injective _ (injective_sumInr basePoint)
    (frobeniusPow_naturality _ 1 basePoint iterate_basePoint) _ (mem_aroots_lineSheaf 1))
  rw [isWeilNumber_three_zpow one_pos] at h₀ h₁
  omega

end WeightPureSanity
