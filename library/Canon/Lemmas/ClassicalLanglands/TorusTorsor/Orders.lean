import Canon.Lemmas.ClassicalLanglands.TorusTorsor.Characters
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.OpenGlue
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.OrderOfVanishing.Noetherian

/-!
# Rational characters of torus points and their orders

On an integral scheme over `k` a point of a split torus on a non-empty open subset is a
homomorphism from the characters to the units of the function field.  At a point whose local ring
is a discrete valuation ring these have an order, which vanishes exactly for those regular near
the point; near a closed point some rational function has order one and no other zero or pole.

## Main results

* `AlgebraicGeometry.SplitTorus.genericChar`: the rational characters of a point of the torus.
* `AlgebraicGeometry.SplitTorus.exists_genericChar_eq`: which homomorphisms occur.
* `AlgebraicGeometry.exists_isRationalUnit_of_pointOrder_eq_one`: order zero means a unit nearby.
* `AlgebraicGeometry.exists_uniformiser_nhds`: a uniformiser without other zeros nearby.
-/

universe u

open CategoryTheory TopologicalSpace
open scoped MonObj

noncomputable section

namespace AlgebraicGeometry

section Scheme

variable {X : Scheme.{u}} [IsIntegral X]

/-- A rational function is a unit on an open subset. -/
def IsRationalUnit (V : X.Opens) (f : X.functionFieldˣ) : Prop :=
  ∀ [Nonempty V], ∃ u : Γ(X, V)ˣ, X.germToFunctionField V u = (f : X.functionField)

omit [IsIntegral X] in
/-- The image in the function field of a section is that of its restrictions. -/
theorem germToFunctionField_res [IrreducibleSpace X] {U V : X.Opens} [Nonempty U] [Nonempty V]
    (h : V ≤ U) (a : Γ(X, U)) :
    X.germToFunctionField V (X.presheaf.map (homOfLE h).op a) = X.germToFunctionField U a :=
  X.presheaf.germ_res_apply _ _ _ _

/-- The order of a rational function at a point whose local ring is a discrete valuation ring. -/
def pointOrder (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)] :
    X.functionFieldˣ →* Multiplicative ℤ :=
  WithZero.unitsWithZeroEquiv.toMonoidHom.comp
    (Units.map (Ring.ordFrac (X.presheaf.stalk x)).toMonoidHom)

variable {x : X} [IsDiscreteValuationRing (X.presheaf.stalk x)]

/-- The order in terms of the order of vanishing. -/
theorem pointOrder_eq_iff {f : X.functionFieldˣ} {n : ℤ} :
    pointOrder x f = Multiplicative.ofAdd n ↔
      Ring.ordFrac (X.presheaf.stalk x) (f : X.functionField) = WithZero.exp n := by
  have h : ((pointOrder x f : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) =
      Ring.ordFrac (X.presheaf.stalk x) (f : X.functionField) :=
    WithZero.coe_unitsWithZeroEquiv_eq_units_val _
  rw [← h]
  exact WithZero.coe_inj.symm

/-- A unit near a point has order zero at it. -/
theorem pointOrder_eq_one_of_isRationalUnit {V : X.Opens} (hx : x ∈ V) {f : X.functionFieldˣ}
    (hf : IsRationalUnit V f) : pointOrder x f = 1 := by
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  obtain ⟨u, hu⟩ := hf
  rw [← ofAdd_zero, pointOrder_eq_iff, WithZero.exp_zero, ← hu,
    ← X.algebraMap_germ_eq_germToFunctionField hx]
  exact Ring.ordFrac_of_isUnit (u.isUnit.map (X.presheaf.germ V x hx).hom)

/-- A rational function of order zero at a point is a unit near it. -/
theorem exists_isRationalUnit_of_pointOrder_eq_one {f : X.functionFieldˣ}
    (hf : pointOrder x f = 1) : ∃ V : X.Opens, x ∈ V ∧ IsRationalUnit V f := by
  rw [← ofAdd_zero, pointOrder_eq_iff, WithZero.exp_zero] at hf
  obtain ⟨u, hu⟩ := Ring.associated_of_ordFrac_eq (R := X.presheaf.stalk x) (1 : X.functionField)
    (f : X.functionField) (by rw [map_one, hf])
  rw [Units.smul_def, Algebra.smul_def, mul_one] at hu
  obtain ⟨U, hxU, a, ha⟩ := X.presheaf.exists_germ_eq (u : X.presheaf.stalk x)
  have hxV : x ∈ X.basicOpen a := (X.mem_basicOpen a x hxU).2 (ha ▸ u.isUnit)
  refine ⟨X.basicOpen a, hxV, @fun _ ↦ ?_⟩
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  obtain ⟨b, hb⟩ := X.toRingedSpace.isUnit_res_basicOpen a
  refine ⟨b, ?_⟩
  refine (congrArg (X.germToFunctionField (X.basicOpen a)) hb).trans ?_
  rw [← hu, ← ha, X.algebraMap_germ_eq_germToFunctionField hxU]
  exact germToFunctionField_res (X.basicOpen_le a) a

/-- Near a closed point some rational function has order one and is a unit away from it. -/
theorem exists_uniformiser_nhds [IsLocallyNoetherian X] (hx : IsClosed ({x} : Set X)) :
    ∃ (f : X.functionFieldˣ) (W : X.Opens), x ∈ W ∧ pointOrder x f = Multiplicative.ofAdd 1 ∧
      ∀ V ≤ W, x ∉ V → IsRationalUnit V f := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk x)
  obtain ⟨U, hxU, a₀, ha₀⟩ := X.presheaf.exists_germ_eq ϖ
  obtain ⟨_, ⟨A, hA, rfl⟩, hxA, hAU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU U.isOpen
  have : Nonempty A := ⟨⟨x, hxA⟩⟩
  let a : Γ(X, A) := X.presheaf.map (homOfLE hAU).op a₀
  have ha : X.presheaf.germ A x hxA a = ϖ := (X.presheaf.germ_res_apply _ _ _ _).trans ha₀
  have hf : algebraMap (X.presheaf.stalk x) X.functionField ϖ = X.germToFunctionField A a := by
    rw [← ha, X.algebraMap_germ_eq_germToFunctionField]
  have hne : X.germToFunctionField A a ≠ 0 := by
    rw [← hf]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hϖ.ne_zero
  let f : X.functionFieldˣ := Units.mk0 _ hne
  -- near `x` every function vanishing at `x` is a multiple of `a`
  let p : Ideal Γ(X, A) := (IsLocalRing.maximalIdeal _).comap (X.presheaf.germ A x hxA).hom
  have := IsLocallyNoetherian.component_noetherian ⟨A, hA⟩
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian p
  have hdiv : ∀ b ∈ s, ∃ (O : X.Opens) (hO : O ≤ A), x ∈ O ∧ ∃ c : Γ(X, O),
      X.presheaf.map (homOfLE hO).op b = X.presheaf.map (homOfLE hO).op a * c := by
    intro b hb
    have hb' : X.presheaf.germ A x hxA b ∈ IsLocalRing.maximalIdeal _ :=
      show b ∈ p from hs ▸ Submodule.subset_span hb
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hb'
    obtain ⟨c', hc'⟩ := hb'
    obtain ⟨U', hxU', c, hc⟩ := X.presheaf.exists_germ_eq c'
    let O₀ := A ⊓ U'
    have hxO₀ : x ∈ O₀ := ⟨hxA, hxU'⟩
    have heq : X.presheaf.germ O₀ x hxO₀ (X.presheaf.map (homOfLE inf_le_left).op b) =
        X.presheaf.germ O₀ x hxO₀ (X.presheaf.map (homOfLE inf_le_left).op a *
          X.presheaf.map (homOfLE inf_le_right).op c) := by
      rw [map_mul, X.presheaf.germ_res_apply, X.presheaf.germ_res_apply,
        X.presheaf.germ_res_apply, hc', ha, hc]
    obtain ⟨O, hxO, i₁, i₂, e⟩ := X.presheaf.germ_eq _ hxO₀ hxO₀ _ _ heq
    refine ⟨O, i₁.le.trans inf_le_left, hxO,
      X.presheaf.map (homOfLE (i₁.le.trans inf_le_right)).op c, ?_⟩
    have e' : ∀ (V : X.Opens) (h₁ : O ≤ O₀) (h₂ : O₀ ≤ V) (z : Γ(X, V)),
        X.presheaf.map (homOfLE h₁).op (X.presheaf.map (homOfLE h₂).op z) =
          X.presheaf.map (homOfLE (h₁.trans h₂)).op z := fun V h₁ h₂ z ↦ by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
    rw [Subsingleton.elim i₂ i₁, map_mul, Subsingleton.elim i₁ (homOfLE i₁.le), e', e',
      e'] at e
    exact e
  choose O hO hxO c hc using hdiv
  let W : X.Opens := A ⊓ s.attach.inf fun b ↦ O b.1 b.2
  refine ⟨f, W, ⟨hxA, ?_⟩, ?_, fun V hV hxV ↦ @fun _ ↦ ?_⟩
  · exact Finset.inf_induction (p := fun V : X.Opens ↦ x ∈ V) (show x ∈ (⊤ : X.Opens) from trivial)
      (fun _ h₁ _ h₂ ↦ ⟨h₁, h₂⟩) fun b _ ↦ hxO b.1 b.2
  · rw [pointOrder_eq_iff, Units.val_mk0, ← hf]
    exact Ring.ordFrac_irreducible hϖ
  have hVA : V ≤ A := hV.trans inf_le_left
  have hunit : IsUnit (X.presheaf.map (homOfLE hVA).op a) := by
    refine X.toRingedSpace.isUnit_of_isUnit_germ V _ fun y hy ↦ ?_
    change IsUnit (X.presheaf.germ V y hy (X.presheaf.map (homOfLE hVA).op a))
    rw [X.presheaf.germ_res_apply]
    by_contra hay
    -- otherwise every function vanishing at `x` vanishes at `y`, so `y` is `x`
    have hq : p ≤ (IsLocalRing.maximalIdeal _).comap (X.presheaf.germ A y (hVA hy)).hom := by
      rw [← hs, Ideal.span_le]
      intro b hb
      have hyO : y ∈ O b hb := (Finset.inf_le (Finset.mem_attach s ⟨b, hb⟩) :
        _ ≤ O b hb) (hV hy).2
      change X.presheaf.germ A y (hVA hy) b ∈ IsLocalRing.maximalIdeal _
      rw [← X.presheaf.germ_res_apply (homOfLE (hO b hb)) y hyO b, hc b hb, map_mul]
      refine Ideal.mul_mem_right _ _ ((IsLocalRing.mem_maximalIdeal _).2 ?_)
      rwa [X.presheaf.germ_res_apply]
    refine hxV ?_
    have hyx : y ∈ closure ({x} : Set X) := by
      rw [mem_closure_iff]
      intro N hN hyN
      obtain ⟨g, hgN, hyg⟩ := hA.exists_basicOpen_le ⟨y, (show y ∈ (⟨N, hN⟩ : X.Opens) from hyN)⟩
        (hVA hy)
      refine ⟨x, hgN ((X.mem_basicOpen g x hxA).2 ?_), rfl⟩
      by_contra hgx
      exact (IsLocalRing.mem_maximalIdeal _).1 (hq ((IsLocalRing.mem_maximalIdeal _).2 hgx))
        ((X.mem_basicOpen g y (hVA hy)).1 hyg)
    rw [hx.closure_eq, Set.mem_singleton_iff] at hyx
    exact hyx ▸ hy
  obtain ⟨u, hu⟩ := hunit
  exact ⟨u, by rw [hu, germToFunctionField_res]; rfl⟩

end Scheme

namespace SplitTorus

variable {k : Type u} [CommRing k] {M : Type u} [AddCommGroup M]
  {X : Over (Spec (CommRingCat.of k))} [IsIntegral X.left]

/-- The functions on an open subscheme as rational functions. -/
def openToFunctionField (U : X.left.Opens) [Nonempty U] :
    Γ((openOver U).left, ⊤) →+* X.left.functionField :=
  (U.topIso.hom ≫ X.left.germToFunctionField U).hom

/-- The rational functions of regular functions do not depend on the open subset. -/
theorem openToFunctionField_comp {U V : X.left.Opens} [Nonempty U] [Nonempty V]
    (f : openOver V ⟶ openOver U) (hf : f ≫ openι U = openι V) :
    (openToFunctionField V).comp f.left.appTop.hom = openToFunctionField U := by
  have hVU : V ≤ U := by
    intro y hy
    have e : U.ι (f.left ⟨y, hy⟩) = y := congrArg (fun g : openOver V ⟶ X ↦ g.left ⟨y, hy⟩) hf
    exact e ▸ (f.left ⟨y, hy⟩).2
  have hfl : f.left = X.left.homOfLE hVU :=
    (cancel_mono U.ι).1 ((congrArg (fun g ↦ g.left) hf).trans (X.left.homOfLE_ι hVU).symm)
  refine RingHom.ext fun a ↦ ?_
  change X.left.germToFunctionField V (V.topIso.hom (f.left.appTop a)) =
    X.left.germToFunctionField U (U.topIso.hom a)
  rw [hfl, ← germToFunctionField_res hVU]
  congr 1
  change ((X.left.homOfLE hVU).appTop ≫ V.topIso.hom) a =
    (U.topIso.hom ≫ X.left.presheaf.map (homOfLE hVU).op) a
  congr 2
  simp only [Scheme.Opens.topIso, Scheme.Hom.appTop, Scheme.homOfLE_app]
  refine (X.left.presheaf.map_comp _ _).symm.trans (Eq.trans ?_ (X.left.presheaf.map_comp _ _))
  rfl

/-- **The rational characters** of a point of the torus on an open subset. -/
def genericChar (U : X.left.Opens) [Nonempty U] :
    (openOver U ⟶ scheme k M) →* (Multiplicative M →* X.left.functionFieldˣ) where
  toFun g := (Units.map (openToFunctionField U).toMonoidHom).comp (charactersEquiv M _ g)
  map_one' := by simp
  map_mul' g g' := by
    rw [map_mul]
    exact MonoidHom.comp_mul _ _ _

/-- The rational characters do not change under restriction. -/
theorem genericChar_comp {U V : X.left.Opens} [Nonempty U] [Nonempty V]
    (f : openOver V ⟶ openOver U) (hf : f ≫ openι U = openι V) (g : openOver U ⟶ scheme k M) :
    genericChar V (f ≫ g) = genericChar U g := by
  refine MonoidHom.ext fun m ↦ Units.ext ?_
  change openToFunctionField V (charactersEquiv M _ (f ≫ g) m : Γ((openOver V).left, ⊤)) = _
  rw [characters_comp]
  exact RingHom.congr_fun (openToFunctionField_comp f hf) _

/-- A point of the torus is determined by its rational characters. -/
theorem genericChar_injective (U : X.left.Opens) [Nonempty U] :
    Function.Injective (genericChar (M := M) U) := by
  intro g g' h
  refine (charactersEquiv M _).injective (MonoidHom.ext fun m ↦ Units.ext ?_)
  refine ((X.left.germToFunctionField_injective U).comp
    (ConcreteCategory.bijective_of_isIso U.topIso.hom).1) ?_
  exact congrArg Units.val (DFunLike.congr_fun h m)

/-- The rational characters of points of the torus are the units of the open subset. -/
theorem isRationalUnit_genericChar (U : X.left.Opens) [Nonempty U]
    (g : openOver U ⟶ scheme k M) (m : Multiplicative M) :
    IsRationalUnit U (genericChar U g m) :=
  @fun _ ↦ ⟨Units.map U.topIso.hom.hom.toMonoidHom (charactersEquiv M _ g m), rfl⟩

/-- A homomorphism to the units of the function field whose values are units on an open subset
comes from a point of the torus there. -/
theorem exists_genericChar_eq (U : X.left.Opens) [Nonempty U]
    (χ : Multiplicative M →* X.left.functionFieldˣ) (h : ∀ m, IsRationalUnit U (χ m)) :
    ∃ g : openOver U ⟶ scheme k M, genericChar U g = χ := by
  choose u hu using fun m ↦ h m
  let v : Multiplicative M →* Γ(X.left, U)ˣ :=
    MonoidHom.mk' u fun m m' ↦ Units.ext (X.left.germToFunctionField_injective U (by
      rw [Units.val_mul, map_mul (X.left.germToFunctionField U).hom, hu, hu, hu, map_mul,
        Units.val_mul]))
  refine ⟨(charactersEquiv M _).symm ((Units.map U.topIso.inv.hom.toMonoidHom).comp v),
    MonoidHom.ext fun m ↦ Units.ext ?_⟩
  change X.left.germToFunctionField U (U.topIso.hom
    (charactersEquiv M (openOver U) ((charactersEquiv M (openOver U)).symm _) m :
      Γ((openOver U).left, ⊤))) = _
  rw [MulEquiv.apply_symm_apply]
  change X.left.germToFunctionField U (U.topIso.hom (U.topIso.inv (v m : Γ(X.left, U)))) = _
  rw [Iso.inv_hom_id_apply]
  exact hu m

end SplitTorus

end AlgebraicGeometry
