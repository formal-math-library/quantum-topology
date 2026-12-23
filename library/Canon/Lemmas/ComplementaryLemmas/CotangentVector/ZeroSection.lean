import Canon.Lemmas.ComplementaryLemmas.CotangentVector.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Etale.Kaehler

/-!
# The zero section of the cotangent bundle

## Main results

* `ComplementaryLemmas.CotangentVector.isClosed_zeroSection`: the zero section of the cotangent bundle of a
  smooth scheme over a field is closed.
* `ComplementaryLemmas.CotangentVector.continuous_smul`: the multiplication of cotangent vectors by a
  scalar is continuous.
-/

universe u

open CategoryTheory IsLocalRing AlgebraicGeometry MonoidalCategory

noncomputable section

namespace ComplementaryLemmas

/-- If the differentials of `A` form a projective module, a differential of `A` vanishes in the
fibre at a prime exactly if the values of all linear forms on it vanish there. -/
theorem DifferentialFiber.mk_map_eq_zero_iff {k A B : Type*} [CommRing k] [CommRing A]
    [CommRing B] [IsLocalRing B] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    (M : Submonoid A) [IsLocalization M B] [Module.Projective A Ω[A⁄k]] (m : Ω[A⁄k]) :
    (Submodule.Quotient.mk (KaehlerDifferential.map k k A B m) : DifferentialFiber k B) = 0 ↔
      ∀ φ : Ω[A⁄k] →ₗ[A] A, algebraMap A B (φ m) ∈ maximalIdeal B := by
  rw [Submodule.Quotient.mk_eq_zero]
  refine ⟨fun h φ => ?_, fun h => ?_⟩
  · let φ' : Ω[B⁄k] →ₗ[B] B := IsLocalizedModule.mapExtendScalars M
      (KaehlerDifferential.map k k A B) (Algebra.linearMap A B) B φ
    have h1 : φ' (KaehlerDifferential.map k k A B m) = algebraMap A B (φ m) :=
      IsLocalizedModule.map_apply M _ _ φ m
    rw [← h1]
    refine (Submodule.smul_le (P := Submodule.comap φ' (maximalIdeal B))).2 (fun r hr n _ => ?_) h
    rw [Submodule.mem_comap, map_smul]
    exact Ideal.mul_mem_right _ _ hr
  · obtain ⟨s, hs⟩ := Module.projective_def'.1 (inferInstance : Module.Projective A Ω[A⁄k])
    have hm : m = ∑ x ∈ (s m).support, s m x • x := (LinearMap.congr_fun hs m).symm
    rw [hm, map_sum]
    refine Submodule.sum_mem _ fun x _ => ?_
    rw [map_smul, ← algebraMap_smul B (s m x) (KaehlerDifferential.map k k A B x)]
    exact Submodule.smul_mem_smul (h (Finsupp.lapply x ∘ₗ s)) trivial

variable {k : Type u} [Field k] {X Y : Over (Spec (.of k))}

/-- The sections of the structure sheaf of a scheme over `k` form a `k`-algebra. -/
abbrev sectionAlgebra (V : Y.left.Opens) : Algebra k Γ(Y.left, V) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ Y.hom.appLE ⊤ V le_top).hom.toAlgebra

attribute [local instance] stalkAlgebra sectionAlgebra

namespace RationalPoint

/-- The value of a constant function. -/
theorem value_algebraMap (x : RationalPoint X) (c : k) : x.value (algebraMap k _ c) = c := by
  let s : Spec (.of k) ⟶ X.left := x.left
  have h : X.hom.appTop ≫ s.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop]
    exact congrArg Scheme.Hom.appTop (Over.w x)
  have e : X.hom.appLE ⊤ ⊤ le_top = X.hom.appTop := X.hom.appLE_eq_app
  change (Scheme.ΓSpecIso (.of k)).hom (s.appTop (X.hom.appLE ⊤ ⊤ le_top
    ((Scheme.ΓSpecIso (.of k)).inv c))) = c
  rw [e, ← ConcreteCategory.comp_apply X.hom.appTop, h]
  simp

/-- A function on a scheme over `k` differs from its value at a rational point by a function that
vanishes there. -/
theorem germ_sub_value_mem (x : RationalPoint X) (c : Γ(X.left, ⊤)) :
    X.left.presheaf.germ ⊤ x.image trivial c - algebraMap k _ (x.value c) ∈
      maximalIdeal (X.left.presheaf.stalk x.image) := by
  let s : Spec (.of k) ⟶ X.left := x.left
  let p : Spec (.of k) := closedPoint k
  have h : X.hom.appTop ≫ s.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop]
    exact congrArg Scheme.Hom.appTop (Over.w x)
  let σ : X.left.presheaf.stalk x.image →+* _ := (s.stalkMap p).hom
  have : IsLocalHom σ := inferInstanceAs (IsLocalHom (s.stalkMap p).hom)
  have h1 : σ (X.left.presheaf.germ ⊤ x.image trivial c - algebraMap k _ (x.value c)) = 0 := by
    rw [map_sub, sub_eq_zero]
    refine (Scheme.Hom.germ_stalkMap_apply s ⊤ p trivial c).trans
      (Eq.trans ?_ (Scheme.Hom.germ_stalkMap_apply s ⊤ p trivial _).symm)
    congr 1
    change s.appTop c = (X.hom.appTop ≫ s.appTop) ((Scheme.ΓSpecIso (.of k)).inv
      ((Scheme.ΓSpecIso (.of k)).hom (s.appTop c)))
    rw [h]
    simp
  exact fun hu => not_isUnit_zero (h1 ▸ hu.map σ)

end RationalPoint

/-- The functions on an affine open subset of a smooth scheme over `k` are formally smooth. -/
theorem formallySmooth_sections [Smooth Y.hom] {V : Y.left.Opens} (hV : IsAffineOpen V) :
    Algebra.FormallySmooth k Γ(Y.left, V) :=
  (RingHom.FormallySmooth.of_bijective
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv)).comp
      (Y.hom.smooth_appLE (isAffineOpen_top (Spec (.of k))) hV le_top).formallySmooth

namespace CovectorFamily

variable {g : X ⟶ Y} (ω : CovectorFamily g) {V : Y.left.Opens} (hV : V ≤ ω.domain)

/-- The differentials over a smaller open subset of the functions of a family. -/
def restrictedDifferential (i : Fin ω.length) : Ω[Γ(Y.left, V)⁄k] :=
  KaehlerDifferential.D k _ (Y.left.presheaf.map (homOfLE hV).op (ω.function i))

/-- The function `∑ cᵢ φ(daᵢ)` of the parameters, for a linear form `φ` on differentials. -/
def contract (φ : Ω[Γ(Y.left, V)⁄k] →ₗ[Γ(Y.left, V)] Γ(Y.left, V)) : Γ(X.left, g.left ⁻¹ᵁ V) :=
  ∑ i, X.left.presheaf.map (homOfLE le_top).op (ω.coefficient i) *
    g.left.app V (φ (ω.restrictedDifferential hV i))

/-- A family of cotangent vectors of a smooth scheme vanishes at a parameter exactly if all linear
forms on the differentials do. -/
theorem eval_eq_zero_iff [Smooth Y.hom] (hV' : IsAffineOpen V) (x : RationalPoint X)
    (hx : g.left x.image ∈ V) :
    ω.eval x = 0 ↔ ∀ φ, x.image ∉ X.left.basicOpen (ω.contract hV φ) := by
  let y : Y.left := RationalPoint.image (x ≫ g)
  let m : Ω[Γ(Y.left, V)⁄k] :=
    ∑ i, x.value (ω.coefficient i) • ω.restrictedDifferential hV i
  let : Algebra Γ(Y.left, V) (Y.left.presheaf.stalk y) :=
    (Y.left.presheaf.germ V y hx).hom.toAlgebra
  have := formallySmooth_sections hV'
  have : IsLocalization.AtPrime (Y.left.presheaf.stalk y) (hV'.primeIdealOf ⟨y, hx⟩).asIdeal :=
    hV'.isLocalization_stalk ⟨y, hx⟩
  have : IsScalarTower k Γ(Y.left, V) (Y.left.presheaf.stalk y) := by
    have h : (Scheme.ΓSpecIso (.of k)).inv ≫ Y.hom.appTop ≫ Y.left.presheaf.germ ⊤ y trivial =
        ((Scheme.ΓSpecIso (.of k)).inv ≫ Y.hom.appLE ⊤ V le_top) ≫ Y.left.presheaf.germ V y hx := by
      have e : Y.hom.appLE ⊤ V le_top = Y.hom.appTop ≫ Y.left.presheaf.map (homOfLE le_top).op :=
        rfl
      rw [e, Category.assoc, Category.assoc]
      exact congrArg _ (congrArg _ (Y.left.presheaf.germ_res _ _ _).symm)
    exact .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom h)
  have h1 : ω.eval x = (Submodule.Quotient.mk (KaehlerDifferential.map k k Γ(Y.left, V)
      (Y.left.presheaf.stalk y) m) : DifferentialFiber k (Y.left.presheaf.stalk y)) := by
    let L : Ω[Γ(Y.left, V)⁄k] →ₗ[k] DifferentialFiber k (Y.left.presheaf.stalk y) :=
      (Submodule.mkQ _).restrictScalars k ∘ₗ
        (KaehlerDifferential.map k k Γ(Y.left, V) (Y.left.presheaf.stalk y)).restrictScalars k
    change _ = L m
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    refine congrArg (x.value (ω.coefficient i) • ·) (congrArg Submodule.Quotient.mk ?_)
    refine Eq.trans ?_ (KaehlerDifferential.map_D k k Γ(Y.left, V) _ _).symm
    exact congrArg (KaehlerDifferential.D k (Y.left.presheaf.stalk y))
      (Y.left.presheaf.germ_res_apply (homOfLE hV) y hx (ω.function i)).symm
  rw [h1]
  refine (DifferentialFiber.mk_map_eq_zero_iff (hV'.primeIdealOf ⟨y, hx⟩).asIdeal.primeCompl
    m).trans (forall_congr' fun φ => ?_)
  rw [Scheme.mem_basicOpen _ _ x.image hx]
  let σ : Y.left.presheaf.stalk y →+* X.left.presheaf.stalk x.image :=
    (g.left.stalkMap x.image).hom
  have : IsLocalHom σ := inferInstanceAs (IsLocalHom (g.left.stalkMap x.image).hom)
  let t (i : Fin ω.length) : X.left.presheaf.stalk x.image :=
    X.left.presheaf.germ (g.left ⁻¹ᵁ V) x.image hx
      (g.left.app V (φ (ω.restrictedDifferential hV i)))
  have h2 : σ (algebraMap _ _ (φ m)) =
      ∑ i, algebraMap k _ (x.value (ω.coefficient i)) * t i := by
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.map_smul_of_tower, Algebra.smul_def, map_mul, map_mul,
      ← IsScalarTower.algebraMap_apply]
    exact congrArg₂ (· * ·) ((stalkAlgHom g x.image).commutes _)
      (Scheme.Hom.germ_stalkMap_apply g.left V x.image hx _)
  have h3 : X.left.presheaf.germ (g.left ⁻¹ᵁ V) x.image hx (ω.contract hV φ) =
      ∑ i, X.left.presheaf.germ ⊤ x.image trivial (ω.coefficient i) * t i := by
    rw [contract, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
    exact congrArg (· * t i) (X.left.presheaf.germ_res_apply (homOfLE le_top) x.image hx _)
  have h4 : X.left.presheaf.germ (g.left ⁻¹ᵁ V) x.image hx (ω.contract hV φ) -
      σ (algebraMap _ _ (φ m)) ∈ maximalIdeal (X.left.presheaf.stalk x.image) := by
    rw [h2, h3, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [← sub_mul]
    exact Ideal.mul_mem_right _ _ (x.germ_sub_value_mem _)
  have h5 := Submodule.add_mem_iff_right _ (y := σ (algebraMap _ _ (φ m))) h4
  rw [sub_add_cancel] at h5
  exact (not_congr (isUnit_map_iff σ _)).symm.trans h5.symm

/-- The family multiplied by a scalar. -/
def smul (c : k) : CovectorFamily g :=
  { ω with coefficient := fun i => algebraMap k _ c * ω.coefficient i }

/-- The members of the family multiplied by a scalar. -/
theorem eval_smul (c : k) (x : RationalPoint X) : (ω.smul c).eval x = c • ω.eval x := by
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) Finset.smul_sum.symm
  have h : x.value (algebraMap k _ c * ω.coefficient i) = c * x.value (ω.coefficient i) := by
    rw [RationalPoint.value, map_mul, map_mul]
    exact congrArg (· * _) (x.value_algebraMap c)
  exact (congrArg (· • _) h).trans (mul_smul c _ _)

end CovectorFamily

namespace CotangentVector

/-- The zero section of the cotangent bundle of a smooth scheme is closed. -/
theorem isClosed_zeroSection [Smooth Y.hom] : IsClosed (zeroSection Y) := by
  refine isClosed_iff.2 fun X g ω => ?_
  let := RationalPoint.zariskiTopology X
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x₀ hx₀
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVω⟩ := Y.left.isBasis_affineOpens.exists_subset_of_mem_open
    (ω.mem_domain x₀.image) ω.domain.isOpen
  have key := ω.eval_eq_zero_iff hVω hV
  obtain ⟨φ, hφ⟩ := not_forall.1 (fun h => hx₀ ((key x₀ hxV).2 h))
  exact ⟨RationalPoint.image ⁻¹' X.left.basicOpen (ω.contract hVω φ),
    fun x hx h => (key x (X.left.basicOpen_le _ hx)).1 h φ hx,
    ⟨_, (X.left.basicOpen (ω.contract hVω φ)).2, rfl⟩, not_not.1 hφ⟩

/-- The multiplication of cotangent vectors by a scalar is continuous. -/
theorem continuous_smul (c : k) :
    Continuous fun v : CotangentVector Y => CotangentVector.mk v.point (c • v.covector) := by
  refine continuous_iff_isClosed.2 fun N hN => isClosed_iff.2 fun X g ω => ?_
  convert isClosed_iff.1 hN X g (ω.smul c) using 1
  ext x
  exact iff_of_eq (congrArg (fun ξ => (⟨x ≫ g, ξ⟩ : CotangentVector Y) ∈ N) (ω.eval_smul c x).symm)

end CotangentVector

end ComplementaryLemmas
