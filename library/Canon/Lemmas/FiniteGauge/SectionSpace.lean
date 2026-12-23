/-
The inner product of the quantum Hilbert space of finite gauge theory.
-/
import Canon.FiniteGauge.IsoClassMeasure
import Canon.FiniteGauge.SectionSpace
import Canon.Lemmas.FiniteGauge.SimplyConnected

/-!
# The inner product of the quantum Hilbert space of a closed manifold

The quantum Hilbert space `FiniteGauge.invariantSectionSpace Y F` consists of the invariant sections of
the hermitian line bundle `F` over the principal bundles on the closed manifold `Y`, and its
inner product is a sum over the isomorphism classes of bundles.

## Main results

* `FiniteGauge.invariantSectionSpace.map_apply`: an element is an invariant section.
* `FiniteGauge.invariantSectionSpace.inner_eq_finsum_of_forall_mk_eq`: the inner product may be written
  on any bundles that represent the classes.
* `FiniteGauge.invariantSectionSpace.inner_eq_finsum_isoClassMeasure`: the weights are the groupoid
  cardinality measure.
* `FiniteGauge.invariantSectionSpace.inner_eq_of_simplyConnectedSpace`: over a simply connected
  manifold the inner product is that of the values at any bundle divided by the order of the
  group.
* `FiniteGauge.invariantSectionSpace.apply_eq_zero_of_map_ne`: a section vanishes at the bundles with
  holonomy.
* `FiniteGauge.invariantSectionSpace.finrank_eq_card`: the dimension is the number of the classes of
  bundles without holonomy.
-/

universe v w

open CategoryTheory ComplexConjugate

noncomputable section

namespace FiniteGauge

namespace invariantSectionSpace

open BordismB

variable {Γ : Type v} [Group Γ] [Finite Γ] {d : ℕ} {Y : ClosedOrientedManifold d}
  {F : PrincipalBundleB Γ Y.carrier ⥤ HermitianSpace.{w}}
  [∀ Q : PrincipalBundleB Γ Y.carrier, Fact (Module.finrank ℂ (F.obj Q) = 1)]

/-- An element of the quantum Hilbert space is an invariant section of the line bundle. -/
theorem isInvariantSection (s : invariantSectionSpace Y F) : IsInvariantSection F s :=
  Subtype.property
    (p := fun t => t ∈ ModuleCat.sectionsSubmodule (F ⋙ forget₂ HermitianSpace (ModuleCat ℂ))) s

/-- The unitary isomorphism of a morphism of bundles carries the value of a section at the
source to its value at the target. -/
theorem map_apply (s : invariantSectionSpace Y F) {Q Q' : PrincipalBundleB Γ Y.carrier} (φ : Q ⟶ Q') :
    F.map φ (s Q) = s Q' :=
  (ModuleCat.mem_sectionsSubmodule_iff (F ⋙ forget₂ HermitianSpace (ModuleCat ℂ)) _).mp
    (isInvariantSection s) φ

/-- The element of the quantum Hilbert space that an invariant section is. -/
def mk (s : ∀ Q : PrincipalBundleB Γ Y.carrier, F.obj Q) (hs : IsInvariantSection F s) :
    invariantSectionSpace Y F :=
  Subtype.mk
    (p := fun t => t ∈ ModuleCat.sectionsSubmodule (F ⋙ forget₂ HermitianSpace (ModuleCat ℂ)))
    s hs

/-- The values of the element of an invariant section are those of the section. -/
theorem mk_apply (s : ∀ Q : PrincipalBundleB Γ Y.carrier, F.obj Q)
    (hs : IsInvariantSection F s) (Q : PrincipalBundleB Γ Y.carrier) : mk s hs Q = s Q :=
  rfl

/-- The inner product of the quantum Hilbert space, on the chosen bundles of the classes. -/
theorem inner_def (s s' : invariantSectionSpace Y F) :
    inner ℂ s s' = ∑ᶠ c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)),
      (Nat.card (Aut c.out) : ℂ)⁻¹ * inner ℂ (s c.out) (s' c.out) :=
  rfl

/-- The term of a class in the inner product is the same on isomorphic bundles. -/
theorem inv_card_aut_mul_inner_eq (s s' : invariantSectionSpace Y F)
    {Q Q' : PrincipalBundleB Γ Y.carrier} (h : IsIsomorphic Q Q') :
    (Nat.card (Aut Q) : ℂ)⁻¹ * inner ℂ (s Q) (s' Q) =
      (Nat.card (Aut Q') : ℂ)⁻¹ * inner ℂ (s Q') (s' Q') := by
  obtain ⟨e⟩ := h
  rw [Nat.card_congr e.conjAut.toEquiv, ← map_apply s e.hom, ← map_apply s' e.hom]
  exact congrArg _ ((ConcreteCategory.hom (F.map e.hom)).inner_map_map _ _).symm

/-- **The inner product on any representatives.**  For every choice `r` of a bundle in each
isomorphism class, `(v, v') = ∑ (v (r c), v' (r c)) / #Aut (r c)`. -/
theorem inner_eq_finsum_of_forall_mk_eq (s s' : invariantSectionSpace Y F)
    (r : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)) →
      PrincipalBundleB Γ Y.carrier)
    (hr : ∀ c, Quotient.mk (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)) (r c) = c) :
    inner ℂ s s' = ∑ᶠ c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)),
      (Nat.card (Aut (r c)) : ℂ)⁻¹ * inner ℂ (s (r c)) (s' (r c)) := by
  rw [inner_def]
  refine finsum_congr fun c => inv_card_aut_mul_inner_eq s s' ?_
  exact Quotient.exact ((Quotient.out_eq c).trans (hr c).symm)

/-- **The measure of the inner product**: the weight of a class is its groupoid cardinality
measure `FiniteGauge.isoClassMeasure`. -/
theorem inner_eq_finsum_isoClassMeasure (s s' : invariantSectionSpace Y F) :
    inner ℂ s s' = ∑ᶠ c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)),
      ((isoClassMeasure c : ℚ) : ℂ) * inner ℂ (s c.out) (s' c.out) := by
  rw [inner_def]
  refine finsum_congr fun c => ?_
  have h : isoClassMeasure c = 1 / (Nat.card (Aut c.out) : ℚ) := by
    conv_lhs => rw [← Quotient.out_eq c]
    rfl
  rw [h]
  push_cast
  rw [one_div]

/-- **Simply connected manifolds.**  Over a simply connected closed manifold all bundles are
isomorphic and have `#Γ` automorphisms, so the inner product of two sections is the inner
product of their values at any bundle divided by the order of the group. -/
theorem inner_eq_of_simplyConnectedSpace [SimplyConnectedSpace Y.carrier]
    (s s' : invariantSectionSpace Y F) (Q : PrincipalBundleB Γ Y.carrier) :
    inner ℂ s s' = inner ℂ (s Q) (s' Q) / (Nat.card Γ : ℂ) := by
  have : LocallyPathConnectedSpace Y.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin d)) Y.carrier
  rw [inner_def, PrincipalBundleB.finsum_isoClass_of_simplyConnectedSpace _ Q,
    inv_card_aut_mul_inner_eq s s' (PrincipalBundleB.isIsomorphic_of_simplyConnectedSpace _ Q),
    PrincipalBundleB.card_aut_of_simplyConnectedSpace, div_eq_inv_mul]

/-- **A section vanishes at the bundles with holonomy**: if an automorphism of the bundle `Q`
acts on the line of `Q` otherwise than by the identity, every element of the quantum Hilbert
space has the value `0` at `Q`. -/
theorem apply_eq_zero_of_map_ne (s : invariantSectionSpace Y F) {Q : PrincipalBundleB Γ Y.carrier}
    (φ : Q ⟶ Q) (h : F.map φ ≠ 𝟙 (F.obj Q)) : s Q = 0 := by
  by_contra h0
  refine h (LinearIsometryEquiv.ext fun y => ?_)
  obtain ⟨a, rfl⟩ := (finrank_eq_one_iff_of_nonzero' (s Q) h0).1
    (Fact.out : Module.finrank ℂ (F.obj Q) = 1) y
  change ConcreteCategory.hom (F.map φ) (a • s Q) = a • s Q
  rw [map_smul]
  exact congrArg _ (map_apply s φ)

/-- **The dimension of the quantum Hilbert space** is the number of the isomorphism classes of
bundles without holonomy: the classes of the bundles all of whose automorphisms act on the line
by the identity. -/
theorem finrank_eq_card (Y : ClosedOrientedManifold d)
    (F : PrincipalBundleB Γ Y.carrier ⥤ HermitianSpace.{w})
    [∀ Q : PrincipalBundleB Γ Y.carrier, Fact (Module.finrank ℂ (F.obj Q) = 1)] :
    Module.finrank ℂ (invariantSectionSpace Y F) =
      Nat.card {c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)) //
        ∀ φ : c.out ⟶ c.out, F.map φ = 𝟙 (F.obj c.out)} := by
  classical
  have := finite_isoClass_closedOrientedManifold (Γ := Γ) Y
  have := Fintype.ofFinite (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)))
  change Module.finrank ℂ
    (ModuleCat.sectionsSubmodule (F ⋙ forget₂ HermitianSpace (ModuleCat ℂ))) = _
  -- a spanning vector of every line
  have hl : ∀ c : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)),
      ∃ l : F.obj c.out, l ≠ 0 ∧ ∀ v : F.obj c.out, ∃ a : ℂ, a • l = v := fun c =>
    finrank_eq_one_iff'.1 (Fact.out : Module.finrank ℂ (F.obj c.out) = 1)
  choose l hl0 hspan using hl
  obtain ⟨Φ, -, hinj, hrange⟩ := ModuleCat.exists_linearMap_sectionsSubmodule
    (F ⋙ forget₂ HermitianSpace (ModuleCat ℂ)) Quotient.out
    (fun Q => ⟨Quotient.mk (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)) Q,
      (Quotient.mk_out (s := isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)) Q).map
        Iso.hom⟩) l hl0 hspan
  -- the functions that vanish at the classes with holonomy
  let p : Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)) → Prop := fun c =>
    ∀ φ : c.out ⟶ c.out, F.map φ = 𝟙 (F.obj c.out)
  let W : Submodule ℂ (Quotient (isIsomorphicSetoid (PrincipalBundleB Γ Y.carrier)) → ℂ) :=
    { carrier := {f | ∀ c, ¬ p c → f c = 0}
      add_mem' := fun {f g} hf hg c hc => by
        rw [Pi.add_apply, hf c hc, hg c hc, add_zero]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun a f hf c hc => by rw [Pi.smul_apply, hf c hc, smul_zero] }
  have hW : LinearMap.range Φ = W := by
    refine SetLike.coe_injective ?_
    rw [LinearMap.coe_range, hrange]
    ext f
    constructor
    · intro hf c hc
      obtain ⟨φ, hφ⟩ := not_forall.1 hc
      obtain ⟨a, ha⟩ := hspan c (F.map φ (l c))
      have ha1 : a ≠ 1 := by
        rintro rfl
        refine hφ (LinearIsometryEquiv.ext fun y => ?_)
        obtain ⟨b, rfl⟩ := hspan c y
        change ConcreteCategory.hom (F.map φ) (b • l c) = b • l c
        rw [map_smul]
        exact congrArg _ (ha.symm.trans (one_smul ℂ (l c)))
      have h1 : f c = a * f c := hf c c φ a ha.symm
      have h2 : (1 - a) * f c = 0 := by rw [sub_mul, one_mul, ← h1, sub_self]
      exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (Ne.symm ha1))
    · intro hf c c' φ a ha
      have hcc : c = c' := by
        rw [← Quotient.out_eq c, ← Quotient.out_eq c']
        have := PrincipalBundleB.isIso_hom φ
        exact Quotient.sound ⟨asIso φ⟩
      subst hcc
      by_cases hc : p c
      · have h1 : a • l c = (1 : ℂ) • l c := by
          rw [one_smul, ← ha]
          exact congrArg (fun ψ : F.obj c.out ⟶ F.obj c.out => ConcreteCategory.hom ψ (l c))
            (hc φ)
        rw [smul_left_injective ℂ (hl0 c) h1, one_mul]
      · rw [hf c hc, mul_zero]
  let e : W ≃ₗ[ℂ] ({c // p c} → ℂ) :=
    { toFun := fun f c => f.1 c.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun g => ⟨fun c => if h : p c then g ⟨c, h⟩ else 0, fun c hc => dif_neg hc⟩
      left_inv := fun f => Subtype.ext (funext fun c => by
        by_cases h : p c
        · exact dif_pos h
        · exact (dif_neg h).trans (f.2 c h).symm)
      right_inv := fun g => funext fun c => dif_pos c.2 }
  rw [← LinearMap.finrank_range_of_inj hinj, hW, e.finrank_eq,
    Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

end invariantSectionSpace

end FiniteGauge
