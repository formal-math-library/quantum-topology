import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Operations

/-!
# Invariant sections of a finite group action on a scheme

For an action of a group on a scheme and an open stable under it, the group acts on the ring of
sections. This file relates the invariant sections on a stable affine open to those on its basic
opens at invariant sections: the latter are a localisation of the former, and for a finite group
those basic opens form a basis at every orbit.

## Main results

* `AlgebraicGeometry.Scheme.IsStableOpen.invariantSections`: the subring of invariant sections.
* `AlgebraicGeometry.Scheme.IsStableOpen.exists_invariant_basicOpen_le`: invariant basic neighbourhoods.
* `AlgebraicGeometry.Scheme.IsStableOpen.isLocalization_invariantSections`: invariant sections on a basic open.
-/

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {G : Type*} [Group G] (σ : G →* Aut X)

/-- An open is stable under an action when every element maps it into itself. -/
def IsStableOpen (U : X.Opens) : Prop :=
  ∀ g : G, U ≤ (σ g).hom ⁻¹ᵁ U

variable {σ}

theorem hom_map_mul (g h : G) : (σ (g * h)).hom = (σ h).hom ≫ (σ g).hom := by
  rw [map_mul]
  rfl

theorem hom_map_apply_map_inv (g : G) (x : X) : (σ g).hom ((σ g⁻¹).hom x) = x := by
  rw [← Scheme.Hom.comp_apply, ← hom_map_mul, mul_inv_cancel, map_one]
  rfl

variable {U V : X.Opens}

/-- A point of an affine open lies on a basic open when its prime ideal avoids the section. -/
theorem mem_basicOpen_iff_notMem_primeIdealOf (hU : IsAffineOpen U) (x : U) (s : Γ(X, U)) :
    (x : X) ∈ X.basicOpen s ↔ s ∉ (hU.primeIdealOf x).asIdeal := by
  rw [← PrimeSpectrum.mem_basicOpen, ← basicOpen_eq_of_affine,
    ← hU.fromSpec_preimage_basicOpen']
  change (x : X) ∈ X.basicOpen s ↔ hU.fromSpec (hU.primeIdealOf x) ∈ X.basicOpen s
  rw [hU.fromSpec_primeIdealOf]

namespace IsStableOpen

theorem inf (hU : IsStableOpen σ U) (hV : IsStableOpen σ V) : IsStableOpen σ (U ⊓ V) :=
  fun g _ hx => ⟨hU g hx.1, hV g hx.2⟩

theorem preimage_eq (hU : IsStableOpen σ U) (g : G) : (σ g).hom ⁻¹ᵁ U = U := by
  refine le_antisymm (fun x hx => ?_) (hU g)
  have := hU g⁻¹ hx
  change (σ g⁻¹).hom ((σ g).hom x) ∈ U at this
  rwa [← Scheme.Hom.comp_apply, ← hom_map_mul, inv_mul_cancel, map_one] at this

/-- The translation of sections on a stable open by a group element. -/
noncomputable def translate (hU : IsStableOpen σ U) (g : G) : Γ(X, U) ⟶ Γ(X, U) :=
  (σ g).hom.appLE U U (hU g)

theorem translate_mul (hU : IsStableOpen σ U) (g h : G) :
    hU.translate (g * h) = hU.translate g ≫ hU.translate h := by
  rw [translate, translate, translate, Scheme.Hom.appLE_comp_appLE]
  congr 1
  exact hom_map_mul g h

theorem translate_one (hU : IsStableOpen σ U) : hU.translate 1 = 𝟙 _ := by
  have h1 : (σ 1).hom = 𝟙 X := by rw [map_one]; rfl
  unfold translate
  rw [show (σ 1).hom.appLE U U (hU 1) = (𝟙 X : X ⟶ X).appLE U U le_rfl from by congr 1]
  exact (Category.id_comp _).trans (X.presheaf.map_id _)

theorem translate_res (hU : IsStableOpen σ U) (hV : IsStableOpen σ V) (hle : V ≤ U) (g : G)
    (s : Γ(X, U)) :
    hV.translate g (X.presheaf.map (homOfLE hle).op s) =
      X.presheaf.map (homOfLE hle).op (hU.translate g s) := by
  simp only [translate, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

/-- The action of the group on the sections of a stable open, through the inverse. -/
noncomputable abbrev sectionsAction (hU : IsStableOpen σ U) : MulSemiringAction G Γ(X, U) where
  smul g s := hU.translate g⁻¹ s
  one_smul s := by
    change hU.translate 1⁻¹ s = s
    rw [inv_one, hU.translate_one]
    rfl
  mul_smul g h s := by
    change hU.translate (g * h)⁻¹ s = hU.translate g⁻¹ (hU.translate h⁻¹ s)
    rw [mul_inv_rev, hU.translate_mul]
    rfl
  smul_zero g := map_zero (hU.translate g⁻¹).hom
  smul_add g s t := map_add (hU.translate g⁻¹).hom s t
  smul_one g := map_one (hU.translate g⁻¹).hom
  smul_mul g s t := map_mul (hU.translate g⁻¹).hom s t

/-- The subring of invariant sections on a stable open. -/
noncomputable def invariantSections (hU : IsStableOpen σ U) : Subring Γ(X, U) :=
  ⨅ g : G, RingHom.eqLocus (hU.translate g).hom (RingHom.id _)

theorem mem_invariantSections {hU : IsStableOpen σ U} {s : Γ(X, U)} :
    s ∈ hU.invariantSections ↔ ∀ g : G, hU.translate g s = s := by
  simp only [invariantSections, Subring.mem_iInf]
  rfl

/-- The invariant sections are the fixed points of the action on sections. -/
theorem isInvariant_invariantSections (hU : IsStableOpen σ U) :
    letI := hU.sectionsAction
    Algebra.IsInvariant hU.invariantSections Γ(X, U) G := by
  let := hU.sectionsAction
  refine ⟨fun s hs => ⟨⟨s, mem_invariantSections.2 fun g => ?_⟩, rfl⟩⟩
  simpa [show g⁻¹ • s = hU.translate (g⁻¹)⁻¹ s from rfl] using hs g⁻¹

/-- The action fixes the invariant sections. -/
theorem smulCommClass_invariantSections (hU : IsStableOpen σ U) :
    letI := hU.sectionsAction
    SMulCommClass G hU.invariantSections Γ(X, U) := by
  let := hU.sectionsAction
  refine ⟨fun g a s => ?_⟩
  change hU.translate g⁻¹ ((a : Γ(X, U)) * s) = (a : Γ(X, U)) * hU.translate g⁻¹ s
  rw [map_mul, mem_invariantSections.1 a.2 g⁻¹]

theorem res_mem_invariantSections (hU : IsStableOpen σ U) (hV : IsStableOpen σ V) (hle : V ≤ U)
    {s : Γ(X, U)} (hs : s ∈ hU.invariantSections) :
    X.presheaf.map (homOfLE hle).op s ∈ hV.invariantSections :=
  mem_invariantSections.2 fun g => by
    rw [translate_res hU hV hle, mem_invariantSections.1 hs g]

/-- The restriction of invariant sections between stable opens. -/
noncomputable def resInvariant (hU : IsStableOpen σ U) (hV : IsStableOpen σ V) (hle : V ≤ U) :
    hU.invariantSections →+* hV.invariantSections :=
  ((X.presheaf.map (homOfLE hle).op).hom.comp hU.invariantSections.subtype).codRestrict _
    fun s => res_mem_invariantSections hU hV hle s.2

@[simp]
theorem coe_resInvariant (hU : IsStableOpen σ U) (hV : IsStableOpen σ V) (hle : V ≤ U)
    (s : hU.invariantSections) :
    (resInvariant hU hV hle s : Γ(X, V)) = X.presheaf.map (homOfLE hle).op (s : Γ(X, U)) :=
  rfl

/-- A basic open at an invariant section is stable. -/
theorem basicOpen (hU : IsStableOpen σ U) {f : Γ(X, U)} (hf : f ∈ hU.invariantSections) :
    IsStableOpen σ (X.basicOpen f) := fun g x hx => by
  rw [Scheme.preimage_basicOpen]
  have hxU : x ∈ U := X.basicOpen_le f hx
  have : x ∈ X.basicOpen (hU.translate g f) := by rwa [mem_invariantSections.1 hf g]
  rw [translate, Scheme.Hom.appLE, CommRingCat.comp_apply, Scheme.basicOpen_res] at this
  exact this.2

variable [Finite G]

/-- Invariant basic opens of an affine stable open form a basis at every orbit. -/
theorem exists_invariant_basicOpen_le (hU : IsStableOpen σ U) (hUa : IsAffineOpen U)
    (hV : IsStableOpen σ V) {x : X} (hxU : x ∈ U) (hxV : x ∈ V) :
    ∃ f ∈ hU.invariantSections, x ∈ X.basicOpen f ∧ X.basicOpen f ≤ V := by
  classical
  cases nonempty_fintype G
  let y : G → U := fun g => ⟨(σ g).hom x, hU g hxU⟩
  choose r hr hr' using fun g => hUa.exists_basicOpen_le (V := V) ⟨(y g).1, hV g hxV⟩ (y g).2
  have hmem (s : Γ(X, U)) (z : U) := mem_basicOpen_iff_notMem_primeIdealOf hUa z s
  obtain ⟨h, hh, hh'⟩ : ∃ h ∈ Ideal.span (Set.range r),
      ∀ g, (y g : X) ∈ X.basicOpen h := by
    by_contra hne
    push Not at hne
    have hsub : (Ideal.span (Set.range r) : Set Γ(X, U)) ⊆
        ⋃ g ∈ ((Finset.univ : Finset G) : Set G), (hUa.primeIdealOf (y g)).asIdeal := fun s hs => by
      obtain ⟨g, hg⟩ := hne s hs
      exact Set.mem_iUnion₂.2 ⟨g, Finset.mem_coe.2 (Finset.mem_univ g),
        not_not.1 fun h => hg ((hmem s _).2 h)⟩
    obtain ⟨g, -, hg⟩ :=
      (Ideal.subset_union_prime 1 1 fun g _ _ _ => (hUa.primeIdealOf (y g)).2).1 hsub
    exact (hmem _ _).1 (hr' g) (hg (Ideal.subset_span ⟨g, rfl⟩))
  refine ⟨∏ g : G, hU.translate g h, mem_invariantSections.2 fun k => ?_, ?_, ?_⟩
  · rw [map_prod]
    simp_rw [← CommRingCat.comp_apply, ← hU.translate_mul]
    exact Fintype.prod_bijective _ (Group.mulRight_bijective k) _ _ fun _ => rfl
  · refine (hmem _ ⟨x, hxU⟩).2 fun hp => ?_
    obtain ⟨g, -, hg⟩ := (hUa.primeIdealOf ⟨x, hxU⟩).2.prod_mem_iff.1 hp
    refine (hmem _ ⟨x, hxU⟩).1 ?_ hg
    rw [translate, Scheme.Hom.appLE, CommRingCat.comp_apply, Scheme.basicOpen_res,
      ← Scheme.preimage_basicOpen]
    exact ⟨hxU, hh' g⟩
  · refine (fun z hz => ?_ : X.basicOpen (∏ g : G, hU.translate g h) ≤ V)
    have hzU := X.basicOpen_le _ hz
    have hzh : z ∈ X.basicOpen h := by
      refine (hmem _ ⟨z, hzU⟩).2 fun hp => (hmem _ ⟨z, hzU⟩).1 hz ?_
      exact (hUa.primeIdealOf ⟨z, hzU⟩).2.prod_mem_iff.2
        ⟨1, Finset.mem_univ _, by rw [hU.translate_one]; exact hp⟩
    by_contra hzV
    refine (hmem h ⟨z, hzU⟩).1 hzh ((Ideal.span_le.2 ?_) hh)
    rintro _ ⟨g, rfl⟩
    exact not_not.1 fun h' => hzV (hr g ((hmem _ ⟨z, hzU⟩).2 h'))

/-- Invariant sections on an invariant basic open are a localisation of the invariant sections. -/
theorem isLocalization_invariantSections (hU : IsStableOpen σ U) (hUa : IsAffineOpen U)
    (f : hU.invariantSections) :
    letI := (resInvariant hU (hU.basicOpen f.2) (X.basicOpen_le (f : Γ(X, U)))).toAlgebra
    IsLocalization.Away f (hU.basicOpen f.2).invariantSections := by
  cases nonempty_fintype G
  let hD := hU.basicOpen f.2
  let := (resInvariant hU hD (X.basicOpen_le (f : Γ(X, U)))).toAlgebra
  have := hUa.isLocalization_basicOpen (f : Γ(X, U))
  let res := X.presheaf.map (homOfLE (X.basicOpen_le (f : Γ(X, U)))).op
  have hres : ∀ s, algebraMap Γ(X, U) Γ(X, X.basicOpen (f : Γ(X, U))) s = res s := fun _ => rfl
  have hunit : IsUnit (res (f : Γ(X, U))) := by
    rw [← hres]
    exact IsLocalization.Away.algebraMap_isUnit _
  constructor
  constructor
  · rintro ⟨_, n, rfl⟩
    obtain ⟨v, hv⟩ := hunit.pow n
    have hinv : ((v⁻¹ : Γ(X, X.basicOpen (f : Γ(X, U)))ˣ) : Γ(X, _)) ∈ hD.invariantSections := by
      refine mem_invariantSections.2 fun g => ?_
      refine v.isUnit.mul_left_cancel ?_
      have hvg : hD.translate g (v : Γ(X, X.basicOpen (f : Γ(X, U)))) = v := by
        rw [hv, map_pow, mem_invariantSections.1 (res_mem_invariantSections hU hD _ f.2) g]
      conv_lhs => rw [← hvg]
      rw [← map_mul, Units.mul_inv, map_one]
    refine IsUnit.of_mul_eq_one (⟨_, hinv⟩ : hD.invariantSections) (Subtype.ext ?_)
    simp [RingHom.algebraMap_toAlgebra, ← hv, res] at *
  · rintro ⟨s, hs⟩
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (f : Γ(X, U)) s
    rw [hres, hres] at ha
    have hkey (g : G) : ∃ m : ℕ, (f : Γ(X, U)) ^ m * hU.translate g a = (f : Γ(X, U)) ^ m * a := by
      refine IsLocalization.Away.exists_of_eq (S := Γ(X, X.basicOpen (f : Γ(X, U)))) _ ?_
      rw [hres, hres, ← translate_res hU hD (X.basicOpen_le _), ← ha, map_mul, map_pow,
        mem_invariantSections.1 hs g,
        mem_invariantSections.1 (res_mem_invariantSections hU hD _ f.2) g]
    choose m hm using hkey
    let N := ∑ g : G, m g
    have hN : (f : Γ(X, U)) ^ N * a ∈ hU.invariantSections := by
      refine mem_invariantSections.2 fun g => ?_
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le
        (Finset.single_le_sum (fun g _ => (m g).zero_le) (Finset.mem_univ g) : m g ≤ N)
      rw [map_mul, map_pow, mem_invariantSections.1 f.2 g, show N = m g + d from hd, pow_add, mul_assoc, mul_assoc,
        mul_left_comm, mul_left_comm _ _ a, hm g]
    refine ⟨⟨⟨_, hN⟩, ⟨f ^ (N + n), N + n, rfl⟩⟩, Subtype.ext ?_⟩
    simp only [RingHom.algebraMap_toAlgebra, Subring.coe_mul, coe_resInvariant,
      SubmonoidClass.coe_pow]
    change s * res ((f : Γ(X, U)) ^ (N + n)) = res ((f : Γ(X, U)) ^ N * a)
    rw [map_pow, map_mul, map_pow, ← ha, pow_add]
    ring
  · intro a b hab
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (f : Γ(X, U)) ^ m * a = (f : Γ(X, U)) ^ m * b :=
      IsLocalization.Away.exists_of_eq (S := Γ(X, X.basicOpen (f : Γ(X, U)))) _
        (congrArg Subtype.val hab)
    exact ⟨⟨f ^ m, m, rfl⟩, Subtype.ext hm⟩

end IsStableOpen

end AlgebraicGeometry.Scheme
