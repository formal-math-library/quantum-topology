import Canon.Lemmas.ComplementaryLemmas.UpperShriek.Factor
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.Algebra.Category.Ring.Epi
import Mathlib.RingTheory.Flat.Basic

/-!
# Quasi-finite ring maps are open immersions over finite ones

The étale map in the factorisation of a quasi-finite ring map given by Zariski's main theorem is
injective and an epimorphism (`exists_finite_etale_epi`). Squares of finite maps and flat
epimorphisms are pushouts as soon as one of the epimorphisms is injective
(`isPushout_of_injective`).
-/

universe u

namespace ComplementaryLemmas.UpperShriek

open CategoryTheory TensorProduct

section

variable {C B E D : Type u} [CommRing C] [CommRing B] [CommRing E] [CommRing D] [Algebra C B]
  [Algebra C E] [Algebra C D] [Algebra B D] [Algebra E D] [IsScalarTower C B D]
  [IsScalarTower C E D]

theorem isPushout_of_injective [Module.Flat C B] [Algebra.IsEpi C B] [Algebra.IsEpi E D]
    [Module.Finite B D] (h : Function.Injective (algebraMap E D)) : Algebra.IsPushout C B E D := by
  let e : B ⊗[C] E →ₐ[B] D := Algebra.TensorProduct.lift (Algebra.ofId B D)
    (IsScalarTower.toAlgHom C E D) fun _ _ => .all _ _
  have he (x : E) : e (1 ⊗ₜ x) = algebraMap E D x := by
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  have hinj : Function.Injective e := by
    let T : B ⊗[C] E →ₗ[C] D :=
      TensorProduct.lift (LinearMap.restrictScalars₁₂ C C (LinearMap.lsmul B D)) ∘ₗ
        (IsScalarTower.toAlgHom C E D).toLinearMap.lTensor B
    have hT : Function.Injective T := (Algebra.injective_lift_lsmul C B D).comp
      (Module.Flat.lTensor_preserves_injective_linearMap (M := B)
        (IsScalarTower.toAlgHom C E D).toLinearMap h)
    have h2 : e.toLinearMap.restrictScalars C = T :=
      TensorProduct.ext' fun b y => (Algebra.smul_def b (algebraMap E D y)).symm
    exact fun x y hxy => hT (by rw [← h2]; exact hxy)
  have hsurj : Function.Surjective e := by
    let f : CommRingCat.of E ⟶ CommRingCat.of (B ⊗[C] E) := CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : E →ₐ[C] B ⊗[C] E).toRingHom
    let g : CommRingCat.of (B ⊗[C] E) ⟶ CommRingCat.of D := CommRingCat.ofHom e.toRingHom
    have : f ≫ g = CommRingCat.ofHom (algebraMap E D) := CommRingCat.hom_ext (RingHom.ext he)
    have : Epi (f ≫ g) := this ▸ CommRingCat.epi_iff_epi.2 ‹_›
    have : Epi g := epi_of_epi f g
    have hfin : (e.toRingHom.comp (algebraMap B (B ⊗[C] E))).Finite := by
      have : e.toRingHom.comp (algebraMap B (B ⊗[C] E)) = algebraMap B D := by
        ext b
        exact e.commutes b
      rw [this]
      exact RingHom.finite_algebraMap.2 ‹_›
    exact RingHom.surjective_of_epi_of_finite g (.of_comp_finite hfin)
  exact (Algebra.isPushout_iff ..).2
    (.of_equiv (LinearEquiv.ofBijective e.toLinearMap ⟨hinj, hsurj⟩) he)

end

/-- An algebra is an epimorphic extension of a subalgebra that contains a conductor. -/
theorem IsConductor.isEpi {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {J : Submodule A B}
    (hJ : IsConductor A B J) {S : Subalgebra A B} (hS : ∀ x ∈ J, x ∈ S) : Algebra.IsEpi S B := by
  refine (Algebra.isEpi_iff_forall_one_tmul_eq S B).2 fun b => ?_
  rw [← sub_eq_zero]
  let I : Ideal B := LinearMap.ker (LinearMap.toSpanSingleton B (B ⊗[S] B) (1 ⊗ₜ b - b ⊗ₜ 1))
  have hI : Ideal.span (J : Set B) ≤ I.radical := by
    refine Ideal.span_le.2 fun x hx => ?_
    obtain ⟨n, hn⟩ := hJ.exists_mul_mem b
    have hx' : x ^ (n + 1) ∈ J := pow_le_self hJ.mul_le n (Submodule.pow_mem_pow J hx _)
    refine ⟨n + 1, ?_⟩
    let s : S := ⟨x ^ (n + 1), hS _ hx'⟩
    let t : S := ⟨b * x ^ (n + 1), hS _ (hn _ (Submodule.pow_mem_pow J hx _))⟩
    have h1 : (x ^ (n + 1) * 1) ⊗ₜ[S] b = (x ^ (n + 1) * b) ⊗ₜ[S] (1 : B) := calc
      (x ^ (n + 1) * 1) ⊗ₜ[S] b = (s • (1 : B)) ⊗ₜ[S] b := rfl
      _ = (1 : B) ⊗ₜ[S] (t • (1 : B)) := by
        rw [TensorProduct.smul_tmul]
        exact congrArg _ ((mul_comm _ _).trans (mul_one (b * x ^ (n + 1))).symm)
      _ = (t • (1 : B)) ⊗ₜ[S] (1 : B) := (TensorProduct.smul_tmul ..).symm
      _ = (x ^ (n + 1) * b) ⊗ₜ[S] (1 : B) :=
        congrArg (· ⊗ₜ[S] (1 : B)) ((mul_one (b * x ^ (n + 1))).trans (mul_comm _ _))
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_sub, sub_eq_zero]
    exact h1
  rw [hJ.span_eq_top, top_le_iff, Ideal.radical_eq_top] at hI
  have : (1 : B) ∈ I := hI ▸ Submodule.mem_top
  rwa [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, one_smul] at this

variable {A B : CommRingCat.{u}}

/-- **Zariski's main theorem**: a quasi-finite ring map of finite type is a finite map followed by
an injective étale epimorphism, that is, an open immersion with dense image over a finite map. -/
theorem exists_finite_etale_epi (f : A ⟶ B) (hq : f.hom.QuasiFinite) (ht : f.hom.FiniteType) :
    ∃ (C : CommRingCat.{u}) (g : A ⟶ C) (h : C ⟶ B), g.hom.Finite ∧ h.hom.Etale ∧ Epi h ∧
      Function.Injective h.hom ∧ g ≫ h = f := by
  let := f.hom.toAlgebra
  have : Algebra.QuasiFinite A B := hq
  have : Algebra.FiniteType A B := ht
  obtain ⟨J, hJ⟩ := exists_isConductor (A := A) (B := B)
  obtain ⟨S, hfin, hS⟩ := hJ.exists_subalgebra
  refine ⟨.of S, CommRingCat.ofHom (algebraMap A S), CommRingCat.ofHom (algebraMap S B), hfin,
    hJ.etale hS, CommRingCat.epi_iff_epi.2 (hJ.isEpi hS), Subtype.val_injective, rfl⟩

/-- A square of finite maps and flat epimorphisms, one of them injective, is a pushout. -/
theorem isPushout_of_epi {C B E D : CommRingCat.{u}} {g : C ⟶ B} {k : C ⟶ E} {l : E ⟶ D}
    {v : B ⟶ D} (w : k ≫ l = g ≫ v) (hg : g.hom.Flat) [Epi g] [Epi l]
    (hl : Function.Injective l.hom) (hv : v.hom.Finite) : IsPushout k g l v := by
  let := g.hom.toAlgebra
  let := k.hom.toAlgebra
  let := l.hom.toAlgebra
  let := v.hom.toAlgebra
  let : Algebra C D := (g ≫ v).hom.toAlgebra
  have : IsScalarTower C B D := .of_algebraMap_eq' rfl
  have : IsScalarTower C E D := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom w).symm
  have : Module.Flat C B := hg
  have : Module.Finite B D := hv
  have : Algebra.IsEpi C B := CommRingCat.epi_iff_epi.1 (inferInstanceAs (Epi g))
  have : Algebra.IsEpi E D := CommRingCat.epi_iff_epi.1 (inferInstanceAs (Epi l))
  have := isPushout_of_injective (C := C) (B := B) (E := E) (D := D) hl
  exact (CommRingCat.isPushout_of_isPushout C B E D).flip

/-- Two factorisations of a map over finite maps have a common refinement. -/
theorem exists_refinement {C₁ C₂ : CommRingCat.{u}} {g₁ : A ⟶ C₁} {h₁ : C₁ ⟶ B} {g₂ : A ⟶ C₂}
    {h₂ : C₂ ⟶ B} (w : g₁ ≫ h₁ = g₂ ≫ h₂) (hg₁ : g₁.hom.Finite) (hg₂ : g₂.hom.Finite) :
    ∃ (C : CommRingCat.{u}) (k₁ : C₁ ⟶ C) (k₂ : C₂ ⟶ C) (l : C ⟶ B), k₁ ≫ l = h₁ ∧ k₂ ≫ l = h₂ ∧
      Function.Injective l.hom ∧ g₁ ≫ k₁ = g₂ ≫ k₂ ∧ (g₁ ≫ k₁).hom.Finite := by
  let := g₁.hom.toAlgebra
  let := g₂.hom.toAlgebra
  let := (g₁ ≫ h₁).hom.toAlgebra
  have : Module.Finite A C₁ := hg₁
  have : Module.Finite A C₂ := hg₂
  let e₁ : C₁ →ₐ[A] B := ⟨h₁.hom, fun _ => rfl⟩
  let e₂ : C₂ →ₐ[A] B := ⟨h₂.hom, fun a => congr($(w).hom a).symm⟩
  have : Module.Finite A e₁.range := .range e₁.toLinearMap
  have : Module.Finite A e₂.range := .range e₂.toLinearMap
  have := Subalgebra.finite_sup e₁.range e₂.range
  refine ⟨.of (e₁.range ⊔ e₂.range : Subalgebra A B),
    CommRingCat.ofHom (e₁.codRestrict _ fun x => ?_).toRingHom,
    CommRingCat.ofHom (e₂.codRestrict _ fun x => ?_).toRingHom,
    CommRingCat.ofHom (Subalgebra.val _).toRingHom, rfl, rfl, Subtype.val_injective, ?_, ?_⟩
  · exact le_sup_left (a := e₁.range) ⟨x, rfl⟩
  · exact le_sup_right (b := e₂.range) ⟨x, rfl⟩
  · refine CommRingCat.hom_ext (RingHom.ext fun a => Subtype.ext ?_)
    exact congr($(w).hom a)
  · exact RingHom.finite_algebraMap.2 this

end ComplementaryLemmas.UpperShriek
