import Canon.Lemmas.CategoryTheory.StableSystem.Limits
import Mathlib.CategoryTheory.Abelian.Basic

/-!
# The stable systems of abelian categories along exact functors form an abelian category

A map of systems is a monomorphism only if the members of a family representing it are from some
level on, as the system of the kernels is then zero from some level on. So a monomorphism is the
kernel of its cokernel, a lift through the members being compatible by cancellation, and dually
an epimorphism is the cokernel of its kernel.

## Main results

* `CategoryTheory.StableSystemCat.exists_mono_of_mono_germ`,
  `CategoryTheory.StableSystemCat.exists_epi_of_epi_germ`.
* `CategoryTheory.StableSystemCat.abelian`.
-/

noncomputable section

universe w v u

namespace CategoryTheory.StableSystemCat

open Limits StableSystem
open scoped ZeroObject

variable {R : Type w} [CommRing R] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  [∀ n, Abelian (C n)] [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R] [∀ n, PreservesFiniteLimits (F n)]
  [∀ n, PreservesFiniteColimits (F n)] {A B : StableSystemCat R F}

omit [∀ n, PreservesFiniteColimits (F n)] in
/-- The members of a family whose germ is a monomorphism are monomorphisms from some level on. -/
theorem exists_mono_of_mono_germ (f : compatibleFamilies R A B) [Mono (germ f)] :
    ∃ m, ∀ n, m ≤ n → Mono (f.1 n) := by
  obtain ⟨m, hf⟩ := f.2
  let K : StableSystemCat R F := kernelSystem f.1 m hf
  let i : compatibleFamilies R K A :=
    ⟨fun n => kernel.ι (f.1 n), 0, fun n _ hK hA => by simp [K, kernelSystem]⟩
  have h : germ i ≫ germ f = 0 := by
    rw [germ_comp_germ, germ_hom_eq_zero_iff]
    exact ⟨0, fun n _ => kernel.condition (f.1 n)⟩
  obtain ⟨l, hl⟩ := germ_hom_eq_zero_iff.1 (zero_of_comp_mono (germ f) h)
  exact ⟨l, fun n hn => Preadditive.mono_of_kernel_zero (hl n hn)⟩

omit [∀ n, PreservesFiniteLimits (F n)] in
/-- The members of a family whose germ is an epimorphism are epimorphisms from some level on. -/
theorem exists_epi_of_epi_germ (f : compatibleFamilies R A B) [Epi (germ f)] :
    ∃ m, ∀ n, m ≤ n → Epi (f.1 n) := by
  obtain ⟨m, hf⟩ := f.2
  let Q : StableSystemCat R F := cokernelSystem f.1 m hf
  let p : compatibleFamilies R B Q :=
    ⟨fun n => cokernel.π (f.1 n), 0, fun n _ hB hQ => by simp [Q, cokernelSystem]⟩
  have h : germ f ≫ germ p = 0 := by
    rw [germ_comp_germ, germ_hom_eq_zero_iff]
    exact ⟨0, fun n _ => cokernel.condition (f.1 n)⟩
  obtain ⟨l, hl⟩ := germ_hom_eq_zero_iff.1 (zero_of_epi_comp (germ f) h)
  exact ⟨l, fun n hn => Preadditive.epi_of_cokernel_zero (hl n hn)⟩

/-- A monomorphism of systems is normal. -/
theorem nonempty_normalMono_germ (f : compatibleFamilies R A B) [Mono (germ f)] :
    Nonempty (NormalMono (germ f)) := by
  obtain ⟨m, hf⟩ := f.2
  obtain ⟨l, hl⟩ := exists_mono_of_mono_germ f
  let Q : StableSystemCat R F := cokernelSystem f.1 m hf
  let p : compatibleFamilies R B Q :=
    ⟨fun n => cokernel.π (f.1 n), 0, fun n _ hB hQ => by simp [Q, cokernelSystem]⟩
  have h : germ f ≫ germ p = 0 := by
    rw [germ_comp_germ, germ_hom_eq_zero_iff]
    exact ⟨0, fun n _ => cokernel.condition (f.1 n)⟩
  refine ⟨⟨Q, germ p, h, KernelFork.IsLimit.ofι' (germ f) h fun {D} g hg =>
    Classical.indefiniteDescription _ ?_⟩⟩
  obtain ⟨g, rfl⟩ := exists_germ_eq g
  rw [germ_comp_germ, germ_hom_eq_zero_iff] at hg
  obtain ⟨a, ha⟩ := hg
  obtain ⟨b, hb⟩ := g.2
  classical
  let t : ∀ n, StableSystem.obj D n ⟶ StableSystem.obj A n := fun n =>
    if h : Mono (f.1 n) ∧ g.1 n ≫ cokernel.π (f.1 n) = 0 then
      haveI := h.1
      Abelian.monoLift (f.1 n) (g.1 n) h.2
    else 0
  have ht : ∀ n, max l a ≤ n → t n ≫ f.1 n = g.1 n := fun n hn => by
    have hn' : Mono (f.1 n) ∧ g.1 n ≫ cokernel.π (f.1 n) = 0 :=
      ⟨hl n ((le_max_left _ _).trans hn), ha n ((le_max_right _ _).trans hn)⟩
    simp only [t]
    rw [dif_pos hn']
    have := hn'.1
    exact Abelian.monoLift_comp _ _ hn'.2
  refine ⟨germ ⟨t, max (max b m) (max (max l a) B.start), fun n hn hD hA => ?_⟩, ?_⟩
  · have hB : B.start ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have hla : max l a ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have h₁ := hb n (((le_max_left _ _).trans (le_max_left _ _)).trans hn) hD hB
    have h₂ := hf n (((le_max_right _ _).trans (le_max_left _ _)).trans hn) hA hB
    have := hl (n + 1) (((le_max_left _ _).trans hla).trans n.le_succ)
    refine (cancel_mono (f.1 (n + 1))).1 ?_
    rw [Category.assoc, Category.assoc, ← h₂, ← Category.assoc, ← Functor.map_comp, ht n hla,
      ht (n + 1) (hla.trans n.le_succ)]
    exact h₁
  · rw [germ_comp_germ]
    exact Hom.mk_eq_mk.2 ⟨max l a, ht⟩

/-- An epimorphism of systems is normal. -/
theorem nonempty_normalEpi_germ (f : compatibleFamilies R A B) [Epi (germ f)] :
    Nonempty (NormalEpi (germ f)) := by
  obtain ⟨m, hf⟩ := f.2
  obtain ⟨l, hl⟩ := exists_epi_of_epi_germ f
  let K : StableSystemCat R F := kernelSystem f.1 m hf
  let i : compatibleFamilies R K A :=
    ⟨fun n => kernel.ι (f.1 n), 0, fun n _ hK hA => by simp [K, kernelSystem]⟩
  have h : germ i ≫ germ f = 0 := by
    rw [germ_comp_germ, germ_hom_eq_zero_iff]
    exact ⟨0, fun n _ => kernel.condition (f.1 n)⟩
  refine ⟨⟨K, germ i, h, CokernelCofork.IsColimit.ofπ' (germ f) h fun {D} g hg =>
    Classical.indefiniteDescription _ ?_⟩⟩
  obtain ⟨g, rfl⟩ := exists_germ_eq g
  rw [germ_comp_germ, germ_hom_eq_zero_iff] at hg
  obtain ⟨a, ha⟩ := hg
  obtain ⟨b, hb⟩ := g.2
  classical
  let t : ∀ n, StableSystem.obj B n ⟶ StableSystem.obj D n := fun n =>
    if h : Epi (f.1 n) ∧ kernel.ι (f.1 n) ≫ g.1 n = 0 then
      haveI := h.1
      Abelian.epiDesc (f.1 n) (g.1 n) h.2
    else 0
  have ht : ∀ n, max l a ≤ n → f.1 n ≫ t n = g.1 n := fun n hn => by
    have hn' : Epi (f.1 n) ∧ kernel.ι (f.1 n) ≫ g.1 n = 0 :=
      ⟨hl n ((le_max_left _ _).trans hn), ha n ((le_max_right _ _).trans hn)⟩
    simp only [t]
    rw [dif_pos hn']
    have := hn'.1
    exact Abelian.comp_epiDesc _ _ hn'.2
  refine ⟨germ ⟨t, max (max b m) (max (max l a) A.start), fun n hn hB hD => ?_⟩, ?_⟩
  · have hA : A.start ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have hla : max l a ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have h₁ := hb n (((le_max_left _ _).trans (le_max_left _ _)).trans hn) hA hD
    have h₂ := hf n (((le_max_right _ _).trans (le_max_left _ _)).trans hn) hA hB
    have := hl n ((le_max_left _ _).trans hla)
    have : Epi ((F n).map (f.1 n)) := (F n).map_epi _
    refine (cancel_epi ((F n).map (f.1 n))).1 ?_
    rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ht n hla, h₂, Category.assoc,
      ht (n + 1) (hla.trans n.le_succ)]
    exact h₁
  · rw [germ_comp_germ]
    exact Hom.mk_eq_mk.2 ⟨max l a, ht⟩

variable (R F) in
/-- The systems of objects of abelian categories, stable along exact functors, form an abelian
category. -/
@[implicit_reducible]
def abelian : Abelian (StableSystemCat R F) :=
  haveI := hasKernels (R := R) (F := F)
  haveI := hasCokernels (R := R) (F := F)
  haveI := hasFiniteBiproducts (R := R) (F := F)
  haveI : IsNormalMonoCategory (StableSystemCat R F) :=
    { normalMonoOfMono := fun g _ => by
        obtain ⟨g, rfl⟩ := exists_germ_eq g
        exact nonempty_normalMono_germ g }
  haveI : IsNormalEpiCategory (StableSystemCat R F) :=
    { normalEpiOfEpi := fun g _ => by
        obtain ⟨g, rfl⟩ := exists_germ_eq g
        exact nonempty_normalEpi_germ g }
  Abelian.mk

end CategoryTheory.StableSystemCat

end
