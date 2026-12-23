import Canon.CategoryTheory.StableSystem
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Biproducts, kernels and cokernels of stable systems

In the colimit of a sequence of linear categories along linear functors a biproduct of two systems
is formed levelwise, the functors being additive. So are the kernel and the cokernel of a map when
the functors preserve them, the family representing the map being compatible from some level on.

## Main results

* `CategoryTheory.StableSystemCat.hasFiniteBiproducts`: finite biproducts, from those of the
  levels.
* `CategoryTheory.StableSystemCat.hasKernels`, `CategoryTheory.StableSystemCat.hasCokernels`:
  kernels and cokernels, for left exact and right exact functors.
* `CategoryTheory.StableSystem.biprodSystem`: the levelwise biproduct.
* `CategoryTheory.StableSystemCat.exists_iso_of_iso`: isomorphic systems have isomorphic members
  from some level on.
-/

noncomputable section

universe w v u

namespace CategoryTheory

open Limits
open scoped ZeroObject

variable {R : Type w} [CommRing R] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R]

namespace StableSystem

variable (A B : StableSystem F)

/-- The system of the levelwise biproducts, stable from where both systems are. -/
def biprodSystem [∀ n, HasBinaryBiproducts (C n)] : StableSystem F where
  obj n := A.obj n ⊞ B.obj n
  start := max A.start B.start
  iso n h :=
    { hom := biprod.lift ((F n).map biprod.fst ≫ (A.iso n ((le_max_left _ _).trans h)).hom)
        ((F n).map biprod.snd ≫ (B.iso n ((le_max_right _ _).trans h)).hom)
      inv := biprod.desc ((A.iso n ((le_max_left _ _).trans h)).inv ≫ (F n).map biprod.inl)
        ((B.iso n ((le_max_right _ _).trans h)).inv ≫ (F n).map biprod.inr)
      hom_inv_id := by simp [biprod.lift_desc, ← Functor.map_comp, ← Functor.map_add]
      inv_hom_id := by
        ext <;> simp [← Functor.map_comp_assoc] }

/-- The system of zero objects. -/
def zeroSystem [∀ n, HasZeroObject (C n)] : StableSystem F where
  obj _ := 0
  start := 0
  iso _ _ := ((F _).map_isZero (isZero_zero _)).iso (isZero_zero _)

variable {A B}

/-- The system of the kernels of a family, from a level where it is compatible on. -/
def kernelSystem [∀ n, HasKernels (C n)] [∀ n, PreservesFiniteLimits (F n)]
    (f : ∀ n, A.obj n ⟶ B.obj n) (m : ℕ) (hf : A.CompatibleFrom B m f) : StableSystem F where
  obj n := kernel (f n)
  start := max m (max A.start B.start)
  iso n h := PreservesKernel.iso (F n) (f n) ≪≫
    kernel.mapIso _ _ (A.iso n (((le_max_left _ _).trans (le_max_right _ _)).trans h))
      (B.iso n (((le_max_right _ _).trans (le_max_right _ _)).trans h))
      (hf n ((le_max_left _ _).trans h) _ _)

/-- The system of the cokernels of a family, from a level where it is compatible on. -/
def cokernelSystem [∀ n, HasCokernels (C n)] [∀ n, PreservesFiniteColimits (F n)]
    (f : ∀ n, A.obj n ⟶ B.obj n) (m : ℕ) (hf : A.CompatibleFrom B m f) : StableSystem F where
  obj n := cokernel (f n)
  start := max m (max A.start B.start)
  iso n h := PreservesCokernel.iso (F n) (f n) ≪≫
    cokernel.mapIso _ _ (A.iso n (((le_max_left _ _).trans (le_max_right _ _)).trans h))
      (B.iso n (((le_max_right _ _).trans (le_max_right _ _)).trans h))
      (hf n ((le_max_left _ _).trans h) _ _)

end StableSystem

namespace StableSystemCat

open StableSystem

variable {A B : StableSystemCat R F}

/-- Isomorphic systems have isomorphic members from some level on. -/
theorem exists_iso_of_iso (e : A ≅ B) :
    ∃ m, ∀ n, m ≤ n → Nonempty (StableSystem.obj A n ≅ StableSystem.obj B n) := by
  obtain ⟨f, hf⟩ := Hom.mk_surjective e.hom
  obtain ⟨g, hg⟩ := Hom.mk_surjective e.inv
  have h₁ : (Hom.mk f).comp (Hom.mk g) = Hom.id R A := by rw [hf, hg]; exact e.hom_inv_id
  have h₂ : (Hom.mk g).comp (Hom.mk f) = Hom.id R B := by rw [hf, hg]; exact e.inv_hom_id
  obtain ⟨m, hm⟩ := Hom.mk_eq_mk.1 h₁
  obtain ⟨m', hm'⟩ := Hom.mk_eq_mk.1 h₂
  exact ⟨max m m', fun n hn => ⟨⟨f.1 n, g.1 n, hm n ((le_max_left _ _).trans hn),
    hm' n ((le_max_right _ _).trans hn)⟩⟩⟩

/-- The germ of a compatible family as a map of the colimit category. -/
def germ (f : compatibleFamilies R A B) : A ⟶ B :=
  Hom.mk f

theorem exists_germ_eq (f : A ⟶ B) : ∃ f', germ f' = f :=
  Hom.mk_surjective f

theorem germ_hom_eq_zero_iff {f : compatibleFamilies R A B} :
    germ f = 0 ↔ ∃ m, ∀ n, m ≤ n → f.1 n = 0 :=
  Hom.mk_eq_mk (g := 0)

theorem germ_comp_germ {D : StableSystemCat R F} (f : compatibleFamilies R A B)
    (g : compatibleFamilies R B D) : germ f ≫ germ g = germ (compFamily f g) :=
  rfl

variable (A B)

/-- The levelwise biproduct as a bicone of systems. -/
def biprodBicone [∀ n, HasBinaryBiproducts (C n)] : BinaryBicone A B where
  pt := biprodSystem A B
  fst := Hom.mk (A := biprodSystem A B) (B := A)
    ⟨fun _ => biprod.fst, 0, fun n _ hP hA => by simp [biprodSystem]⟩
  snd := Hom.mk (A := biprodSystem A B) (B := B)
    ⟨fun _ => biprod.snd, 0, fun n _ hP hB => by simp [biprodSystem]⟩
  inl := Hom.mk (A := A) (B := biprodSystem A B)
    ⟨fun _ => biprod.inl, 0, fun n _ hA hP => by
      simp [biprodSystem, ← Functor.map_comp_assoc, biprod.hom_ext_iff]⟩
  inr := Hom.mk (A := B) (B := biprodSystem A B)
    ⟨fun _ => biprod.inr, 0, fun n _ hB hP => by
      simp [biprodSystem, ← Functor.map_comp_assoc, biprod.hom_ext_iff]⟩
  inl_fst := Hom.mk_eq_mk.2 ⟨0, fun _ _ => biprod.inl_fst⟩
  inl_snd := Hom.mk_eq_mk.2 ⟨0, fun _ _ => biprod.inl_snd⟩
  inr_fst := Hom.mk_eq_mk.2 ⟨0, fun _ _ => biprod.inr_fst⟩
  inr_snd := Hom.mk_eq_mk.2 ⟨0, fun _ _ => biprod.inr_snd⟩

/-- The levelwise biproduct is a biproduct of systems. -/
def isBilimitBiprodBicone [∀ n, HasBinaryBiproducts (C n)] : (biprodBicone A B).IsBilimit :=
  isBinaryBilimitOfTotal _ (Hom.mk_eq_mk.2 ⟨0, fun _ _ => biprod.total⟩)

variable {A B}

/-- The colimit category has binary biproducts when the levels have them. -/
theorem hasBinaryBiproducts [∀ n, HasBinaryBiproducts (C n)] :
    HasBinaryBiproducts (StableSystemCat R F) :=
  ⟨fun A B => HasBinaryBiproduct.mk ⟨biprodBicone A B, isBilimitBiprodBicone A B⟩⟩

/-- The system of zero objects is a zero object. -/
theorem isZero_zeroSystem [∀ n, HasZeroObject (C n)] :
    IsZero (C := StableSystemCat R F) (zeroSystem (F := F)) := by
  refine (IsZero.iff_id_eq_zero _).2 ?_
  exact Hom.mk_eq_mk.2 ⟨0, fun n _ => (isZero_zero (C n)).eq_of_src _ _⟩

/-- The colimit category has finite biproducts when the levels have them. -/
theorem hasFiniteBiproducts [∀ n, HasBinaryBiproducts (C n)] [∀ n, HasZeroObject (C n)] :
    HasFiniteBiproducts (StableSystemCat R F) := by
  have := hasBinaryBiproducts (R := R) (F := F)
  have : HasZeroObject (StableSystemCat R F) := ⟨⟨_, isZero_zeroSystem (R := R) (F := F)⟩⟩
  have : HasFiniteProducts (StableSystemCat R F) := hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

/-- The kernels of the members of a family form a kernel of its germ. -/
theorem exists_isLimit_kernelSystem [∀ n, HasKernels (C n)] [∀ n, PreservesFiniteLimits (F n)]
    (f : compatibleFamilies R A B) (m : ℕ) (hf : CompatibleFrom A B m f.1) :
    ∃ c : KernelFork (germ f), c.pt = kernelSystem f.1 m hf ∧ Nonempty (IsLimit c) := by
  let K : StableSystemCat R F := kernelSystem f.1 m hf
  let i : compatibleFamilies R K A :=
    ⟨fun n => kernel.ι (f.1 n), 0, fun n _ hK hA => by simp [K, kernelSystem]⟩
  have hi : germ i ≫ germ f = 0 := by
    rw [germ_comp_germ, germ_hom_eq_zero_iff]
    exact ⟨0, fun n _ => kernel.condition (f.1 n)⟩
  have : Mono (germ i) := Preadditive.mono_of_cancel_zero _ fun g hg => by
    obtain ⟨g, rfl⟩ := exists_germ_eq g
    rw [germ_comp_germ, germ_hom_eq_zero_iff] at hg
    obtain ⟨l, hl⟩ := hg
    exact germ_hom_eq_zero_iff.2 ⟨l, fun n hn =>
      (cancel_mono (kernel.ι (f.1 n))).1 ((hl n hn).trans zero_comp.symm)⟩
  refine ⟨KernelFork.ofι (germ i) hi, rfl, ⟨KernelFork.IsLimit.ofι' (germ i) hi fun {D} g hg =>
    Classical.indefiniteDescription _ ?_⟩⟩
  obtain ⟨g, rfl⟩ := exists_germ_eq g
  rw [germ_comp_germ, germ_hom_eq_zero_iff] at hg
  obtain ⟨l, hl⟩ := hg
  obtain ⟨l', hg'⟩ := g.2
  classical
  let t : ∀ n, StableSystem.obj D n ⟶ kernel (f.1 n) := fun n =>
    if h : g.1 n ≫ f.1 n = 0 then kernel.lift _ (g.1 n) h else 0
  have ht : ∀ n, l ≤ n → t n ≫ kernel.ι (f.1 n) = g.1 n := fun n hn => by
    simp only [t]
    rw [dif_pos (show g.1 n ≫ f.1 n = 0 from hl n hn), kernel.lift_ι]
  refine ⟨germ ⟨t, max l l', fun n hn hD hK => ?_⟩, ?_⟩
  · have hA : A.start ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
    have h := hg' n ((le_max_right _ _).trans hn) hD hA
    rw [← ht n ((le_max_left _ _).trans hn),
      ← ht (n + 1) (((le_max_left _ _).trans hn).trans n.le_succ), Functor.map_comp,
      Category.assoc] at h
    refine (cancel_mono (kernel.ι (f.1 (n + 1)))).1 ?_
    simpa [K, kernelSystem] using h
  · rw [germ_comp_germ]
    exact Hom.mk_eq_mk.2 ⟨l, ht⟩

/-- A kernel of the map of a family is formed levelwise. -/
theorem hasKernel_germ [∀ n, HasKernels (C n)] [∀ n, PreservesFiniteLimits (F n)]
    (f : compatibleFamilies R A B) : HasKernel (germ f) :=
  have ⟨m, hf⟩ := f.2
  have ⟨_, _, ⟨h⟩⟩ := exists_isLimit_kernelSystem f m hf
  HasLimit.mk ⟨_, h⟩

/-- The colimit category has kernels when the levels have them and the functors are left exact. -/
theorem hasKernels [∀ n, HasKernels (C n)] [∀ n, PreservesFiniteLimits (F n)] :
    HasKernels (StableSystemCat R F) :=
  ⟨fun f => by
    obtain ⟨f, rfl⟩ := exists_germ_eq f
    exact hasKernel_germ f⟩

/-- The cokernels of the members of a family form a cokernel of its germ. -/
theorem exists_isColimit_cokernelSystem [∀ n, HasCokernels (C n)]
    [∀ n, PreservesFiniteColimits (F n)]
    (f : compatibleFamilies R A B) (m : ℕ) (hf : CompatibleFrom A B m f.1) :
    ∃ c : CokernelCofork (germ f), c.pt = cokernelSystem f.1 m hf ∧ Nonempty (IsColimit c) := by
  let Q : StableSystemCat R F := cokernelSystem f.1 m hf
  let p : compatibleFamilies R B Q :=
    ⟨fun n => cokernel.π (f.1 n), 0, fun n _ hB hQ => by simp [Q, cokernelSystem]⟩
  have hp : germ f ≫ germ p = 0 := by
    rw [germ_comp_germ, germ_hom_eq_zero_iff]
    exact ⟨0, fun n _ => cokernel.condition (f.1 n)⟩
  have : Epi (germ p) := Preadditive.epi_of_cancel_zero _ fun g hg => by
    obtain ⟨g, rfl⟩ := exists_germ_eq g
    rw [germ_comp_germ, germ_hom_eq_zero_iff] at hg
    obtain ⟨l, hl⟩ := hg
    exact germ_hom_eq_zero_iff.2 ⟨l, fun n hn =>
      (cancel_epi (cokernel.π (f.1 n))).1 ((hl n hn).trans comp_zero.symm)⟩
  refine ⟨CokernelCofork.ofπ (germ p) hp, rfl,
    ⟨CokernelCofork.IsColimit.ofπ' (germ p) hp fun {D} g hg =>
    Classical.indefiniteDescription _ ?_⟩⟩
  obtain ⟨g, rfl⟩ := exists_germ_eq g
  rw [germ_comp_germ, germ_hom_eq_zero_iff] at hg
  obtain ⟨l, hl⟩ := hg
  obtain ⟨l', hg'⟩ := g.2
  classical
  let t : ∀ n, cokernel (f.1 n) ⟶ StableSystem.obj D n := fun n =>
    if h : f.1 n ≫ g.1 n = 0 then cokernel.desc _ (g.1 n) h else 0
  have ht : ∀ n, l ≤ n → cokernel.π (f.1 n) ≫ t n = g.1 n := fun n hn => by
    simp only [t]
    rw [dif_pos (show f.1 n ≫ g.1 n = 0 from hl n hn), cokernel.π_desc]
  refine ⟨germ ⟨t, max l l', fun n hn hQ hD => ?_⟩, ?_⟩
  · have hB : B.start ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hQ
    have h := hg' n ((le_max_right _ _).trans hn) hB hD
    rw [← ht n ((le_max_left _ _).trans hn),
      ← ht (n + 1) (((le_max_left _ _).trans hn).trans n.le_succ), Functor.map_comp,
      Category.assoc] at h
    have : Epi ((F n).map (cokernel.π (f.1 n))) := (F n).map_epi _
    refine (cancel_epi ((F n).map (cokernel.π (f.1 n)))).1 ?_
    simpa [Q, cokernelSystem] using h
  · rw [germ_comp_germ]
    exact Hom.mk_eq_mk.2 ⟨l, ht⟩

/-- A cokernel of the map of a family is formed levelwise. -/
theorem hasCokernel_germ [∀ n, HasCokernels (C n)] [∀ n, PreservesFiniteColimits (F n)]
    (f : compatibleFamilies R A B) : HasCokernel (germ f) :=
  have ⟨m, hf⟩ := f.2
  have ⟨_, _, ⟨h⟩⟩ := exists_isColimit_cokernelSystem f m hf
  HasColimit.mk ⟨_, h⟩

/-- The colimit category has cokernels when the levels have them and the functors are right
exact. -/
theorem hasCokernels [∀ n, HasCokernels (C n)] [∀ n, PreservesFiniteColimits (F n)] :
    HasCokernels (StableSystemCat R F) :=
  ⟨fun f => by
    obtain ⟨f, rfl⟩ := exists_germ_eq f
    exact hasCokernel_germ f⟩

end StableSystemCat

end CategoryTheory

end
