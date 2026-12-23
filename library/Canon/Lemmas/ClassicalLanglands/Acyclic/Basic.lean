import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.AlgebraicGeometry.StructureSheaf
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Exactness of sections on basic opens of a spectrum

A sheaf on the spectrum of a commutative ring splits over basic opens if every section on an
intersection of two basic opens whose union is basic is a difference of sections on the two.
Flasque and quasi-coherent sheaves do. A bounded below exact complex of such sheaves has exact
sections on every basic open, and this is the acyclicity needed to compute hypercohomology by
global sections.

## Main results

* `TopCat.Sheaf.exists_local_lift`: a cycle of an exact sequence of sheaves lifts locally.
* `TopCat.Sheaf.exists_d_eq_of_splitsOnBasicOpens`: cycles on a basic open are boundaries.
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace PrimeSpectrum Limits

universe u

namespace TopCat.Sheaf

variable {X : TopCat.{u}} {k : Type u} [Ring k]

/-- The restriction of a section to a smaller open. -/
abbrev resSection (F : TopCat.Sheaf (ModuleCat.{u} k) X) {U V : Opens X} (h : V ≤ U) :
    F.obj.obj (op U) →ₗ[k] F.obj.obj (op V) :=
  (F.obj.map (homOfLE h).op).hom

/-- Restricting twice is restricting once. -/
theorem resSection_resSection (F : TopCat.Sheaf (ModuleCat.{u} k) X) {U V W : Opens X}
    (h : V ≤ U) (h' : W ≤ V) (s : F.obj.obj (op U)) :
    F.resSection h' (F.resSection h s) = F.resSection (h'.trans h) s := by
  rw [← LinearMap.comp_apply, resSection, resSection, ← ModuleCat.hom_comp, ← F.obj.map_comp]
  rfl

/-- Morphisms of sheaves commute with restriction. -/
theorem app_resSection {F G : TopCat.Sheaf (ModuleCat.{u} k) X} (f : F ⟶ G) {U V : Opens X}
    (h : V ≤ U) (s : F.obj.obj (op U)) :
    f.hom.app (op V) (F.resSection h s) = G.resSection h (f.hom.app (op U) s) := by
  exact ConcreteCategory.congr_hom (f.hom.naturality (homOfLE h).op) s

/-- In an exact sequence of sheaves, a section killed by the second map is locally in the image of
the first. -/
theorem exists_local_lift {S : ShortComplex (TopCat.Sheaf (ModuleCat.{u} k) X)} (hS : S.Exact)
    {U : Opens X} (s : S.X₂.obj.obj (op U)) (hs : S.g.hom.app (op U) s = 0) {x : X} (hx : x ∈ U) :
    ∃ (V : Opens X) (hVU : V ≤ U), x ∈ V ∧
      ∃ t, S.f.hom.app (op V) t = S.X₂.resSection hVU s := by
  let G := sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k) ⋙
    (evaluation _ _).obj (op U)
  have hexact : (ShortComplex.mk (kernel.ι S.g) S.g (kernel.condition _)).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
  obtain ⟨t', ht'⟩ := (ShortComplex.moduleCat_exact_iff _).1
    ((((Functor.preservesFiniteLimits_tfae G).out 3 1 rfl rfl).1 inferInstance _
      ⟨hexact, inferInstanceAs (Mono (kernel.ι S.g))⟩).1) s hs
  have hepi : Epi (kernel.lift S.g S.f S.zero) := (S.exact_iff_epi_kernel_lift).1 hS
  obtain ⟨V, i, ⟨t, ht⟩, hxV⟩ := (TopCat.Presheaf.isLocallySurjective_iff _).1
    ((TopCat.Sheaf.isLocallySurjective_iff_epi _).2 hepi) U t' x hx
  refine ⟨V, i, hxV, t, ?_⟩
  have h1 : S.f.hom.app (op V) t =
      (kernel.ι S.g).hom.app (op V) ((kernel.lift S.g S.f S.zero).hom.app (op V) t) := by
    conv_lhs => rw [← kernel.lift_ι S.g S.f S.zero]
    rfl
  rw [h1, ht]
  exact (app_resSection (kernel.ι S.g) i t').trans (congrArg (S.X₂.resSection i) ht')

end TopCat.Sheaf

namespace TopCat.Sheaf

variable {R : Type u} [CommRing R] {k : Type u} [Ring k]

/-- A sheaf on a spectrum splits over basic opens if, whenever `D(a) ∪ D(b)` is a basic open,
every section on `D(ab)` is a difference of sections on `D(a)` and on `D(b)`. -/
def SplitsOnBasicOpens (F : TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (PrimeSpectrum R))) : Prop :=
  ∀ a b c : R, (basicOpen a ⊔ basicOpen b : Opens (PrimeSpectrum R)) = basicOpen c →
    ∀ s : F.obj.obj (op (basicOpen (a * b))),
      ∃ x y, F.resSection (basicOpen_mul_le_left a b) x
        - F.resSection (basicOpen_mul_le_right a b) y = s

/-- The basic open of a product with a sum is covered by those of the products with the
summands. -/
theorem _root_.PrimeSpectrum.basicOpen_add_mul_cover (f g : R) (c : R) :
    (basicOpen (f * ((f + g) * c)) ⊔ basicOpen (g * ((f + g) * c)) : Opens (PrimeSpectrum R)) =
      basicOpen ((f + g) * c) := by
  refine le_antisymm (sup_le (basicOpen_mul_le_right _ _) (basicOpen_mul_le_right _ _)) ?_
  intro p hp
  rcases em (f ∈ p.asIdeal) with hf | hf
  · refine Or.inr (p.isPrime.mul_notMem (fun hg => hp ?_) hp)
    exact p.asIdeal.mul_mem_right _ (add_mem hf hg)
  · exact Or.inl (p.isPrime.mul_notMem hf hp)

variable (C : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (PrimeSpectrum R))) ℤ)

/-- Composing two differentials on sections gives zero. -/
theorem d_d_apply (i j l : ℤ) (U : Opens (TopCat.of (PrimeSpectrum R))) (s : (C.X i).obj.obj (op U)) :
    (C.d j l).hom.app (op U) ((C.d i j).hom.app (op U) s) = 0 := by
  show ((C.d i j ≫ C.d j l).hom.app (op U)) s = 0
  rw [C.d_comp_d i j l]
  rfl

/-- One step of the induction: if cycles of degree `j` are boundaries on every basic open, and
degree `j` splits over basic opens, then so are cycles of the next degree. -/
theorem exists_d_eq_step {i j l m : ℤ} (hij : j + 1 = i) (hil : i + 1 = l)
    (hex : C.ExactAt i) (hsplit : SplitsOnBasicOpens (C.X m))
    (ih : ∀ (c : R) (s : (C.X j).obj.obj (op (basicOpen c))),
      (C.d j i).hom.app _ s = 0 → ∃ t, (C.d m j).hom.app _ t = s)
    (c : R) (s : (C.X i).obj.obj (op (basicOpen c))) (hs : (C.d i l).hom.app _ s = 0) :
    ∃ t, (C.d j i).hom.app _ t = s := by
  set P : R → Prop := fun g => ∃ t, (C.d j i).hom.app _ t =
    (C.X i).resSection (basicOpen_mul_le_right g c) s with hP
  have hmono : ∀ g (V : Opens (PrimeSpectrum R)) (hVU : V ≤ basicOpen c)
      (hgV : basicOpen (g * c) ≤ V),
      (∃ t, (C.d j i).hom.app (op V) t = (C.X i).resSection hVU s) → P g := by
    rintro g V hVU hgV ⟨t, ht⟩
    refine ⟨(C.X j).resSection hgV t, ?_⟩
    rw [app_resSection, ht, resSection_resSection]
  have hzero : P 0 := by
    refine ⟨0, ?_⟩
    rw [map_zero]
    refine (C.X i).eq_of_locally_eq' (fun e : Empty => e.elim) _ (fun e => e.elim) ?_ _ _
      (fun e => e.elim)
    simp
  have hadd : ∀ f g, P f → P g → P (f + g) := by
    intro f g hf hg
    have hU : basicOpen (f * ((f + g) * c)) ≤ basicOpen c :=
      (basicOpen_mul_le_right _ _).trans (basicOpen_mul_le_right _ _)
    have hV : basicOpen (g * ((f + g) * c)) ≤ basicOpen c :=
      (basicOpen_mul_le_right _ _).trans (basicOpen_mul_le_right _ _)
    have hfU : basicOpen (f * ((f + g) * c)) ≤ basicOpen (f * c) := by
      rw [mul_left_comm]
      exact basicOpen_mul_le_right _ _
    have hgV : basicOpen (g * ((f + g) * c)) ≤ basicOpen (g * c) := by
      rw [mul_left_comm]
      exact basicOpen_mul_le_right _ _
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    have hcov := basicOpen_add_mul_cover f g c
    generalize hu : f * ((f + g) * c) = u at hU hfU hcov
    generalize hv : g * ((f + g) * c) = v at hV hgV hcov
    obtain ⟨a', hda⟩ : ∃ a', (C.d j i).hom.app _ a' = (C.X i).resSection hU s :=
      ⟨(C.X j).resSection hfU a, by rw [app_resSection, ha, resSection_resSection]⟩
    obtain ⟨b', hdb⟩ : ∃ b', (C.d j i).hom.app _ b' = (C.X i).resSection hV s :=
      ⟨(C.X j).resSection hgV b, by rw [app_resSection, hb, resSection_resSection]⟩
    clear ha hb a b hfU hgV
    have hw : (C.d j i).hom.app _ ((C.X j).resSection (basicOpen_mul_le_left u v) a' -
        (C.X j).resSection (basicOpen_mul_le_right u v) b') = 0 := by
      rw [map_sub, app_resSection, app_resSection, hda, hdb, resSection_resSection,
        resSection_resSection, sub_self]
    obtain ⟨e, he⟩ := ih _ _ hw
    obtain ⟨x, y, hxy⟩ := hsplit u v _ hcov e
    let sec : ∀ w : Bool, (C.X j).obj.obj (op (basicOpen (if w then u else v)))
      | true => a' - (C.d m j).hom.app _ x
      | false => b' - (C.d m j).hom.app _ y
    have hagree : (C.X j).resSection (basicOpen_mul_le_left u v)
          (a' - (C.d m j).hom.app _ x) =
        (C.X j).resSection (basicOpen_mul_le_right u v) (b' - (C.d m j).hom.app _ y) := by
      rw [← hxy, map_sub, app_resSection, app_resSection] at he
      rw [map_sub, map_sub, sub_eq_sub_iff_sub_eq_sub]
      exact he.symm
    have hinf : (basicOpen u ⊓ basicOpen v : Opens (PrimeSpectrum R)) ≤ basicOpen (u * v) :=
      (basicOpen_mul u v).ge
    obtain ⟨t, ht, -⟩ := (C.X j).existsUnique_gluing' (fun w : Bool => basicOpen (if w then u else v))
      (basicOpen ((f + g) * c))
      (fun w => homOfLE (by cases w; exacts [hcov ▸ le_sup_right, hcov ▸ le_sup_left]))
      (by rw [← hcov]; exact sup_le (le_iSup_of_le true le_rfl) (le_iSup_of_le false le_rfl))
      sec (by
        rintro (_ | _) (_ | _)
        · rfl
        · have := congrArg ((C.X j).resSection ((inf_comm _ _).le.trans hinf)) hagree.symm
          rwa [resSection_resSection, resSection_resSection] at this
        · have := congrArg ((C.X j).resSection hinf) hagree
          rwa [resSection_resSection, resSection_resSection] at this
        · rfl)
    refine ⟨t, (C.X i).eq_of_locally_eq₂ (homOfLE (hcov ▸ le_sup_left))
      (homOfLE (hcov ▸ le_sup_right)) hcov.ge _ _ ?_ ?_⟩
    · show (C.X i).resSection _ _ = (C.X i).resSection _ _
      rw [← app_resSection, resSection_resSection,
        show (C.X j).resSection _ t = _ from ht true, map_sub, hda, d_d_apply, sub_zero]
    · show (C.X i).resSection _ _ = (C.X i).resSection _ _
      rw [← app_resSection, resSection_resSection,
        show (C.X j).resSection _ t = _ from ht false, map_sub, hdb, d_d_apply, sub_zero]
  let I : Ideal R :=
    { carrier := {g | P g}
      add_mem' := fun {f g} => hadd f g
      zero_mem' := hzero
      smul_mem' := fun r g hg => by
        obtain ⟨t, ht⟩ := hg
        exact hmono _ _ _ (by rw [smul_eq_mul, mul_assoc]; exact basicOpen_mul_le_right _ _)
          ⟨t, ht⟩ }
  obtain ⟨n, hn⟩ : c ∈ I.radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro J ⟨hIJ, hJ⟩
    by_contra hc
    obtain ⟨V, hVU, hpV, hlift⟩ := exists_local_lift
      ((C.exactAt_iff' j i l (by simp [← hij]) (by simp [← hil])).1 hex) s hs
      (x := (⟨J, hJ⟩ : PrimeSpectrum R)) hc
    obtain ⟨_, ⟨g, rfl⟩, hpg, hgV⟩ :=
      isTopologicalBasis_basic_opens.exists_subset_of_mem_open hpV V.isOpen
    exact hpg (hIJ (hmono g V hVU ((basicOpen_mul_le_left g c).trans hgV) hlift))
  obtain ⟨t, ht⟩ := hn
  have hle : basicOpen c ≤ basicOpen (c ^ n * c) := by
    rw [← pow_succ, basicOpen_pow _ _ n.succ_pos]
  refine ⟨(C.X j).resSection hle t, ?_⟩
  rw [app_resSection, ht, resSection_resSection]
  exact (ConcreteCategory.congr_hom ((C.X i).obj.map_id _) s)

/-- A bounded below exact complex of sheaves splitting over basic opens has exact sections on
every basic open. -/
theorem exists_d_eq_of_splitsOnBasicOpens (N : ℤ) (hN : ∀ i < N, IsZero (C.X i))
    (hex : ∀ i, C.ExactAt i) (hsplit : ∀ i, SplitsOnBasicOpens (C.X i))
    (i : ℤ) (c : R) (s : (C.X i).obj.obj (op (basicOpen c)))
    (hs : (C.d i (i + 1)).hom.app _ s = 0) : ∃ t, (C.d (i - 1) i).hom.app _ t = s := by
  suffices ∀ (n : ℕ) (i : ℤ), i < N + n → ∀ (c : R) (s : (C.X i).obj.obj (op (basicOpen c))),
      (C.d i (i + 1)).hom.app _ s = 0 → ∃ t, (C.d (i - 1) i).hom.app _ t = s from
    this (i - N + 1).toNat i (by omega) c s hs
  intro n
  induction n with
  | zero =>
    intro i hi c s _
    refine ⟨0, ?_⟩
    have hz : IsZero ((C.X i).obj.obj (op (basicOpen c))) :=
      ((sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op (basicOpen c))).map_isZero
        (hN i (by simpa using hi)) :)
    have := ModuleCat.subsingleton_of_isZero hz
    exact Subsingleton.elim _ _
  | succ n ih =>
    intro i hi c s hs
    refine exists_d_eq_step C (j := i - 1) (m := i - 1 - 1) (l := i + 1) (by omega) rfl
      (hex i) (hsplit _) (fun c' s' hs' => ?_) c s hs
    have := ih (i - 1) (by push_cast at hi; omega) c' s'
    rw [show i - 1 + 1 = i by omega] at this
    exact this hs'

end TopCat.Sheaf
