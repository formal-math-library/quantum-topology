/-
`Tor` of the polynomial ring, over its enveloping algebra, by Koszul chains.
-/
import Canon.Lemmas.Checks.Soergel.HomologyClass
import Canon.Lemmas.Checks.Soergel.KoszulResolution
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Monoidal.Tor
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# `Tor` over the enveloping algebra by Koszul chains

Let `R` be the polynomial ring in `n` variables and `N` a module over `R ⊗ R`.  The group
`Tor^{R ⊗ R}(R, N)` of degree `i` is the group of the families `f` of elements of `N` indexed by the
sets of `i` variables that the Koszul differential kills, modulo the images of the families indexed
by the sets of `i + 1` variables.

## Main results

* `Checks.Hochschild.torClass`: the class of a cycle.
* `Checks.Hochschild.torClass_surjective`, `Checks.Hochschild.torClass_eq_zero_iff`.
-/

open CategoryTheory MonoidalCategory TensorProduct Soergel MvPolynomial

noncomputable section

namespace Checks.Hochschild

/-- The functor `Tor^{R ⊗ R}(R, -)` of degree `i`, for the polynomial ring `R` in `n` variables. -/
abbrev torFunctor (k : Type) [CommRing k] (n i : ℕ) :
    ModuleCat.{0} (Env k n) ⥤ ModuleCat.{0} (Env k n) :=
  (Tor' (ModuleCat.{0} (Env k n)) i).obj (ringModule k n)

variable {k : Type} [CommRing k] {n : ℕ} (N : ModuleCat.{0} (Env k n))

/-- The Koszul resolution tensored with a bimodule. -/
abbrev tensorComplex : ChainComplex (ModuleCat.{0} (Env k n)) ℕ :=
  (((tensoringRight _).obj N).mapHomologicalComplex _).obj (koszulResolution k n).complex

/-- The group `Tor^{R ⊗ R}(R, N)` is the homology of the Koszul resolution tensored with `N`. -/
def torIso (i : ℕ) : (torFunctor k n i).obj N ≅ (tensorComplex N).homology i :=
  (koszulResolution k n).isoLeftDerivedObj ((tensoringRight _).obj N) i

/-- A family of elements of `N` indexed by the sets of `i` variables as a chain. -/
def tensorEquiv (i : ℕ) : (tensorComplex N).X i ≃ₗ[Env k n] (Sets n i → N) :=
  (TensorProduct.comm (Env k n) (Sets n i → Env k n) N).trans
    (TensorProduct.piScalarRight (Env k n) (Env k n) N (Sets n i))

/-- The tensor of a family `f` of ring elements and an element `m` is the family of the elements
`f I • m`. -/
theorem tensorEquiv_tmul {i : ℕ} (f : Sets n i → Env k n) (m : N) (I : Sets n i) :
    tensorEquiv N i (f ⊗ₜ[Env k n] m : (Sets n i → Env k n) ⊗[Env k n] N) I = f I • m :=
  congrFun (TensorProduct.piScalarRightHom_tmul (Env k n) (Env k n) N (Sets n i) m f) I

/-- The Koszul differential of the multiples of one element. -/
theorem diff_smul {A V : Type} [CommRing A] [AddCommGroup V] [Module A V] (r : Fin n → A) {j : ℕ}
    (f : Sets n (j + 1) → A) (m : V) (I : Sets n j) :
    diff (fun l => LinearMap.lsmul A V (r l)) j (fun J => f J • m) I =
      diff (fun l => LinearMap.mulLeft A (r l)) j f I • m := by
  refine Eq.trans ?_ (Finset.sum_smul ..).symm
  refine Finset.sum_congr rfl fun l hl => ?_
  have h : (insert l I.1).card = j + 1 := by
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hl), I.2]
  have h1 : extend A V n (j + 1) (fun J => f J • m) (insert l I.1) =
      f ⟨_, h⟩ • m := extend_apply (A := A) _ ⟨_, h⟩
  have h2 : extend A A n (j + 1) f (insert l I.1) = f ⟨_, h⟩ := extend_apply (A := A) f ⟨_, h⟩
  rw [h1, h2, smul_assoc, LinearMap.lsmul_apply, LinearMap.mulLeft_apply, mul_smul]

/-- The differential of the Koszul resolution tensored with a bimodule. -/
theorem tensorEquiv_d {i : ℕ} (x : (tensorComplex N).X (i + 1)) :
    tensorEquiv N i ((tensorComplex N).d (i + 1) i x) =
      diff (commutator N) i (tensorEquiv N (i + 1) x) := by
  refine LinearMap.congr_fun
    (f := (tensorEquiv N i).toLinearMap ∘ₗ ((tensorComplex N).d (i + 1) i).hom)
    (g := diff (commutator N) i ∘ₗ (tensorEquiv N (i + 1)).toLinearMap)
    (TensorProduct.ext' fun (f : Sets n (i + 1) → Env k n) m => funext fun I => ?_) x
  have h : (tensorComplex N).d (i + 1) i
        (f ⊗ₜ[Env k n] m : (Sets n (i + 1) → Env k n) ⊗[Env k n] N) =
      (diff (difference k n) i f ⊗ₜ[Env k n] m : (Sets n i → Env k n) ⊗[Env k n] N) :=
    congrArg (fun g : (koszulComplex k n).X (i + 1) ⟶ (koszulComplex k n).X i =>
      (g f ⊗ₜ[Env k n] m : (Sets n i → Env k n) ⊗[Env k n] N)) (koszulComplex_d k n i)
  refine (congrFun (congrArg (tensorEquiv N i) h) I).trans ((tensorEquiv_tmul N _ m I).trans ?_)
  refine (diff_smul _ f m I).symm.trans ?_
  exact congrFun (congrArg (diff (commutator N) i)
    (funext fun J => (tensorEquiv_tmul N f m J).symm)) I

/-- The chain of a family of elements. -/
def chainOf (i : ℕ) : (Finset (Fin n) → N) →ₗ[Env k n] (tensorComplex N).X i :=
  (tensorEquiv N i).symm.toLinearMap ∘ₗ restrict (Env k n) N n i

/-- The differential of the chain of a family is the chain of its Koszul differential. -/
theorem d_chainOf (i : ℕ) (f : Finset (Fin n) → N) :
    (tensorComplex N).d (i + 1) i (chainOf N (i + 1) f) =
      chainOf N i (koszulDiff (commutator N) f) := by
  refine (LinearEquiv.eq_symm_apply _).2 ((tensorEquiv_d N _).trans ?_)
  rw [restrict_koszulDiff]
  exact congrArg _ (LinearEquiv.apply_symm_apply _ _)

/-- The chain of a Koszul cycle is a cycle. -/
theorem chainOf_mem_ker (i : ℕ) {f : Finset (Fin n) → N} (hf : koszulDiff (commutator N) f = 0) :
    chainOf N i f ∈
      LinearMap.ker ((tensorComplex N).d i ((ComplexShape.down ℕ).next i)).hom := by
  rcases i with - | i
  · have h : (tensorComplex N).d 0 ((ComplexShape.down ℕ).next 0) = 0 :=
      (tensorComplex N).shape _ _ (by simp)
    rw [h]
    rfl
  · rw [ChainComplex.next_nat_succ]
    exact (d_chainOf N i f).trans ((congrArg _ hf).trans (map_zero _))

/-- The class in `Tor` of a Koszul cycle. -/
def torClass (i : ℕ) (f : Finset (Fin n) → N) (hf : koszulDiff (commutator N) f = 0) :
    (torFunctor k n i).obj N :=
  (torIso N i).inv (homologyClass rfl ⟨chainOf N i f, chainOf_mem_ker N i hf⟩)

/-- The class of a sum of cycles is the sum of their classes. -/
theorem torClass_add (i : ℕ) {f g : Finset (Fin n) → N} (hf : koszulDiff (commutator N) f = 0)
    (hg : koszulDiff (commutator N) g = 0) (hfg : koszulDiff (commutator N) (f + g) = 0) :
    torClass N i (f + g) hfg = torClass N i f hf + torClass N i g hg := by
  refine Eq.trans (congrArg (torIso N i).inv ?_) (map_add (torIso N i).inv.hom _ _)
  exact (congrArg (homologyClass rfl) (Subtype.ext (map_add (chainOf N i) f g))).trans
    (map_add (homologyClass rfl) _ _)

/-- The class of a multiple of a cycle is the multiple of its class. -/
theorem torClass_smul (i : ℕ) (c : Env k n) {f g : Finset (Fin n) → N}
    (hf : koszulDiff (commutator N) f = 0) (hg : koszulDiff (commutator N) g = 0)
    (h : ∀ I, g I = c • f I) : torClass N i g hg = c • torClass N i f hf := by
  obtain rfl : g = c • f := funext h
  refine Eq.trans (congrArg (torIso N i).inv ?_) (map_smul (torIso N i).inv.hom _ _)
  exact (congrArg (homologyClass rfl) (Subtype.ext (map_smul (chainOf N i) c f))).trans
    (map_smul (homologyClass rfl) _ _)

/-- The family of elements that belongs to a chain. -/
def familyOf {i : ℕ} (y : (tensorComplex N).X i) : Finset (Fin n) → N :=
  extend (Env k n) N n i (tensorEquiv N i y)

/-- The family of a chain of degree `i` vanishes on the sets that do not have `i` variables. -/
theorem familyOf_of_ne {i : ℕ} (y : (tensorComplex N).X i) {I : Finset (Fin n)} (hI : I.card ≠ i) :
    familyOf N y I = 0 :=
  extend_of_ne (A := Env k n) _ hI

/-- The chain of the family of a chain is the given chain. -/
theorem chainOf_familyOf {i : ℕ} (y : (tensorComplex N).X i) : chainOf N i (familyOf N y) = y :=
  (LinearEquiv.symm_apply_eq _).2 (funext (extend_apply (A := Env k n) _))

/-- The family of the chain of a family on the sets of `i` variables is the given family. -/
theorem familyOf_chainOf {i : ℕ} {f : Finset (Fin n) → N} (h : ∀ I, I.card ≠ i → f I = 0) :
    familyOf N (chainOf N i f) = f := by
  funext I
  by_cases hI : I.card = i
  · exact (extend_apply (A := Env k n) _ (⟨I, hI⟩ : Sets n i)).trans
      (congrFun ((tensorEquiv N i).apply_symm_apply (restrict (Env k n) N n i f)) ⟨I, hI⟩)
  · rw [familyOf_of_ne N _ hI, h I hI]

/-- The Koszul differential of the family of a chain is the family of its differential. -/
theorem koszulDiff_familyOf {i : ℕ} (y : (tensorComplex N).X (i + 1)) :
    koszulDiff (commutator N) (familyOf N y) = familyOf N ((tensorComplex N).d (i + 1) i y) :=
  (koszulDiff_extend _ i _).trans (congrArg (extend (Env k n) N n i) (tensorEquiv_d N y).symm)

/-- Every class in `Tor` is the class of a cycle. -/
theorem torClass_surjective {i : ℕ} (x : (torFunctor k n i).obj N) :
    ∃ (f : Finset (Fin n) → N) (hf : koszulDiff (commutator N) f = 0),
      (∀ I, I.card ≠ i → f I = 0) ∧ torClass N i f hf = x := by
  obtain ⟨⟨y, hy⟩, hx⟩ := homologyClass_surjective (K := tensorComplex N) (i := i) rfl
    ((torIso N i).hom x)
  have hf : koszulDiff (commutator N) (familyOf N y) = 0 := by
    rcases i with - | i
    · exact koszulDiff_extend_zero _ _
    · rw [ChainComplex.next_nat_succ] at hy
      rw [koszulDiff_familyOf, show (tensorComplex N).d (i + 1) i y = 0 from hy]
      exact (congrArg (extend (Env k n) N n i) (map_zero (tensorEquiv N i))).trans (map_zero _)
  refine ⟨familyOf N y, hf, fun I => familyOf_of_ne N _, ?_⟩
  have h : (⟨chainOf N i (familyOf N y), chainOf_mem_ker N i hf⟩ :
      LinearMap.ker ((tensorComplex N).d i ((ComplexShape.down ℕ).next i)).hom) = ⟨y, hy⟩ :=
    Subtype.ext (chainOf_familyOf N y)
  rw [torClass, h, hx]
  exact (torIso N i).toLinearEquiv.symm_apply_apply x

/-- The class of a cycle vanishes if and only if the cycle is a boundary. -/
theorem torClass_eq_zero_iff {i : ℕ} {f : Finset (Fin n) → N}
    (hf : koszulDiff (commutator N) f = 0) (h : ∀ I, I.card ≠ i → f I = 0) :
    torClass N i f hf = 0 ↔
      ∃ g : Finset (Fin n) → N, (∀ I, I.card ≠ i + 1 → g I = 0) ∧
        koszulDiff (commutator N) g = f := by
  refine (LinearEquiv.map_eq_zero_iff (torIso N i).toLinearEquiv.symm).trans
    ((homologyClass_eq_zero_iff (l := i + 1) rfl (by simp) _).trans ⟨?_, ?_⟩)
  · rintro ⟨y, hy⟩
    refine ⟨familyOf N y, fun I => familyOf_of_ne N y, ?_⟩
    rw [koszulDiff_familyOf, hy, familyOf_chainOf N h]
  · rintro ⟨g, -, rfl⟩
    exact ⟨chainOf N (i + 1) g, d_chainOf N i g⟩

/-- A map of bimodules acts on the chains element by element. -/
theorem tensorEquiv_whiskerLeft {N N' : ModuleCat.{0} (Env k n)} (g : N ⟶ N') {i : ℕ}
    (y : (tensorComplex N).X i) (I : Sets n i) :
    tensorEquiv N' i (((koszulResolution k n).complex.X i ◁ g) y) I = g (tensorEquiv N i y I) := by
  refine LinearMap.congr_fun
    (f := LinearMap.proj I ∘ₗ (tensorEquiv N' i).toLinearMap ∘ₗ
      ((koszulResolution k n).complex.X i ◁ g).hom)
    (g := g.hom ∘ₗ LinearMap.proj I ∘ₗ (tensorEquiv N i).toLinearMap)
    (TensorProduct.ext' fun (f : Sets n i → Env k n) m => ?_) y
  exact (tensorEquiv_tmul N' f (g m) I).trans
    ((map_smul g.hom (f I) m).symm.trans (congrArg g (tensorEquiv_tmul N f m I).symm))

/-- A map of bimodules acts on the classes of cycles by composition. -/
theorem map_torClass {N N' : ModuleCat.{0} (Env k n)} (g : N ⟶ N') (i : ℕ)
    {f : Finset (Fin n) → N} (hf : koszulDiff (commutator N) f = 0)
    {f' : Finset (Fin n) → N'} (hf' : koszulDiff (commutator N') f' = 0) (h : ∀ I, g (f I) = f' I) :
    (torFunctor k n i).map g (torClass N i f hf) = torClass N' i f' hf' := by
  let u : tensorComplex N ⟶ tensorComplex N' :=
    (NatTrans.mapHomologicalComplex ((tensoringRight _).map g) _).app (koszulResolution k n).complex
  have hu : u.f i (chainOf N i f) = chainOf N' i f' := by
    refine (LinearEquiv.eq_symm_apply _).2 (funext fun I => ?_)
    refine (tensorEquiv_whiskerLeft g _ I).trans (Eq.trans (congrArg g ?_) (h I))
    exact congrFun (LinearEquiv.apply_symm_apply _ _) I
  have hmap : (torFunctor k n i).map g =
      (torIso N i).hom ≫ HomologicalComplex.homologyMap u i ≫ (torIso N' i).inv :=
    ProjectiveResolution.leftDerived_app_eq ((tensoringRight _).map g) (koszulResolution k n) i
  rw [hmap, torClass]
  refine congrArg (torIso N' i).inv ?_
  refine (congrArg (HomologicalComplex.homologyMap u i) ?_).trans
    (homologyMap_homologyClass rfl u ⟨_, chainOf_mem_ker N i hf⟩ ⟨_, chainOf_mem_ker N' i hf'⟩ hu)
  exact (torIso N i).toLinearEquiv.apply_symm_apply _

/-- A map of bimodules takes Koszul cycles to Koszul cycles. -/
theorem koszulDiff_comp {N N' : ModuleCat.{0} (Env k n)} (g : N ⟶ N') {f : Finset (Fin n) → N}
    (hf : koszulDiff (commutator N) f = 0) : koszulDiff (commutator N') (fun I => g (f I)) = 0 := by
  funext J
  refine Eq.trans ?_ ((congrArg g (congrFun hf J)).trans (map_zero g.hom))
  refine ((map_sum g.hom _ _).trans (Finset.sum_congr rfl fun i _ => ?_)).symm
  exact (map_zsmul g.hom _ _).trans (congrArg (_ • ·) (map_smul g.hom _ _))

instance additive_torFunctor (i : ℕ) : (torFunctor k n i).Additive where
  map_add {N N' g h} := ModuleCat.hom_ext (LinearMap.ext fun x => by
    obtain ⟨f, hf, -, rfl⟩ := torClass_surjective N x
    refine (map_torClass (g + h) i hf (koszulDiff_comp (g + h) hf) fun I => rfl).trans ?_
    refine (torClass_add N' i (koszulDiff_comp g hf) (koszulDiff_comp h hf) _).trans ?_
    exact congrArg₂ (· + ·) (map_torClass g i hf (koszulDiff_comp g hf) fun I => rfl).symm
      (map_torClass h i hf (koszulDiff_comp h hf) fun I => rfl).symm)

end Checks.Hochschild
