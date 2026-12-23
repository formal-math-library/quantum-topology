/-
Classes killed by shells over cobordisms there and back.
-/
import Canon.Bridge.Proofs.Lasagna.Twist.SaddleNonzero
import Canon.Lasagna.KhovanovTheory.Proofs.IntegralFunctor
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Compose
import Canon.Lemmas.Lasagna.ShellLaw
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Flat.Basic

/-!
# Classes killed by shells

Over a field of characteristic zero a family of integral maps whose common kernel is torsion has
no common kernel.  So a class of a drawn link killed by the shells over cobordisms, each followed
by the shell over the reverse, is zero when the values of these cobordisms have torsion common
kernel on the classes of that bidegree.

## Main results

* `Lasagna.eq_zero_of_baseChange_eq_zero`: the algebra.
* `Lasagna.Theory.IsKhRTwo.eq_zero_of_shells`: the shells.
-/

open BarNatan CategoryTheory
open scoped Manifold TensorProduct DirectSum

noncomputable section

namespace Lasagna

/-- The base change of a map restricted to a submodule. -/
theorem baseChange_comp_subtype_apply {R k M N : Type} [CommRing R] [CommRing k] [Algebra R k]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (p : Submodule R M)
    (t : k ⊗[R] p) :
    (f ∘ₗ p.subtype).baseChange k t = f.baseChange k (p.toBaseChange k t).1 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul c y => simp
  | add a b ha hb => simp only [map_add, ha, hb, Submodule.coe_add]

/-- **Base change to a flat field kills a torsion common kernel.** -/
theorem eq_zero_of_baseChange_eq_zero {R k M N : Type} [CommRing R] [Field k] [Algebra R k]
    [Module.Flat R k] {_ : AddCommGroup M} {_ : Module R M} {_ : AddCommGroup N} {_ : Module R N}
    (hR : Function.Injective (algebraMap R k)) {ι : Type} [Finite ι] (g : ι → M →ₗ[R] N)
    (hker : ∀ y, (∀ i, g i y = 0) → ∃ n : R, n ≠ 0 ∧ n • y = 0) {t : k ⊗[R] M}
    (ht : ∀ i, (g i).baseChange k t = 0) : t = 0 := by
  classical
  cases nonempty_fintype ι
  let ψ : M →ₗ[R] ι → N := LinearMap.pi g
  have hψ : ψ.lTensor k t = 0 := by
    refine (TensorProduct.piRight R R k fun _ : ι => N).injective ?_
    rw [map_zero]
    refine funext fun i => ?_
    have hcomp : ∀ s : k ⊗[R] M,
        TensorProduct.piRight R R k (fun _ : ι => N) (ψ.lTensor k s) i = (g i).baseChange k s :=
      fun s => by
        induction s using TensorProduct.induction_on with
        | zero => simp
        | tmul c y => simp [ψ]
        | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]
    exact (hcomp t).trans (ht i)
  obtain ⟨s, rfl⟩ := (Module.Flat.lTensor_exact k (LinearMap.exact_subtype_ker_map ψ) t).1 hψ
  have hs : ∀ s : k ⊗[R] LinearMap.ker ψ, s = 0 := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => rfl
    | tmul c y =>
      obtain ⟨n, hn, hny⟩ := hker y.1 fun i => congrFun (LinearMap.mem_ker.1 y.2) i
      have hn' : algebraMap R k n ≠ 0 := (map_ne_zero_iff _ hR).2 hn
      rw [show c = n • ((algebraMap R k n)⁻¹ * c) by
          rw [Algebra.smul_def, mul_inv_cancel_left₀ hn'],
        TensorProduct.smul_tmul, show n • y = 0 from Subtype.ext hny, TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  rw [hs s, map_zero]

variable {k : Type} [Field k] [CharZero k] {A : Theory.{0} k 2}

/-- **A class killed by shells over cobordisms and their reverses is zero**, if the classes of its
bidegree that the integral values of all these kill up to torsion are torsion. -/
theorem Theory.IsKhRTwo.eq_zero_of_shells (hA : A.IsKhRTwo) (so : StateOrders) {X : DrawnRecord}
    {K : SphereLink} (hK : IsVerticalMirror K X.link) {ι : Type} [Finite ι]
    (Y : ι → DrawnRecord) (L : ι → SphereLink) (hL : ∀ i, IsVerticalMirror (L i) (Y i).link)
    (S : ∀ i, Knot.LinkCobordism X.link (Y i).link)
    (E : ∀ i, Diagram (fun _ : Unit => K) (L i)) (E' : ∀ i, Diagram (fun _ : Unit => L i) K)
    (hE : ∀ i, (E i).IsShellOf (S i)) (hE' : ∀ i, (E' i).IsShellOf (S i).reverse) {p : ℤ × ℤ}
    (hker : ∀ y ∈ khRTwoPart so X.diagram p, (∀ i, ∃ n : ℤ, n ≠ 0 ∧
        n • DrawnRecord.value so (Y i) X (S i).reverse p.1
          (DrawnRecord.value so X (Y i) (S i) p.1 y) = 0) →
      ∃ n : ℤ, n ≠ 0 ∧ n • y = 0)
    {w : A.space K p}
    (h : ∀ i, A.totalMap (E' i) (A.totalMap (E i) (DirectSum.of (fun q => A.space K q) p w)) = 0) :
    w = 0 := by
  classical
  obtain ⟨e, he⟩ := hA.shellLaw so
  set x := e X.diagram X.frame X.shows' K hK p w with hx
  obtain ⟨t, ht⟩ := Submodule.toBaseChange_surjective' k (khRTwoPart so X.diagram p) x.2
  -- the composite of the movie maps kills the class
  have key : ∀ i, ∃ f : khTotal so X.diagram p.1 →ₗ[ℤ] khTotal so X.diagram p.1,
      (∀ y, f y = 0 → DrawnRecord.value so (Y i) X (S i).reverse p.1
          (DrawnRecord.value so X (Y i) (S i) p.1 y) = 0) ∧
        f.baseChange k x.1 = 0 := fun i => by
    obtain ⟨m, J, hm, hJ⟩ := BarNatan.exists_movie_represents X.frame (Y i).frame
      ((OrientedTangleDiagram.isPlaneRecord_iff _ _).1 X.shows')
      ((OrientedTangleDiagram.isPlaneRecord_iff _ _).1 (Y i).shows') (S i)
    obtain ⟨m', J', hm', hJ'⟩ := BarNatan.exists_movie_represents (Y i).frame X.frame
      ((OrientedTangleDiagram.isPlaneRecord_iff _ _).1 (Y i).shows')
      ((OrientedTangleDiagram.isPlaneRecord_iff _ _).1 X.shows') (S i).reverse
    obtain ⟨ε, hε⟩ :=
      DrawnRecord.exists_sign_value so hm (Knot.LinkCobordism.IsotopicB.refl (S i))
    obtain ⟨ε', hε'⟩ :=
      DrawnRecord.exists_sign_value so hm' (Knot.LinkCobordism.IsotopicB.refl (S i).reverse)
    let f := fun r => (m.homologyMap khFunctor so r).hom
    let f' := fun r => (m'.homologyMap khFunctor so r).hom
    refine ⟨f' p.1 ∘ₗ f p.1, fun y hy => ?_, ?_⟩
    · rw [hε, hε']
      rcases Int.units_eq_one_or ε with rfl | rfl <;>
        rcases Int.units_eq_one_or ε' with rfl | rfl <;> simpa [f, f'] using hy
    obtain ⟨s, hs, h₁⟩ := he X.diagram (Y i).diagram X.frame (Y i).frame X.shows' (Y i).shows' K
      (L i) hK (hL i) (S i) (S i) m J (E i) hJ hm (Knot.LinkCobordism.IsotopicB.refl _) (hE i)
    obtain ⟨s', hs', h₂⟩ := he (Y i).diagram X.diagram (Y i).frame X.frame (Y i).shows' X.shows'
      (L i) K (hL i) hK (S i).reverse (S i).reverse m' J' (E' i) hJ' hm'
      (Knot.LinkCobordism.IsotopicB.refl _) (hE' i)
    have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> simp
    have hs0' : s' ≠ 0 := by rcases hs' with rfl | rfl <;> simp
    have h0 := h i
    rw [A.totalMap_of, A.totalMap_of] at h0
    have h0' := DirectSum.of_injective (β := fun q => A.space K q) _ (h0.trans (map_zero _).symm)
    have e₁ := congrArg (DirectSum.lmap fun r => (f' r).baseChange k) (h₁ p w)
    rw [map_smul, DirectSum.lmap_lof, DirectSum.lmap_lof] at e₁
    have e₂ := h₂ ((E i).surface.degree 2 fun _ => p) (A.evaluate (E i) (fun _ => p) fun _ => w)
    rw [h0', map_zero, ZeroMemClass.coe_zero, map_zero, e₁, smul_smul] at e₂
    rw [LinearMap.baseChange_comp, LinearMap.comp_apply]
    exact DirectSum.of_injective (β := fun r => k ⊗[ℤ] khTotal so X.diagram r) p.1
      (((IsUnit.mk0 _ (mul_ne_zero hs0' hs0)).smul_eq_zero.1 e₂.symm).trans (map_zero _).symm)
  choose f hf hf0 using key
  have ht0 : t = 0 := eq_zero_of_baseChange_eq_zero (algebraMap ℤ k).injective_int
    (fun i => f i ∘ₗ (khRTwoPart so X.diagram p).subtype)
    (fun y hy => by
      obtain ⟨n, hn, hny⟩ := hker y.1 y.2 fun i =>
        ⟨1, one_ne_zero, by rw [one_smul, hf i y.1 (hy i)]⟩
      refine ⟨n, hn, Subtype.ext ?_⟩
      rw [Submodule.coe_smul, ZeroMemClass.coe_zero]
      exact (int_smul_eq_zsmul _ _ _).trans hny)
    fun i => (baseChange_comp_subtype_apply (f i) _ t).trans
      ((congrArg ((f i).baseChange k) ht).trans (hf0 i))
  have hx0 : x = 0 := Subtype.ext (by rw [← ht, ht0, map_zero])
  exact (e X.diagram X.frame X.shows' K hK p).map_eq_zero_iff.1 (hx.symm.trans hx0)

end Lasagna

end
