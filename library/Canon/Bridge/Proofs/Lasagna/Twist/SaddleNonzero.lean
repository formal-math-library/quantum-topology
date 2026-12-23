/-
Ribbon shells of Euler characteristic minus one act nonzero on Khovanov–Rozansky homology.
-/
import Canon.Bridge.Proofs.LevineZemke.RibbonValue
import Canon.Lasagna.KhovanovTheory.Proofs.CobordismMap
import Canon.Lemmas.Lasagna.ShellLaw
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Ribbon shells act nonzero

Let `S` be a cobordism between drawn links without local maxima of the time, each component of
which meets the bottom, of Euler characteristic `-1`.  In a lasagna algebra of `gl₂`
Khovanov–Rozansky homology the shell over `S` followed by the shell over its reverse is a nonzero
map, whatever the framings of the two shells.

## Main results

* `Lasagna.Theory.IsKhRTwo.exists_evaluate_ne_zero`,
  `Lasagna.Theory.IsKhRTwo.exists_evaluate_evaluate_ne_zero`: from movies whose maps of integral
  Khovanov homology do not compose to a torsion map;
* `Lasagna.Theory.IsKhRTwo.exists_evaluate_evaluate_ne_zero_of_ribbon`: for such cobordisms;
* `Lasagna.Theory.IsKhRTwo.exists_evaluate_ne_zero_of_ribbon`: so the shell over `S` is nonzero.
-/

open BarNatan CategoryTheory
open scoped Manifold TensorProduct DirectSum

noncomputable section

namespace Lasagna

/-- Over a field of characteristic zero only torsion goes to zero. -/
theorem exists_smul_eq_zero_of_one_tmul_eq_zero {k : Type} [Field k] [CharZero k]
    {M : ModuleCat.{0} ℤ} {y : M} (h : (1 : k) ⊗ₜ[ℤ] y = 0) : ∃ n : ℤ, n ≠ 0 ∧ n • y = 0 := by
  have hinj : Function.Injective (Algebra.linearMap ℚ k) := (algebraMap ℚ k).injective
  obtain ⟨ρ, hρ⟩ := (Algebra.linearMap ℚ k).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hinj)
  have h1 : ρ 1 = 1 := by
    have := LinearMap.congr_fun hρ 1
    simpa using this
  have hQ : (1 : ℚ) ⊗ₜ[ℤ] y = 0 := by
    have := congrArg (ρ.toAddMonoidHom.toIntLinearMap.rTensor M) h
    rw [map_zero, LinearMap.rTensor_tmul] at this
    rwa [show ρ.toAddMonoidHom.toIntLinearMap 1 = 1 from h1] at this
  have hloc : IsLocalizedModule (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ M 1) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors ℤ) ℚ _).mpr
      (TensorProduct.isBaseChange ℤ M ℚ)
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ M 1)).mp hQ
  exact ⟨s, nonZeroDivisors.coe_ne_zero s, (int_smul_eq_zsmul _ _ _).symm.trans hs⟩

/-- A map of Khovanov homology with a value that is not torsion is nonzero over a field of
characteristic zero on some quantum part. -/
theorem exists_mem_khPart_baseChange_ne_zero {k : Type} [Field k] [CharZero k] (so : StateOrders)
    {D : OrientedTangleDiagram []} {r : ℤ} {N : ModuleCat.{0} ℤ}
    (f : khTotal so D r →ₗ[ℤ] N) {y : khTotal so D r} (hy : ∀ n : ℤ, n ≠ 0 → n • f y ≠ 0) :
    ∃ q : ℤ, ∃ w ∈ (khRTwoPart so D (r, q)).baseChange k, f.baseChange k w ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hker : ∀ j, (khPart so D r j).baseChange k ≤ LinearMap.ker (f.baseChange k) := fun j w hw => by
    have hj : khPart so D r j =
        khRTwoPart so D (r, -j - ((D.numNegative : ℤ) - D.numPositive)) := by
      simp only [khPart, khRTwoPart]
      congr 1
      ring
    exact LinearMap.mem_ker.2 (hcon _ w (hj ▸ hw))
  have htop := (GlTwo.isInternal_khPart_baseChange so k D r).submodule_iSup_eq_top
  have h0 : f.baseChange k ((1 : k) ⊗ₜ[ℤ] y) = 0 :=
    LinearMap.mem_ker.1 ((htop ▸ iSup_le hker :
      (⊤ : Submodule k _) ≤ LinearMap.ker (f.baseChange k)) Submodule.mem_top)
  rw [LinearMap.baseChange_tmul] at h0
  obtain ⟨n, hn, hn0⟩ := exists_smul_eq_zero_of_one_tmul_eq_zero h0
  exact hy n hn hn0

namespace Theory.IsKhRTwo

variable {k : Type} [Field k] [CharZero k] {A : Theory.{0} k 2}

/-- **A shell is a nonzero map** if a movie that presents its cobordism has a map of integral
Khovanov homology that is not torsion. -/
theorem exists_evaluate_ne_zero (hA : A.IsKhRTwo) {so : StateOrders} {X Y : DrawnRecord}
    {S : Knot.LinkCobordism X.link Y.link} {m : Movie X.diagram Y.diagram}
    {J : List (Σ Z : Σ P : _root_.Diagram.PD, P.Orientation, Knot.Frame Z)}
    (hm : m.toKnot.Represents X.frame J Y.frame S) (hJ : m.HasPlaneFrames J)
    (hne : ∃ r x, ∀ n : ℤ, n ≠ 0 → n • m.homologyMap khFunctor so r x ≠ 0)
    {K L : SphereLink} (hK : IsVerticalMirror K X.link) (hL : IsVerticalMirror L Y.link)
    {E : Diagram (fun _ : Unit => K) L} (hE : E.IsShellOf S) :
    ∃ (p : ℤ × ℤ) (x : A.space K p), A.evaluate E (fun _ => p) (fun _ => x) ≠ 0 := by
  obtain ⟨e, he⟩ := hA.shellLaw so
  obtain ⟨r, y, hy⟩ := hne
  obtain ⟨q, w, hw, hwne⟩ := exists_mem_khPart_baseChange_ne_zero (k := k) so
    (m.homologyMap khFunctor so r).hom hy
  let p : ℤ × ℤ := (r, q)
  refine ⟨p, (e X.diagram X.frame X.shows' K hK p).symm ⟨w, hw⟩, fun h0 => hwne ?_⟩
  obtain ⟨s, hs, h₁⟩ := he X.diagram Y.diagram X.frame Y.frame X.shows' Y.shows' K L hK hL S S m J E
    hJ hm (Knot.LinkCobordism.IsotopicB.refl S) hE
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> simp
  have e₁ := h₁ p ((e X.diagram X.frame X.shows' K hK p).symm ⟨w, hw⟩)
  rw [h0, map_zero, ZeroMemClass.coe_zero, map_zero, LinearEquiv.apply_symm_apply] at e₁
  exact DirectSum.of_injective (β := fun h => k ⊗[ℤ] khTotal so Y.diagram h) p.1
    (((smul_eq_zero.1 e₁.symm).resolve_left hs0).trans (map_zero _).symm)

/-- **Two shells compose to a nonzero map** if movies that present their cobordisms have maps of
integral Khovanov homology that do not compose to a torsion map. -/
theorem exists_evaluate_evaluate_ne_zero (hA : A.IsKhRTwo) {so : StateOrders}
    {X Y Z : DrawnRecord} {S : Knot.LinkCobordism X.link Y.link}
    {T : Knot.LinkCobordism Y.link Z.link} {m : Movie X.diagram Y.diagram}
    {m' : Movie Y.diagram Z.diagram}
    {J J' : List (Σ Z : Σ P : _root_.Diagram.PD, P.Orientation, Knot.Frame Z)}
    (hm : m.toKnot.Represents X.frame J Y.frame S) (hJ : m.HasPlaneFrames J)
    (hm' : m'.toKnot.Represents Y.frame J' Z.frame T) (hJ' : m'.HasPlaneFrames J')
    (hne : ∃ r x, ∀ n : ℤ, n ≠ 0 →
      n • m'.homologyMap khFunctor so r (m.homologyMap khFunctor so r x) ≠ 0)
    {K L M : SphereLink} (hK : IsVerticalMirror K X.link) (hL : IsVerticalMirror L Y.link)
    (hM : IsVerticalMirror M Z.link) {E : Diagram (fun _ : Unit => K) L}
    (hE : E.IsShellOf S) {E' : Diagram (fun _ : Unit => L) M} (hE' : E'.IsShellOf T) :
    ∃ (p : ℤ × ℤ) (x : A.space K p), A.evaluate E' (fun _ => E.surface.degree 2 fun _ => p)
      (fun _ => A.evaluate E (fun _ => p) fun _ => x) ≠ 0 := by
  classical
  obtain ⟨e, he⟩ := hA.shellLaw so
  let f := fun r => (m.homologyMap khFunctor so r).hom
  let f' := fun r => (m'.homologyMap khFunctor so r).hom
  obtain ⟨r, y, hy⟩ := hne
  obtain ⟨q, w, hw, hwne⟩ := exists_mem_khPart_baseChange_ne_zero (k := k) so (f' r ∘ₗ f r) hy
  let p : ℤ × ℤ := (r, q)
  rw [LinearMap.baseChange_comp, LinearMap.comp_apply] at hwne
  refine ⟨p, (e X.diagram X.frame X.shows' K hK p).symm ⟨w, hw⟩, fun h0 => hwne ?_⟩
  obtain ⟨s, hs, h₁⟩ := he X.diagram Y.diagram X.frame Y.frame X.shows' Y.shows' K L hK hL S S m J E
    hJ hm (Knot.LinkCobordism.IsotopicB.refl S) hE
  obtain ⟨s', hs', h₂⟩ := he Y.diagram Z.diagram Y.frame Z.frame Y.shows' Z.shows' L M hL hM T T m'
    J' E' hJ' hm' (Knot.LinkCobordism.IsotopicB.refl T) hE'
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> simp
  have hs0' : s' ≠ 0 := by rcases hs' with rfl | rfl <;> simp
  set x := (e X.diagram X.frame X.shows' K hK p).symm ⟨w, hw⟩
  have hx : (e X.diagram X.frame X.shows' K hK p x).val = w := by
    simp only [x, LinearEquiv.apply_symm_apply]
  have e₁ := congrArg (DirectSum.lmap fun h => (f' h).baseChange k) (h₁ p x)
  rw [map_smul, DirectSum.lmap_lof, DirectSum.lmap_lof, hx] at e₁
  have e₂ := h₂ (E.surface.degree 2 fun _ => p) (A.evaluate E (fun _ => p) fun _ => x)
  rw [h0, map_zero, ZeroMemClass.coe_zero, map_zero, e₁, smul_smul] at e₂
  exact DirectSum.of_injective (β := fun h => k ⊗[ℤ] khTotal so Z.diagram h) p.1
    (((smul_eq_zero.1 e₂.symm).resolve_left (mul_ne_zero hs0' hs0)).trans (map_zero _).symm)

/-- **The shell over a ribbon saddle and the one over its reverse compose to a nonzero map.** -/
theorem exists_evaluate_evaluate_ne_zero_of_ribbon (hA : A.IsKhRTwo) {X Y : DrawnRecord}
    {S : Knot.LinkCobordism X.link Y.link} (hS : S.HasRibbonHeight) (hbot : S.MeetsBottom)
    (hχ : AlgebraicTopology.eulerCharacteristic S.surface = -1)
    {K L : SphereLink} (hK : IsVerticalMirror K X.link) (hL : IsVerticalMirror L Y.link)
    {E : Diagram (fun _ : Unit => K) L} (hE : E.IsShellOf S)
    {E' : Diagram (fun _ : Unit => L) K} (hE' : E'.IsShellOf S.reverse) :
    ∃ (p : ℤ × ℤ) (x : A.space K p), A.evaluate E' (fun _ => E.surface.degree 2 fun _ => p)
      (fun _ => A.evaluate E (fun _ => p) fun _ => x) ≠ 0 := by
  classical
  let so : StateOrders := fun Z => LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
  obtain ⟨m, J, hm, hJ⟩ := DrawnRecord.exists_movie S
  obtain ⟨m', J', hm', hJ'⟩ := DrawnRecord.exists_movie S.reverse
  exact exists_evaluate_evaluate_ne_zero hA (so := so) hm hJ hm' hJ'
    (TopologicalFour.BallSurfaces.exists_smul_homologyMap_ne_zero_of_ribbon hS hbot hχ hm hm')
    hK hL hK hE hE'

/-- **The shell over a ribbon saddle acts nonzero**, whatever its framing. -/
theorem exists_evaluate_ne_zero_of_ribbon (hA : A.IsKhRTwo) {X Y : DrawnRecord}
    {S : Knot.LinkCobordism X.link Y.link} (hS : S.HasRibbonHeight) (hbot : S.MeetsBottom)
    (hχ : AlgebraicTopology.eulerCharacteristic S.surface = -1)
    {K L : SphereLink} (hK : IsVerticalMirror K X.link) (hL : IsVerticalMirror L Y.link)
    {E : Diagram (fun _ : Unit => K) L} (hE : E.IsShellOf S) :
    ∃ (p : ℤ × ℤ) (x : A.space K p), A.evaluate E (fun _ => p) (fun _ => x) ≠ 0 := by
  classical
  let so : StateOrders := fun Z => LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
  obtain ⟨m, J, hm, hJ⟩ := DrawnRecord.exists_movie S
  obtain ⟨m', J', hm', -⟩ := DrawnRecord.exists_movie S.reverse
  obtain ⟨r, y, hy⟩ := TopologicalFour.BallSurfaces.exists_smul_homologyMap_ne_zero_of_ribbon
    (so := so) hS hbot hχ hm hm'
  exact exists_evaluate_ne_zero hA hm hJ ⟨r, y, fun n hn h => hy n hn
    ((map_zsmul _ _ _).symm.trans ((congrArg _ h).trans (map_zero _)))⟩ hK hL hE

end Theory.IsKhRTwo

end Lasagna

end
