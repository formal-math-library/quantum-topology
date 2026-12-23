import Canon.Bridge.Proofs.Kirby.HandleSlideOriented
import Canon.Bridge.Proofs.QuantumLie.IsotopicVia
import Canon.Lemmas.Knot.Isotopy
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.SlideDirections

/-!
# The marked value of framed links in the sphere

A framed link of the 3-sphere with numbered components has the marked values of the framed links of
space with the same numbering, the same framing numbers and an isotopic link.  They do not depend on
the one chosen, do not change under isotopy, and under the hypotheses of band slides do not change
when the marked component slides over another with its direction kept.

## Main definitions

* `SkeinStructure.NullType.IsSphereValue`: the marked value of a framed link of the sphere.

## Main results

* `SkeinStructure.NullType.exists_isSphereValue`, `SkeinStructure.NullType.IsSphereValue.unique`.
* `SkeinStructure.NullType.IsSphereValue.of_isotopicB`.
* `SkeinStructure.NullType.IsSphereValue.of_isHandleSlideAt`.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric Function
open Canon.FiniteType (Skeleton FramedChordSpace)

namespace SkeinStructure.NullType

variable {k n : ℕ} {α : Type*} {F : (∀ d, FramedChordSpace ℂ (Skeleton.circles (k + 2)) d) → α}

/-- The value of `F` on a framed link of the sphere with the component `i` marked: that of a framed
link of space with the same numbering, framings and isotopy class. -/
def IsSphereValue (F : (∀ d, FramedChordSpace ℂ (Skeleton.circles (k + 2)) d) → α)
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (i : Fin n)
    (v : α) : Prop :=
  ∃ (A : Canon.SpatialFramedLink) (a : Fin n ≃ Fin A.numComponents),
    L.toLink.IsotopicB (Knot.IntFramedLink.ofPeriodOne A a).toSphere.toLink ∧
      (∀ c, L.framing c = A.framingNumber (a c)) ∧ IsMarkedValue F A (a i) v

variable {L L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {i : Fin n} {v v' : α}

/-- A framed link of the sphere with as many components as circles has a value at each of them. -/
theorem exists_isSphereValue
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (i : Fin n)
    (hn : n = k + 2) : ∃ v, IsSphereValue F L i v := by
  obtain ⟨l, hl⟩ := L.toLink.exists_isotopic_toSphere
  obtain ⟨A, a, ha⟩ := Knot.IntFramedLink.exists_eq_ofPeriodOne ⟨l, L.framing⟩
  obtain ⟨v, hv⟩ := exists_isMarkedValue (F := F) A (a i) ((Fin.equiv_iff_eq.1 ⟨a.symm⟩).trans hn)
  exact ⟨v, A, a, by rw [ha]; exact hl,
    fun c => (congrFun (congrArg Knot.IntFramedLink.framing ha) c).symm, hv⟩

/-- Framed links with equal framings and isotopic links have the same values. -/
theorem IsSphereValue.of_isotopicB (h : IsSphereValue F L i v)
    (hiso : L.toLink.IsotopicB L'.toLink) (hf : ∀ c, L'.framing c = L.framing c) :
    IsSphereValue F L' i v :=
  let ⟨A, a, hA, hAf, hv⟩ := h
  ⟨A, a, hiso.symm.trans hA, fun c => (hf c).trans (hAf c), hv⟩

/-- A framed link of the sphere has at most one value at a component. -/
theorem IsSphereValue.unique (hsym : IsSymmetricBeside F) (h : IsSphereValue F L i v)
    (h' : IsSphereValue F L i v') : v = v' := by
  obtain ⟨A, a, hA, hAf, hv⟩ := h
  obtain ⟨A', a', hA', hAf', hv'⟩ := h'
  have hw := hv.of_isIsotopicVia (Knot.IntFramedLink.isIsotopicVia_of_isotopicB_toLink
    (hA.symm.trans hA') fun c => (hAf c).symm.trans (hAf' c))
  rw [Equiv.trans_apply, Equiv.symm_apply_apply] at hw
  exact hw.unique hsym hv'

/-- **A handle slide of the marked component that keeps its direction keeps the value.** -/
theorem IsSphereValue.of_isHandleSlideAt {ρ : α → α} (hF : IsDoublingInvariant F)
    (hsym : IsSymmetricBeside F) (hρ : IsReversalCompatible F ρ) {e : Fin n ≃ Fin n} {j : Fin n}
    (hslide : Kirby.IsHandleSlideAt e i j L L')
    (hdir : Kirby.Codirected (L'.toLink.component (e i)) (L.toLink.component i))
    (h : IsSphereValue F L i v) : IsSphereValue F L' (e i) v := by
  obtain ⟨δ, A, B, a, b, hδ, hA, hAf, hB, hBf, ε, φ, hband, hkeep⟩ :=
    hslide.exists_isOrientedBandSlide
  rw [hδ hdir, update_eq_self (f := fun _ : Fin n => false) i] at hA
  have hA' : L.toLink.IsotopicB (Knot.IntFramedLink.ofPeriodOne A a).toSphere.toLink := by
    rwa [show L.toLink.reorient (fun _ : Fin n => false) = L.toLink from
      Knot.Link.ext fun c t => rfl] at hA
  obtain ⟨A₀, a₀, hA₀, hA₀f, hv⟩ := h
  have hw := hv.of_isIsotopicVia (Knot.IntFramedLink.isIsotopicVia_of_isotopicB_toLink
    (hA₀.symm.trans hA') fun c => (hA₀f c).symm.trans (hAf c))
  rw [Equiv.trans_apply, Equiv.symm_apply_apply] at hw
  have hwB := hw.of_isBandedAlong hF hsym hρ hband hkeep
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at hwB
  exact ⟨B, b, hB, hBf, hwB⟩

end SkeinStructure.NullType

end
