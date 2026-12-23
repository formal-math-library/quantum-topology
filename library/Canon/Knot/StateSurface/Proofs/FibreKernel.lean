/-
Loops in a fibre of a bundle over the circle.
-/
import Canon.Knot.Ambient
import Canon.Lemmas.CobordismLow.HomotopyLifting
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Topology.CircleBundle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Loops in a fibre of a bundle over the circle

Let a space fibre over the circle and let a subset `S` be ambient isotopic to a fibre.  Moving
the fibration by the isotopy makes `S` itself a fibre, and lifting homotopies shows that a path
with ends in a fibre whose track in the base shrinks to the point is homotopic to a path in the
fibre.

## Main results

* `SkeinStructure.Fibre.exists_fibration_preimage_eq`: the moved fibration.
* `SkeinStructure.Fibre.exists_path_fibre_homotopic`: lifting to a fibre.
-/

open Set Bundle
open scoped unitInterval

namespace SkeinStructure.Fibre

variable {E : Type*} [TopologicalSpace E] {B : Type*} [TopologicalSpace B]

/-- Over a connected base the trivialisations with the fibres for models can all be given one
fibre for model. -/
theorem exists_trivialization_fibre [ConnectedSpace B] {p : E → B}
    (hp : ∀ b, ∃ e : Trivialization (p ⁻¹' {b}) p, b ∈ e.baseSet) (z b : B) :
    ∃ e : Trivialization (p ⁻¹' {z}) p, b ∈ e.baseSet := by
  obtain ⟨e, he⟩ := hp b
  obtain ⟨h⟩ := Trivialization.nonempty_homeomorph_fiber hp b z
  exact ⟨e.transFiberHomeomorph h, he⟩

/-- If a subset is ambient isotopic to a fibre of a bundle over a connected base, then it is a
fibre of a homotopic bundle. -/
theorem exists_fibration_preimage_eq [ConnectedSpace B] {p : C(E, B)}
    (hp : ∀ b, ∃ e : Trivialization (p ⁻¹' {b}) p, b ∈ e.baseSet) {S : Set E} {z : B}
    (hS : Knot.AmbientIsotopic S (p ⁻¹' {z})) :
    ∃ q : C(E, B), p.Homotopic q ∧ q ⁻¹' {z} = S ∧
      ∀ b, ∃ e : Trivialization (p ⁻¹' {z}) q, b ∈ e.baseSet := by
  obtain ⟨h, hh, h0, h1⟩ := hS
  refine ⟨p.comp ⟨h 1, (h 1).continuous⟩,
    ⟨⟨⟨fun x => p (h x.1 x.2), p.continuous.comp hh⟩, fun x => ?_, fun x => rfl⟩⟩,
    ?_, fun b => ?_⟩
  · change p (h 0 x) = p x
    rw [h0]
    rfl
  · change h 1 ⁻¹' (p ⁻¹' {z}) = S
    rw [← h1, (h 1).injective.preimage_image]
  · obtain ⟨e, he⟩ := exists_trivialization_fibre hp z b
    exact ⟨e.compHomeomorph (h 1), he⟩

/-- A path between two points of a fibre whose track in the base can be shrunk to the point,
keeping the end points, is homotopic to a path in the fibre. -/
theorem exists_path_fibre_homotopic {F : Type*} [TopologicalSpace F] {q : C(E, B)}
    (hq : ∀ b, ∃ e : Trivialization F q, b ∈ e.baseSet) {z : B} {x y : E} (hx : q x = z)
    (hy : q y = z) (γ : Path x y)
    (hγ : ((γ.map q.continuous).cast hx.symm hy.symm).Homotopic (Path.refl z)) :
    ∃ δ : Path x y, (∀ t, q (δ t) = z) ∧ γ.Homotopic δ := by
  obtain ⟨H⟩ := hγ
  choose e he using hq
  obtain ⟨L, hL, hL0⟩ := CobordismLow.exists_homotopyLift e (fun b => ⟨b, he b⟩)
    ⟨fun w => H (w.2, w.1), by fun_prop⟩ (γ : C(I, E)) fun t => by simp
  have hs : ∀ w : I × I, w.1 = 0 ∨ w.1 = 1 ∨ w.2 = 1 → q (L w) = z := by
    rintro ⟨t, s⟩ (rfl | rfl | rfl) <;> rw [hL] <;> simp
  let a : Path x (L (0, 1)) :=
    ⟨⟨fun s => L (0, s), by fun_prop⟩, (hL0 0).trans γ.source, rfl⟩
  let b : Path y (L (1, 1)) :=
    ⟨⟨fun s => L (1, s), by fun_prop⟩, (hL0 1).trans γ.target, rfl⟩
  let c : Path (L (0, 1)) (L (1, 1)) := ⟨⟨fun t => L (t, 1), by fun_prop⟩, rfl, rfl⟩
  refine ⟨(a.trans c).trans b.symm, fun t => ?_, ?_⟩
  · have h : (t : ℝ) ∈ Icc (0 : ℝ) 1 := t.2
    simp only [Path.trans_apply, Path.symm_apply]
    split_ifs <;> exact hs _ (by simp)
  · -- the two ways round the square are homotopic in it
    have : ContractibleSpace I :=
      (convex_Icc (0 : ℝ) 1).contractibleSpace (nonempty_Icc.2 zero_le_one)
    have : SimplyConnectedSpace (I × I) := SimplyConnectedSpace.ofContractible _
    let bot : Path ((0 : I), (0 : I)) (1, 0) := ⟨⟨fun t => (t, 0), by fun_prop⟩, rfl, rfl⟩
    let left : Path ((0 : I), (0 : I)) (0, 1) := ⟨⟨fun t => (0, t), by fun_prop⟩, rfl, rfl⟩
    let right : Path ((1 : I), (0 : I)) (1, 1) := ⟨⟨fun t => (1, t), by fun_prop⟩, rfl, rfl⟩
    let top : Path ((0 : I), (1 : I)) (1, 1) := ⟨⟨fun t => (t, 1), by fun_prop⟩, rfl, rfl⟩
    have h := ((SimplyConnectedSpace.paths_homotopic bot ((left.trans top).trans right.symm)).map
      L).pathCast ((hL0 0).trans γ.source).symm ((hL0 1).trans γ.target).symm
    convert h using 1
    · exact Path.ext (funext fun t => (hL0 t).symm)
    · refine Path.ext (funext fun t => ?_)
      simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply,
        Path.symm_apply]
      split_ifs <;> rfl

end SkeinStructure.Fibre
