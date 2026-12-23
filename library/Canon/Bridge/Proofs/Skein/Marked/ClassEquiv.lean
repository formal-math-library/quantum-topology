/-
The monoid of classes of links of a marked surface in the two parts of the library.
-/
import Canon.Bridge.Proofs.Skein.Marked.TangleClassOf
import Canon.Bridge.Proofs.Skein.Marked.Reconstruct

/-!
# The correspondence of classes of links

A link of `(F, B)` is determined by the framed curves along its bands, so, when `B` is dual to
the marked points, the classes of links of `(F, B)` form the monoid of classes of links of the
marked surface, read in the opposite order.

## Main definitions and results

* `Skein.MarkedBridge.injective_curveClass`.
* `Skein.MarkedBridge.classEquiv`, with `Skein.MarkedBridge.classEquiv_mk`.
-/

noncomputable section

open Set Function Canon Canon.Skein
open scoped Manifold ContDiff

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] [CompactSpace F]

/-- **A link is determined by the class of its framed curves.** -/
theorem injective_curveClass {B : Set F} (o : ManifoldOrientation (𝓡∂ 2) F) (hB : B.Finite) :
    Injective (curveClass (B := B) o hB) := by
  rintro ⟨L⟩ ⟨L'⟩ e
  obtain ⟨x, hx⟩ := exists_isCurveClassOf o L
  obtain ⟨y, hy⟩ := exists_isCurveClassOf o L'
  change curveClass o hB (MarkedLinkClass.mk L) = curveClass o hB (MarkedLinkClass.mk L') at e
  rw [curveClass_mk o hB hx, curveClass_mk o hB hy] at e
  obtain ⟨n, m, c, A, loop, arc, hT, hd, h, hL, hg, rfl⟩ := hx
  obtain ⟨n', m', c', A', loop', arc', hT', hd', h', hL', hg', rfl⟩ := hy
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  let L₁ : MarkedLink (𝓡∂ 2) B := ⟨bandSystemSet c (A 1), n, m, _, _, h 1 i1, rfl⟩
  let L₁' : MarkedLink (𝓡∂ 2) B := ⟨bandSystemSet c' (A' 1), n', m', _, _, h' 1 i1, rfl⟩
  calc MarkedLinkClass.mk L = MarkedLinkClass.mk L₁ :=
        markedLinkClass_eq_of_family hd h hL rfl
    _ = MarkedLinkClass.mk L₁' := class_eq_of_isAxis o hB ⟨h 1 i1, hg⟩ ⟨h' 1 i1, hg'⟩
        (L := L₁) (L' := L₁') rfl rfl hT hT' (Quot.eqvGen_exact e)
    _ = MarkedLinkClass.mk L' := (markedLinkClass_eq_of_family hd' h' hL' rfl).symm

variable {S : Canon.MarkedSurface} {B : Set S.carrier}

/-- **The monoids of classes of links of the two parts of the library**, the order of products reversed. -/
def classEquiv (hB : IsDual S B) : MarkedLinkClass (𝓡∂ 2) B ≃* (S.linkClasses)ᵐᵒᵖ where
  toEquiv := (Equiv.ofBijective (tangleClassOf hB)
    ((bijective_lowerClass hB).comp ⟨injective_curveClass _ _, surjective_curveClass _ _⟩)).trans
      MulOpposite.opEquiv
  map_mul' x y := congrArg MulOpposite.op (tangleClassOf_mul hB x y)

/-- A link with good bands goes to the lowered class of any axis. -/
theorem classEquiv_mk (hB : IsDual S B) {n m : ℕ} {c : Fin n → ℝ × ℝ → S.carrier × ℝ}
    {a : Fin m → ℝ × ℝ → S.carrier × ℝ} (h : IsGoodParam B c a) {L : MarkedLink (𝓡∂ 2) B}
    (hL : L.1 = bandSystemSet c a) {loop : Fin n → ℝ → FramedPoint S.carrier}
    {arc : Fin m → ℝ → FramedPoint S.carrier} (hT : IsAxis B c a loop arc) :
    classEquiv hB (MarkedLinkClass.mk L) =
      .op (lowerClass hB (Quot.mk _ ⟨n, m, loop, arc, hT.1⟩)) :=
  congrArg (fun z => MulOpposite.op (lowerClass hB z))
    (curveClass_mk_of_isGoodParam S.orientation hB.finite h hL hT)

end Skein.MarkedBridge
