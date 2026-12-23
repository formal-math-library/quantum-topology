import Canon.AlgebraicTopology.Spectrum.EInfinityRing.OperadOverL
import Canon.AlgebraicTopology.Spectrum.HInfinity.Basic.Sanity
import Canon.Lemmas.ComplementaryLemmas.OperadOverL.Algebras
import Canon.Lemmas.ComplementaryLemmas.OperadOverL.Cofree
import Canon.Lemmas.ComplementaryLemmas.OperadOverL.FreeAlgebra
import Canon.Lemmas.ComplementaryLemmas.OperadOverL.GeneratedPower
import Canon.Lemmas.ComplementaryLemmas.OperadOverL.SphereAction
import Canon.Lemmas.ComplementaryLemmas.OperadOverL.Wedge.Formula

/-!
# `E∞` ring spectra: tests
-/

noncomputable section

namespace CoordinateFree.Sanity

universe u v w

open CategoryTheory Bundle Topology

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "ℒ(" n ")" => LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

/-- `θ(c(c₁, …, cₙ); x₁, …, xₙ) = θ(c; θ(c₁; x₁), …, θ(cₙ; xₙ))` for algebras over an
operad, with the points `xᵢ` in blocks. -/
theorem map_comp_blocks {C : ComplementaryLemmas.OperadOverL.{u, w} U} {X : Spectrum.{u, v} 𝕌}
    (a : C.Action X) {n : ℕ} (m : Fin n → ℕ) (c : C.ops n) (cs : ∀ i, C.ops (m i))
    (V : ∀ i, Fin (m i) → 𝕌) (Vi : Fin n → 𝕌)
    (hi : ∀ i, (Vi i).1 = (IndexingSet.imageLevel (C.aug (m i) (cs i)) (V i)).1)
    (W : 𝕌) (h h') (x : ∀ i j, X.obj.space (V i j)) :
    (a.family n).map c Vi W h (fun i => (a.family (m i)).map (cs i) (V i) (Vi i) (hi i) (x i)) =
      (a.family (∑ i, m i)).map (C.comp m c cs)
        (fun k => V (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2) W h'
        fun k => x (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2 := by
  have key : ∀ i (s : Fin (m i) → Σ i, Fin (m i)), s = (fun l => ⟨i, l⟩) →
      ∃ hV, (a.family (m i)).map (cs i) (V i) (Vi i) (hi i) (x i) =
        (a.family (m i)).map (cs i) (fun l => V (s l).1 (s l).2) (Vi i) hV
          fun l => x (s l).1 (s l).2 := by
    rintro i _ rfl
    exact ⟨hi i, rfl⟩
  choose hV hx using fun i => key i (fun l => finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, l⟩))
    (funext fun l => finSigmaFinEquiv.symm_apply_apply ⟨i, l⟩)
  exact (congrArg ((a.family n).map c Vi W h) (funext hx)).trans (a.map_comp m c cs
    (fun k => V (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2) Vi W hV h h'
      fun k => x (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2).symm

variable [IsUniverse U]

end CoordinateFree.Sanity

end
