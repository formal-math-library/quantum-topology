import Canon.CobordismProgram.CalabiYau
import Canon.Lemmas.CobordismProgram.CalabiYau.CounitModel

/-!
# Counits for given triangles in the target with the 2-morphisms going upwards

A criterion for `CobordismProgram.IsCounitArrow` there, by the truth values of the triangle and
of the target of the 2-morphism, and identities as units of composition.

## Main results

* `CobordismProgram.upTarget.isCounitArrow`
-/

open CategoryTheory Simplicial Opposite HigherCat
open HigherCat.monotoneSquareHo HigherCat.monotoneSquareNerve

noncomputable section

namespace CobordismProgram.upTarget

/-- The pasting diagram of a point of the levels of the target. -/
def diagram {i j : ℕ} (p : ((pairLevels (target true) _⦋i⦌) _⦋j⦌) _⦋0⦌) : ZeroLineSquare i j :=
  square (up := true) p

/-- Two chains of 1-morphisms with the same values are equal. -/
theorem chain_ext {i : ℕ} {p q : ((pairLevels (target true) _⦋i⦌) _⦋0⦌) _⦋0⦌}
    (h : ∀ a b, (diagram p).val a b 0 0 = (diagram q).val a b 0 0) : p = q := by
  refine MonoidChain.ext_one (M := monotoneSquares true i 0) (Subtype.ext (ZeroLineSquare.ext
    (funext fun a => funext fun b => funext fun u => funext fun v => ?_)))
  obtain rfl : u = 0 := Fin.fin_one_eq_zero u
  obtain rfl : v = 0 := Fin.fin_one_eq_zero v
  exact h a b

/-- The identity before a 2-morphism. -/
theorem isComposite_id_left {u v w : HoArrow (pairLevels (target true) _⦋1⦌)}
    (hu : u.src = u.tgt) (huv : u.tgt = v.src) (h₀ : w.src = u.src) (h₁ : w.tgt = v.tgt) :
    HoArrow.IsComposite u v w := by
  obtain rfl : w = v := counitModel.eq_of_ends w v (h₀.trans (hu.trans huv)) h₁
  obtain rfl : u = HoArrow.id w.src := counitModel.eq_of_ends u _
    ((hu.trans huv).trans (HoArrow.src_id _).symm) (huv.trans (HoArrow.tgt_id _).symm)
  obtain ⟨c, rfl⟩ := HoArrow.exists_eq_ofEdge (X := monotoneSquareNerve true _⦋1⦌)
    (hasConstantPaths_discrete ((monotoneSquareRow true 1 1).obj (op ⦋0⦌))) w
  exact HoArrow.isComposite_id_ofEdge c

/-- The identity after a 2-morphism. -/
theorem isComposite_id_right {u v w : HoArrow (pairLevels (target true) _⦋1⦌)}
    (hv : v.src = v.tgt) (huv : u.tgt = v.src) (h₀ : w.src = u.src) (h₁ : w.tgt = v.tgt) :
    HoArrow.IsComposite u v w := by
  obtain rfl : w = u := counitModel.eq_of_ends w u h₀ (h₁.trans (hv.symm.trans huv.symm))
  obtain rfl : v = HoArrow.id w.tgt := counitModel.eq_of_ends v _
    (huv.symm.trans (HoArrow.src_id _).symm)
    ((hv.symm.trans huv.symm).trans (HoArrow.tgt_id _).symm)
  obtain ⟨c, rfl⟩ := HoArrow.exists_eq_ofEdge (X := monotoneSquareNerve true _⦋1⦌)
    (hasConstantPaths_discrete ((monotoneSquareRow true 1 1).obj (op ⦋0⦌))) w
  exact HoArrow.isComposite_ofEdge_id c

/-- The first triangle of the chain of the unit, `Z` and the unit again. -/
theorem triangle_fourChain (a b : Fin 3) :
    (square (triangleOf (monotoneSquareNerve true) fourChain 0 1 2)).val a b 0 0 =
      (ZeroLineChain.alternating 2 true false false).val a b := by
  revert a b
  decide

/-- The long edge of the chain from the unit through `Z` to the unit is the idempotent. -/
theorem alternating_long (a b : Fin 2) :
    (square (chainPoint true (ZeroLineChain.alternating 1 true true false))).val a b 0 0 =
      (ZeroLineChain.alternating 2 true false false).val
        ((SimplexCategory.δ 1).toOrderHom a) ((SimplexCategory.δ 1).toOrderHom b) := by
  revert a b
  decide

/-- The identity of the unit. -/
theorem alternating_unit (a b : Fin 2) :
    (square (chainPoint true (ZeroLineChain.alternating 1 true true true))).val a b 0 0 = true := by
  revert a b
  decide

/-- The target of the image of an identity. -/
theorem tgt_map_id {A B : SimplicialObject SSet.{0}} (f : A ⟶ B) (x : (A _⦋0⦌) _⦋0⦌) :
    ((HoArrow.id x).map f).tgt = (f.app (op ⦋0⦌)).app (op ⦋0⦌) x := by
  rw [HoArrow.tgt_map, HoArrow.tgt_id]

/-- The source of the image of an identity. -/
theorem src_map_id {A B : SimplicialObject SSet.{0}} (f : A ⟶ B) (x : (A _⦋0⦌) _⦋0⦌) :
    ((HoArrow.id x).map f).src = (f.app (op ⦋0⦌)).app (op ⦋0⦌) x := by
  rw [HoArrow.src_map, HoArrow.src_id]

/-- An edge of a triangle of a triangle is an edge of the chain. -/
theorem edgeOf_two_two {Y : SimplicialObject (SimplicialObject SSet.{0})} {n : ℕ}
    (ω : ((Y _⦋n⦌) _⦋0⦌) _⦋0⦌) (a b c : Fin (n + 1)) :
    edgeOf Y (triangleOf Y ω a b c) 2 2 = edgeOf Y ω (a ⊔ b ⊔ c) (a ⊔ b ⊔ c) := by
  unfold edgeOf triangleOf
  erw [map_op_map_op]
  exact congrArg (fun g : ⦋1⦌ ⟶ ⦋n⦌ => ((Y.map g.op).app (op ⦋0⦌)).app (op ⦋0⦌) ω)
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
      fin_cases i <;> simp [SimplexCategory.mkOfLe, SimplexCategory.mkOfLeComp] <;> rfl)))

/-- On a composable pair from the unit to `Z` and back an arrow from the composite to the
identity is a counit. -/
theorem isCounitArrow {t : ((pairLevels (target true) _⦋2⦌) _⦋0⦌) _⦋0⦌}
    (ht : ∀ a b, (diagram t).val a b 0 0 = (ZeroLineChain.alternating 2 true false false).val a b)
    (hY : IsCompleteNFoldSegal (target true))
    {e : HoArrow (pairLevels (target true) _⦋1⦌)}
    (hsrc : e.src = (((pairLevels (target true)).δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) t)
    (htgt : ∀ a b, (diagram e.tgt).val a b 0 0 = true) :
    IsCounitArrow (target true) hY t e := by
  have he : e.tgt = edgeOf (pairLevels (target true)) t 2 2 :=
    chain_ext fun a b => (htgt a b).trans (Eq.symm (by
      fin_cases a <;> fin_cases b <;> exact (ht 2 2).trans (by decide)))
  obtain ⟨ω, η, ε, h, hω, hs, hε⟩ := counitModel.exists_adjunction
  refine ⟨he, counitModel.labels true, ω, η, ε, HoArrow.id t, e, h,
    HoArrow.isIso_id _, ?_, HoArrow.tgt_id _,
    isComposite_id_left ((src_map_id _ _).trans (tgt_map_id _ _).symm)
      ((tgt_map_id _ _).trans hsrc.symm) (hsrc.trans (src_map_id _ _).symm) rfl,
    isComposite_id_right ((src_map_id _ _).trans (tgt_map_id _ _).symm)
      ((hε.trans ?_).trans (he.trans (src_map_id _ _).symm)) (Eq.trans ?_ hs.symm)
        (he.trans (tgt_map_id _ _).symm)⟩
  · refine (HoArrow.src_id _).trans
      (Eq.trans ?_ (counitModel.triangleOf_image _ ω 0 1 2).symm)
    rw [hω]
    exact chain_ext fun a b => (ht a b).trans (triangle_fourChain a b).symm
  · exact chain_ext fun a b => (alternating_unit a b).trans (htgt a b).symm
  · exact hsrc.trans (chain_ext fun a b => (ht _ _).trans (alternating_long a b).symm)

end CobordismProgram.upTarget
