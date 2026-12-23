/-
Proof of the handle slide over the last strand of a framed braid.
-/
import Canon.Bridge.Proofs.Export.FiniteType.ClosureSurgery.Slide
import Canon.Bridge.Proofs.Export.FiniteType.FramedClosure
import Canon.Bridge.Proofs.Export.FiniteType.StrandLoops
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidCalculus.Meridian
import Canon.Export.FiniteType.FramedClosurePairSlide.Statements
import Canon.Lemmas.Export.FiniteType.FramedClosureExists

/-!
# A slide over the last strand: proof
-/

open scoped Manifold
open Metric (sphere)

namespace Export

open Braid

/-- The slide over the last strand keeps the Kirby class of the framed closure.

Route: the slide drawn at the crossing of the last strand with its neighbour
(`Export.ClosureSurgery.presented_pairSlide`, from the older proof of `closureClass_pairSlide`,
here for all closed oriented manifolds); links that present the same manifolds are Kirby
equivalent by Kirby's theorem (`Export.kirbyEquivalent_of_presented_eq`); the linking number of
the two components is read from the crossings. -/
theorem framedBraidClosure_pairSlide_proved (n : ℕ) (X : BraidGroup (n + 1)) (u : FreeGroup (Fin n))
    (φ : Fin (n + 2) → ℤ) :
    let outer : BraidGroup (n + 2) := strandInclusion (n + 1) X *
      FreeGroup.lift (fun i : Fin n => PureBraidGroup.A i.castSucc.castSucc (Fin.last (n + 1))) u
    let pair : BraidGroup (n + 2) := strandInclusion (n + 1) X *
      FreeGroup.lift (fun i : Fin n =>
        strandInclusion (n + 1) (PureBraidGroup.A i.castSucc (Fin.last n)) *
          PureBraidGroup.A i.castSucc.castSucc (Fin.last (n + 1))) u *
      BraidGroup.σ (n := n + 2) ⟨n, Decidable.byContradiction fun h ↦
        framedBraidClosure_pairSlide._proof_1 n h⟩ ^ (2 * φ (Fin.last (n + 1)))
    ((∀ p q, (BraidGroup.toPerm (n + 2) outer).SameCycle p q → φ p = φ q) →
      ∃ (m : ℕ) (g : Fin (n + 2) → Fin m)
        (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
        (IsBraidClosureThrough outer g L.toLink ∧
           ∀ p, L.framing (g p) = φ p)) ∧
      ∀ (m : ℕ) (g : Fin (n + 2) → Fin m)
        (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
        (IsBraidClosureThrough outer g L.toLink ∧
           ∀ p, L.framing (g p) = φ p) →
          let ψ : Fin (n + 2) → ℤ :=
            Kirby.slideFraming L (g (Fin.last n).castSucc) (g (Fin.last (n + 1))) ∘ g
          (∃ (m' : ℕ) (g' : Fin (n + 2) → Fin m')
              (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'),
            (IsBraidClosureThrough pair g' L'.toLink ∧
               ∀ p, L'.framing (g' p) = ψ p)) ∧
          (∀ (m' : ℕ) (g' : Fin (n + 2) → Fin m')
              (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'),
            (IsBraidClosureThrough pair g' L'.toLink ∧
               ∀ p, L'.framing (g' p) = ψ p) → Kirby.Equivalent L' L) ∧
          ∀ M : BordismB.ClosedOrientedManifold 3,
            (∃ (m' : ℕ) (g' : Fin (n + 2) → Fin m')
                (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'),
              (IsBraidClosureThrough pair g' L'.toLink ∧
                 ∀ p, L'.framing (g' p) = ψ p) ∧
                Kirby.IsSurgery L' M.carrier M.orientation) ↔
              ∃ (m₁ : ℕ) (g₁ : Fin (n + 2) → Fin m₁)
                (L₁ : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m₁),
              (IsBraidClosureThrough outer g₁ L₁.toLink ∧
                 ∀ p, L₁.framing (g₁ p) = φ p) ∧
                Kirby.IsSurgery L₁ M.carrier M.orientation := by
  intro outer pair
  have houter : Bridge.Braid.groupEquiv (n + 2) outer =
      Canon.BraidGroup.inclusion (n + 1).le_succ (Bridge.Braid.groupEquiv (n + 1) X) *
        Canon.BraidGroup.outerLoop n u := by
    simp only [outer, strandInclusion, map_mul, groupEquiv_inclSucc]
    congr 1
    exact DFunLike.congr_fun (g := Canon.BraidGroup.outerLoop n)
      (f := (Bridge.Braid.groupEquiv (n + 2)).toMonoidHom.comp (FreeGroup.lift
        fun i : Fin n => PureBraidGroup.A i.castSucc.castSucc (Fin.last (n + 1))))
      (FreeGroup.ext_hom _ _ fun i => by
        simp [Canon.BraidGroup.outerLoop, groupEquiv_A_last]) u
  have hpair : Bridge.Braid.groupEquiv (n + 2) pair =
      Canon.BraidGroup.inclusion (n + 1).le_succ (Bridge.Braid.groupEquiv (n + 1) X) *
        Canon.BraidGroup.pairLoop n u * Canon.BraidGroup.natGen (n + 2) n ^ (2 * φ (Fin.last (n + 1))) := by
    simp only [pair, strandInclusion, map_mul, map_zpow, groupEquiv_inclSucc, groupEquiv_σ_natGen]
    congr 2
    exact DFunLike.congr_fun (g := Canon.BraidGroup.pairLoop n)
      (f := (Bridge.Braid.groupEquiv (n + 2)).toMonoidHom.comp (FreeGroup.lift
        fun i : Fin n => BraidGroup.inclSucc (n + 1) (PureBraidGroup.A i.castSucc (Fin.last n)) *
          PureBraidGroup.A i.castSucc.castSucc (Fin.last (n + 1))))
      (FreeGroup.ext_hom _ _ fun i => by
        simp [Canon.BraidGroup.pairLoop, groupEquiv_A_last, groupEquiv_inclSucc]) u
  have hperm : Canon.BraidGroup.toPerm (Bridge.Braid.groupEquiv (n + 2) pair) =
      Canon.BraidGroup.toPerm (Bridge.Braid.groupEquiv (n + 2) outer) := by
    rw [houter, hpair, map_mul, map_mul, map_mul, Canon.BraidGroup.toPerm_pairLoop,
      Canon.BraidGroup.toPerm_outerLoop, Canon.BraidGroup.toPerm_natGen_zpow_two_mul, mul_one]
  refine ⟨exists_isFramedBraidClosure_of_constant outer φ, fun m g L hL => ?_⟩
  intro ψ
  have hg := hL.1.apply_eq_iff
  simp only [houter, map_mul, Canon.BraidGroup.toPerm_outerLoop, mul_one] at hg
  set B := Bridge.Braid.groupEquiv (n + 1) X with hB
  set τ := Canon.BraidGroup.toPerm (Canon.BraidGroup.inclusion (n + 1).le_succ B) with hτ
  have hlast : τ (Fin.last (n + 1)) = Fin.last (n + 1) :=
    Canon.BraidGroup.toPerm_inclusion_last _ B
  have hne : ∀ p : Fin (n + 1), g p.castSucc ≠ g (Fin.last (n + 1)) := fun p e => by
    obtain ⟨i, hi⟩ := ((hg _ _).1 e).symm
    exact Fin.castSucc_ne_last p
      (hi.symm.trans (Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hlast i))
  have hlabels : g ∘ τ = g := funext fun p => ((hg _ _).2 ⟨1, by rw [zpow_one]⟩).symm
  have hR : ∀ p : Fin (n + 1), g p.castSucc = g (Fin.last n).castSucc ↔
      (Canon.BraidGroup.toPerm B).SameCycle (Fin.last n) p := fun p => by
    rw [hg, hτ, Canon.BraidGroup.sameCycle_inclusion_castSucc]
    exact ⟨fun e => e.symm, fun e => e.symm⟩
  have hlk : L.toLink.sphereLinkingNumber (g (Fin.last n).castSucc) (g (Fin.last (n + 1))) =
      (Canon.BraidGroup.loopWinding B u).toAdd := by
    have hc := hL.1.crossingCount_eq (hne (Fin.last n))
    rw [houter, Canon.BraidGroup.crossingCount_mul, Canon.BraidGroup.crossingCount_inclusion,
      Canon.BraidGroup.crossingCount_eq_zero_of_forall_ne B (g ∘ Fin.castSucc)
        (Sym2.mem_mk_right _ _) hne, zero_add, ← hτ, hlabels,
      Canon.BraidGroup.crossingCount_outerLoop g _ (Canon.BraidGroup.loopWinding B) (fun i => ?_)
        u] at hc
    · linarith
    · rw [Canon.BraidGroup.loopWinding, FreeGroup.lift_apply_of, toAdd_ofAdd,
        Canon.BraidGroup.pairIndicator]
      have hz : (s(g (Fin.last n).castSucc, g (Fin.last (n + 1))) =
          s(g i.castSucc.castSucc, g (Fin.last (n + 1)))) ↔
            (Canon.BraidGroup.toPerm B).SameCycle (Fin.last n) i.castSucc := by
        rw [← hR, Sym2.congr_left]
        exact eq_comm
      split_ifs with h₁ h₂ h₂
      · rfl
      · exact absurd (hz.2 h₁) (by simpa [Sym2.eq_swap, eq_comm] using h₂)
      · exact absurd (hz.1 (by simpa [Sym2.eq_swap, eq_comm] using h₂)) h₁
      · rfl
  have hfr : ∀ p, L.framing (g p) = φ p := by
    exact hL.2
  have hslide : ∀ x, Kirby.slideFraming L (g (Fin.last n).castSucc) (g (Fin.last (n + 1))) x =
      Function.update L.framing (g (Fin.last n).castSucc)
        (L.framing (g (Fin.last n).castSucc) + L.framing (g (Fin.last (n + 1))) +
          2 * L.toLink.sphereLinkingNumber (g (Fin.last n).castSucc) (g (Fin.last (n + 1)))) x :=
    fun x => by rw [Kirby.slideFraming, if_neg (hne (Fin.last n))]
  have hψ : ψ = Canon.BraidGroup.slideFraming B u φ := by
    funext p
    induction p using Fin.lastCases with
    | last =>
      simp [ψ, hslide, Canon.BraidGroup.slideFraming,
        Function.update_of_ne (hne (Fin.last n)).symm, hfr]
    | cast p =>
      simp only [ψ, hslide, Canon.BraidGroup.slideFraming, Function.comp_apply,
        Fin.lastCases_castSucc]
      by_cases hp : g p.castSucc = g (Fin.last n).castSucc
      · rw [hp, Function.update_self, if_pos ((hR p).1 hp), hlk, ← hfr p.castSucc, hp, hfr, hfr]
        ring
      · rw [Function.update_of_ne hp, if_neg (fun e => hp ((hR p).2 e)), hfr, add_zero]
  have h : ClosureSurgery.presented (Bridge.Braid.groupEquiv (n + 2) pair) ψ =
      ClosureSurgery.presented (Bridge.Braid.groupEquiv (n + 2) outer) φ := by
    rw [houter, hpair, hψ]
    exact ClosureSurgery.presented_pairSlide n _ u φ
  refine ⟨exists_isFramedBraidClosure_of_constant pair ψ fun p q e => ?_,
    fun m' g' L' hL' => kirbyEquivalent_of_presented_eq hL' hL h, fun M => ?_⟩
  · have e' : g p = g q := (hL.1.apply_eq_iff p q).2
      (hperm ▸ (Braid.toPerm_groupEquiv pair).symm ▸ e)
    exact congrArg (Kirby.slideFraming L (g (Fin.last n).castSucc) (g (Fin.last (n + 1)))) e'
  · rw [exists_isFramedBraidClosure_isSurgery_iff, exists_isFramedBraidClosure_isSurgery_iff, h]

end Export
