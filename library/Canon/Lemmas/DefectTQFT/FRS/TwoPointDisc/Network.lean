/-
The network of a two-point disc.
-/
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Diagram
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Drawn

/-!
# The network of a two-point disc

The two-point drawing on the disc, read by the coordinates of a two-point disc: the module lines
along the loop through the two coupons of the fields, and the lines of the fields from the
insertions to their coupons.

## Main definitions

* `DefectTQFT.FRS.TwoPointDisc.discNet`: the network.
-/

open CategoryTheory MonoidalCategory MonObj RibbonGraphB Set DGGPR DefectTQFT.TwoPointDisc
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.TwoPointDisc

theorem mapsTo_stroke (r : Fin 4) : MapsTo (stroke 1 r) (Icc 0 1) unitDisc := fun _ hs =>
  (stroke_mem ⟨by norm_num, le_rfl⟩ r hs).1

theorem mapsTo_squarePt (c : Fin 2) : MapsTo (squarePt c) unitSquare unitDisc := fun _ hq =>
  (lenSq_squarePt_lt c hq).le

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {M N : Mod C A} {U U' : C}
  {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
  (T : TwoPointDisc A M N U U' ψ ψ')

/-- **The network of a two-point disc.** -/
def discNet : Network T.sheet where
  graph := discGraph
  colouring := discColouring ![U, U', N.X, M.X] ψ.1 ψ'.1
  kind c := .boundaryField (T.bdryEquiv (![true, false] c))
  strand r s := (T.pt (stroke 1 r s), 0)
  framing _ _ := ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))
  plaque c q := T.pt (squarePt c q)
  dir_eq _ := rfl
  annular_eq _ := rfl
  strand_contMDiffOn r := (T.contMDiffOn_curve (contDiff_stroke one_pos r) (mapsTo_stroke r)).prodMk
    contMDiffOn_const
  framing_continuousOn r := T.framing_continuousOn_drawn (contDiff_stroke one_pos r)
    (mapsTo_stroke r)
  framing_independent r s hs := T.linearIndependent_drawn (contDiff_stroke one_pos r)
    (mapsTo_stroke r) hs (deriv_stroke_ne_zero ⟨by norm_num, le_rfl⟩ r hs)
  plaque_contMDiffOn c := T.contMDiffOn_square (contDiff_squarePt c) (mapsTo_squarePt c)
  plaque_interior c q hq := T.pt_mem_interior (lenSq_squarePt_lt c hq)
  plaque_positive c q hq := T.isPositivePair_square (contDiff_squarePt c) (mapsTo_squarePt c) hq
    (by
      rw [fderiv_squarePt, fderiv_squarePt]
      norm_num)
  plaque_injective c c' q hq q' hq' h :=
    squarePt_injective hq hq' (T.injOn_pt (mapsTo_squarePt c hq) (mapsTo_squarePt c' hq') h)
  strand_injective r r' s hs s' hs' h :=
    stroke_injective ⟨by norm_num, le_rfl⟩ hs hs'
      (T.injOn_pt (mapsTo_stroke r hs) (mapsTo_stroke r' hs') (congrArg Prod.fst h))
  strand_plaque r c s hs q hq h := stroke_squarePt_legs ⟨by norm_num, le_rfl⟩ hs hq
    (T.injOn_pt (mapsTo_stroke r hs) (mapsTo_squarePt c hq) (congrArg Prod.fst h))
  legs_attached c top := by
    have key : ∀ (b : Fin 4 × Bool) (x : ℝ), x ∈ Icc (0 : ℝ) 1 → b ∈ discLegs c top →
        stroke 1 b.1 (level b.2) = squarePt c (x, level top) →
        IsAttachedAt (fun s => (T.pt (stroke 1 b.1 s), (0 : ℝ)))
          (fun _ => ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)))
          (fun q => T.pt (squarePt c q)) b.2 top x := by
      intro b x hxI hb hx
      have hq : (x, level top) ∈ unitSquare :=
        ⟨hxI, by cases top <;> simp [level], by cases top <;> simp [level]⟩
      have hs : level b.2 ∈ Icc (0 : ℝ) 1 := by cases b.2 <;> simp [level]
      obtain ⟨a, β, hβ, hv⟩ := exists_leg_velocity (L := 1) (by norm_num) hb
      refine ⟨congrArg (fun p => (T.pt p, (0 : ℝ))) hx, ⟨a, β, hβ, ?_⟩, rfl⟩
      rw [curveVelocity_slice hs ((T.contMDiffOn_curve (contDiff_stroke one_pos b.1)
        (mapsTo_stroke b.1) _ hs).mdifferentiableWithinAt (by simp))]
      refine Prod.ext ?_ (smul_zero _)
      have hmove : ∀ {p p' : T.sheet.carrier}, p = p' → ∀ v : EuclideanSpace ℝ (Fin 2),
          T.rate (x := p) v = T.rate (x := p') v := fun h _ => by subst h; rfl
      have hsq : ∀ v, T.rate (x := T.pt (stroke 1 b.1 (level b.2)))
          (squareDeriv (fun q => T.pt (squarePt c q)) (x, level top) v) =
          (v.1 / 100, -(v.2 / 100)) := fun v =>
        (hmove (congrArg T.pt hx) _).trans
          ((T.rate_square (contDiff_squarePt c) (mapsTo_squarePt c) hq v).trans
            (fderiv_squarePt c _ v))
      refine T.eq_of_rate_eq (x := T.pt (stroke 1 b.1 (level b.2))) ?_
      refine (T.rate_smul _ _).trans ?_
      erw [T.rate_curve (contDiff_stroke one_pos b.1) (mapsTo_stroke b.1) hs, hv]
      refine Eq.symm ((map_add _ _ _).trans (congrArg₂ (· + ·)
        ((T.rate_smul _ _).trans (congrArg _ ((hsq _).trans ?_)))
        ((T.rate_smul _ _).trans (congrArg _ ((hsq _).trans ?_))))) <;> norm_num
    obtain ⟨a0, a1, a2, a3⟩ := stroke_zero (L := 1) (by norm_num)
    obtain ⟨b0, b1, b2, b3⟩ := stroke_one (L := 1) (by norm_num)
    refine ⟨if top then [1 / 2] else [1 / 2, 3 / 4], ?_, ?_, ?_⟩
    · cases top <;> norm_num [List.sortedLT_iff_pairwise]
    · cases top <;> norm_num
    · have h2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have h3 : (3 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      rcases fin_two_eq c with rfl | rfl <;> cases top <;>
        simp only [discLegs, if_true, if_false, Bool.false_eq_true, Matrix.cons_val]
      · exact .cons (key (3, true) _ h2 (by simp [discLegs]) b3)
          (.cons (key (0, true) _ h3 (by simp [discLegs]) b0) .nil)
      · exact .cons (key (2, false) _ h2 (by simp [discLegs]) a2) .nil
      · exact .cons (key (2, true) _ h2 (by simp [discLegs]) b2)
          (.cons (key (1, true) _ h3 (by simp [discLegs]) b1) .nil)
      · exact .cons (key (3, false) _ h2 (by simp [discLegs]) a3) .nil

end DefectTQFT.FRS.TwoPointDisc

end
