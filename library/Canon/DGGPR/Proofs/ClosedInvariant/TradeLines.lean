/-
Straight lines of a graph in a column, replaced in its cube.
-/
import Canon.Lyubashenko.Proofs.Bichrome.CubeReplace
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StraightRowPicture

/-!
# Straight lines in a column replaced by a tangle

A closed graph in space that is straight lines in the column `[-1, 1] × [-2, 2] × [-1, 1]`, with
the bands of a drawing, shows the identity there; a tangle with the same ends and bands in the
rows takes their place in the cube.

## Main results

* `Canon.Skein.restrict_eq_straightLines`: recognition of straight lines.
* `Canon.Skein.exists_replace_straightLines`: the replacement.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Skein

open RibbonExamples (Space framedPoint)
open RibbonLevel (lineFraming)

universe v u

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space}
  {s : List (TangleEnd κ)} {x : Fin s.length → ℝ} {a b : ℝ}

/-- **Straight lines** are recognised by their decorated points. -/
theorem restrict_eq_straightLines (hlt : ∀ j, |x j| < 1)
    (hcoupon : ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c q ∉ columnBox a b)
    (hrib : ∀ q ∈ (RibbonPicture.ofGraph T.1).ribbons, q.framed.proj ∈ columnBox a b →
      ∃ j y, q.framed.proj = !₂[x j, y, 0] ∧
        (q.framed.2 : Space) = lineFraming (s.get j).2 ∧
        (∃ r : ℝ, 0 < r ∧ (q.direction.2 : Space) =
          (r * rowSign (s.get j)) • EuclideanSpace.single 1 1) ∧
        q.colour = (s.get j).1)
    (hcov : ∀ j, ∀ y ∈ Icc a b, !₂[x j, y, 0] ∈ (RibbonPicture.ofGraph T.1).ribbonSet)
    (hinj : Function.Injective x) :
    (RibbonPicture.ofGraph T.1).restrict (columnBox a b) = straightLines s x (Icc a b) := by
  have hdir : ∀ q ∈ (RibbonPicture.ofGraph T.1).ribbons, q.direction.proj = q.framed.proj := by
    rintro _ ⟨e, t, -, r, -, rfl⟩
    rfl
  refine Prod.ext (Set.ext fun q => ⟨?_, ?_⟩) (eq_empty_of_forall_notMem ?_)
  · rintro ⟨hq, hm⟩
    obtain ⟨j, y, hp, hf, ⟨r, hr, hd⟩, hc⟩ := hrib q hq hm
    have hy : y ∈ Icc a b := by simpa [hp, columnBox] using hm.2.2
    exact ⟨j, y, hy, r, hr, Prod.ext (Bundle.TotalSpace.ext hp (heq_of_eq hf))
      (Prod.ext (Bundle.TotalSpace.ext ((hdir q hq).trans hp) (heq_of_eq hd)) hc)⟩
  · rintro ⟨j, y, hy, l, hl, rfl⟩
    have hm : (!₂[x j, y, 0] : Space) ∈ columnBox a b :=
      ⟨by simpa using (hlt j).le, by simp, by simpa using hy⟩
    refine ⟨?_, hm⟩
    obtain ⟨_, ⟨e, t, ht, r₀, hr₀, rfl⟩, he⟩ := hcov j y hy
    change T.1.curve e t = _ at he
    obtain ⟨i, y', hp, hf, ⟨r, hr, hd⟩, hc⟩ := hrib _ ⟨e, t, ht, r₀, hr₀, rfl⟩
      (show T.1.curve e t ∈ _ from he ▸ hm)
    change T.1.curve e t = _ at hp
    obtain rfl : i = j := hinj (by
      simpa using congrArg (fun z : Space => z 0) (hp.symm.trans he))
    refine ⟨e, t, ht, l / r * r₀, by positivity, Prod.ext ?_ (Prod.ext ?_ hc.symm)⟩
    · show framedPoint !₂[x i, y, 0] (lineFraming (s.get i).2) = T.1.band e t
      exact Bundle.TotalSpace.ext he.symm (heq_of_eq hf.symm)
    · refine Bundle.TotalSpace.ext he.symm (heq_of_eq ?_)
      refine (?_ : (l * rowSign (s.get i)) • EuclideanSpace.single 1 1 =
        ((l / r * r₀) • (T.1.velocity e t : Space)))
      have hd' : r₀ • (T.1.velocity e t : Space) =
          (r * rowSign (s.get i)) • EuclideanSpace.single 1 1 := hd
      rw [mul_smul (l / r) r₀, hd', smul_smul (l / r), ← mul_assoc, div_mul_cancel₀ l hr.ne']
  · rintro ⟨w, lab⟩ ⟨⟨c, hc⟩, p, hp⟩
    obtain ⟨rfl, -⟩ := Prod.mk.inj hc
    exact hcoupon c _ p.2 hp

/-- **Straight lines are replaced** by a tangle with their ends and bands in the rows. -/
theorem exists_replace_straightLines (hx : StrictMono x) (hlt : ∀ j, |x j| < 1)
    (hT : (RibbonPicture.ofGraph T.1).restrict (columnBox (-(1 + 1)) (1 + 1)) =
      straightLines s x (Icc (-(1 + 1)) (1 + 1)))
    {d' : SlicedTangle κ Coupon s s} {S₀ : RibbonTangle.Tangle κ Coupon}
    (hS₀ : ShowsInCube id S₀ d' 1 x x (RibbonPicture.ofGraph S₀))
    (hS₀e : ∀ i b k, S₀.endpoint (i, b) = Sum.inr k →
      |(S₀.edge i ((b : ℕ) : ℝ)).proj 1| = 1 + 1)
    (hSW : ∀ j, ∀ w ∈ Icc (-(1 + 1) : ℝ) (-1) ∪ Icc (1 : ℝ) (1 + 1),
      ∀ p ∈ (RibbonPicture.ofGraph S₀).ribbons, p.framed.proj = !₂[x j, w, 0] →
        p.framed.2 = lineFraming (s.get j).2) :
    ∃ T' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space,
      (RibbonPicture.ofGraph T'.1).restrict closedBoxᶜ =
        (RibbonPicture.ofGraph T.1).restrict closedBoxᶜ ∧
      (RibbonPicture.ofGraph T'.1).restrict (columnBox (-(1 + 1)) (1 + 1)) =
        RibbonPicture.ofGraph S₀ ∧
      IsDrawing ((RibbonPicture.ofGraph T'.1).restrict closedBox) d' ∧
      IsStraightRow (RibbonPicture.ofGraph T'.1) s x (-(1 + 1)) (-1) ∧
      IsStraightRow (RibbonPicture.ofGraph T'.1) s x 1 (1 + 1) := by
  set P : SpacePicture κ Coupon := straightLines s x (Icc (-(1 + 1)) (1 + 1))
  have hI : Icc (-1 : ℝ) 1 ⊆ Icc (-(1 + 1)) (1 + 1) := Icc_subset_Icc (by norm_num) (by norm_num)
  have hshow : ShowsInCube id T.1 (SlicedTangle.id s) 1 x x P := by
    refine ⟨by rw [image_id, RibbonPicture.map_id_self]; exact hT, ?_,
      isStraightRow_straightLines hx hlt (Icc_subset_Icc le_rfl (by norm_num)),
      isStraightRow_straightLines hx hlt (Icc_subset_Icc (by norm_num) le_rfl)⟩
    rw [restrict_straightLines hlt hI]
    exact isDrawing_straightLines hx hlt
  have hW : ∀ j w, ∀ p ∈ P.ribbons, p.framed.proj = !₂[x j, w, 0] →
      p.framed.2 = lineFraming (s.get j).2 := by
    rintro j w _ ⟨i, y, -, l, -, rfl⟩ e
    obtain rfl : i = j := hx.injective (by
      simpa [straightPoint, framedPoint, RibbonPoint.framed] using
        congrArg (fun z : Space => z 0) e)
    rfl
  obtain ⟨G', hG', hout, hfree⟩ := hshow.exists_replace_of_tangle
    Closure.isPositiveEmbedding_identity one_pos (fun i k m _ => (Fin.cast T.2 m).elim0)
    (W := fun j _ => lineFraming (s.get j).2) (fun j w _ => hW j w)
    (W' := fun j _ => lineFraming (s.get j).2) (fun j w _ => hW j w) hS₀ hS₀e
    (fun j w hw => hSW j w (Or.inl hw)) (fun j w hw => hSW j w (Or.inr hw))
  have hclosed : G'.numEnds = 0 := by
    by_contra h
    obtain ⟨i', k', m', -, -⟩ := hfree _ _ ⟨0, Nat.pos_of_ne_zero h⟩
      (G'.endpoint.apply_symm_apply (Sum.inr ⟨0, Nat.pos_of_ne_zero h⟩))
    exact (Fin.cast T.2 m').elim0
  have he : (RibbonPicture.ofGraph G').restrict (columnBox (-(1 + 1)) (1 + 1)) =
      RibbonPicture.ofGraph S₀ := by
    simpa [RibbonPicture.map_id_self] using hG'.restrict_eq
  have hcol : closedBox ⊆ columnBox (-(1 + 1)) (1 + 1) := closedBox_subset_columnBox one_pos.le
  refine ⟨⟨G', hclosed⟩, by simpa using hout, he, ?_, hG'.below.congr ?_, hG'.above.congr ?_⟩
  · rw [← RibbonPicture.restrict_restrict _ hcol, he]
    exact hG'.isDrawing
  · rw [← RibbonPicture.restrict_restrict _ (columnBox_subset (b := 1 + 1) (b' := -1) le_rfl
      (by norm_num)), he]
  · rw [← RibbonPicture.restrict_restrict _ (columnBox_subset (a := -(1 + 1)) (a' := 1)
      (by norm_num) le_rfl), he]

end Canon.Skein

end
