/-
The dual graph of the lenses filled with systems.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.JoinFigure
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.JoinRegular
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.PushFigure

/-!
# The dual graph of the book with systems in the lenses

When systems on bands are attached to the book pushed off the lenses in a bordism placed in the
book, the dual graph of the joined system, read in the book, is the part of the dual graph of the
book off the insides of the lenses and the dual graphs of the bands.

## Main results

* `FieldTheoryResults.Orbifold.IsLensFamily.innerFigure_map_joinSystem`: the figure.
-/

open Set Function Filter Topology RibbonGraphB DGGPR CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open DefectTQFT DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookSchedule bookLayering bookFlips)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (IsStraightening slope simplexPoint)
open DefectTQFT.TetraSystem (inward)
open Canon.HandlebodyProfile (edge)

universe w' v' v u

noncomputable section

namespace FieldTheoryResults.Orbifold.IsLensFamily

variable {n : ℕ} {ι κ' : Type} [Fintype κ'] {X : Type v'} [TopologicalSpace X] {x₀ : X}
  {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x₀ ≃* G}
  {B₀ B₁ A₀ A₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {γ : C(V.carrier, X)}
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d₀ : ReshetikhinTuraev.Component w → G}
  {g a : ι → ℕ} {δ : ∀ j, RegionIndex (g j) → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {K : ι → ℝ × ℝ × ℝ → ℂ} {P : Presentation φ w t d₀ V.orientation γ}
  {hL : IsRegionLayout w g a} {b κ : ℝ} {ρ : C(page n, ℝ)}
  {Φ : ∀ j, C(closedRounded (g j), V.carrier)} (hΦ : IsLensFamily P hL δ K b κ ρ Φ)
  {χ : ℝ → ℝ} {h : ℝ} (H : IsLensProfile ρ χ h)
  (hμ : Continuous fun p => pageMonodromy w ((bookSchedule w).isotopy (1, p)))
  {c : ℝ} (hc : 0 < c) (hcF : ((bookFlips w).length : ℝ) * c + MoveBall.rate ≤ 1 / 2)
  (hzero : ∀ s, c ≤ s → χ s = 0)
  {Cs : Fin (bookLayering w).flips → Set (page n)} {hts : ℕ → page n → ℝ}
  {hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) Cs hts}
  {e : V.carrier ≃ₜ V.carrier} {S : Fin (bookFlips w).length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {τ : Fin (bookFlips w).length × Fin 4 → ℝ × ℝ × ℝ → ℝ}
  {r : Fin (bookFlips w).length × Fin 4 → ℝ}
  (hT : (heightLayering hh).IsTimed P.isBookMap_bookMap S e τ r)
  {ℓ : Fin (heightLayering hh).flips →
    C(stdSimplex ℝ (Fin 4), range (lensMap H P.bookMap hμ))}
  (hℓ : IsLensLift (L := heightLayering hh) P.isBookMap_bookMap e ℓ)
  (hχ : ContDiff ℝ ∞ χ) (hκh : κ * Real.sqrt edge < h)
  (hB : (𝓡∂ (2 + 1)).boundary V.carrier = ∅) {ε : Fin (bookFlips w).length → ℝ}
  (hS : ∀ k, IsStraightening (slope ((bookSchedule w).ratios k)) (ε k) (S k))
  {he : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier}
  {W : BordismB A₀ A₁} {S' : κ' → BordismB.ClosedOrientedManifold 2}
  {Q : ∀ i, SurfacePattern (S' i)}
  {Cb : ∀ i, TetraSystem (BordismB.cylinder (S' i)).carrier
    ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder (S' i)).carrier)}
  {face : ∀ i, Fin (Q i).card → Fin (Cb i).card × Fin 4}
  {col : C(range (lensMap H P.bookMap hμ), V.carrier)}
  {f : C(range (lensMap H P.bookMap hμ), W.carrier)}
  {β : ∀ i, C((BordismB.cylinder (S' i)).carrier, W.carrier)}
  {att : {x // cutMate (((heightLayering hh).system P.isBookMap_bookMap).map e (image_empty e)) ℓ x
    = none} ≃ Σ i, Fin (Q i).card}
  (hJ : IsAttached col (((heightLayering hh).system P.isBookMap_bookMap).map e (image_empty e)) ℓ
    Q Cb face f β att)
  {hbd : ⇑(Homeomorph.refl W.carrier) '' (⋃ i, β i '' {z | cylinderHeight (S' i) z = 0}) =
    (𝓡∂ (2 + 1)).boundary W.carrier}
  {C : Type u} [Category.{v} C] [MonoidalCategory C]

include hΦ H hc hcF hzero hT hℓ hχ hκh hB hS in
/-- **The dual graph of the joined system, read in the book**: the dual graph of the book off
the insides of the lenses, with those of the bands. -/
theorem innerFigure_map_joinSystem (hr : ∀ x, r x < ε x.1)
    {j : W.carrier → V.carrier} (hjf : ∀ x, j (f x) = x.1)
    (hj : ∀ x ∉ (𝓡∂ (2 + 1)).boundary W.carrier,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j x)
    (hjβ : ∀ i, ∀ x ∉ (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (S' i)).carrier,
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (j ∘ β i) x)
    (hR : ((joinSystem hJ).map (Homeomorph.refl W.carrier) hbd).IsRegular)
    (hCb : ∀ i, (Cb i).IsRegular)
    {dR : ((joinSystem hJ).map (Homeomorph.refl W.carrier) hbd).DualData C}
    {dC : ∀ i, (Cb i).DualData C} (D : ((P.system hh hB).map e he).DualData C)
    (hobj : ∀ k l, D.obj (k, l) = dR.obj (joinIndex _ Cb (.inl k), l))
    (hcoupon : ∀ k, Arrow.mk (D.coupon k) = Arrow.mk (dR.coupon (joinIndex _ Cb (.inl k))))
    (hobjC : ∀ i k l, dR.obj (joinIndex _ Cb (.inr ⟨i, k⟩), l) = (dC i).obj (k, l))
    (hcouponC : ∀ i k,
      Arrow.mk (dR.coupon (joinIndex _ Cb (.inr ⟨i, k⟩))) = Arrow.mk ((dC i).coupon k)) :
    dR.innerFigure.map j =
      figureWithin D.innerFigure (⋃ i, Φ i '' {y | y.1 ∈ openRounded (g i)})ᶜ ⊔
        ⨆ i, (dC i).innerFigure.map (j ∘ β i) := by
  classical
  let T₀ := ((heightLayering hh).system P.isBookMap_bookMap).map e (image_empty e)
  let R := (joinSystem hJ).map (Homeomorph.refl W.carrier) hbd
  let idx : (Fin T₀.card ⊕ Σ i, Fin (Cb i).card) ≃ Fin R.card := joinIndex T₀ Cb
  have hmate : ∀ x l, R.mate (idx x, l) =
      (joinMateSum face att (x, l)).map fun y => (idx y.1, y.2) := fun x l => by
    show (joinMateSum face att ((joinIndex T₀ Cb).symm (joinIndex T₀ Cb x), l)).map _ = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hpos : ∀ x, R.positive (idx x) = Sum.elim T₀.positive (fun y => (Cb y.1).positive y.2) x :=
    fun x => by
      show joinPositive T₀ Cb (joinIndex T₀ Cb x) = _
      rw [joinPositive, Equiv.symm_apply_apply]
  have hin : ∀ k l, R.mate (idx (.inl k), l) ≠ none := fun k l => by
    rw [hmate]
    cases hcut : cutMate T₀ ℓ (k, l) with
    | none => simp [joinMateSum_free ⟨(k, l), hcut⟩]
    | some y => simp [joinMateSum_cut hcut]
  have hout : ∀ k l, R.outgoing (idx (.inl k), l) = ((P.system hh hB).map e he).outgoing (k, l) :=
    fun k l => by
      simp only [TetraSystem.outgoing, hpos]
      rfl
  let sw : Fin T₀.card → Fin 4 → ℝ × ℝ × ℝ → V.carrier := fun k l =>
    let x := (idx (.inl k), l)
    let y := (R.mate x).getD x
    if R.outgoing x then j ∘ R.sew x y else j ∘ R.sew y x
  have hsew : ∀ x y, R.mate x = some y →
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (j ∘ R.sew x y) 0 := fun x y hxy =>
    (hj _ (R.sew_zero_notMem hxy)).comp _ ((hR.sew_regular x y hxy).mdifferentiableAt (by simp))
  have hsw₀ : ∀ k l, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (sw k l) 0 := fun k l => by
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (hin k l)
    simp only [sw, hy, Option.getD_some]
    split
    · exact hsew _ _ hy
    · exact hsew _ _ (R.mate_symm _ _ hy)
  have hlifted : ∀ k p, j (R.chart (idx (.inl k)) p) = (ℓ k (simplexPoint p) : V.carrier) :=
    fun k p => by
      refine (congrArg j (((joinSystem hJ).chart_map _ _ _ p).trans ?_)).trans (hjf _)
      exact chart_joinSystem_inl hJ k p
  have hsw : ∀ k l, ∀ᶠ z in 𝓝[{z | 0 ≤ z.2.2}] (0 : ℝ × ℝ × ℝ),
      sw k l (z.1, z.2.1,
          -outward (((P.system hh hB).map e he).outgoing (k, l)) * z.2.2) =
        (ℓ k (simplexPoint (inward l z.1 z.2.1 z.2.2)) : V.carrier) := fun k l => by
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (hin k l)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0 : ℝ × ℝ × ℝ) (show (0 : ℝ) < 1 / 12 by norm_num))]
      with z (hz : 0 ≤ z.2.2) hball
    have hside : j (R.sew (idx (.inl k), l) y (z.1, z.2.1, -z.2.2)) =
        (ℓ k (simplexPoint (inward l z.1 z.2.1 z.2.2)) : V.carrier) := by
      rw [R.sew_of_le _ _ (show -z.2.2 ≤ 0 by linarith), neg_neg]
      exact hlifted k _
    rw [← hout]
    cases ho : R.outgoing (idx (.inl k), l)
    · simp only [sw, hy, Option.getD_some, ho, Bool.false_eq_true, if_false, Function.comp_apply,
        outward, neg_neg, one_mul, Prod.mk.eta]
      rw [← R.sew_symm (R.mate_symm _ _ hy) hball]
      exact hside
    · simp only [sw, hy, Option.getD_some, ho, if_true, Function.comp_apply, outward, neg_mul,
        one_mul]
      exact hside
  rw [innerFigure_map_split hR hCb hj hjβ idx (sw := sw) (fun i k q => ?_)
    (fun i k => hpos (.inr ⟨i, k⟩)) (fun i x y hxy => ?_) (fun i x hx y hy => ?_) hin hobjC
    hcouponC (fun k l y hy => by
      have hy' : R.mate (idx (.inl k), l) = some y := hy
      simp only [sw, hy', Option.getD_some]
      rfl),
    hΦ.figureWithin_innerFigure H hμ hc hcF hzero hT hℓ hχ hκh hB hS D hr hsw₀ hsw]
  · refine congrArg (· ⊔ _) (congrArg₂ (· ⊔ ·) (iSup_congr fun k => ?_)
      (iSup_congr fun k => iSup_congr fun l => by rw [hobj k l]; rfl))
    rw [show j ∘ R.chart (idx (.inl k)) = fun p => (ℓ k (simplexPoint p) : V.carrier) from
      funext (hlifted k), hpos, hcoupon k, funext (hobj k)]
    rfl
  · show Sum.elim (fun x => f.comp (ℓ x)) (fun x => (β x.1).comp ((Cb x.1).cell x.2))
      ((joinIndex T₀ Cb).symm (joinIndex T₀ Cb _)) q = _
    rw [Equiv.symm_apply_apply]
    rfl
  · rw [hmate, joinMateSum_band hJ hxy]
    rfl
  · rw [hmate] at hy
    obtain ⟨y', hy', rfl⟩ := Option.map_eq_some_iff.1 hy
    rcases joinMateSum_cases hJ hy' with ⟨a', _, -, e₁, -⟩ | ⟨z, e₁, -⟩ | ⟨z, rfl, -⟩ |
        ⟨i', a', b', hab, e₁, -⟩
    · exact absurd (Prod.ext_iff.1 e₁).1 (by simp)
    · exact absurd (Prod.ext_iff.1 e₁).1 (by simp)
    · exact ⟨_, rfl⟩
    · obtain ⟨e₂, e₃⟩ := Prod.ext_iff.1 e₁
      obtain ⟨rfl, e₄⟩ := Sigma.mk.inj_iff.1 (Sum.inr.inj e₂)
      obtain rfl : x = a' := Prod.ext (eq_of_heq e₄) e₃
      exact absurd hab (by rw [hx]; simp)

end FieldTheoryResults.Orbifold.IsLensFamily

end
