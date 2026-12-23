/-
A cube with red loops inside as a combination of cubes without.
-/
import Canon.Bridge.Proofs.SpinModular.Pair.Loops
import Canon.Bridge.Proofs.SpinModular.Pair.Substitution
import Canon.Lyubashenko.Proofs.Bichrome.CubeContent
import Canon.Lyubashenko.Proofs.Bichrome.GraphValue
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.CollaredPicture

/-!
# A cube as a combination

A diagram in a cube, red loops inside it included, is one morphism between its rows: whenever the
evaluations of diagrams without red minima combine to it, the value of a graph that shows the
diagram is the combination of the values of the graphs that show these in the same surroundings.
Loops inside the open cube keep a graph collared along it.

## Main results

* `Lyubashenko.Bichrome.exists_morphism_sum_of_cube`
* `Lyubashenko.Bichrome.exists_isCollared_withLoops`
-/

open CategoryTheory MonoidalCategory Limits Set
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat Lyubashenko.Contraction
open Canon.Skein Canon.Skein.RibbonLevel RibbonTangle
open scoped Manifold ContDiff

noncomputable section

namespace Lyubashenko.Bichrome

universe w v u

section Collared

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Loops in the open cube keep a graph collared. -/
theorem exists_isCollared_withLoops {G : ClosedGraph C} {δ : ℝ} (hG : IsCollared id G δ)
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (hL : L.image ⊆ modelBox)
    (c : Fin L.numComponents → C) (h : Disjoint L.image G.1.image) :
    ∃ δ', δ' ≤ δ ∧ IsCollared id (RibbonValue.withLoops G L c h) δ' := by
  obtain ⟨ε, hε, hεle, hLε⟩ : ∃ ε, 0 < ε ∧ ε ≤ δ ∧ ∀ z ∈ L.image, -1 + ε < z 1 := by
    rcases L.image.eq_empty_or_nonempty with he | hne
    · exact ⟨δ, hG.pos, le_rfl, by simp [he]⟩
    · obtain ⟨z₀, hz₀, hmin⟩ := L.isCompact_image.exists_isMinOn hne
        (f := fun z : EuclideanSpace ℝ (Fin 3) => z 1) (by fun_prop)
      have h1 : -1 < z₀ 1 := (abs_lt.1 (hL hz₀ 1)).1
      refine ⟨min δ ((1 + z₀ 1) / 2), lt_min hG.pos (by linarith), min_le_left _ _,
        fun z hz => ?_⟩
      have := isMinOn_iff.1 hmin z hz
      linarith [min_le_right δ ((1 + z₀ 1) / 2)]
  obtain ⟨-, hrib, hcoup⟩ := isCollared_iff.1 hG
  have himg : (L.toRibbonGraph (Coupon := CouponColour C) c).1.image = L.image :=
    FramedLink.image_toRibbonGraph ..
  have hpic : RibbonPicture.ofGraph (RibbonValue.withLoops G L c h).1 =
      (RibbonPicture.ofGraph (L.toRibbonGraph (Coupon := CouponColour C) c).1).union
        (RibbonPicture.ofGraph G.1) :=
    RibbonPicture.ofGraph_union _ _ (by rwa [himg])
  refine ⟨ε, hεle, isCollared_iff.2 ⟨hε, ?_, ?_⟩⟩ <;> rw [hpic]
  · rintro d (hd | hd) z hz he
    · have hzL : z ∈ L.image := by
        rw [← himg, ← RibbonPicture.points_ofGraph]
        exact .inl ⟨d, hd, he⟩
      exact ⟨hL hzL 0, hL hzL 2, (abs_lt.1 (hL hzL 1)).2,
        fun hle => absurd hle (hLε z hzL).not_ge⟩
    · obtain ⟨h0, h2, h1, hcol⟩ := hrib d hd z hz he
      exact ⟨h0, h2, h1, fun hle => hcol (hle.trans (by linarith))⟩
  · rintro q (hq | hq) p z hz he
    · have hzL : z ∈ L.image := by
        rw [← himg, ← RibbonPicture.points_ofGraph]
        exact .inr (mem_iUnion₂.2 ⟨q, hq, p, he⟩)
      exact ⟨hL hzL, hLε z hzL⟩
    · obtain ⟨hb, hh⟩ := hcoup q hq p z hz he
      exact ⟨hb, by linarith⟩

end Collared

section Sum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {red : C → Prop}
  {I : ObjectProperty C} (hj : IsRightDualCoend F j) (hI : ModifiedTrace.IsIdeal I)
  (tr : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k)
  (htr : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
    tr P (f ≫ g) = tr Q (g ≫ f))

include hj hI htr

/-- **A cube is one morphism.**  For a diagram with blue ends, one of them in the ideal, there is
one morphism between its rows such that, whenever the evaluations of diagrams without red minima
combine to it, every admissible graph that shows the diagram in a cube has the combination of the
values of the graphs with the same surroundings that show these. -/
theorem exists_morphism_sum_of_cube {s u : List (TangleEnd C)}
    (d : SlicedTangle C (Box C) s u) (hblue : ∀ e ∈ s ++ u, ¬ red e.1)
    (hP : ∃ e ∈ s ++ u, I e.1) :
    ∃ g : lineObj s ⟶ lineObj u, ∀ (T : ClosedGraph C) {n : ℕ} (T' : Fin n → ClosedGraph C)
      (a : Fin n → k) (d' : Fin n → SlicedTangle C (Box C) s u),
      IsDrawing ((RibbonPicture.ofGraph T.1).restrict closedBox) d →
      (∀ i, (RibbonPicture.ofGraph (T' i).1).restrict closedBoxᶜ =
        (RibbonPicture.ofGraph T.1).restrict closedBoxᶜ) →
      (∀ i, IsDrawing ((RibbonPicture.ofGraph (T' i).1).restrict closedBox) (d' i)) →
      ∀ {δ : ℝ}, 0 < δ → ∀ {x : Fin s.length → ℝ} {x' : Fin u.length → ℝ},
      (IsStraightRow (RibbonPicture.ofGraph T.1) s x (-(1 + δ)) (-1) ∧
        IsStraightRow (RibbonPicture.ofGraph T.1) u x' 1 (1 + δ)) →
      (∀ i, IsStraightRow (RibbonPicture.ofGraph (T' i).1) s x (-(1 + δ)) (-1) ∧
        IsStraightRow (RibbonPicture.ofGraph (T' i).1) u x' 1 (1 + δ)) →
      IsAdmissibleGraph red I T → (∀ i, IsAdmissibleGraph red I (T' i)) →
      (∀ i, ∀ y ∈ (d' i).slices, ∀ e, y.gen = .cup e → ¬ red e.1) →
      ∑ i, a i • ((d' i).eval id boxMap : lineObj s ⟶ lineObj u) = g →
        graphValue j α red (fun P f => tr P f) T =
          ∑ i, a i * graphValue j α red (fun P f => tr P f) (T' i) := by
  by_cases hsep : IsSeparated red d.slices
  swap
  · refine ⟨0, fun T n T' a d' hin _ _ {δ} hδ {x x'} hrow _ hA _ _ _ => absurd ?_ hsep⟩
    obtain ⟨b, c, -, -, hD⟩ := exists_common_surroundings (fun _ : Unit => T) (fun _ => d)
      (fun _ _ => rfl) (fun _ => hin) hδ (fun _ => hrow)
    obtain ⟨T₀, D, hiso, hdraw, hsl⟩ := hD ()
    have h := (hsl ▸ isAdmissible_of_isDrawing (hA.of_isIsotopic hiso) hdraw).1
    exact (isSeparated_map_whisker_iff _ _).1
      (isSeparated_append.1 (isSeparated_append.1 h).2).1
  obtain ⟨g, hg⟩ := exists_coupon_of_middle (j := j) (α := α) (t := fun P f => tr P f) hj hI htr d
    hblue hP hsep
  refine ⟨g, fun T n T' a d' hin hout hin' {δ} hδ {x x'} hrow hrow' hA hA' hcup hsum => ?_⟩
  let Ts : Option (Fin n) → ClosedGraph C := fun i => i.elim T T'
  let ds : Option (Fin n) → SlicedTangle C (Box C) s u := fun i => i.elim d d'
  obtain ⟨b, c, hb, hc, hD⟩ := exists_common_surroundings Ts ds
    (fun i i' => by
      have e : ∀ i, (RibbonPicture.ofGraph (Ts i).1).restrict closedBoxᶜ =
          (RibbonPicture.ofGraph T.1).restrict closedBoxᶜ := fun i => by
        rcases i with _ | i
        exacts [rfl, hout i]
      exact (e i).trans (e i').symm)
    (fun i => by rcases i with _ | i; exacts [hin, hin' i]) hδ
    (fun i => by rcases i with _ | i; exacts [hrow, hrow' i])
  choose T₁ D hiso hdraw hsl using hD
  have hAs : ∀ i, IsAdmissibleGraph red I (Ts i) := fun i => by
    rcases i with _ | i
    exacts [hA, hA' i]
  have hW : ∀ i, IsAdmissible red I
      (b ++ ((ds i).slices.map (Slice.whisker · [] (turnEnds s)) ++ c)) :=
    fun i => hsl i ▸ isAdmissible_of_isDrawing ((hAs i).of_isIsotopic (hiso i)) (hdraw i)
  obtain ⟨sb, sc⟩ := isSeparated_append.1 (hW none).1
  obtain ⟨-, sc⟩ := isSeparated_append.1 sc
  obtain ⟨φ, hφ⟩ := exists_linearMap_value_coupon (j := j) (α := α) (red := red) (I := I) tr
    (l := []) (r := turnEnds s) (s := s) (u := u) (by simpa using hb) (by simpa using hc) sb sc
  have hT : graphValue j α red (fun P f => tr P f) T = φ g := by
    rw [graphValue_eq_of_isDrawing hj hI htr hA (hiso none) (hdraw none), hsl none]
    exact (hg (l := []) (r := turnEnds s) (by simpa using hb) (by simpa using hc)
      (hW none)).trans (hφ g)
  have hT' : ∀ i, graphValue j α red (fun P f => tr P f) (T' i) =
      φ ((d' i).eval id boxMap) := fun i => by
    rw [graphValue_eq_of_isDrawing hj hI htr (hA' i) (hiso (some i)) (hdraw (some i)),
      hsl (some i)]
    exact (value_middle_eq_coupon hj hI htr (l := []) (d' i) hblue (hcup i) (by simpa using hb)
      (by simpa using hc) (hW (some i)) (.inl hP)).trans (hφ _)
  rw [hT, ← hsum, map_sum]
  simp only [map_smul, smul_eq_mul, hT']

end Sum

end Lyubashenko.Bichrome

end
