/-
The value of a graph cut below a cube into two halves with coupons.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.CubeRow
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.CubeSum
import Canon.Lyubashenko.Proofs.Bichrome.CouponPair
import Canon.Lyubashenko.Proofs.Bichrome.CubeReplace
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.HeightChange
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StackedCubes

/-!
# A value split below a cube

A graph enters a cube only from below, along a row of blue ends with one in the ideal.  Its value
is the sum, over dual families of the row, of the products of the values of two halves: the graph
with the cube filled by a coupon out of the row, and the filling of the cube closed from below by
a coupon into the row.

## Main results

* `Lyubashenko.Bichrome.forall_coupons_of_isDrawing_couponDiagram`
* `Lyubashenko.Bichrome.graphValue_eq_sum_mul_of_cube`
-/

open CategoryTheory MonoidalCategory Limits Set Function
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat Lyubashenko.Contraction
open Canon.Skein Canon.Skein.RibbonLevel RibbonTangle
open scoped Manifold ContDiff

noncomputable section

namespace Lyubashenko.Bichrome

universe w v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Labels

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A drawing of one coupon has one kind of coupon, which it does show. -/
theorem forall_coupons_of_isDrawing_couponDiagram {P : SpacePicture κ Coupon}
    {s t : List (TangleEnd κ)} {f : Coupon s t} (h : IsDrawing P (SlicedTangle.couponDiagram f)) :
    (∀ q ∈ P.coupons, q.2 = ⟨s, t, f⟩) ∧ ∃ q ∈ P.coupons, q.2 = ⟨s, t, f⟩ := by
  classical
  have hband : ∀ q ∈ P.coupons, ∃ p, q.1 p 1 ∈ Icc (-1 : ℝ) 1 := fun q hq =>
    ⟨⟨0, le_rfl, zero_le_one⟩, abs_le.1 (h.1 _ (.inr (mem_iUnion₂.2 ⟨q, hq, _, rfl⟩))).2.1⟩
  have key : ∀ g : CouponLabel κ Coupon → ℕ, ∃ S : Finset _,
      (∀ q, q ∈ S ↔ q ∈ P.coupons) ∧ ∏ q ∈ S, g q.2 = g ⟨s, t, f⟩ := fun g => by
    obtain ⟨S, hS, -, hprod⟩ := exists_coupons_of_isWordPicture g h.2.1
    refine ⟨S, fun q => (hS q).trans (and_iff_left_of_imp (hband q)), hprod.trans ?_⟩
    simp [ofGenerator, sliceFactor]
  constructor
  · intro q hq
    obtain ⟨S, hS, hprod⟩ := key fun l => if l = ⟨s, t, f⟩ then 1 else 0
    by_contra hne
    rw [if_pos rfl, Finset.prod_eq_zero ((hS q).2 hq) (if_neg hne)] at hprod
    exact zero_ne_one hprod
  · obtain ⟨S, hS, hprod⟩ := key fun l => if l = ⟨s, t, f⟩ then 0 else 1
    by_contra hne
    push Not at hne
    rw [if_pos rfl, Finset.prod_eq_one fun q hq => if_neg (hne q ((hS q).1 hq))] at hprod
    exact one_ne_zero hprod

end Labels

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {red : C → Prop}
  {I : ObjectProperty C}

omit [BraidedCategory C] [Canon.RibbonCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- The pictures of a moved graph in a region. -/
private theorem restrict_eq_map {T S : ClosedGraph C} {φ : E3 → E3}
    (h : RibbonPicture.ofGraph S.1 = (RibbonPicture.ofGraph T.1).map φ) (U : Set E3) :
    (RibbonPicture.ofGraph S.1).restrict U =
      ((RibbonPicture.ofGraph T.1).restrict (φ ⁻¹' U)).map φ := by
  rw [h, RibbonPicture.restrict_map]

variable (hj : IsRightDualCoend F j) (hI : ModifiedTrace.IsIdeal I)
  (tr : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k)
  (htr : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
    tr P (f ≫ g) = tr Q (g ≫ f))

include hj hI htr

/-- **A value split below a cube.**  The graph `G` enters the cube by a blue row `s` from below
only.  For families in which every morphism out of the row expands by the trace, its value is the
sum of the products of the values of `H n`, which is `G` with the coupon `y n` in the cube, and
of `K n`, which is `G` in the cube closed by the coupon `x n` in the cube three units lower. -/
theorem graphValue_eq_sum_mul_of_cube {s : List (TangleEnd C)} (hs : ∀ e ∈ s, ¬ red e.1)
    {e₀ : TangleEnd C} (he₀ : e₀ ∈ s) (heI : I e₀.1) {A : Type*} [Fintype A]
    (x : A → (𝟙_ C ⟶ lineObj s)) (y : A → (lineObj s ⟶ 𝟙_ C))
    (hy : ∀ v : lineObj s ⟶ 𝟙_ C,
      v = ∑ n, tr ⟨lineObj s, prop_lineObj hI he₀ heI⟩ (v ≫ x n) • y n)
    {G : ClosedGraph C} (hG : IsAdmissibleGraph red I G) {δ : ℝ} (hδ : 0 < δ)
    {p : Fin s.length → ℝ} (hcol : IsCollared id G δ)
    (hrow : IsStraightRow (RibbonPicture.ofGraph G.1) s p (-(1 + δ)) (-1))
    (htop : IsStraightRow (RibbonPicture.ofGraph G.1) [] Fin.elim0 1 (1 + δ))
    (H K : A → ClosedGraph C) (hHA : ∀ n, IsAdmissibleGraph red I (H n))
    (hKA : ∀ n, IsAdmissibleGraph red I (K n))
    (hHout : ∀ n, (RibbonPicture.ofGraph (H n).1).restrict closedBoxᶜ =
      (RibbonPicture.ofGraph G.1).restrict closedBoxᶜ)
    (hHin : ∀ n, IsDrawing ((RibbonPicture.ofGraph (H n).1).restrict closedBox)
      (SlicedTangle.couponDiagram (s := s) (t := []) (y n)))
    (hHrow : ∀ n, IsStraightRow (RibbonPicture.ofGraph (H n).1) s p (-(1 + δ)) (-1))
    (hHtop : ∀ n, IsStraightRow (RibbonPicture.ofGraph (H n).1) [] Fin.elim0 1 (1 + δ))
    (hKin : ∀ n, (RibbonPicture.ofGraph (K n).1).restrict closedBox =
      (RibbonPicture.ofGraph G.1).restrict closedBox)
    (hKimage : ∀ n, (K n).1.image ⊆ columnBox (-4) 1)
    (hKlow : ∀ n, IsDrawing (((RibbonPicture.ofGraph (K n).1).restrict
      (columnBox (-4) (-2))).map (Skein.heightShift 3))
        (SlicedTangle.couponDiagram (s := []) (t := s) (x n)))
    (hKrows : ∀ n, IsStraightRow (RibbonPicture.ofGraph (K n).1) [] Fin.elim0 (-5) (-4) ∧
      IsStraightRow (RibbonPicture.ofGraph (K n).1) s p (-2) (-1) ∧
      IsStraightRow (RibbonPicture.ofGraph (K n).1) [] Fin.elim0 1 2) :
    graphValue j α red (fun P f => tr P f) G = ∑ n,
      graphValue j α red (fun P f => tr P f) (H n) *
        graphValue j α red (fun P f => tr P f) (K n) := by
  set O : I.FullSubcategory := ⟨lineObj s, prop_lineObj hI he₀ heI⟩ with hO
  obtain ⟨d, hd⟩ := hcol.exists_diagram hrow
  obtain ⟨g, hg⟩ := exists_morphism_sum_of_cube (j := j) (α := α) (red := red) hj hI tr htr d
    (by simpa using hs) ⟨e₀, by simpa using he₀, heI⟩
  set a : A → k := fun n => tr O (g ≫ x n) with ha
  have hev : ∀ n,
      ((SlicedTangle.couponDiagram (s := s) (t := ([] : List (TangleEnd C))) (y n)).eval id
      Contraction.boxMap : lineObj s ⟶ lineObj ([] : List (TangleEnd C))) = y n := fun n =>
    eval_couponDiagram id boxMap (s := s) (t := []) (y n)
  have hsum : ∀ {m : ℕ} (e : Fin m ≃ A), ∑ i, a (e i) •
      ((SlicedTangle.couponDiagram (s := s) (t := ([] : List (TangleEnd C))) (y (e i))).eval id
        Contraction.boxMap : lineObj s ⟶ lineObj ([] : List (TangleEnd C))) = g := fun e => by
    simp only [hev]
    exact (e.sum_comp fun n => a n • y n).trans (hy g).symm
  have hcup : ∀ n, ∀ z ∈ (@SlicedTangle.couponDiagram C (Box C) s [] (y n)).slices,
      ∀ e, z.gen = .cup e → ¬ red e.1 := fun n z hz e he => by
    simp [ofGenerator] at hz
    subst hz
    cases he
  let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  -- the value of the whole
  have hdisj : Disjoint closedBoxᶜ modelBox := disjoint_compl_left.mono_right
    RibbonTangle.modelBox_subset_closedBox
  obtain ⟨G', hiso, hdraw, hoff⟩ := hd G rfl
  have hlow := disjoint_column_cube (a := -(1 + δ)) (b := -1) (.inl le_rfl)
  have hhigh := disjoint_column_cube (a := 1) (b := 1 + δ) (.inr le_rfl)
  have hval : graphValue j α red (fun P f => tr P f) G =
      ∑ n, a n * graphValue j α red (fun P f => tr P f) (H n) := by
    rw [graphValue_eq_of_isIsotopic hj hI htr hG hiso,
      hg G' (fun i => H (e i)) (fun i => a (e i)) _ hdraw
        (fun i => (hHout (e i)).trans (hoff _ hdisj).symm) (fun i => hHin (e i)) hδ
        ⟨hrow.congr (hoff _ hlow), htop.congr (hoff _ hhigh)⟩
        (fun i => ⟨hHrow (e i), hHtop (e i)⟩) (hG.of_isIsotopic hiso) (fun i => hHA (e i))
        (fun i => hcup (e i)) (hsum e)]
    exact e.sum_comp fun n => a n * graphValue j α red (fun P f => tr P f) (H n)
  -- the value of the inner half
  suffices hK : ∀ n, graphValue j α red (fun P f => tr P f) (K n) = a n by
    rw [hval]
    exact Finset.sum_congr rfl fun n _ => by rw [hK n, mul_comm]
  intro n
  obtain ⟨K', hKiso, hKdraw, hKoff⟩ := hd (K n) (hKin n)
  obtain ⟨hK0, hK1, hK2⟩ := hKrows n
  have hKbelow : IsStraightRow (RibbonPicture.ofGraph K'.1) s p (-2) (-1) :=
    hK1.congr (hKoff _ (disjoint_column_cube (.inl le_rfl)))
  have hKabove : IsStraightRow (RibbonPicture.ofGraph K'.1) [] Fin.elim0 1 2 :=
    hK2.congr (hKoff _ (disjoint_column_cube (.inr le_rfl)))
  choose R hRout hRin hRlow hRhigh using fun m =>
    exists_graph_replace_in_cube K' hKdraw one_pos (by convert hKbelow using 1; norm_num)
      (by convert hKabove using 1; norm_num) (SlicedTangle.couponDiagram (s := s) (t := []) (y m))
  have hRK : ∀ {U : Set E3} m, U ⊆ closedBoxᶜ → (RibbonPicture.ofGraph (R m).1).restrict U =
      (RibbonPicture.ofGraph (K n).1).restrict U := fun m hU => by
    rw [← RibbonPicture.restrict_restrict _ hU, hRout m,
      RibbonPicture.restrict_restrict _ hU,
      hKoff _ (hdisj.mono_left hU)]
  have hboxlow : columnBox (-4) (-2) ⊆ (closedBox : Set E3)ᶜ := fun z hz hm => by
    linarith [(abs_le.1 (hm 1)).1, hz.2.2.2]
  have hbox5 : columnBox (-5) (-4) ⊆ (closedBox : Set E3)ᶜ := fun z hz hm => by
    linarith [(abs_le.1 (hm 1)).1, hz.2.2.2]
  -- the labels of the coupons of the replaced graphs
  have hRA : ∀ m, IsAdmissibleGraph red I (R m) := fun m => by
    obtain ⟨hlab, q, hq, hql⟩ := forall_coupons_of_isDrawing_couponDiagram (hRin m)
    refine ⟨fun c a ha => ?_, ?_⟩
    · have hc : ((fun r : Icc (0 : ℝ × ℝ) 1 => (R m).1.coupon c r), (R m).1.label c) ∈
          (RibbonPicture.ofGraph (R m).1).coupons := ⟨c, rfl⟩
      by_cases hin : ∃ r : Icc (0 : ℝ × ℝ) 1, (R m).1.coupon c r ∈ closedBox
      · have e := hlab _ ⟨hc, hin⟩
        dsimp only at e
        rw [e] at ha
        exact hs a (by simpa using ha)
      · have hm : ((fun r : Icc (0 : ℝ × ℝ) 1 => (R m).1.coupon c r), (R m).1.label c) ∈
            ((RibbonPicture.ofGraph (R m).1).restrict closedBoxᶜ).coupons :=
          ⟨hc, ⟨0, le_rfl, zero_le_one⟩, fun h => hin ⟨_, h⟩⟩
        rw [hRK m subset_rfl] at hm
        obtain ⟨c', hc'⟩ := hm.1
        have e : (K n).1.label c' = (R m).1.label c := congrArg Prod.snd hc'
        exact (hKA n).1 c' a (e ▸ ha)
    · obtain ⟨c, rfl⟩ := hq.1
      have hlabel : (R m).1.label c = ⟨s, [], y m⟩ := hql
      obtain ⟨b, hb⟩ := (R m).1.exists_edgeColour_eq c (a := e₀)
        (by rw [hlabel]; simpa using he₀)
      exact ⟨.inr b, (hb ▸ hs e₀ he₀ :), (hb ▸ heI :)⟩
  have hKv : graphValue j α red (fun P f => tr P f) (K n) =
      ∑ m, a m * graphValue j α red (fun P f => tr P f) (R m) := by
    rw [graphValue_eq_of_isIsotopic hj hI htr (hKA n) hKiso,
      hg K' (fun i => R (e i)) (fun i => a (e i)) _ hKdraw (fun i => hRout (e i))
        (fun i => hRin (e i)) one_pos
        ⟨by convert hKbelow using 1; norm_num, by convert hKabove using 1; norm_num⟩
        (fun i => ⟨hRlow (e i), hRhigh (e i)⟩) ((hKA n).of_isIsotopic hKiso)
        (fun i => hRA (e i)) (fun i => hcup (e i)) (hsum e)]
    exact e.sum_comp fun m => a m * graphValue j α red (fun P f => tr P f) (R m)
  -- the two cubes of a replaced graph squeezed into one
  have hRv : ∀ m, graphValue j α red (fun P f => tr P f) (R m) = tr O (y m ≫ x n) := fun m => by
    have hpts : (RibbonPicture.ofGraph (R m).1).points ⊆ columnBox (-4) 1 := by
      have hbox : (closedBox : Set E3) ⊆ columnBox (-4) 1 := fun z hz =>
        ⟨hz 0, hz 2, by linarith [(abs_le.1 (hz 1)).1], (abs_le.1 (hz 1)).2⟩
      intro z hz
      by_cases hzb : z ∈ closedBox
      · exact hbox hzb
      · have hm : z ∈ ((RibbonPicture.ofGraph (R m).1).restrict closedBoxᶜ).points := by
          rcases hz with ⟨d', hd', rfl⟩ | hz
          · exact .inl ⟨d', ⟨hd', hzb⟩, rfl⟩
          · obtain ⟨c, hc, r, rfl⟩ := mem_iUnion₂.1 hz
            exact .inr (mem_iUnion₂.2 ⟨c, ⟨hc, r, hzb⟩, r, rfl⟩)
        rw [hRK m subset_rfl] at hm
        exact hKimage n ((RibbonPicture.points_ofGraph _).le
          (RibbonPicture.points_restrict_subset _ _ hm))
    obtain ⟨T, hT, hTP⟩ := exists_isIsotopic_heightChange (R m) (g := fun u => u + 3)
      (by fun_prop) (fun u => by simp)
    have hsh : heightChange (fun u => u + 3) = Skein.heightShift 3 := funext fun z => by
      ext i
      fin_cases i <;> simp [heightChange, Skein.heightShift]
    rw [hsh] at hTP
    have hcubes : (Skein.heightShift 3 : E3 → E3) ⁻¹' closedBox = columnBox (-4) (-2) ∧
        (Skein.heightShift 3 : E3 → E3) ⁻¹' columnBox 2 4 = closedBox := by
      constructor
      · rw [closedBox_eq_columnBox, heightShift_preimage_columnBox]; norm_num
      · rw [closedBox_eq_columnBox, heightShift_preimage_columnBox]; norm_num
    have hrowT : ∀ {l : List (TangleEnd C)} {q : Fin l.length → ℝ} {b c : ℝ},
        IsStraightRow (RibbonPicture.ofGraph (R m).1) l q b c →
        IsStraightRow (RibbonPicture.ofGraph T.1) l q (b + 3) (c + 3) := fun h => by
      rw [hTP]; exact h.map_heightShift 3
    have hdT := isDrawing_squeeze_stacked (T := T) (s := ([] : List (TangleEnd C)))
      (d₁ := @SlicedTangle.couponDiagram C (Box C) [] s (x n))
      (d₂ := @SlicedTangle.couponDiagram C (Box C) s [] (y m))
      (x := Fin.elim0) (y := p) (z := Fin.elim0)
      (by convert hrowT (hK0.congr (hRK m hbox5)) using 1 <;> norm_num)
      (by convert hrowT ((hRlow m).mono (a' := -2) (b' := -1) (by norm_num) le_rfl) using 1 <;>
        norm_num)
      (by convert hrowT ((hRhigh m).mono (a' := 1) (b' := 2) le_rfl (by norm_num)) using 1 <;>
        norm_num)
      (by rw [restrict_eq_map hTP, hcubes.1, hRK m hboxlow]; exact hKlow n)
      (by rw [restrict_eq_map hTP, hcubes.2, map_heightShift_heightShift]; exact hRin m)
    obtain ⟨U, hU, hUP⟩ := exists_isIsotopic_heightChange T (g := fun u => u / 3 - 1 / 2)
      (by fun_prop) (fun u => by simp)
    have hsq : heightChange (fun u => u / 3 - 1 / 2) = stackSqueeze := funext fun z => by
      ext i
      fin_cases i <;> simp [heightChange]
    rw [hsq] at hUP
    rw [← hUP] at hdT
    have hall : (RibbonPicture.ofGraph U.1).restrict closedBox = RibbonPicture.ofGraph U.1 := by
      refine RibbonPicture.restrict_eq_self ?_
      rw [hUP, hTP, RibbonPicture.points_map, RibbonPicture.points_map]
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ i
      obtain ⟨h0, h2, h1, h1'⟩ := hpts hz
      fin_cases i
      · simpa [Skein.heightShift] using h0
      · simp [Skein.heightShift, abs_le]; constructor <;> linarith
      · simpa [Skein.heightShift] using h2
    rw [hall] at hdT
    rw [graphValue_eq_of_isDrawing hj hI htr (hRA m) (Relation.EqvGen.trans _ _ _ hT hU) hdT]
    refine Eq.trans ?_ (value_coupon_pair (j := j) (α := α) (t := fun P f => tr P f) hI htr hs
      (prop_lineObj hI he₀ heI) (x n) (y m))
    congr 1
  rw [hKv]
  simp only [hRv]
  calc ∑ m, a m * tr O (y m ≫ x n) = tr O (∑ m, a m • (y m ≫ x n)) := by
        rw [map_sum]; simp [map_smul]
    _ = tr O ((∑ m, a m • y m) ≫ x n) := by
        rw [Preadditive.sum_comp]; simp [Linear.smul_comp]
    _ = a n := by
        show tr O ((∑ m, a m • y m) ≫ x n) = tr O (g ≫ x n)
        exact congrArg (fun v => tr O (v ≫ x n)) (hy g).symm

end Lyubashenko.Bichrome

end
