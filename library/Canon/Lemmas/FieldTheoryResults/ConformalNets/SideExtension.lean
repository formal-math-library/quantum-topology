/-
Actions of the intervals around a defect point, built from the half of the circle around it.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SideFamilies
import Canon.Lemmas.ConformalNet.Intertwiners

/-!
# The intervals around a defect point

On a Hilbert space let the half of the bicoloured circle around one defect point act through a
defect and the white and the black intervals through the two nets, compatibly and locally. Every
interval around that point then acts, in one way only: it is moved into the half by diffeomorphisms
supported in a white and in a black interval, which inner covariance implements.

## Main definitions

* `FieldTheoryResults.ConformalNets.half`: the half of the circle around a defect point.
* `FieldTheoryResults.ConformalNets.SideData`: the actions to start with.
* `FieldTheoryResults.ConformalNets.SideData.IsCompatible`: the actions of bigger intervals.

## Main results

* `FieldTheoryResults.ConformalNets.SideData.exists_isCompatible`: existence.
* `FieldTheoryResults.ConformalNets.SideData.IsCompatible.comp_eq`: what intertwines the pieces intertwines
  the whole, so compatible actions are unique.
-/

open Set VonNeumannAlgebra ConformalNet
open scoped ContDiff

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A B : Net}

/-- The bicoloured interval `[a, b]` around a defect point with orientation bit `p`. -/
def biInterval (p : Bool) (a b : ℝ) (ha : a < 0) (hb : 0 < b) : BiInterval :=
  ⟨⟨a, b, ha.trans hb⟩, ha, hb, p⟩

/-- The half of the circle around the upper defect point (`true`) or, in the lower coordinate,
around the lower one (`false`). -/
def half (p : Bool) : BiInterval := biInterval p (-1) 1 (by norm_num) one_pos

/-- The two halves are the standard interval and its reversal. -/
theorem half_eq : half true = BiInterval.standard ∧ half false = BiInterval.standard.reverse :=
  ⟨rfl, rfl⟩

/-- Embeddings of bicoloured intervals with the same values induce the same map. -/
theorem map_congr (D : BicolouredNet A B) {I J : BiInterval} {f g : BiInterval.Emb I J}
    (h : ∀ t, (f.toFun t : ℝ) = g.toFun t) (x : (D.alg I).Elements) : D.map f x = D.map g x := by
  rw [BiInterval.Emb.ext (funext fun t => Subtype.ext (h t))]

/-- White embeddings with the same values induce the same map. -/
theorem white_congr (D : BicolouredNet A B) {K : Interval} {I : BiInterval}
    {f g : BiInterval.WhiteEmb K I} (h : ∀ t, (f.toFun t : ℝ) = g.toFun t)
    (x : (A.alg K).Elements) : D.white f x = D.white g x := by
  rw [BiInterval.WhiteEmb.ext (funext fun t => Subtype.ext (h t))]

/-- Black embeddings with the same values induce the same map. -/
theorem black_congr (D : BicolouredNet A B) {K : Interval} {I : BiInterval}
    {f g : BiInterval.BlackEmb K I} (h : ∀ t, (f.toFun t : ℝ) = g.toFun t)
    (x : (B.alg K).Elements) : D.black f x = D.black g x := by
  rw [BiInterval.BlackEmb.ext (funext fun t => Subtype.ext (h t))]

/-- An interval of the white part of a bicoloured interval, read on the circle and embedded back
through the chart. -/
def whiteChartEmb (p : Bool) (I : BiInterval) (K : Interval) (h₁ : I.lo ≤ K.lo) (h₂ : K.hi < 0) :
    BiInterval.WhiteEmb (chartImage p (-2) K) I :=
  ⟨Interval.Emb.ofFun (chart p (-2)) (contDiff_chart p _) (fun t _ => deriv_chart_ne_zero p _ t)
    fun _ ht => ⟨h₁.trans (chart_mem_carrier ht).1,
      (chart_mem_carrier ht).2.trans (h₂.le.trans I.hi_pos.le)⟩,
    fun t => (chart_mem_carrier t.2).2.trans_lt h₂⟩

/-- An interval of the black part of a bicoloured interval, read on the circle and embedded back
through the chart. -/
def blackChartEmb (p : Bool) (I : BiInterval) (K : Interval) (h₁ : 0 < K.lo) (h₂ : K.hi ≤ I.hi) :
    BiInterval.BlackEmb (chartImage p 2 K) I :=
  ⟨Interval.Emb.ofFun (chart p 2) (contDiff_chart p _) (fun t _ => deriv_chart_ne_zero p _ t)
    fun _ ht => ⟨(I.lo_neg.le.trans h₁.le).trans (chart_mem_carrier ht).1,
      (chart_mem_carrier ht).2.trans h₂⟩,
    fun t => h₁.trans_le (chart_mem_carrier t.2).1⟩

/-- The image of the charted white embedding is the interval it came from. -/
theorem range_whiteChartEmb (p : Bool) (I : BiInterval) (K : Interval) (h₁ : I.lo ≤ K.lo)
    (h₂ : K.hi < 0) : (whiteChartEmb p I K h₁ h₂).toEmb.range = Icc K.lo K.hi := by
  ext t
  constructor
  · rintro ⟨s, rfl⟩
    exact chart_mem_carrier s.2
  · exact fun ht => ⟨⟨chart p (-2) t, chart_mem_chartImage ht⟩, chart_chart p _ t⟩

/-- The image of the charted black embedding is the interval it came from. -/
theorem range_blackChartEmb (p : Bool) (I : BiInterval) (K : Interval) (h₁ : 0 < K.lo)
    (h₂ : K.hi ≤ I.hi) : (blackChartEmb p I K h₁ h₂).toEmb.range = Icc K.lo K.hi := by
  ext t
  constructor
  · rintro ⟨s, rfl⟩
    exact chart_mem_carrier s.2
  · exact fun ht => ⟨⟨chart p 2 t, chart_mem_chartImage ht⟩, chart_chart p _ t⟩

/-- A white part of the side coordinate is a white interval of the circle. -/
theorem isWhite_chartImage (p : Bool) {K : Interval} (h₁ : -2 < K.lo) (h₂ : K.hi < 0) :
    (chartImage p (-2) K).IsWhite := by
  cases p
  · exact ⟨show -2 < -2 - K.hi by linarith, show -2 - K.lo < 0 by linarith⟩
  · exact ⟨h₁, h₂⟩

/-- A black part of the side coordinate is a black interval of the circle. -/
theorem isBlack_chartImage (p : Bool) {K : Interval} (h₁ : 0 < K.lo) (h₂ : K.hi < 2) :
    (chartImage p 2 K).IsBlack := by
  cases p
  · exact ⟨show 0 < 2 - K.hi by linarith, show 2 - K.lo < 2 by linarith⟩
  · exact ⟨h₁, h₂⟩

/-- An operator intertwines two representations of the algebra of a bicoloured interval when it
does on a middle part and on the white and the black part at the ends. -/
theorem comp_eq_of_parts {D : BicolouredNet A B} (hD : D.IsDefect) (p : Bool) {I : BiInterval}
    {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {π : (D.alg I).Elements →⋆ₐ[ℂ] (X →L[ℂ] X)} {π' : (D.alg I).Elements →⋆ₐ[ℂ] (Y →L[ℂ] Y)}
    (hπ : IsNormalMap fun x => π x) (hπ' : IsNormalMap fun x => π' x) (T : X →L[ℂ] Y)
    (M : BiInterval) (hM₁ : I.lo ≤ M.lo) (hM₂ : M.hi ≤ I.hi)
    (hmid : ∀ x, T ∘L π (D.map (BiInterval.Emb.incl hM₁ hM₂) x) =
      π' (D.map (BiInterval.Emb.incl hM₁ hM₂) x) ∘L T)
    (hwhite : ∀ (h : I.lo < M.lo) x,
      T ∘L π (D.white (whiteChartEmb p I ⟨I.lo, M.lo, h⟩ le_rfl M.lo_neg) x) =
        π' (D.white (whiteChartEmb p I ⟨I.lo, M.lo, h⟩ le_rfl M.lo_neg) x) ∘L T)
    (hblack : ∀ (h : M.hi < I.hi) x,
      T ∘L π (D.black (blackChartEmb p I ⟨M.hi, I.hi, h⟩ M.hi_pos le_rfl) x) =
        π' (D.black (blackChartEmb p I ⟨M.hi, I.hi, h⟩ M.hi_pos le_rfl) x) ∘L T)
    (z : (D.alg I).Elements) : T ∘L π z = π' z ∘L T := by
  by_cases hhi : M.hi < I.hi
  · -- the middle and the white part make up `[lo, M.hi]`
    let N : BiInterval := ⟨⟨I.lo, M.hi, I.lo_neg.trans M.hi_pos⟩, I.lo_neg, M.hi_pos, I.positive⟩
    let e : BiInterval.Emb N I := BiInterval.Emb.incl (I := N) (J := I) (le_refl I.lo) hhi.le
    refine Sector.comp_eq_of_generated hπ hπ' (D.map_oriented _).map_star
      (D.black_oriented _).map_star (hD.additivity_black e
        (blackChartEmb p I ⟨M.hi, I.hi, hhi⟩ M.hi_pos le_rfl) ?_) T (fun x => ?_) (hblack hhi) z
    · rw [range_blackChartEmb]
      refine (congrArg (· ∪ _) (Interval.Emb.range_incl (I := N.toInterval) (J := I.toInterval)
        (le_refl I.lo) hhi.le)).trans ?_
      exact Icc_union_Icc_eq_Icc N.lt.le hhi.le
    have he : e.IsPreserving := rfl
    by_cases hlo : I.lo < M.lo
    · refine Sector.comp_eq_of_generated
        (π := compHom π (D.map e) (D.map_oriented e) he)
        (π' := compHom π' (D.map e) (D.map_oriented e) he)
        (isNormalMap_comp (φ := fun y => D.map e y) (π := fun y => π y)
          (D.map_oriented e).normal hπ)
        (isNormalMap_comp (φ := fun y => D.map e y) (π := fun y => π' y)
          (D.map_oriented e).normal hπ')
        (D.map_oriented _).map_star (D.white_oriented _).map_star
        (hD.additivity_white (BiInterval.Emb.incl (I := M) (J := N) hM₁ le_rfl)
          (whiteChartEmb p N ⟨I.lo, M.lo, hlo⟩ le_rfl M.lo_neg) ?_) T (fun y => ?_)
        (fun y => ?_) x
      · rw [range_whiteChartEmb]
        refine (congrArg (· ∪ _) (Interval.Emb.range_incl (I := M.toInterval) (J := N.toInterval)
          hM₁ le_rfl)).trans ((union_comm _ _).trans ?_)
        exact Icc_union_Icc_eq_Icc hlo.le M.lt.le
      · show T ∘L π (D.map e (D.map _ y)) = π' (D.map e (D.map _ y)) ∘L T
        rw [← D.map_comp, show D.map (e.comp (BiInterval.Emb.incl hM₁ le_rfl)) y =
          D.map (BiInterval.Emb.incl hM₁ hM₂) y from map_congr D (fun _ => rfl) y]
        exact hmid y
      · show T ∘L π (D.map e (D.white _ y)) = π' (D.map e (D.white _ y)) ∘L T
        rw [← D.map_white, show D.white (e.compWhite (whiteChartEmb p N ⟨I.lo, M.lo, hlo⟩ le_rfl
            M.lo_neg)) y = D.white (whiteChartEmb p I ⟨I.lo, M.lo, hlo⟩ le_rfl M.lo_neg) y from
          white_congr D (fun _ => rfl) y]
        exact hwhite hlo y
    · have hlo' : M.lo = I.lo := le_antisymm (not_lt.1 hlo) hM₁
      let e' : BiInterval.Emb N M := BiInterval.Emb.incl (I := N) (J := M) hlo'.le le_rfl
      rw [show D.map e x = D.map (BiInterval.Emb.incl hM₁ hM₂) (D.map e' x) by
        rw [← D.map_comp]; exact map_congr D (fun _ => rfl) x]
      exact hmid _
  · have hhi' : M.hi = I.hi := le_antisymm hM₂ (not_lt.1 hhi)
    by_cases hlo : I.lo < M.lo
    · refine Sector.comp_eq_of_generated hπ hπ' (D.map_oriented _).map_star
        (D.white_oriented _).map_star (hD.additivity_white (BiInterval.Emb.incl hM₁ hM₂)
          (whiteChartEmb p I ⟨I.lo, M.lo, hlo⟩ le_rfl M.lo_neg) ?_) T hmid (hwhite hlo) z
      rw [range_whiteChartEmb]
      refine (congrArg (· ∪ _) (Interval.Emb.range_incl hM₁ hM₂)).trans ((union_comm _ _).trans ?_)
      refine (Icc_union_Icc_eq_Icc hlo.le M.lt.le).trans ?_
      rw [hhi']; rfl
    · have hlo' : M.lo = I.lo := le_antisymm (not_lt.1 hlo) hM₁
      let back : BiInterval.Emb I M :=
        BiInterval.Emb.incl (I := I) (J := M) hlo'.le hhi'.ge
      rw [show z = D.map (BiInterval.Emb.incl hM₁ hM₂) (D.map back z) by
        rw [← D.map_comp]
        exact ((map_congr D (f := (BiInterval.Emb.incl hM₁ hM₂).comp back)
          (g := BiInterval.Emb.id I) (fun _ => rfl) z).trans (D.map_id I z)).symm]
      exact hmid _

/-- Actions on one space of the half of the circle around a defect point, through a defect, and
of all white and black intervals, through the two nets, compatible and local. -/
structure SideData (D : BicolouredNet A B) (p : Bool) (X : Type) [NormedAddCommGroup X]
    [InnerProductSpace ℂ X] [CompleteSpace X] where
  /-- The action of the half. -/
  act : (D.alg (half p)).Elements →⋆ₐ[ℂ] (X →L[ℂ] X)
  /-- It is normal. -/
  act_normal : IsNormalMap fun x => act x
  /-- The white intervals. -/
  white : IntervalRep A X (-2) 0
  /-- The black intervals. -/
  black : IntervalRep B X 0 2
  /-- White intervals in the half. -/
  act_white : ∀ {J : Interval} (hJ : J.IsWhite) (g : BiInterval.WhiteEmb J (half p)),
    (∀ t, (g.toFun t : ℝ) = chart p (-2) t) → ∀ x, act (D.white g x) = white.rep J hJ x
  /-- Black intervals in the half. -/
  act_black : ∀ {J : Interval} (hJ : J.IsBlack) (g : BiInterval.BlackEmb J (half p)),
    (∀ t, (g.toFun t : ℝ) = chart p 2 t) → ∀ x, act (D.black g x) = black.rep J hJ x
  /-- A white and a black interval commute. -/
  white_black : ∀ {J K : Interval} (hJ : J.IsWhite) (hK : K.IsBlack) x y,
    Commute (white.rep J hJ x) (black.rep K hK y)
  /-- A white interval beyond a part of the half commutes with it. -/
  white_act : ∀ {J : Interval} (hJ : J.IsWhite) {K : BiInterval} (_ : K.positive = p)
    (e : BiInterval.Emb K (half p)), (∀ t, (e.toFun t : ℝ) = t) →
      (∀ t : J.carrier, chart p (-2) (t : ℝ) ≤ K.lo) →
        ∀ y x, Commute (white.rep J hJ y) (act (D.map e x))
  /-- A black interval beyond a part of the half commutes with it. -/
  black_act : ∀ {J : Interval} (hJ : J.IsBlack) {K : BiInterval} (_ : K.positive = p)
    (e : BiInterval.Emb K (half p)), (∀ t, (e.toFun t : ℝ) = t) →
      (∀ t : J.carrier, K.hi ≤ chart p 2 (t : ℝ)) →
        ∀ y x, Commute (black.rep J hJ y) (act (D.map e x))

namespace SideData

variable {D : BicolouredNet A B} {p : Bool} {X Y : Type} [NormedAddCommGroup X]
  [InnerProductSpace ℂ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  [CompleteSpace Y] (d : SideData D p X) {I : BiInterval}

/-- A representation of an interval around the defect point that is the given action on its parts
in the half and on its white and black parts. -/
structure IsCompatible (I : BiInterval) (π : (D.alg I).Elements →⋆ₐ[ℂ] (X →L[ℂ] X)) : Prop where
  /-- It is normal. -/
  normal : IsNormalMap fun x => π x
  /-- Its white parts. -/
  map_white : ∀ {J : Interval} (hJ : J.IsWhite) (g : BiInterval.WhiteEmb J I),
    (∀ t, (g.toFun t : ℝ) = chart p (-2) t) → ∀ x, π (D.white g x) = d.white.rep J hJ x
  /-- Its black parts. -/
  map_black : ∀ {J : Interval} (hJ : J.IsBlack) (g : BiInterval.BlackEmb J I),
    (∀ t, (g.toFun t : ℝ) = chart p 2 t) → ∀ x, π (D.black g x) = d.black.rep J hJ x
  /-- Its parts in the half. -/
  map_half : ∀ {K : BiInterval} (_ : K.positive = p) (e : BiInterval.Emb K I)
    (e' : BiInterval.Emb K (half p)), (∀ t, (e.toFun t : ℝ) = t) →
      (∀ t, (e'.toFun t : ℝ) = t) → ∀ x, π (D.map e x) = d.act (D.map e' x)

/-- The part in the half of an interval around the defect point. -/
def middle (p : Bool) (I : BiInterval) : BiInterval :=
  biInterval p (max I.lo (-1)) (min I.hi 1) (max_lt I.lo_neg (by norm_num))
    (lt_min I.hi_pos one_pos)

/-- **What intertwines the pieces intertwines compatible actions.** -/
theorem IsCompatible.comp_eq {d' : SideData D p Y} (hD : D.IsDefect) (hI₁ : -2 < I.lo)
    (hI₂ : I.hi < 2) {π : (D.alg I).Elements →⋆ₐ[ℂ] (X →L[ℂ] X)}
    {π' : (D.alg I).Elements →⋆ₐ[ℂ] (Y →L[ℂ] Y)} (hπ : d.IsCompatible I π)
    (hπ' : d'.IsCompatible I π') (T : X →L[ℂ] Y)
    (hw : ∀ (J : Interval) (hJ : J.IsWhite), (∀ t : J.carrier, I.lo ≤ chart p (-2) (t : ℝ)) →
      ∀ x, T ∘L d.white.rep J hJ x = d'.white.rep J hJ x ∘L T)
    (hb : ∀ (J : Interval) (hJ : J.IsBlack), (∀ t : J.carrier, chart p 2 (t : ℝ) ≤ I.hi) →
      ∀ x, T ∘L d.black.rep J hJ x = d'.black.rep J hJ x ∘L T)
    (hm : ∀ (e : BiInterval.Emb (middle p I) (half p)), (∀ t, (e.toFun t : ℝ) = t) →
      ∀ x, T ∘L d.act (D.map e x) = d'.act (D.map e x) ∘L T)
    (z : (D.alg I).Elements) : T ∘L π z = π' z ∘L T := by
  refine comp_eq_of_parts hD p hπ.normal hπ'.normal T (middle p I) (le_max_left _ _)
    (min_le_left _ _) (fun x => ?_) (fun h x => ?_) (fun h x => ?_) z
  · let e : BiInterval.Emb (middle p I) (half p) :=
      BiInterval.Emb.incl (I := middle p I) (J := half p) (le_max_right _ _) (min_le_right _ _)
    rw [hπ.map_half rfl _ e (fun _ => rfl) (fun _ => rfl),
      hπ'.map_half rfl _ e (fun _ => rfl) (fun _ => rfl)]
    exact hm e (fun _ => rfl) x
  · have hJ := isWhite_chartImage p (K := ⟨I.lo, _, h⟩) hI₁ (middle p I).lo_neg
    rw [hπ.map_white hJ _ (fun _ => rfl), hπ'.map_white hJ _ (fun _ => rfl)]
    exact hw _ hJ (fun t => (chart_mem_carrier t.2).1) x
  · have hJ := isBlack_chartImage p (K := ⟨_, I.hi, h⟩) (middle p I).hi_pos hI₂
    rw [hπ.map_black hJ _ (fun _ => rfl), hπ'.map_black hJ _ (fun _ => rfl)]
    exact hb _ hJ (fun t => (chart_mem_carrier t.2).2) x

/-- Compatible actions are unique. -/
theorem IsCompatible.eq (hD : D.IsDefect) (hI₁ : -2 < I.lo) (hI₂ : I.hi < 2)
    {π π' : (D.alg I).Elements →⋆ₐ[ℂ] (X →L[ℂ] X)} (hπ : d.IsCompatible I π)
    (hπ' : d.IsCompatible I π') : π = π' := by
  refine StarAlgHom.ext fun z => ?_
  exact (one_mul _).symm.trans ((hπ.comp_eq d (d' := d) hD hI₁ hI₂ hπ' 1
    (fun J hJ _ x => (one_mul _).trans (mul_one _).symm)
    (fun J hJ _ x => (one_mul _).trans (mul_one _).symm)
    (fun e _ x => (one_mul _).trans (mul_one _).symm) z).trans (mul_one _))

/-- What commutes with the pieces commutes with a compatible action. -/
theorem IsCompatible.commute (hD : D.IsDefect) (hI₁ : -2 < I.lo) (hI₂ : I.hi < 2)
    {π : (D.alg I).Elements →⋆ₐ[ℂ] (X →L[ℂ] X)} (hπ : d.IsCompatible I π) (T : X →L[ℂ] X)
    (hw : ∀ (J : Interval) (hJ : J.IsWhite), (∀ t : J.carrier, I.lo ≤ chart p (-2) (t : ℝ)) →
      ∀ x, Commute T (d.white.rep J hJ x))
    (hb : ∀ (J : Interval) (hJ : J.IsBlack), (∀ t : J.carrier, chart p 2 (t : ℝ) ≤ I.hi) →
      ∀ x, Commute T (d.black.rep J hJ x))
    (hm : ∀ (e : BiInterval.Emb (middle p I) (half p)), (∀ t, (e.toFun t : ℝ) = t) →
      ∀ x, Commute T (d.act (D.map e x)))
    (z : (D.alg I).Elements) : Commute T (π z) :=
  hπ.comp_eq d (d' := d) hD hI₁ hI₂ hπ T hw hb hm z

end SideData

end FieldTheoryResults.ConformalNets
