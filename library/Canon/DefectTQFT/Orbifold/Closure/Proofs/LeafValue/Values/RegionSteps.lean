/-
A step at a strand of a region as the crossing of its kind.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Values.BandSteps
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Values.GermSteps

/-!
# Steps at the strands of a region

A step with the coupon of a layer at a triangle on its side, and a step with a crossing at any
other strand, is the crossing, or the crossing back, of that strand by the layer.  Its two edges
have no horizontal point and no coupon.

## Main results

* `FurtherProofs.Orbifold.exists_quietSet_regionStep`: a step below the middle.
* `FurtherProofs.Orbifold.exists_quietSet_regionStep_bar`: a step above it.
-/

open CategoryTheory MonoidalCategory Set Autonomous RibbonGraphB RibbonGraphB.Diagram
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum FieldTheoryResults.Orbifold
open TangleB.RibbonCat (signedObj)

universe w v u

noncomputable section

namespace FurtherProofs.Orbifold

section Edges

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {A B : Boundary V} {E : Diagram A B} {W : Finset (ℝ × ℝ)} {p q : ℝ}

/-- **A level without events**: no horizontal point and no coupon. -/
def IsPlainLevel (E : Diagram A B) (z : ℝ) : Prop :=
  (∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (E.strand r s).2.2 = z → (deriv (E.strand r) s).2.2 ≠ 0) ∧
    ∀ c, ∀ x ∈ unitSquare, (E.plaque c x).2.2 ≠ z

/-- The edges of a band are plain. -/
theorem CrossingBand.isPlainLevel {bent : Bool × Bool → Bool} (S : CrossingBand E p q bent)
    {z : ℝ} (hz : z = p ∨ z = q) : IsPlainLevel E z := by
  have := S.lo_lt_below
  have := S.above_lt_up
  have := S.below_lt_above
  have hm : z ∈ Icc p q := by rcases hz with rfl | rfl <;> constructor <;> linarith
  refine ⟨fun r s hs e => deriv_height_ne_zero S hm (fun k hk e' => ?_) hs e, fun c x hx e => ?_⟩
  · have h := S.turn_level k hk
    rcases hz with rfl | rfl <;> cases hk' : k.1 <;> simp [hk', e'] at h <;> linarith [h.1]
  · obtain rfl := S.only c x hx (e ▸ hm)
    have h := S.plaque_mem x hx
    rcases hz with rfl | rfl <;> linarith [h.1, h.2]

/-- A row of a germ without coupons in it is plain. -/
theorem isPlainLevel_of_isRow {ι : Type*} {G : Germ E p q ι} {z : ℝ} {es : List ι}
    (h : G.IsRow z es) (hc : ∀ c, ∀ x ∈ unitSquare, (E.plaque c x).2.2 ∉ Icc p q) :
    IsPlainLevel E z := by
  refine ⟨fun r s hs e => ?_, fun c x hx e => hc c x hx (e ▸ h.mem)⟩
  obtain ⟨i, rfl, hi⟩ := h.isRowOf.all r s hs e
  exact right_ne_zero_of_mul ((h.isRowOf.crosses i).2 s hi e).ne'

/-- The edges of a crossing step are plain. -/
theorem IsCrossingStep.isPlainLevel {f : Bool} {Lc Rc : List (V × Bool)} {y t : V × Bool}
    (h : IsCrossingStep E p q f Lc y t Rc) {z : ℝ} (hz : z = p ∨ z = q) : IsPlainLevel E z := by
  obtain ⟨ι, G, l, r, i, j, hP, hQ, hX, -⟩ := h
  rcases hz with rfl | rfl
  exacts [isPlainLevel_of_isRow hP hX.plaques, isPlainLevel_of_isRow hQ hX.plaques]

/-- The edges of a coupon step are plain. -/
theorem IsBandStep.isPlainLevel {bent : Bool × Bool → Bool} {T : V} {Lc Rc : List (V × Bool)}
    {g : T ⊗ T ⟶ T ⊗ T} (h : IsBandStep E W p q bent T Lc Rc g) {z : ℝ} (hz : z = p ∨ z = q) :
    IsPlainLevel E z :=
  h.elim fun S _ => CrossingBand.isPlainLevel S hz

end Edges

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] {k : Type w} [Field k] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V] {θ : 𝟭 V ≅ 𝟭 V} {hθ : TensorCat.IsRibbon θ}
  (D : SpecialOrbifoldDatum k θ) {g : ℕ} (sl : Fin g → V) {A B : Boundary V} {E : Diagram A B}
  {a b p q : ℝ} {W : Finset (ℝ × ℝ)} {Lc Rc : List (V × Bool)} {i : Fin 2} {x : RegionStrand g}

/-- A crossing of a pair among crossings by one braiding. -/
theorem cast_pair_eq_crossMap {f f' : Bool} (q : LineLetter (C := V) D.T) {b : V × Bool}
    (h : q.1 = b) (h₁ : q.2.1 = crossMap f (signedObj q.1) D.T)
    (h₂ : q.2.2 = crossMap f' D.T (signedObj q.1)) :
    (h ▸ q.2).1 = crossMap f (signedObj b) D.T ∧ (h ▸ q.2).2 = crossMap f' D.T (signedObj b) := by
  subst h
  exact ⟨h₁, h₂⟩

/-- **Off its coupons a layer crosses by the braiding**, the upper before, the lower behind. -/
theorem regionPair_eq_crossMap (h : ¬ IsCouponStrand i x) :
    (regionPair D sl i x).1 =
        crossMap (decide (i = 1)) (signedObj (regionFactor D.T sl x)) D.T ∧
      (regionPair D sl i x).2 =
        crossMap (decide (i ≠ 1)) D.T (signedObj (regionFactor D.T sl x)) := by
  have key : (regionLetter D sl i x).2.1 =
        crossMap (decide (i = 1)) (signedObj (regionLetter D sl i x).1) D.T ∧
      (regionLetter D sl i x).2.2 =
        crossMap (decide (i ≠ 1)) D.T (signedObj (regionLetter D sl i x).1) := by
    rcases x with (⟨j, _ | _⟩ | ⟨j, _ | _⟩) | s <;> fin_cases i <;>
      first
        | (exfalso; exact h ⟨_, rfl, rfl⟩)
        | exact ⟨rfl, rfl⟩
  exact cast_pair_eq_crossMap D _ (regionLetter_fst D sl i x) key.1 key.2

/-- **A step below the middle is the crossing of its strand.** -/
theorem exists_quietSet_regionStep (hF : IsFrontSlab E a b W) (ha : a ≤ p) (hpq : p < q)
    (hb : q ≤ b)
    (hc : ∀ t : RegionIndex g, x = .inl t → regionAbove t = decide (i = 1) →
      IsBandStep E W p q (stepBent (regionFactor D.T sl (.inl t)).2 true) D.T Lc Rc
        (datumCoupon D (layerPositive t false) (layerExponent t false)))
    (hx : ¬ IsCouponStrand i x →
      IsCrossingStep E p q (decide (i = 1)) Lc (regionFactor D.T sl x) (D.T, true) Rc) :
    IsPlainLevel E p ∧ ∃ M, IsQuietSet E W p q M ∧
      ∀ L, M ⊆ L → L ⊆ Ioo a b → p ∈ insert a L → q ∈ insert b L →
        HasPieceMorphism hθ E a b W L p q (Lc ++ ([regionFactor D.T sl x, (D.T, true)] ++ Rc))
          (Lc ++ ([(D.T, true), regionFactor D.T sl x] ++ Rc))
          (blockOp signedObj Lc (pairOp signedObj (x := regionFactor D.T sl x) (y := (D.T, true))
            (x' := (D.T, true)) (y' := regionFactor D.T sl x) (regionPair D sl i x).1) Rc) := by
  by_cases h : IsCouponStrand i x
  · obtain ⟨t, rfl, ht⟩ := h
    have hs := hc t rfl ht
    refine ⟨hs.isPlainLevel (Or.inl rfl), ?_⟩
    rw [← regionLetter_fst D sl i] at hs
    rw [blockOp_regionPair]
    rcases t with ⟨j, _ | _⟩ | ⟨j, _ | _⟩ <;> fin_cases i <;>
      first
        | (exfalso; exact Bool.noConfusion (show _ = _ from ht))
        | (obtain ⟨M, hM, hv⟩ := IsBandStep.exists_plain (hθ := hθ) hF hs ha hb
           exact ⟨M, hM, fun L h₁ h₂ h₃ h₄ X Y P hP hann hdir =>
             (hv L h₁ h₂ h₃ h₄ P hP hann hdir).congr _ _⟩)
        | (obtain ⟨M, hM, hv⟩ := IsBandStep.exists_turnRight (hθ := hθ) hF hs ha hb
           exact ⟨M, hM, fun L h₁ h₂ h₃ h₄ X Y P hP hann hdir =>
             (hv L h₁ h₂ h₃ h₄ P hP hann hdir).congr _ _⟩)
  · have hs := hx h
    refine ⟨hs.isPlainLevel (Or.inl rfl), ∅, ⟨finite_empty, empty_subset _, by simp, by simp,
      by simp⟩, fun L _ _ _ _ => ?_⟩
    rw [(regionPair_eq_crossMap D sl h).1]
    exact hs.hasPieceMorphism hθ ha hpq hb

/-- **A step above the middle is the crossing back of its strand.** -/
theorem exists_quietSet_regionStep_bar (hF : IsFrontSlab E a b W) (ha : a ≤ p) (hpq : p < q)
    (hb : q ≤ b)
    (hc : ∀ t : RegionIndex g, x = .inl t → regionAbove t = decide (i = 1) →
      IsBandStep E W p q (stepBent (regionFactor D.T sl (.inl t)).2 false) D.T Lc Rc
        (datumCoupon D (layerPositive t true) (layerExponent t true)))
    (hx : ¬ IsCouponStrand i x →
      IsCrossingStep E p q (decide (i ≠ 1)) Lc (D.T, true) (regionFactor D.T sl x) Rc) :
    IsPlainLevel E q ∧ ∃ M, IsQuietSet E W p q M ∧
      ∀ L, M ⊆ L → L ⊆ Ioo a b → p ∈ insert a L → q ∈ insert b L →
        HasPieceMorphism hθ E a b W L p q (Lc ++ ([(D.T, true), regionFactor D.T sl x] ++ Rc))
          (Lc ++ ([regionFactor D.T sl x, (D.T, true)] ++ Rc))
          (blockOp signedObj Lc (pairOp signedObj (x := (D.T, true)) (y := regionFactor D.T sl x)
            (x' := regionFactor D.T sl x) (y' := (D.T, true)) (regionPair D sl i x).2) Rc) := by
  by_cases h : IsCouponStrand i x
  · obtain ⟨t, rfl, ht⟩ := h
    have hs := hc t rfl ht
    refine ⟨hs.isPlainLevel (Or.inr rfl), ?_⟩
    rw [← regionLetter_fst D sl i] at hs
    rw [blockOp_regionPair_bar]
    rcases t with ⟨j, _ | _⟩ | ⟨j, _ | _⟩ <;> fin_cases i <;>
      first
        | (exfalso; exact Bool.noConfusion (show _ = _ from ht))
        | (obtain ⟨M, hM, hv⟩ := IsBandStep.exists_plain (hθ := hθ) hF hs ha hb
           exact ⟨M, hM, fun L h₁ h₂ h₃ h₄ X Y P hP hann hdir =>
             (hv L h₁ h₂ h₃ h₄ P hP hann hdir).congr _ _⟩)
        | (obtain ⟨M, hM, hv⟩ := IsBandStep.exists_turnLeft (hθ := hθ) hF hs ha hb
           exact ⟨M, hM, fun L h₁ h₂ h₃ h₄ X Y P hP hann hdir =>
             (hv L h₁ h₂ h₃ h₄ P hP hann hdir).congr _ _⟩)
  · have hs := hx h
    refine ⟨hs.isPlainLevel (Or.inr rfl), ∅, ⟨finite_empty, empty_subset _, by simp, by simp,
      by simp⟩, fun L _ _ _ _ => ?_⟩
    rw [(regionPair_eq_crossMap D sl h).2]
    exact hs.hasPieceMorphism hθ ha hpq hb

end FurtherProofs.Orbifold

end
