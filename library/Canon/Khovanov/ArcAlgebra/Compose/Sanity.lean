/-
Tests of the contraction of two stacked resolutions.
-/
import Canon.Khovanov.ArcAlgebra.Compose
import Canon.Lemmas.Khovanov.ArcAlgebra.ComposeBijective
import Canon.Lemmas.Khovanov.ArcAlgebra.ComposeLaws
import Canon.Lemmas.Khovanov.ArcAlgebra.StackModuleHom

/-!
# Tests of the contraction

A cap on a cup multiplies in `A`, a cup on a cap is the tensor product, the contraction of two
vertical tangles is the product of the arc algebra, balanced and of degree zero, a surface of
genus one gives `2 X`, summands with different middle matchings contract to zero, and the induced
map on the tensor product over the middle arc algebra is bijective.
-/

namespace KhovanovArc.ComposeSanity

open TangleB

/-- A cup: an arc with both ends on the top line. -/
def cup : PD (2 * 0) (2 * 1) where
  numCrossings := 0
  edge := Sum.elim (fun x => x.1.elim0)
    (Sum.elim (fun i => i.elim0) fun j => Sum.inr (Sum.inr (Fin.rev j)))
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun c => c.elim0
  loops := 0

/-- A cap: an arc with both ends on the bottom line. -/
def cap : PD (2 * 1) (2 * 0) where
  numCrossings := 0
  edge := Sum.elim (fun x => x.1.elim0)
    (Sum.elim (fun j => Sum.inr (Sum.inl (Fin.rev j))) fun i => i.elim0)
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun c => c.elim0
  loops := 0

/-- The resolution of a code without crossings. -/
def emptyState {a b : ℕ} (D : PD a b) (h : D.numCrossings = 0) : D.State :=
  fun k => (Fin.cast h k).elim0

theorem append_emptyState {a b c : ℕ} (D₂ : PD b c) (D₁ : PD a b) (h₂ : D₂.numCrossings = 0)
    (h₁ : D₁.numCrossings = 0) (h : (D₂.stack D₁).numCrossings = 0) :
    emptyState (D₂.stack D₁) h = Fin.append (emptyState D₂ h₂) (emptyState D₁ h₁) :=
  funext fun k => (Fin.cast h k).elim0

theorem composeMap_single {k m n : ℕ} {D₂ : PD (2 * m) (2 * k)} {D₁ : PD (2 * n) (2 * m)}
    {s₂ : D₂.State} {s₁ : D₁.State} {s : (D₂.stack D₁).State} (hs : s = Fin.append s₂ s₁)
    (v : Generator D₂ s₂) (w : Generator D₁ s₁) (u : Generator (D₂.stack D₁) s) :
    composeMap hs (Pi.single v 1) (Pi.single w 1) u = composeCoeff hs v w u := by
  show ∑ p, ∑ q, (Pi.single v (1 : ℤ) : Generator D₂ s₂ → ℤ) p *
    (Pi.single w (1 : ℤ) : Generator D₁ s₁ → ℤ) q * composeCoeff hs p q u = _
  rw [Finset.sum_eq_single v (fun p _ hp => by simp [Pi.single_eq_of_ne hp]) (by simp),
    Finset.sum_eq_single w (fun q _ hq => by simp [Pi.single_eq_of_ne hq]) (by simp)]
  simp

/-- A cap on a cup is the product of `A`. -/
theorem cap_cup_mul : ∀ v w u,
    composeMap (append_emptyState cap cup rfl rfl rfl) (Pi.single v 1) (Pi.single w 1) u =
      if (decide (∀ C, v.2 C = true) || decide (∀ C, w.2 C = true)) = decide (∀ C, u.2 C = true) ∧
          ¬(decide (∀ C, v.2 C = true) && decide (∀ C, w.2 C = true)) = true then 1 else 0 := by
  simp only [composeMap_single]
  decide +kernel

/-- The circle through a dart. -/
def circleOf {n m : ℕ} {D : PD (2 * n) (2 * m)} {σ : D.State} {a : Matching n} {c : Matching m}
    (x : D.Dart) : Circle D σ a c :=
  Quotient.mk _ (Sum.inl x)

/-- The circles with the label `X`. -/
def xCircles {n m : ℕ} {D : PD (2 * n) (2 * m)} {σ : D.State} (u : Generator D σ) :
    Finset (Circle D σ u.1.1 u.1.2) :=
  Finset.univ.filter fun C => u.2 C = true

/-- The label of the circle through a bottom end point. -/
def bottomLabel {n m : ℕ} {D : PD (2 * n) (2 * m)} {σ : D.State} (u : Generator D σ)
    (i : Fin (2 * n)) : Bool :=
  decide (circleOf (Sum.inr (Sum.inl i)) ∈ xCircles u)

/-- The label of the circle through a top end point. -/
def topLabel {n m : ℕ} {D : PD (2 * n) (2 * m)} {σ : D.State} (u : Generator D σ)
    (j : Fin (2 * m)) : Bool :=
  decide (circleOf (Sum.inr (Sum.inr j)) ∈ xCircles u)

/-- A cup on a cap puts the label of the cap on the bottom circle and that of the cup on the top
circle. -/
theorem cup_cap_tensor : ∀ v w u,
    composeMap (append_emptyState cup cap rfl rfl rfl) (Pi.single v 1) (Pi.single w 1) u =
      if bottomLabel u 0 = bottomLabel w 0 ∧ topLabel u 0 = topLabel v 0 then 1 else 0 := by
  simp only [composeMap_single]
  decide +kernel

/-- A cup on a cap is onto. -/
theorem cup_cap_surjective : ∀ u, ∃ v w,
    composeMap (append_emptyState cup cap rfl rfl rfl) (Pi.single v 1) (Pi.single w 1) u = 1 := by
  simp only [composeMap_single]
  decide +kernel

/-- Over the middle arc algebra the contraction is balanced. -/
theorem composeMap_middle {k m n : ℕ} {D₂ : PD (2 * m) (2 * k)} {D₁ : PD (2 * n) (2 * m)}
    {s₂ : D₂.State} {s₁ : D₁.State} {s : (D₂.stack D₁).State} (hs : s = Fin.append s₂ s₁)
    (x : Generator D₂ s₂ → ℤ) (r : Generator (vertical m) (verticalState m) → ℤ)
    (y : Generator D₁ s₁ → ℤ) :
    composeMap hs (rightMul D₂ s₂ x r) y = composeMap hs x (leftMul D₁ s₁ r y) :=
  composeMap_balanced hs x r y

/-- The contraction is a map of bimodules. -/
theorem composeMap_outer {k m n : ℕ} {D₂ : PD (2 * m) (2 * k)} {D₁ : PD (2 * n) (2 * m)}
    {s₂ : D₂.State} {s₁ : D₁.State} {s : (D₂.stack D₁).State} (hs : s = Fin.append s₂ s₁)
    (h : Generator (vertical k) (verticalState k) → ℤ) (x : Generator D₂ s₂ → ℤ)
    (y : Generator D₁ s₁ → ℤ) (r : Generator (vertical n) (verticalState n) → ℤ) :
    composeMap hs (leftMul D₂ s₂ h x) y = leftMul (D₂.stack D₁) s h (composeMap hs x y) ∧
      composeMap hs x (rightMul D₁ s₁ y r) = rightMul (D₂.stack D₁) s (composeMap hs x y) r :=
  ⟨composeMap_leftMul hs h x y, composeMap_rightMul hs x y r⟩

/-- The contraction has degree zero. -/
theorem composeMap_degree_zero {k m n : ℕ} {D₂ : PD (2 * m) (2 * k)} {D₁ : PD (2 * n) (2 * m)}
    {s₂ : D₂.State} {s₁ : D₁.State} {s : (D₂.stack D₁).State} (hs : s = Fin.append s₂ s₁)
    (v : Generator D₂ s₂) (w : Generator D₁ s₁) (u : Generator (D₂.stack D₁) s)
    (h : composeMap hs (Pi.single v 1) (Pi.single w 1) u ≠ 0) :
    u.degree = v.degree + w.degree :=
  degree_of_composeCoeff_ne_zero hs (composeMap_single hs v w u ▸ h)

/-- Summands with different middle matchings contract to zero. -/
theorem composeMap_of_ne {k m n : ℕ} {D₂ : PD (2 * m) (2 * k)} {D₁ : PD (2 * n) (2 * m)}
    {s₂ : D₂.State} {s₁ : D₁.State} {s : (D₂.stack D₁).State} (hs : s = Fin.append s₂ s₁)
    (v : Generator D₂ s₂) (w : Generator D₁ s₁) (h : v.1.1 ≠ w.1.2) :
    composeMap hs (Pi.single v 1) (Pi.single w 1) = 0 :=
  funext fun u => (composeMap_single hs v w u).trans (composeCoeff_of_ne hs v w u h)

/-- Six points joined in the pairs `03`, `12`, `45`. -/
def pairsLow : Fin 6 → Fin 6 :=
  ![3, 2, 1, 0, 5, 4]

/-- Six points joined in the pairs `05`, `14`, `23`. -/
def pairsHigh : Fin 6 → Fin 6 :=
  ![5, 4, 3, 2, 1, 0]

/-- The middle matching, in the pairs `01`, `25`, `34`. -/
def middle : Matching 3 :=
  ⟨Sum.elim (fun i => i.elim0) fun j => Sum.inr (![1, 0, 5, 4, 3, 2] j), by decide⟩

/-- A cap on six points with the pairs `pairsLow`. -/
def sixCap : PD (2 * 3) (2 * 0) where
  numCrossings := 0
  edge := Sum.elim (fun x => x.1.elim0)
    (Sum.elim (fun j => Sum.inr (Sum.inl (pairsLow j))) fun i => i.elim0)
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun c => c.elim0
  loops := 0
  planar := by decide +kernel

/-- A cup on six points with the pairs `pairsHigh`. -/
def sixCup : PD (2 * 0) (2 * 3) where
  numCrossings := 0
  edge := Sum.elim (fun x => x.1.elim0)
    (Sum.elim (fun i => i.elim0) fun j => Sum.inr (Sum.inr (pairsHigh j)))
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun c => c.elim0
  loops := 0
  planar := by decide +kernel

/-- The matching of no points. -/
def nothing : Matching 0 :=
  ⟨Sum.elim (fun i => i.elim0) fun j => j.elim0, by decide⟩

theorem genus_one : composeSurfaceCoeff (c := nothing) (d := middle) (e := nothing)
    (append_emptyState sixCap sixCup rfl rfl rfl) (fun _ => false) (fun _ => false)
    (fun _ => true) = 2 := by
  decide +kernel

/-- A basis vector of the stack of two vertical tangles read as one of the vertical tangle: the
same matchings and the same labels at the bottom end points. -/
def asVertical {n : ℕ}
    (u : Generator ((vertical n).stack (vertical n)) (emptyState _ rfl)) :
    Generator (vertical n) (verticalState n) :=
  ⟨u.1, fun C => decide (∃ i, bottomLabel u i = true ∧ circleOf (Sum.inr (Sum.inl i)) = C)⟩

theorem composeCoeff_vertical_two : ∀ v w u,
    composeCoeff (append_emptyState (vertical 2) (vertical 2) rfl rfl rfl) v w u =
      leftCoeff (vertical 2) (verticalState 2) v w (asVertical u) := by
  decide +kernel

/-- The contraction of two vertical tangles is the product of the arc algebra. -/
theorem composeMap_vertical_two
    (v : Generator (vertical 2) (emptyState _ rfl)) (w : Generator (vertical 2) (emptyState _ rfl))
    (u : Generator ((vertical 2).stack (vertical 2)) (emptyState _ rfl)) :
    composeMap (append_emptyState (vertical 2) (vertical 2) rfl rfl rfl) (Pi.single v 1)
        (Pi.single w 1) u =
      leftMul (vertical 2) (verticalState 2) (Pi.single v 1) (Pi.single w 1) (asVertical u) := by
  refine (composeMap_single _ v w u).trans ((composeCoeff_vertical_two v w u).trans (Eq.symm ?_))
  show ∑ p, ∑ q, (Pi.single v (1 : ℤ) : Generator (vertical 2) _ → ℤ) p *
    (Pi.single w (1 : ℤ) : Generator (vertical 2) _ → ℤ) q *
      leftCoeff (vertical 2) (verticalState 2) p q (asVertical u) = _
  rw [Finset.sum_eq_single v (fun p _ hp => by simp [Pi.single_eq_of_ne hp]) (by simp),
    Finset.sum_eq_single w (fun q _ hq => by simp [Pi.single_eq_of_ne hq]) (by simp)]
  simp

theorem composeMap_genus_one :
    composeMap (append_emptyState sixCap sixCup rfl rfl rfl)
      (Pi.single (⟨(middle, nothing), fun _ => false⟩ : Generator sixCap _) 1)
      (Pi.single (⟨(nothing, middle), fun _ => false⟩ : Generator sixCup _) 1)
      ⟨(nothing, nothing), fun _ => true⟩ = 2 := by
  refine (composeMap_single _ _ _ _).trans ?_
  decide +kernel

/-- `l` closed circles and no points. -/
def circles (l : ℕ) : PD (2 * 0) (2 * 0) where
  numCrossings := 0
  edge := Sum.elim (fun x => x.1.elim0) (Sum.elim (fun i => i.elim0) fun j => j.elim0)
  edge_edge := by rintro (x | i | j); exacts [x.1.elim0, i.elim0, j.elim0]
  edge_ne := by rintro (x | i | j); exacts [x.1.elim0, i.elim0, j.elim0]
  oddOver := fun c => c.elim0
  loops := l

/-- The label of the `i`-th closed component of a basis vector. -/
def loopLabel {n m : ℕ} {D : PD (2 * n) (2 * m)} {σ : D.State} (u : Generator D σ)
    (i : Fin D.loops) : Bool :=
  u.2 (Quotient.mk _ (Sum.inr i))

/-- Closed components of the two codes keep their labels: those of the upper code come first. -/
theorem composeCoeff_circles : ∀ v w u,
    composeCoeff (append_emptyState (circles 2) (circles 1) rfl rfl rfl) v w u =
      if loopLabel u ⟨0, by decide⟩ = loopLabel v ⟨0, by decide⟩ ∧
          loopLabel u ⟨1, by decide⟩ = loopLabel v ⟨1, by decide⟩ ∧
          loopLabel u ⟨2, by decide⟩ = loopLabel w ⟨0, by decide⟩ then 1 else 0 := by
  decide +kernel

/-- Four middle points in the pairs `01`, `23`. -/
def pairsSide : Fin 4 → Fin 4 :=
  ![1, 0, 3, 2]

/-- A cap on four points with the pairs `01`, `23`. -/
def twoCaps : PD (2 * 2) (2 * 0) where
  numCrossings := 0
  edge := Sum.elim (fun x => x.1.elim0)
    (Sum.elim (fun j => Sum.inr (Sum.inl (pairsSide j))) fun i => i.elim0)
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun c => c.elim0
  loops := 0
  planar := by decide +kernel

/-- A cup on four points with the pairs `01`, `23`. -/
def twoCups : PD (2 * 0) (2 * 2) where
  numCrossings := 0
  edge := Sum.elim (fun x => x.1.elim0)
    (Sum.elim (fun i => i.elim0) fun j => Sum.inr (Sum.inr (pairsSide j)))
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun c => c.elim0
  loops := 0
  planar := by decide +kernel

/-- The matching `01`, `23` of four points. -/
def sideBySide : Matching 2 :=
  ⟨Sum.elim (fun i => i.elim0) fun j => Sum.inr (pairsSide j), by decide⟩

/-- Two circles closed on the middle line are numbered from the left: an `X` on the left circle
goes to the first new component. -/
theorem composeCoeff_left_first :
    ∀ ℓ : Circle (twoCaps.stack twoCups) (emptyState _ rfl) nothing nothing → Bool,
      let u : Generator (twoCaps.stack twoCups) (emptyState _ rfl) := ⟨(nothing, nothing), ℓ⟩
      composeCoeff (append_emptyState twoCaps twoCups rfl rfl rfl)
          (⟨(sideBySide, nothing), fun C => decide (C = circleOf (Sum.inr (Sum.inl 0)))⟩ :
            Generator twoCaps _)
          (⟨(nothing, sideBySide), fun _ => false⟩ : Generator twoCups _) u =
        if loopLabel u ⟨0, by decide⟩ = true ∧ loopLabel u ⟨1, by decide⟩ = false then 1 else 0 := by
  decide +kernel

open MulOpposite in
/-- The contraction induces a bijection of `F(D₂(s₂)) ⊗ F(D₁(s₁))`, the tensor product over the
arc algebra of the middle line, onto the summand of the stacked resolution. -/
theorem composeMap_bijective {k m n : ℕ} {D₂ : PD (2 * m) (2 * k)} {D₁ : PD (2 * n) (2 * m)}
    {s₂ : D₂.State} {s₁ : D₁.State} {s : (D₂.stack D₁).State} (hs : s = Fin.append s₂ s₁) :
    ∃ (f : (resolutionBimodule D₂ s₂).carrier →+ (resolutionBimodule D₁ s₁).carrier →+
        (Generator (D₂.stack D₁) s → ℤ))
      (hbal : ∀ x (r : ArcAlgebra m) y, f (op r • x) y = f x (r • y)),
      (∀ x y, f x y = composeMap hs x y) ∧
        Function.Bijective (BalancedTensorProduct.lift (R := ArcAlgebra m) f hbal) :=
  ⟨composeAddHom hs, composeAddHom_balanced hs, fun _ _ => rfl,
    composeMap_lift_bijective hs (composeAddHom hs) (fun _ _ => rfl) (composeAddHom_balanced hs)⟩

end KhovanovArc.ComposeSanity
