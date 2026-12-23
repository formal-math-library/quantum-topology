/-
Operators on slots realised inside a region about them.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LoopCoupon.OffLines
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LoopCoupon.PlaneMove
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LoopCoupon.Realise

/-!
# Operators on slots realised inside a region

A diagram of straight slot ribbons and a further figure is moved, keeping the ribbons and the
value, until the further figure stands over a region that contains a rectangle about the slots
without small boxes round them: the square is squeezed onto the rectangle and the slots are
blown up to the boxes.  So every family of operators on the slots is a combination of values of
diagrams whose figures beside the slots lie over the region.

## Main results

* `FieldTheoryResults.Orbifold.exists_increasing_points`: increasing maps with given values.
* `FieldTheoryResults.Orbifold.exists_clearRoom`: the move of one diagram.
* `FieldTheoryResults.Orbifold.exists_blockDiagrams`: the realisation.
-/

open CategoryTheory MonoidalCategory TensorCat Set Filter RibbonGraphB RibbonDiagramB
open scoped ContDiff Topology

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- Increasing maps of the line with given values at finitely many points of the unit interval,
the identity outside it. -/
theorem exists_increasing_points {α : Type*} [Fintype α] (x y : α → ℝ)
    (hx : ∀ i, x i ∈ Ioo (0 : ℝ) 1) (hy : ∀ i, y i ∈ Ioo (0 : ℝ) 1)
    (hinj : Function.Injective x) (h : ∀ i j, x i < x j → y i < y j) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ (∀ t ∉ Ioo (0 : ℝ) 1, g t = t) ∧
      ∀ i, g (x i) = y i := by
  classical
  let : LinearOrder α := LinearOrder.lift' x hinj
  let e := monoEquivOfFin α rfl
  obtain ⟨g, hg, hg', hg0, he⟩ := exists_increasing_nodes (fun i => x (e i)) (fun i => y (e i))
    (fun i j hij => e.strictMono hij) (fun i j hij => h _ _ (e.strictMono hij))
    (fun i => hx _) fun i => hy _
  exact ⟨g, hg, hg', hg0, fun i => by simpa using he (e.symm i)⟩

/-- An increasing map that fixes marked values and carries `[ε, 1 - ε]` into an interval about
them. -/
theorem exists_rowSqueeze {n : ℕ} (y : Fin n → ℝ) (hy : StrictMono y) {ε Y₀ Y₁ : ℝ}
    (hε : 0 < ε) (hε' : ε < 1 / 2) (hY : 0 < Y₀ ∧ Y₁ < 1 ∧ Y₀ < Y₁)
    (hye : ∀ j, ε < y j ∧ y j < 1 - ε) (hyY : ∀ j, Y₀ < y j ∧ y j < Y₁) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ (∀ t ∉ Ioo (0 : ℝ) 1, g t = t) ∧
      (∀ j, g (y j) = y j) ∧ ∀ t ∈ Icc ε (1 - ε), g t ∈ Icc Y₀ Y₁ := by
  obtain ⟨g, hg, hg', hg0, hgv⟩ := exists_increasing_points
    (α := Fin n ⊕ Bool) (Sum.elim y (fun b => if b then 1 - ε / 2 else ε / 2))
    (Sum.elim y (fun b => if b then Y₁ else Y₀))
    (by
      rintro (j | b)
      · exact ⟨hε.trans (hye j).1, by simp; linarith [(hye j).2]⟩
      · cases b <;> constructor <;> simp <;> linarith)
    (by
      rintro (j | b)
      · exact ⟨hY.1.trans (hyY j).1, (hyY j).2.trans hY.2.1⟩
      · cases b <;> constructor <;> simp <;> linarith)
    (by
      rintro (i | b) (j | b') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
      · exact congrArg Sum.inl (hy.injective h)
      · cases b' <;> simp at h <;> linarith [(hye i).1, (hye i).2]
      · cases b <;> simp at h <;> linarith [(hye j).1, (hye j).2]
      · cases b <;> cases b' <;> first | rfl | (simp at h; linarith))
    (by
      rintro (i | b) (j | b') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h ⊢
      · exact h
      · cases b' <;> simp at h ⊢ <;> linarith [(hye i).1, (hyY i).2]
      · cases b <;> simp at h ⊢ <;> linarith [(hye j).2, (hyY j).1]
      · cases b <;> cases b' <;> simp at h ⊢ <;> linarith)
  have hm := strictMono_of_deriv_pos hg'
  refine ⟨g, hg, hg', hg0, fun j => hgv (Sum.inl j), fun t ht => ?_⟩
  have h₁ : g (ε / 2) = Y₀ := hgv (Sum.inr false)
  have h₂ : g (1 - ε / 2) = Y₁ := hgv (Sum.inr true)
  exact ⟨h₁ ▸ hm.monotone (by linarith [ht.1]), h₂ ▸ hm.monotone (by linarith [ht.2])⟩

/-- The offsets of the three nodes at a marked value. -/
theorem abs_nodeOffset_le {δ : ℝ} (hδ : 0 < δ) (c : Fin 3) :
    |(![-1, 0, 1] : Fin 3 → ℝ) c * δ| ≤ δ := by
  fin_cases c <;> simp [abs_of_pos hδ, hδ.le]

/-- An increasing map that fixes marked values and the ends of an interval and blows the
`δ`-surroundings of the values up to given ones. -/
theorem exists_rowBlowUp {n : ℕ} (y R : Fin n → ℝ) {δ Y₀ Y₁ : ℝ} (hδ : 0 < δ)
    (hY : 0 < Y₀ ∧ Y₁ < 1 ∧ Y₀ < Y₁) (hR : ∀ j, δ ≤ R j ∧ Y₀ < y j - R j ∧ y j + R j < Y₁)
    (hsep : ∀ i j, i < j → y i + R i < y j - R j) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ (∀ t ∉ Ioo (0 : ℝ) 1, g t = t) ∧
      (∀ j, g (y j) = y j) ∧ (∀ t ∈ Icc Y₀ Y₁, g t ∈ Icc Y₀ Y₁) ∧
      ∀ j t, δ ≤ |t - y j| → R j ≤ |g t - y j| := by
  let o : Fin 3 → ℝ := ![-1, 0, 1]
  have hin : ∀ (j : Fin n) (c : Fin 3) (r : ℝ), 0 < r → r ≤ R j →
      y j + o c * r ∈ Icc (y j - R j) (y j + R j) := fun j c r hr hr' => by
    have := abs_le.1 (abs_nodeOffset_le hr c)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hpos : ∀ j, 0 < R j := fun j => hδ.trans_le (hR j).1
  obtain ⟨g, hg, hg', hg0, hgv⟩ := exists_increasing_points
    (α := (Fin n × Fin 3) ⊕ Bool)
    (Sum.elim (fun q => y q.1 + o q.2 * δ) (fun b => if b then Y₁ else Y₀))
    (Sum.elim (fun q => y q.1 + o q.2 * R q.1) (fun b => if b then Y₁ else Y₀))
    (by
      rintro (⟨j, c⟩ | b)
      · obtain ⟨h₁, h₂⟩ := hin j c δ hδ (hR j).1
        simp only [Sum.elim_inl]
        constructor <;> linarith [(hR j).2.1, (hR j).2.2]
      · cases b <;> constructor <;> simp <;> linarith)
    (by
      rintro (⟨j, c⟩ | b)
      · obtain ⟨h₁, h₂⟩ := hin j c (R j) (hpos j) le_rfl
        simp only [Sum.elim_inl]
        constructor <;> linarith [(hR j).2.1, (hR j).2.2]
      · cases b <;> constructor <;> simp <;> linarith)
    (by
      rintro (⟨i, c⟩ | b) (⟨j, c'⟩ | b') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
      · obtain ⟨h₁, h₂⟩ := hin i c δ hδ (hR i).1
        obtain ⟨h₃, h₄⟩ := hin j c' δ hδ (hR j).1
        rcases lt_trichotomy i j with e | rfl | e
        · linarith [hsep _ _ e]
        · have h' : o c = o c' := mul_right_cancel₀ hδ.ne' (add_left_cancel h)
          have hc : ∀ c c' : Fin 3, o c = o c' → c = c' := by
            intro c c' h
            fin_cases c <;> fin_cases c' <;> first | rfl | norm_num [o] at h
          rw [hc _ _ h']
        · linarith [hsep _ _ e]
      · obtain ⟨h₁, h₂⟩ := hin i c δ hδ (hR i).1
        cases b' <;> simp at h <;> linarith [(hR i).2.1, (hR i).2.2]
      · obtain ⟨h₁, h₂⟩ := hin j c' δ hδ (hR j).1
        cases b <;> simp at h <;> linarith [(hR j).2.1, (hR j).2.2]
      · cases b <;> cases b' <;> first | rfl | (simp at h; linarith))
    (by
      rintro (⟨i, c⟩ | b) (⟨j, c'⟩ | b') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h ⊢
      · obtain ⟨h₁, h₂⟩ := hin i c δ hδ (hR i).1
        obtain ⟨h₃, h₄⟩ := hin j c' δ hδ (hR j).1
        obtain ⟨h₅, h₆⟩ := hin i c (R i) (hpos i) le_rfl
        obtain ⟨h₇, h₈⟩ := hin j c' (R j) (hpos j) le_rfl
        rcases lt_trichotomy i j with e | rfl | e
        · linarith [hsep _ _ e]
        · have hlt : o c < o c' := by
            by_contra hn
            linarith [mul_le_mul_of_nonneg_right (not_lt.1 hn) hδ.le]
          linarith [mul_lt_mul_of_pos_right hlt (hpos i)]
        · linarith [hsep _ _ e]
      · obtain ⟨h₁, h₂⟩ := hin i c δ hδ (hR i).1
        obtain ⟨h₅, h₆⟩ := hin i c (R i) (hpos i) le_rfl
        cases b' <;> simp at h ⊢ <;> linarith [(hR i).2.1, (hR i).2.2]
      · obtain ⟨h₁, h₂⟩ := hin j c' δ hδ (hR j).1
        obtain ⟨h₅, h₆⟩ := hin j c' (R j) (hpos j) le_rfl
        cases b <;> simp at h ⊢ <;> linarith [(hR j).2.1, (hR j).2.2]
      · cases b <;> cases b' <;> simp at h ⊢ <;> linarith)
  have hm := strictMono_of_deriv_pos hg'
  have h₀ : g Y₀ = Y₀ := hgv (Sum.inr false)
  have h₁ : g Y₁ = Y₁ := hgv (Sum.inr true)
  refine ⟨g, hg, hg', hg0, fun j => by simpa [o] using hgv (Sum.inl (j, 1)),
    fun t ht => ⟨h₀ ▸ hm.monotone ht.1, h₁ ▸ hm.monotone ht.2⟩, fun j t ht => ?_⟩
  rcases le_abs.1 ht with ht | ht
  · have e : g (y j + δ) = y j + R j := by simpa [o] using hgv (Sum.inl (j, 2))
    have := e ▸ hm.monotone (show y j + δ ≤ t by linarith)
    exact le_abs.2 (Or.inl (by linarith))
  · have e : g (y j + -δ) = y j + -R j := by simpa [o] using hgv (Sum.inl (j, 0))
    have := e ▸ hm.monotone (show t ≤ y j + -δ by linarith)
    exact le_abs.2 (Or.inr (by linarith))

/-- An increasing map that fixes the middle, carries `[ε, 1 - ε]` into an interval and blows the
`δ`-surroundings of the middle up to the radius `R`. -/
theorem exists_midBlowUp {ε δ R X₀ X₁ : ℝ} (hε : 0 < ε) (hεδ : ε / 2 < 1 / 2 - δ) (hδ : 0 < δ)
    (hR : 0 < R) (hX : 0 < X₀ ∧ X₁ < 1) (hX₀ : X₀ < 1 / 2 - R) (hX₁ : 1 / 2 + R < X₁) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ (∀ t ∉ Ioo (0 : ℝ) 1, g t = t) ∧
      g (1 / 2) = 1 / 2 ∧ (∀ t ∈ Icc ε (1 - ε), g t ∈ Icc X₀ X₁) ∧
      ∀ t, δ ≤ |t - 1 / 2| → R ≤ |g t - 1 / 2| := by
  obtain ⟨φ, hφ, hφ', hφ0, hφv⟩ := exists_increasing_nodes
    ![ε / 2, 1 / 2 - δ, 1 / 2, 1 / 2 + δ, 1 - ε / 2] ![X₀, 1 / 2 - R, 1 / 2, 1 / 2 + R, X₁]
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp <;> linarith)
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp <;> linarith)
    (fun i => by fin_cases i <;> constructor <;> simp <;> linarith)
    (fun i => by fin_cases i <;> constructor <;> simp <;> linarith)
  have hm := strictMono_of_deriv_pos hφ'
  have e₀ : φ (ε / 2) = X₀ := hφv 0
  have e₁ : φ (1 / 2 - δ) = 1 / 2 - R := hφv 1
  have e₃ : φ (1 / 2 + δ) = 1 / 2 + R := hφv 3
  have e₄ : φ (1 - ε / 2) = X₁ := hφv 4
  refine ⟨φ, hφ, hφ', hφ0, hφv 2, fun t ht => ⟨e₀ ▸ hm.monotone (by linarith [ht.1]),
    e₄ ▸ hm.monotone (by linarith [ht.2])⟩, fun t ht => ?_⟩
  rcases le_abs.1 ht with ht | ht
  · have := e₃ ▸ hm.monotone (show 1 / 2 + δ ≤ t by linarith)
    exact le_abs.2 (Or.inl (by linarith))
  · have := e₁ ▸ hm.monotone (show t ≤ 1 / 2 - δ by linarith)
    exact le_abs.2 (Or.inr (by linarith))

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {n : ℕ} {a : Fin n → ℝ × ℝ} {κ : Type*} {B : κ → Boundary C} {d : Bool}
  {colour : κ → Fin n → C}

/-- A move of the planes that fixes the slot ribbons moves the rest of a family of diagrams and
keeps the values. -/
theorem exists_moved (hθ : IsRibbon θ) (hB : ∀ z, (B z).IsCentred) {D : ℝ × ℝ → ℝ × ℝ}
    (hD : IsPlaneShift D) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hσ' : ∀ t, σ t ∈ Icc (0 : ℝ) 1)
    (hends : ∃ η > 0, ∀ t, (t ≤ η ∨ 1 - η ≤ t) → σ t = 0)
    (ha : ∀ j, D (a j) = 0 ∧ (fderiv ℝ D (a j) (1, 0)).2 = 0) {G : Figure C}
    {X : ∀ z, Diagram (B z) (B z)}
    (hX : ∀ z, (X z).figure = G ⊔ ⨆ j, lineFigure (fun _ => a j) (outward d) (colour z j)) :
    ∃ E : ∀ z, Diagram (B z) (B z),
      (∀ z, (E z).figure = G.map (planeMove D σ 1) ⊔
        ⨆ j, lineFigure (fun _ => a j) (outward d) (colour z j)) ∧
      ∀ z, (E z).presentedVal hθ (hB z) (hB z) = (X z).presentedVal hθ (hB z) (hB z) := by
  choose E hE hEv using fun z => exists_planeMove hθ hD hσ hσ' hends (hB z) (hB z) (X z)
  refine ⟨E, fun z => ?_, hEv⟩
  rw [hE z, hX z, Figure.map_sup, Figure.map_iSup]
  simp only [map_planeMove_lineFigure hD hσ hσ' (ha _).1 (ha _).2]

/-- **A diagram moved over a region about its slots.**  The boxes have the half width `r₁` and
the half heights `r₂ j`, and the region contains the rest of the rectangle. -/
theorem exists_clearRoom [Nonempty κ] (hθ : IsRibbon θ) (hB : ∀ z, (B z).IsCentred)
    (ha : ∀ j, a j ∈ openSquare ∧ (a j).1 = 1 / 2) (hao : ∀ i j, i < j → (a i).2 < (a j).2)
    (hpts : ∀ z, ∀ p ∈ (B z).pts, p.1 ∈ range a) {U : Set (ℝ × ℝ)} {x₀ x₁ y₀ y₁ r₁ : ℝ}
    (r₂ : Fin n → ℝ) (hx : 0 ≤ x₀ ∧ x₁ ≤ 1) (hy : 0 ≤ y₀ ∧ y₁ ≤ 1) (hy' : y₀ < y₁)
    (hr₁ : 0 ≤ r₁ ∧ x₀ < 1 / 2 - r₁ ∧ 1 / 2 + r₁ < x₁)
    (hr₂ : ∀ j, 0 ≤ r₂ j ∧ y₀ < (a j).2 - r₂ j ∧ (a j).2 + r₂ j < y₁)
    (hsep : ∀ i j, i < j → (a i).2 + r₂ i < (a j).2 - r₂ j)
    (hU : ∀ p : ℝ × ℝ, p.1 ∈ Ioo x₀ x₁ → p.2 ∈ Ioo y₀ y₁ →
      (∀ j, r₁ < |p.1 - 1 / 2| ∨ r₂ j < |p.2 - (a j).2|) → p ∈ U)
    {G : Figure C} {X : ∀ z, Diagram (B z) (B z)}
    (hX : ∀ z, (X z).figure = G ⊔ ⨆ j, lineFigure (fun _ => a j) (outward d) (colour z j)) :
    ∃ (G' : Figure C) (E : ∀ z, Diagram (B z) (B z)),
      (∃ K, IsCompact K ∧ LiesIn G' K ∧ ∀ p ∈ K, (p.1, p.2.1) ∈ U ∧ p.2.2 ∈ Ioo (0 : ℝ) 1) ∧
      (∀ z, (E z).figure = G' ⊔ ⨆ j, lineFigure (fun _ => a j) (outward d) (colour z j)) ∧
      ∀ z, (E z).presentedVal hθ (hB z) (hB z) = (X z).presentedVal hθ (hB z) (hB z) := by
  obtain ⟨z₀⟩ := ‹Nonempty κ›
  obtain ⟨K, hK, hKo, hKa, hKG, -⟩ := exists_clearance (hpts z₀) (hX z₀)
  have hX' : ∀ z, (X z).figure =
      offLines a G ⊔ ⨆ j, lineFigure (fun _ => a j) (outward d) (colour z j) := fun z => by
    obtain ⟨-, -, -, -, -, h⟩ := exists_clearance (hpts z) (hX z)
    exact h
  -- a margin of the rectangle and the boxes
  have hlim : ∀ {u v : ℝ}, u < v → ∀ c : ℝ, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), u + c * ρ < v := fun h c =>
    ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually_lt
      continuousAt_const (by simpa using h)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ρ, hρ, hρy, hρx, hρj, hρs⟩ := (eventually_mem_nhdsWithin.and ((hlim hy' 2).and
    (((hlim hr₁.2.1 2).and (hlim hr₁.2.2 2)).and ((eventually_all.2 fun j =>
      (hlim (hr₂ j).2.1 2).and (hlim (hr₂ j).2.2 2)).and
        (eventually_all.2 fun q : {q : Fin n × Fin n // q.1 < q.2} =>
          hlim (hsep _ _ q.2) 2))))).exists
  replace hρ : 0 < ρ := hρ
  replace hρs : ∀ i j, i < j → (a i).2 + r₂ i + 2 * ρ < (a j).2 - r₂ j := fun i j h =>
    hρs ⟨(i, j), h⟩
  set X₀ := x₀ + ρ with hX₀
  set X₁ := x₁ - ρ with hX₁
  set Y₀ := y₀ + ρ with hY₀
  set Y₁ := y₁ - ρ with hY₁
  set R := r₁ + ρ / 2 with hR
  have hXb : 0 < X₀ ∧ X₁ < 1 := ⟨by linarith, by linarith⟩
  have hYb : 0 < Y₀ ∧ Y₁ < 1 ∧ Y₀ < Y₁ := ⟨by linarith, by linarith, by linarith⟩
  have haY : ∀ j, Y₀ < (a j).2 - r₂ j - ρ / 2 ∧ (a j).2 + r₂ j + ρ / 2 < Y₁ := fun j =>
    ⟨by linarith [(hρj j).1], by linarith [(hρj j).2]⟩
  -- a margin of the square
  obtain ⟨e₁, he₁, hKe⟩ := Diagram.exists_pos_lt_of_isCompact hK
    (f := fun p => min (min p.1 (1 - p.1)) (min (min p.2.1 (1 - p.2.1)) (min p.2.2 (1 - p.2.2))))
    (by fun_prop) fun p hp => by
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hKo hp
      simp only [lt_min_iff, sub_pos]
      exact ⟨h₁, h₂, h₃⟩
  obtain ⟨ε, hε, hεe, hεa⟩ := (eventually_mem_nhdsWithin.and ((hlim (lt_min he₁
    (show (0 : ℝ) < 1 / 8 by norm_num)) 1).and (eventually_all.2 fun j =>
      (hlim (ha j).1.2.1 1).and (hlim (ha j).1.2.2 1)))).exists
  replace hε : 0 < ε := hε
  simp only [zero_add, one_mul, lt_min_iff] at hεe hεa
  have hKε : ∀ p ∈ K, p.1 ∈ Icc ε (1 - ε) ∧ p.2.1 ∈ Icc ε (1 - ε) ∧ p.2.2 ∈ Icc ε (1 - ε) :=
    fun p hp => by
      have h := hKe p hp
      simp only [lt_min_iff] at h
      exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, ⟨by linarith [h.2.1.1],
        by linarith [h.2.1.2]⟩, by linarith [h.2.2.1], by linarith [h.2.2.2]⟩
  let σ := plateauStep (ε / 2) ε (1 - ε) (1 - ε / 2)
  have hσ : ContDiff ℝ ∞ σ := contDiff_plateauStep _ _ _ _
  have hσI : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := plateauStep_mem _ _ _ _
  have hσ1 : ∀ t ∈ Icc ε (1 - ε), σ t = 1 := fun t ht =>
    plateauStep_one (by linarith) (by linarith) ht
  have hσ0 : ∀ t, (t ≤ ε / 2 ∨ 1 - ε / 2 ≤ t) → σ t = 0 := fun t ht =>
    plateauStep_zero (by linarith) (by linarith) ht
  have hσend : ∃ η > 0, ∀ t, (t ≤ η ∨ 1 - η ≤ t) → σ t = 0 := ⟨ε / 2, half_pos hε, hσ0⟩
  have hσout : ∀ t ∉ Ioo (0 : ℝ) 1, σ t = 0 := fun t ht => hσ0 t (by
    rcases not_and_or.1 ht with h | h
    · exact Or.inl ((not_lt.1 h).trans (by linarith))
    · exact Or.inr (le_trans (by linarith) (not_lt.1 h)))
  -- first the second coordinates onto the interval
  obtain ⟨g₀, hg₀, hg₀', hg₀0, hg₀a, hg₀I⟩ := exists_rowSqueeze (fun j => (a j).2) hao hε
    (by linarith) hYb (fun j => ⟨(hεa j).1, by linarith [(hεa j).2]⟩)
    fun j => ⟨by linarith [(haY j).1, (hr₂ j).1], by linarith [(haY j).2, (hr₂ j).1]⟩
  have hg₀m := strictMono_of_deriv_pos hg₀'
  let D₁ : ℝ × ℝ → ℝ × ℝ := fun q => (0, σ q.1 * (g₀ q.2 - q.2))
  have hD₁ : IsPlaneShift D₁ := isPlaneShift_snd hg₀ hg₀' hg₀0 hσ hσI hσout
  obtain ⟨E₁, hE₁, hE₁v⟩ := exists_moved hθ hB hD₁ hσ hσI hσend (fun j => ⟨by
    simp [D₁, hg₀a j], by
    rw [((hasFDerivAt_const (0 : ℝ) (a j)).prodMk
      (hasFDerivAt_cutShift hg₀ hσ (a j).1 (a j).2)).fderiv]
    simp [hg₀a j]⟩) hX'
  -- the distance of the rest from the slots
  let K₁ := planeMove D₁ σ 1 '' K
  have hK₁ : IsCompact K₁ :=
    hK.image (contDiff_slice (contDiff_planeMove hD₁.smooth hσ) 1).continuous
  have hm₁ : ∀ p ∈ K, planeMove D₁ σ 1 p = (p.1, g₀ p.2.1, p.2.2) := fun p hp => by
    rw [planeMove_one (hσ1 _ (hKε p hp).2.2)]
    simp [D₁, hσ1 _ (hKε p hp).1]
  have hfar : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p ∈ K₁, ∀ j, δ ≤ ‖(p.1, p.2.1) - a j‖ := by
    have : ∀ j, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p ∈ K₁, δ ≤ ‖(p.1, p.2.1) - a j‖ := fun j => by
      obtain ⟨δ₀, hδ₀, h⟩ := Diagram.exists_pos_lt_of_isCompact hK₁
        (f := fun p : ℝ × ℝ × ℝ => ‖(p.1, p.2.1) - a j‖) (by fun_prop) (by
          rintro _ ⟨p, hp, rfl⟩
          rw [hm₁ p hp, norm_pos_iff, sub_ne_zero]
          intro e
          refine hKa p hp ⟨j, ?_⟩
          exact Prod.ext (congrArg Prod.fst e).symm
            (hg₀m.injective ((hg₀a j).trans (congrArg Prod.snd e).symm)))
      filter_upwards [(eventually_lt_nhds hδ₀).filter_mono nhdsWithin_le_nhds] with δ hδ p hp
      exact hδ.le.trans (h p hp).le
    filter_upwards [eventually_all.2 this] with δ h p hp j using h j p hp
  obtain ⟨δ, hδ, hδρ, hfar⟩ := (eventually_mem_nhdsWithin.and ((hlim (lt_min (half_pos hρ)
    (show (0 : ℝ) < 1 / 8 by norm_num)) 1).and hfar)).exists
  replace hδ : 0 < δ := hδ
  simp only [zero_add, one_mul, lt_min_iff] at hδρ
  -- then the slots blown up to the boxes, in a band about the middle line
  let β := plateauStep (1 / 2 - 2 * δ) (1 / 2 - δ) (1 / 2 + δ) (1 / 2 + 2 * δ)
  obtain ⟨g₁, hg₁, hg₁', hg₁0, hg₁a, hg₁Y, hg₁R⟩ := exists_rowBlowUp (fun j => (a j).2)
    (fun j => r₂ j + ρ / 2) hδ hYb
    (fun j => ⟨by linarith [(hr₂ j).1], by linarith [(haY j).1], by linarith [(haY j).2]⟩)
    fun i j h => by linarith [hρs i j h]
  let D₂ : ℝ × ℝ → ℝ × ℝ := fun q => (0, β q.1 * (g₁ q.2 - q.2))
  have hβ : ContDiff ℝ ∞ β := contDiff_plateauStep _ _ _ _
  have hD₂ : IsPlaneShift D₂ := isPlaneShift_snd hg₁ hg₁' hg₁0 hβ (plateauStep_mem _ _ _ _)
    fun t ht => plateauStep_zero (by linarith) (by linarith) (by
      rcases not_and_or.1 ht with h | h
      · exact Or.inl ((not_lt.1 h).trans (by linarith))
      · exact Or.inr (le_trans (by linarith) (not_lt.1 h)))
  obtain ⟨E₂, hE₂, hE₂v⟩ := exists_moved hθ hB hD₂ hσ hσI hσend (fun j => ⟨by
    simp [D₂, hg₁a j], by
    rw [((hasFDerivAt_const (0 : ℝ) (a j)).prodMk
      (hasFDerivAt_cutShift hg₁ hβ (a j).1 (a j).2)).fderiv]
    simp [hg₁a j]⟩) hE₁
  -- last the first coordinates onto the interval and outside the boxes
  obtain ⟨φ, hφ, hφ', hφ0, hφa, hφI, hφR⟩ := exists_midBlowUp (X₀ := X₀) (X₁ := X₁) (R := R)
    hε (δ := δ) (by linarith) hδ (by linarith) hXb (by linarith) (by linarith)
  let χ := plateauStep (Y₀ / 2) Y₀ Y₁ ((1 + Y₁) / 2)
  have hχ : ContDiff ℝ ∞ χ := contDiff_plateauStep _ _ _ _
  have hχ1 : ∀ t ∈ Icc Y₀ Y₁, χ t = 1 := fun t ht =>
    plateauStep_one (by linarith) (by linarith) ht
  let D₃ : ℝ × ℝ → ℝ × ℝ := fun q => (χ q.2 * (φ q.1 - q.1), 0)
  have hD₃ : IsPlaneShift D₃ := isPlaneShift_fst hφ hφ' hφ0 hχ (plateauStep_mem _ _ _ _)
    fun t ht => plateauStep_zero (by linarith) (by linarith) (by
      rcases not_and_or.1 ht with h | h
      · exact Or.inl ((not_lt.1 h).trans (by linarith))
      · exact Or.inr (le_trans (by linarith) (not_lt.1 h)))
  obtain ⟨E₃, hE₃, hE₃v⟩ := exists_moved hθ hB hD₃ hσ hσI hσend (fun j => ⟨by
    show (χ (a j).2 * (φ (a j).1 - (a j).1), (0 : ℝ)) = 0
    rw [(ha j).2, hφa, sub_self, mul_zero]
    rfl, by
    have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ => χ q.2 * (φ q.1 - q.1)) (a j) :=
      (((hχ.comp contDiff_snd).mul ((hφ.comp contDiff_fst).sub contDiff_fst)).differentiable
        (by simp)) _
    rw [(hd.hasFDerivAt.prodMk (hasFDerivAt_const (0 : ℝ) (a j))).fderiv (f := D₃)]
    simp⟩) hE₂
  refine ⟨_, E₃, ⟨planeMove D₃ σ 1 '' (planeMove D₂ σ 1 '' K₁), ?_,
    ((hKG.map _).map _).map _, ?_⟩, hE₃, fun z => (hE₃v z).trans ((hE₂v z).trans (hE₁v z))⟩
  · exact (hK₁.image (contDiff_slice (contDiff_planeMove hD₂.smooth hσ) 1).continuous).image
      (contDiff_slice (contDiff_planeMove hD₃.smooth hσ) 1).continuous
  rintro _ ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨hpx, hpy, hpz⟩ := hKε p hp
  have hfar' := hfar _ (mem_image_of_mem _ hp)
  rw [hm₁ p hp] at hfar' ⊢
  simp only at hfar'
  obtain ⟨hy₁, hy₂⟩ := hg₀I _ hpy
  set y := g₀ p.2.1 with hy_def
  have hβI := plateauStep_mem (1 / 2 - 2 * δ) (1 / 2 - δ) (1 / 2 + δ) (1 / 2 + 2 * δ) p.1
  set y' := y + β p.1 * (g₁ y - y) with hy'
  have hy'I : y' ∈ Icc Y₀ Y₁ :=
    (convex_Icc Y₀ Y₁).add_smul_sub_mem ⟨hy₁, hy₂⟩ (hg₁Y _ ⟨hy₁, hy₂⟩) hβI
  rw [planeMove_one (D := D₂) (p := (p.1, y, p.2.2)) (hσ1 _ hpz)]
  simp only [D₂, add_zero, ← hy']
  rw [planeMove_one (D := D₃) (p := (p.1, y', p.2.2)) (hσ1 _ hpz)]
  simp only [D₃, add_zero, hχ1 _ hy'I, one_mul, add_sub_cancel]
  refine ⟨hU _ ?_ ⟨by linarith [hy'I.1], by linarith [hy'I.2]⟩ fun j => ?_,
    by linarith [hpz.1], by linarith [hpz.2]⟩
  · obtain ⟨e₁, e₂⟩ := hφI _ hpx
    exact ⟨by linarith, by linarith⟩
  rcases le_or_gt δ |p.1 - 1 / 2| with hb | hb
  · exact Or.inl (lt_of_lt_of_le (by linarith) (hφR _ hb))
  · refine Or.inr ?_
    obtain ⟨hb₁, hb₂⟩ := abs_lt.1 hb
    have hβ1 : β p.1 = 1 :=
      plateauStep_one (by linarith) (by linarith) ⟨by linarith, by linarith⟩
    rw [hy', hβ1, one_mul, add_sub_cancel]
    have hd := hfar' j
    rw [Prod.norm_def, le_max_iff] at hd
    simp only [Prod.fst_sub, Prod.snd_sub, (ha j).2, Real.norm_eq_abs] at hd
    exact lt_of_lt_of_le (by linarith) (hg₁R j y (hd.resolve_left hb.not_ge))

section Modular

variable {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C] [IsAlgClosed k]
  [Fintype (TensorCat.SimpleClass C)]

/-- **Every family of operators on slots is realised over a region about them.** -/
theorem exists_blockDiagrams (hθ : IsModular k θ) {ι : Type*} [Fintype ι] (S : ι → C) (d : Bool)
    [∀ i, Simple (signedObj (S i, d))]
    (hS : ∀ i j, i ≠ j → IsEmpty (signedObj (S i, d) ≅ signedObj (S j, d)))
    (a : Fin n → ℝ × ℝ) (hao : ∀ i j, i < j → (a i).2 < (a j).2)
    {B : (Fin n → ι) → Boundary C} (hB : ∀ col, (B col).IsCentred)
    (hpts : ∀ col, (B col).pts = range fun j => (a j, ((1 : ℝ), (0 : ℝ)), S (col j), d))
    {U : Set (ℝ × ℝ)} {x₀ x₁ y₀ y₁ r₁ : ℝ} (r₂ : Fin n → ℝ) (hx : 0 ≤ x₀ ∧ x₁ ≤ 1)
    (hy : 0 ≤ y₀ ∧ y₁ ≤ 1) (hy' : y₀ < y₁)
    (hr₁ : 0 ≤ r₁ ∧ x₀ < 1 / 2 - r₁ ∧ 1 / 2 + r₁ < x₁)
    (hr₂ : ∀ j, 0 ≤ r₂ j ∧ y₀ < (a j).2 - r₂ j ∧ (a j).2 + r₂ j < y₁)
    (hsep : ∀ i j, i < j → (a i).2 + r₂ i < (a j).2 - r₂ j)
    (hU : ∀ p : ℝ × ℝ, p.1 ∈ Ioo x₀ x₁ → p.2 ∈ Ioo y₀ y₁ →
      (∀ j, r₁ < |p.1 - 1 / 2| ∨ r₂ j < |p.2 - (a j).2|) → p ∈ U)
    (F : ∀ col, (B col).evalObj ⟶ (B col).evalObj) :
    ∃ (N : ℕ) (c : Fin N → k) (G : Fin N → Figure C)
      (D : Fin N → ∀ col, Diagram (B col) (B col)),
      (∀ r, ∃ K, IsCompact K ∧ LiesIn (G r) K ∧
        ∀ p ∈ K, (p.1, p.2.1) ∈ U ∧ p.2.2 ∈ Ioo (0 : ℝ) 1) ∧
      (∀ r col, (D r col).figure =
        G r ⊔ ⨆ j, lineFigure (fun _ => a j) (outward d) (S (col j))) ∧
      ∀ col, F col = ∑ r, c r • (D r col).presentedVal hθ.1.2 (hB col) (hB col) := by
  rcases isEmpty_or_nonempty (Fin n → ι) with he | he
  · exact ⟨0, Fin.elim0, Fin.elim0, fun r => r.elim0, fun r => r.elim0, fun r => r.elim0,
      fun col => he.elim col⟩
  obtain ⟨col₀⟩ := id he
  have ha : ∀ j, a j ∈ openSquare ∧ (a j).1 = 1 / 2 := fun j => by
    have hm : (a j, ((1 : ℝ), (0 : ℝ)), S (col₀ j), d) ∈ (B col₀).pts := by
      rw [hpts]
      exact ⟨j, rfl⟩
    exact ⟨(B col₀).mem_openSquare _ hm, (hB col₀ _ hm).1⟩
  obtain ⟨N, c, G, D, hfig, hval⟩ := exists_slotDiagrams hθ S d hS a hao
    (P₀ := ∅) (fun _ h => h.elim) hB (fun col => (hpts col).trans (empty_union _).symm) F
  choose G' E hK hE hEv using fun r => exists_clearRoom (colour := fun col j => S (col j))
    hθ.1.2 hB ha hao (fun col p hp => by
      rw [hpts col] at hp
      obtain ⟨j, rfl⟩ := hp
      exact ⟨j, rfl⟩) r₂ hx hy hy' hr₁ hr₂ hsep hU (hfig r)
  exact ⟨N, c, G', E, hK, hE, fun col => (hval col).trans (by simp only [hEv])⟩

end Modular

end FieldTheoryResults.Orbifold

end
