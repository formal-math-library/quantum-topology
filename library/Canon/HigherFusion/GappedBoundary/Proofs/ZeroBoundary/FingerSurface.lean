/-
A closed surface times the half-interval as a composite through a disc with free boundary.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.ZeroBoundary.FingerFan
import Canon.Lemmas.HigherFusion.GappedBoundary.FingerSurfaceFan
import Canon.Lemmas.FurtherNotions.HalfIntervalProduct.FreeBoundary

/-!
# A closed surface times the half-interval is a composite through a disc

At a point of the surface the free boundary of the product is pushed in the direction `2` by a
small bump.  The pushed product is the long edge of two steps in that direction, and over a band
inside the bump it is a fan: up to paths a graph cell which is a composite through an arc.

## Main results

* `HigherFusion.exists_middle_isArcComposite_of_surface`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherBord CobordismProgram
open scoped ContDiff

noncomputable section

namespace HigherFusion

open Push

/-- The level of a surface times the half-interval cut in two steps in the direction `2`. -/
abbrev surfaceCutLevel : Fin 3 → SimplexCategory :=
  (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, (consFunctor 0).obj (⦋2⦌, zeroIndex 0)))

/-- The selection of both steps at once. -/
def surfaceLongStep : (loopIndex 3 (zeroIndex 0) : Fin 3 → SimplexCategory) ⟶ surfaceCutLevel :=
  (consFunctor 2).map ((𝟙 _, (consFunctor 1).map ((𝟙 _, (consFunctor 0).map
      ((SimplexCategory.δ 1, 𝟙 _) :
        ((⦋1⦌, zeroIndex 0) : SimplexCategory × _) ⟶ (⦋2⦌, zeroIndex 0))) :
      ((⦋1⦌, (consFunctor 0).obj (⦋1⦌, zeroIndex 0)) : SimplexCategory × _) ⟶
        (⦋1⦌, (consFunctor 0).obj (⦋2⦌, zeroIndex 0)))) :
    ((⦋1⦌, (consFunctor 1).obj (⦋1⦌, (consFunctor 0).obj (⦋1⦌, zeroIndex 0))) :
        SimplexCategory × _) ⟶
      (⦋1⦌, (consFunctor 1).obj (⦋1⦌, (consFunctor 0).obj (⦋2⦌, zeroIndex 0))))

/-- The middle vertex of two steps in one direction. -/
def middleOfTwo : zeroIndex 1 ⟶ (consFunctor 0).obj (⦋2⦌, zeroIndex 0) :=
  fun i => Fin.cases (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (fun j => j.elim0) i

/-- The selection of the middle of the two steps in the direction `2`. -/
def surfaceMiddleStep :
    (loopIndex 2 (zeroIndex 1) : Fin 3 → SimplexCategory) ⟶ surfaceCutLevel :=
  (consFunctor 2).map ((𝟙 _, (consFunctor 1).map ((𝟙 _, middleOfTwo) :
      ((⦋1⦌, zeroIndex 1) : SimplexCategory × _) ⟶
        (⦋1⦌, (consFunctor 0).obj (⦋2⦌, zeroIndex 0)))) :
    ((⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)) : SimplexCategory × _) ⟶
      (⦋1⦌, (consFunctor 1).obj (⦋1⦌, (consFunctor 0).obj (⦋2⦌, zeroIndex 0))))

/-- **A closed surface times the half-interval is, up to paths, the long edge of two steps in the
direction `2` whose middle is the cell of a graph which is a composite through an arc.** -/
theorem exists_middle_isArcComposite_of_surface
    {q : (((PBordFrGamma 2 2).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
    {p : (((freeBoundaryBord 2).obj (1 : ℕ)).obj (op (loopIndex 3 (zeroIndex 0)))) _⦋0⦌}
    (hq : IsClosedCell 2 q)
    (hp : IsTimesHalfInterval 2 (Fin.last 2) q p.1.1.1 (p.1.1.2 0)) :
    ∃ (x : (((((freeBoundaryBord 2).obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌).curry _⦋2⦌).Obj)
      (h : ℝ × (Fin 3 → ℝ) → ℝ) (hh : ContDiff ℝ ∞ h)
      (b : ℝ × (Fin 3 → ℝ) → Fin 3 → Fin 3 → ℝ) (hb : Continuous b)
      (hli : ∀ q, LinearIndependent ℝ (b q))
      (J : ∀ i, IntSimplex (loopIndex 2 (zeroIndex 1) i).len 0)
      (hc : (BdryChart.graphOf h hh b hb hli).IsCell J J),
      SSet.π₀.mk (objMap
          (((((freeBoundaryBord 2).obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌).curry.δ 1) x) =
        SSet.π₀.mk p ∧
      SSet.π₀.mk (((((((freeBoundaryBord 2).obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌).curry.map
          (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op).app (op (zeroIndex 0))).app (op ⦋0⦌) x) =
        SSet.π₀.mk (((((freeBoundaryBord 2).obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌).objZero
          (BdryChart.cell hc fun _ : Fin 1 => 0)) ∧
      IsArcComposite (BdryChart.cell hc fun _ : Fin 1 => 0) := by
  obtain ⟨r, hr⟩ := q.2.1
  obtain ⟨σ, hI, hG⟩ := hr 0
  obtain ⟨-, -, ⟨z₀, hz₀⟩, hcl⟩ := hq
  obtain ⟨-, -, hJ, c, hc₀, hc₁, hmem⟩ := FurtherNotions.HalfInterval.toColoured_iff.1 hp
  rw [← hG] at hz₀ hcl hmem
  rw [← hI] at hcl hJ
  obtain ⟨⟨x₀, hx₀⟩, -, -⟩ := (Fold.mem_graphInf_iff σ _).1 hz₀
  obtain ⟨hcpt, ε, hε, hmargin⟩ := exists_margin (σ := σ) ⟨x₀, hx₀⟩ fun y hy i => by
    refine hcl ((y.toInf, 0), ⟨PUnit.unit, 0⟩) ((Fold.mem_graphInf_iff σ _).2 ⟨⟨_, hy⟩, rfl, ?_⟩)
      i i.2
    exact ((congrArg (extendZeroProd r 2) (Finset.sum_eq_zero fun i _ =>
      zero_smul ℝ _)).trans (map_zero _)).symm
  set y₀ : (Fin r → ℝ) × (Fin 2 → ℝ) := (x₀.1, x₀.2.1)
  have hy₀ : atVertex y₀ ∈ σ.M := (atVertex_fst x₀).symm ▸ hx₀
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ ⟨_, hy₀, rfl⟩)
  obtain ⟨L, hLn, hiso⟩ := exists_small_translation (verticalSpace σ.M (atVertex y₀))
    ((σ.finrank_verticalSpace hy₀).trans (Module.finrank_fin_fun ℝ).symm)
    (show 0 < ε / (2 * (C + 1)) by positivity)
  have hL : ∀ y, atVertex y ∈ σ.M → ∀ i, |L y.1 i| ≤ ε / 2 := fun y hy i => by
    refine ((norm_le_pi_norm (L y.1) i).trans (L.le_opNorm _)).trans ?_
    refine (mul_le_mul hLn (show ‖y.1‖ ≤ C + 1 by linarith [show ‖y.1‖ ≤ C from hC _ ⟨_, hy, rfl⟩])
      (norm_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  have hbetween : ∀ y, atVertex y ∈ σ.M → ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ i,
      (σ.I i).b 0 (ExtSimplex.vertex 0) + ε / 2 ≤ y.2 i + τ * L y.1 i ∧
        y.2 i + τ * L y.1 i + ε / 2 ≤ (σ.I i).a (Fin.last _) (ExtSimplex.vertex 0) := by
    intro y hy τ hτ i
    obtain ⟨e₁, e₂⟩ := hmargin _ hy i
    obtain ⟨l₁, l₂⟩ := abs_le.1 (show |τ * L y.1 i| ≤ ε / 2 by
      rw [abs_mul, abs_of_nonneg hτ.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hτ.2).trans (hL y hy i))
    exact ⟨by change _ ≤ y.2 i at e₁; linarith, by change y.2 i + _ ≤ _ at e₂; linarith⟩
  set b₀ := (p.1.1.1 2).b 0 (ExtSimplex.vertex 0)
  set a₁ := (p.1.1.1 2).a (Fin.last _) (ExtSimplex.vertex 0)
  obtain ⟨μ, hμ₀, hμb, hμa, hμε⟩ : ∃ μ, 0 < μ ∧ 2 * μ ≤ c - b₀ ∧ 2 * μ ≤ a₁ - c ∧
      μ ≤ (ε / 4) ^ 2 :=
    ⟨min (min (c - b₀) (a₁ - c) / 2) ((ε / 4) ^ 2),
      lt_min (half_pos (lt_min (sub_pos.2 hc₀) (sub_pos.2 hc₁))) (by positivity),
      by linarith [min_le_left (min (c - b₀) (a₁ - c) / 2) ((ε / 4) ^ 2),
        min_le_left (c - b₀) (a₁ - c)],
      by linarith [min_le_left (min (c - b₀) (a₁ - c) / 2) ((ε / 4) ^ 2),
        min_le_right (c - b₀) (a₁ - c)], min_le_right _ _⟩
  obtain ⟨P, γ, κ, hP, hs, hκμ, hRμ, hRκ⟩ := exists_isSpot L hy₀ hiso hμ₀
  have hκ := hs.pos
  have hJ' : ∀ i : Fin 2,
      (p.1.1.1 i.castSucc).b 0 (ExtSimplex.vertex 0) = (σ.I i).b 0 (ExtSimplex.vertex 0) ∧
        (p.1.1.1 i.castSucc).a (Fin.last _) (ExtSimplex.vertex 0) =
          (σ.I i).a (Fin.last _) (ExtSimplex.vertex 0) := fun i => by
    fin_cases i
    · exact ⟨(hJ 0 (0 : Fin 2) (0 : Fin 2) rfl).2, (hJ 0 (1 : Fin 2) (1 : Fin 2) rfl).1⟩
    · exact ⟨(hJ 1 (0 : Fin 2) (0 : Fin 2) rfl).2, (hJ 1 (1 : Fin 2) (1 : Fin 2) rfl).1⟩
  have hcuts : ∀ i : Fin 2, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ y, atVertex y ∈ σ.M →
      (p.1.1.1 i.castSucc).b 0 (ExtSimplex.vertex 0) < y.2 i + τ * P.shift y i ∧
        y.2 i + τ * P.shift y i <
          (p.1.1.1 i.castSucc).a (Fin.last _) (ExtSimplex.vertex 0) := by
    intro i τ hτ y hy
    obtain ⟨e₁, e₂⟩ := hbetween y hy τ hτ i
    rw [(hJ' i).1, (hJ' i).2, hP]
    constructor <;> linarith
  have hR' : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ y, b₀ < c - τ * P.height y ∧ c - τ * P.height y < a₁ := by
    intro τ hτ y
    obtain ⟨e, e'⟩ := abs_le.1 (show |τ * P.height y| ≤ μ by
      rw [abs_mul, abs_of_nonneg hτ.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hτ.2).trans (hRμ y))
    constructor <;> linarith
  have hbd : ∃ B, ∀ y, atVertex y ∈ σ.M → |P.height y| ≤ B := ⟨μ, fun y _ => hRμ y⟩
  have hclosure : closure σ.M ⊆ σ.M := hcpt.isClosed.closure_subset
  have hedge : P.IsCell (Fin.last 2) c σ (Set.Icc 0 1) p.1.1.1 p.1.1.1 :=
    isCell_last subset_rfl hbd hclosure
      (fun i j τ hτ y hy => by
        fin_cases i <;> fin_cases j
        · exact Or.inl (hcuts 0 τ hτ y hy).1
        · exact Or.inr (hcuts 0 τ hτ y hy).2
        · exact Or.inl (hcuts 1 τ hτ y hy).1
        · exact Or.inr (hcuts 1 τ hτ y hy).2)
      fun j τ hτ y hy h₁ h₂ => by
        exfalso
        obtain ⟨e, e'⟩ := hR' τ hτ y
        have hb : (p.1.1.1 2).b j (ExtSimplex.vertex 0) ≤ b₀ ∨
            a₁ ≤ (p.1.1.1 2).a j (ExtSimplex.vertex 0) := by
          fin_cases j
          · exact Or.inl le_rfl
          · exact Or.inr le_rfl
        rcases hb with hb | hb
        · exact (h₂.trans hb).not_gt e
        · exact (hb.trans h₁).not_gt e'
  have hlo : (p.1.1.1 2).a 0 (ExtSimplex.vertex 0) < b₀ := (p.1.1.1 2).lt _ _
  have hhi : a₁ < (p.1.1.1 2).b (Fin.last _) (ExtSimplex.vertex 0) := (p.1.1.1 2).lt _ _
  let triple : IntSimplex 2 0 := IntSimplex.ofEnds
    ![(p.1.1.1 2).a 0 (ExtSimplex.vertex 0), c - 11 / 16 * κ, a₁]
    ![b₀, c - 9 / 16 * κ, (p.1.1.1 2).b (Fin.last _) (ExtSimplex.vertex 0)]
    (fun j => by fin_cases j <;> simp <;> linarith)
    (Fin.monotone_iff_le_succ.2 fun j => by fin_cases j <;> simp <;> linarith)
    (Fin.monotone_iff_le_succ.2 fun j => by fin_cases j <;> simp <;> linarith)
  let I₃ := Snake.ints (K := surfaceCutLevel) (p.1.1.1 0) (p.1.1.1 1) triple
  have hcut : P.IsCell (Fin.last 2) c σ {1} I₃ I₃ :=
    isCell_last (by simp) hbd hclosure
      (fun i j τ hτ y hy => by
        obtain rfl := Set.mem_singleton_iff.1 hτ
        fin_cases i <;> fin_cases j
        · exact Or.inl (hcuts 0 1 (by simp) y hy).1
        · exact Or.inr (hcuts 0 1 (by simp) y hy).2
        · exact Or.inl (hcuts 1 1 (by simp) y hy).1
        · exact Or.inr (hcuts 1 1 (by simp) y hy).2)
      fun j τ hτ y hy h₁ h₂ => by
        obtain rfl := Set.mem_singleton_iff.1 hτ
        obtain ⟨e, e'⟩ := hR' 1 (by simp) y
        rw [one_mul] at h₁ h₂ e e'
        fin_cases j
        · exact absurd (show c - P.height y ≤ b₀ from h₂) e.not_ge
        · change c - 11 / 16 * κ ≤ c - P.height y at h₁
          change c - P.height y ≤ c - 9 / 16 * κ at h₂
          obtain ⟨v, hv, hne⟩ := hs.exists_slope hy (by linarith) (by linarith)
          exact ⟨v, hv, by rwa [one_mul]⟩
        · exact absurd (show a₁ ≤ c - P.height y from h₁) e'.not_ge
  have hw₁ : ∀ s, ExtSimplex.stepTime (fun _ : Fin 1 => (1 : ℝ)) s ∈ ({1} : Set ℝ) :=
    fun s => ExtSimplex.stepTime_one s
  let X₂ : NUpleSimplicialSpace.{0} 1 := (((freeBoundaryBord 2).obj (1 : ℕ)).curry _⦋1⦌).curry _⦋1⦌
  let x : (X₂.curry _⦋2⦌).Obj := Push.cell hcut (fun _ : Fin 1 => 1) hw₁
  let band : IntSimplex 0 0 := IntSimplex.ofEnds ![c - 11 / 16 * κ] ![c - 9 / 16 * κ]
    (fun j => by fin_cases j; show c - 11 / 16 * κ < c - 9 / 16 * κ; linarith)
    (fun i j _ => by rw [Subsingleton.elim (α := Fin 1) i j])
    (fun i j _ => by rw [Subsingleton.elim (α := Fin 1) i j])
  have hI₁ : (fun i => (I₃ i).reindex (surfaceMiddleStep i).toOrderHom) =
      Snake.ints (K := loopIndex 2 (zeroIndex 1)) (p.1.1.1 0) (p.1.1.1 1) band := by
    funext i
    fin_cases i <;> refine Circle.int_ext fun j => ?_ <;> fin_cases j <;> exact ⟨rfl, rfl⟩
  have hmid : P.IsCell (Fin.last 2) c σ {1}
      (Snake.ints (K := loopIndex 2 (zeroIndex 1)) (p.1.1.1 0) (p.1.1.1 1) band)
      (Snake.ints (K := loopIndex 2 (zeroIndex 1)) (p.1.1.1 0) (p.1.1.1 1) band) :=
    hI₁ ▸ hcut.reindex fun i => (surfaceMiddleStep i).toOrderHom
  have hnear : ∀ i (t : ℝ), (t - (y₀.2 + L y₀.1) i) ^ 2 ≤ κ →
      (σ.I i).b 0 (ExtSimplex.vertex 0) < t ∧
        t < (σ.I i).a (Fin.last _) (ExtSimplex.vertex 0) := fun i t ht => by
    obtain ⟨e₁, e₂⟩ := hbetween y₀ hy₀ 1 (by simp) i
    obtain ⟨l₁, l₂⟩ := abs_le.1 (abs_le_of_sq_le_sq (ht.trans (hκμ.trans hμε))
      (show (0 : ℝ) ≤ ε / 4 by positivity))
    simp only [Pi.add_apply] at l₁ l₂
    rw [one_mul] at e₁ e₂
    constructor <;> linarith
  obtain ⟨S, hS⟩ := hs.exists_fan_cell_eq (m := c - 5 / 8 * κ) (c := c) (by ring)
    (fun a ha => by
      change c - 11 / 16 * κ ≤ a ∧ a ≤ c - 9 / 16 * κ at ha
      rw [abs_le]
      constructor <;> linarith [ha.1, ha.2])
    (fun t ht => ⟨(hJ' 0).1.trans_lt (hnear 0 t ht).1, (hnear 0 t ht).2.trans_eq (hJ' 0).2.symm⟩)
    (fun t ht => ⟨(hJ' 1).1.trans_lt (hnear 1 t ht).1, (hnear 1 t ht).2.trans_eq (hJ' 1).2.symm⟩)
    hmid hw₁
  obtain ⟨h, hh, b, hb, hli, J, hc, hpath, harc⟩ := FingerFan.exists_graphCell_isArcComposite S
  refine ⟨x, h, hh, b, hb, hli, J, hc, ?_, ?_, harc⟩
  · refine Eq.trans (congrArg SSet.π₀.mk ?_) ((π₀_mk_cell_eq hedge).symm.trans
      (congrArg SSet.π₀.mk (cell_zero_eq p hmem hedge _)))
    refine Eq.trans (Eq.trans ?_ (cell_reindex hcut _ hw₁
      fun i => (surfaceLongStep i).toOrderHom)) (cell_congr _ _ _ _ _ ?_)
    · rfl
    · rw [BdryChart.moving_one, BdryChart.moving_one]
      funext i
      fin_cases i <;> refine Circle.int_ext fun j => ?_ <;> fin_cases j <;> exact ⟨rfl, rfl⟩
  · let F := X₂.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op
    have hm : (X₂.map middleOfTwo.op).app (op ⦋0⦌) x =
        BdryChart.cell S.isCell_start fun _ : Fin 1 => 0 :=
      ((cell_reindex hcut _ hw₁ fun i => (surfaceMiddleStep i).toOrderHom).trans
        (cell_congr _ hmid _ _ _ (by rw [hI₁]))).trans hS
    have hmap : toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)) ≫ middleOfTwo =
        (consFunctor 0).map ((SimplexCategory.const ⦋0⦌ ⦋2⦌ 1, 𝟙 _) :
          ((⦋0⦌, zeroIndex 0) : SimplexCategory × _) ⟶ (⦋2⦌, zeroIndex 0)) := by
      funext i
      fin_cases i
      exact (congrArg (· ≫ SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
        (Subsingleton.elim (α := (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) _ (𝟙 _))).trans (Category.id_comp _)
    have hx : ((X₂.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op).app (op (zeroIndex 0))).app
        (op ⦋0⦌) x = F.app (op ⦋0⦌) ((X₂.map middleOfTwo.op).app (op ⦋0⦌) x) :=
      (congrArg (fun g : (_ ⟶ _) => (X₂.map g.op).app (op ⦋0⦌) x) hmap.symm).trans
        (congrArg (fun t => t.app (op ⦋0⦌) x)
          (X₂.map_comp middleOfTwo.op (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op))
    rw [hx, hm]
    exact (SSet.mapπ₀_mk F _).symm.trans
      ((congrArg (SSet.mapπ₀ F) hpath).trans (SSet.mapπ₀_mk F _))

end HigherFusion

end
