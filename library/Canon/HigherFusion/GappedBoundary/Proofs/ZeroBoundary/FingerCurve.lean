/-
A closed curve times the half-interval as a composite through an arc.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.ZeroBoundary.ArcComposite
import Canon.HigherFusion.GappedBoundary.Proofs.ZeroBoundary.FingerStrip
import Canon.Lemmas.HigherFusion.GappedBoundary.FingerCell
import Canon.Lemmas.HigherFusion.GappedBoundary.FingerCurve
import Canon.Lemmas.HigherFusion.GappedBoundary.FingerDisc
import Canon.Lemmas.FurtherNotions.HalfIntervalProduct.FreeBoundary

/-!
# A closed curve times the half-interval is a composite through an arc

Near a point of the curve the free boundary of the product is pushed into the direction `1` by a
small bump.  The pushed product is the long edge of two steps in that direction: below the bump it
is empty, and over a band inside the bump it is an arc with two free ends.

## Main results

* `HigherFusion.isArcComposite_of_curve`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherBord CobordismProgram Filter Topology

noncomputable section

namespace HigherFusion

open Push

/-- The interval of radius `ε` around `m`. -/
def bandInt (m : ℝ) {ε : ℝ} (hε : 0 < ε) : IntSimplex 0 0 :=
  IntSimplex.ofEnds ![m - ε] ![m + ε] (fun j => by fin_cases j; show m - ε < m + ε; linarith)
    (fun i j _ => by rw [Subsingleton.elim (α := Fin 1) i j])
    (fun i j _ => by rw [Subsingleton.elim (α := Fin 1) i j])

section

variable {r : ℕ} {σ : StrSimplex (EuclideanSpace ℝ (Fin 2))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 2))) r 2 2
      (fun i => (loopIndex 1 (zeroIndex 1) i).len) 0}
  {P : Push 2 r} {c : ℝ} {J₂ : IntSimplex 0 0}

/-- The product with the half-interval moves to the pushed one over a smaller interval in the
direction `2` through cells. -/
theorem isCell_edge (hη : ∀ y, P.shift y 1 = 0)
    (hclosed : ∀ y, atVertex y ∈ σ.M →
      (σ.I 0).b 0 (ExtSimplex.vertex 0) < y.2 0 ∧
        y.2 0 < (σ.I 0).a (Fin.last _) (ExtSimplex.vertex 0))
    (hbetween : ∀ y, atVertex y ∈ σ.M → ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      (σ.I 0).b 0 (ExtSimplex.vertex 0) < y.2 0 + τ * P.shift y 0 ∧
        y.2 0 + τ * P.shift y 0 < (σ.I 0).a (Fin.last _) (ExtSimplex.vertex 0))
    {μ : ℝ} (hR : ∀ y, |P.height y| ≤ μ)
    {J : ∀ i, IntSimplex (loopIndex 2 (zeroIndex 1) i).len 0}
    (h₀ : ∀ j : Fin 2, (J 0).b j (ExtSimplex.vertex 0) ≤ (σ.I 0).b 0 (ExtSimplex.vertex 0) ∨
      (σ.I 0).a (Fin.last _) (ExtSimplex.vertex 0) ≤ (J 0).a j (ExtSimplex.vertex 0))
    (h₁ : ∀ j : Fin 2, (J 1).b j (ExtSimplex.vertex 0) < c - μ ∨
      c + μ < (J 1).a j (ExtSimplex.vertex 0))
    (h₂ : (σ.I 1).a 0 (ExtSimplex.vertex 0) ≤ (J 2).a 0 (ExtSimplex.vertex 0) ∧
      (J 2).b 0 (ExtSimplex.vertex 0) ≤ (σ.I 1).b 0 (ExtSimplex.vertex 0))
    (h₂' : (σ.I 1).a 0 (ExtSimplex.vertex 0) ≤ J₂.a 0 (ExtSimplex.vertex 0) ∧
      J₂.b 0 (ExtSimplex.vertex 0) ≤ (σ.I 1).b 0 (ExtSimplex.vertex 0)) :
    P.IsCell (1 : Fin 3) c σ (Set.Icc 0 1) J (Snake.ints (J 0) (J 1) J₂) := by
  refine isCell_curve rfl hη rfl rfl hclosed hbetween subset_rfl ⟨μ, fun y _ => hR y⟩
    (fun τ _ j => ?_) (fun τ hτ => ?_) fun j τ hτ y _ a _ _ ha hb h0 => ?_
  · show (1 - τ) * (J 0).b j _ + τ * (J 0).b j _ ≤ _ ∨ _ ≤ (1 - τ) * (J 0).a j _ + τ * (J 0).a j _
    rw [← add_mul, ← add_mul, sub_add_cancel, one_mul, one_mul]
    exact h₀ j
  · exact ⟨(show _ ≤ (1 - τ) * (J 2).a 0 (ExtSimplex.vertex 0) +
        τ * J₂.a 0 (ExtSimplex.vertex 0) by
          nlinarith [mul_le_mul_of_nonneg_left h₂.1 (sub_nonneg.2 hτ.2),
            mul_le_mul_of_nonneg_left h₂'.1 hτ.1]),
      (show (1 - τ) * (J 2).b 0 (ExtSimplex.vertex 0) + τ * J₂.b 0 (ExtSimplex.vertex 0) ≤
          (σ.I 1).b 0 (ExtSimplex.vertex 0) by
          nlinarith [mul_le_mul_of_nonneg_left h₂.2 (sub_nonneg.2 hτ.2),
            mul_le_mul_of_nonneg_left h₂'.2 hτ.1])⟩
  · exfalso
    change (1 - τ) * (J 1).a j _ + τ * (J 1).a j _ ≤ a at ha
    change a ≤ (1 - τ) * (J 1).b j _ + τ * (J 1).b j _ at hb
    rw [← add_mul, sub_add_cancel, one_mul] at ha hb
    have hτR : |τ * P.height y| ≤ μ := by
      rw [abs_mul, abs_of_nonneg hτ.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hτ.2).trans (hR y)
    obtain ⟨e, e'⟩ := abs_le.1 hτR
    rcases h₁ j with h | h <;> linarith

/-- The pushed product cut in three steps in the direction `1` is a cell. -/
theorem isCell_triple (hη : ∀ y, P.shift y 1 = 0)
    (hclosed : ∀ y, atVertex y ∈ σ.M →
      (σ.I 0).b 0 (ExtSimplex.vertex 0) < y.2 0 ∧
        y.2 0 < (σ.I 0).a (Fin.last _) (ExtSimplex.vertex 0))
    (hbetween : ∀ y, atVertex y ∈ σ.M → ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      (σ.I 0).b 0 (ExtSimplex.vertex 0) < y.2 0 + τ * P.shift y 0 ∧
        y.2 0 + τ * P.shift y 0 < (σ.I 0).a (Fin.last _) (ExtSimplex.vertex 0))
    {μ : ℝ} (hR : ∀ y, |P.height y| ≤ μ) {P₀ : IntSimplex 1 0}
    (h₀ : ∀ j : Fin 2, P₀.b j (ExtSimplex.vertex 0) ≤ (σ.I 0).b 0 (ExtSimplex.vertex 0) ∨
      (σ.I 0).a (Fin.last _) (ExtSimplex.vertex 0) ≤ P₀.a j (ExtSimplex.vertex 0))
    (h₂ : (σ.I 1).a 0 (ExtSimplex.vertex 0) ≤ J₂.a 0 (ExtSimplex.vertex 0) ∧
      J₂.b 0 (ExtSimplex.vertex 0) ≤ (σ.I 1).b 0 (ExtSimplex.vertex 0))
    {P₁ : IntSimplex 2 0} (hlow : P₁.b 0 (ExtSimplex.vertex 0) < c - μ)
    (hhigh : c + μ < P₁.a 2 (ExtSimplex.vertex 0))
    (hband : ∀ y, atVertex y ∈ σ.M → J₂.a 0 (ExtSimplex.vertex 0) < y.2 1 →
      y.2 1 < J₂.b 0 (ExtSimplex.vertex 0) → P₁.a 1 (ExtSimplex.vertex 0) ≤ c - P.height y →
      c - P.height y ≤ P₁.b 1 (ExtSimplex.vertex 0) →
        ∃ v ∈ verticalSpace σ.M (atVertex y), v.2 1 = 0 ∧ fderiv ℝ P.height y v ≠ 0) :
    P.IsCell (1 : Fin 3) c σ {1} (Snake.ints (K := FingerDisc.cutLevel) P₀ P₁ J₂)
      (Snake.ints (K := FingerDisc.cutLevel) P₀ P₁ J₂) := by
  refine isCell_curve rfl hη rfl rfl hclosed
    (fun y hy τ hτ => hbetween y hy τ (by rw [Set.mem_singleton_iff.1 hτ]; simp)) (by simp)
    ⟨μ, fun y _ => hR y⟩ (fun τ _ j => ?_) (fun τ _ => ?_)
    fun j τ hτ y hy a h h' ha hb h0 => ?_
  · rw [BdryChart.intA_self, BdryChart.intB_self]
    exact h₀ j
  · rw [BdryChart.intA_self, BdryChart.intB_self]
    exact h₂
  obtain rfl := Set.mem_singleton_iff.1 hτ
  rw [BdryChart.intA_self] at h ha
  rw [BdryChart.intB_self] at h' hb
  rw [one_mul] at h0
  have hac : a = c - P.height y := by linarith
  obtain ⟨e, e'⟩ := abs_le.1 (hR y)
  fin_cases j
  · change a ≤ P₁.b 0 _ at hb
    exfalso
    linarith
  · obtain ⟨v, hv, hv₁, hv₂⟩ := hband y hy h h' (hac ▸ ha) (hac ▸ hb)
    exact ⟨v, hv, hv₁, by simpa using hv₂⟩
  · change P₁.a 2 _ ≤ a at ha
    exfalso
    linarith

end

/-- **A closed curve times the half-interval is a composite through an arc.** -/
theorem isArcComposite_of_curve
    {q : (((PBordFrGamma 2 2).obj (1 : ℕ)).obj (op (loopIndex 1 (zeroIndex 1)))) _⦋0⦌}
    {p : (((freeBoundaryBord 2).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 1)))) _⦋0⦌}
    (hq : IsClosedCell 1 q)
    (hp : IsTimesHalfInterval 1 (Fin.last 2) q p.1.1.1 (p.1.1.2 0)) :
    IsArcComposite p := by
  obtain ⟨r, hr⟩ := q.2.1
  obtain ⟨σ, hI, hG⟩ := hr 0
  obtain ⟨-, -, ⟨z₀, hz₀⟩, hcl⟩ := hq
  obtain ⟨-, -, hJ, c, hc₀, hc₁, hmem⟩ := FurtherNotions.HalfInterval.toColoured_iff.1 hp
  rw [← hG] at hz₀ hcl hmem
  rw [← hI] at hcl hJ
  have hclosed : ∀ y : (Fin r → ℝ) × (Fin 2 → ℝ), atVertex y ∈ σ.M →
      (σ.I 0).b 0 (ExtSimplex.vertex 0) < y.2 0 ∧
        y.2 0 < (σ.I 0).a (Fin.last _) (ExtSimplex.vertex 0) := fun y hy => by
    refine hcl (((atVertex y).toInf, 0), ⟨PUnit.unit, 0⟩)
      ((Fold.mem_graphInf_iff σ _).2 ⟨⟨_, hy⟩, rfl, ?_⟩) 0 Nat.zero_lt_one
    exact ((congrArg (extendZeroProd r 2) (Finset.sum_eq_zero fun i _ =>
      zero_smul ℝ _)).trans (map_zero _)).symm
  obtain ⟨⟨x₀, hx₀⟩, -, -⟩ := (Fold.mem_graphInf_iff σ _).1 hz₀
  set y₀ : (Fin r → ℝ) × (Fin 2 → ℝ) := (x₀.1, x₀.2.1)
  have hy₀ : atVertex y₀ ∈ σ.M := (atVertex_fst x₀).symm ▸ hx₀
  obtain ⟨P₀, hη, hbetween, hiso⟩ := exists_shift_curve σ rfl rfl rfl hclosed hy₀
  have hJ₀ : ∀ j : Fin 2, (p.1.1.1 0).b j (ExtSimplex.vertex 0) ≤
      (σ.I 0).b 0 (ExtSimplex.vertex 0) ∨
        (σ.I 0).a (Fin.last _) (ExtSimplex.vertex 0) ≤ (p.1.1.1 0).a j (ExtSimplex.vertex 0) :=
    Fin.forall_fin_two.2 ⟨Or.inl (hJ 0 (0 : Fin 2) (0 : Fin 2) rfl).2.le,
      Or.inr (hJ 0 (1 : Fin 2) (1 : Fin 2) rfl).1.ge⟩
  have hJ₂ : (σ.I 1).a 0 (ExtSimplex.vertex 0) ≤ (p.1.1.1 2).a 0 (ExtSimplex.vertex 0) ∧
      (p.1.1.1 2).b 0 (ExtSimplex.vertex 0) ≤ (σ.I 1).b 0 (ExtSimplex.vertex 0) :=
    ⟨(hJ 1 (0 : Fin 1) (0 : Fin 1) rfl).1.ge, (hJ 1 (0 : Fin 1) (0 : Fin 1) rfl).2.le⟩
  set b₀ := (p.1.1.1 1).b 0 (ExtSimplex.vertex 0)
  set a₁ := (p.1.1.1 1).a (Fin.last _) (ExtSimplex.vertex 0)
  obtain ⟨μ, hμ₀, hμb, hμa⟩ : ∃ μ, 0 < μ ∧ 2 * μ ≤ c - b₀ ∧ 2 * μ ≤ a₁ - c :=
    ⟨min (c - b₀) (a₁ - c) / 2, half_pos (lt_min (sub_pos.2 hc₀) (sub_pos.2 hc₁)),
      by linarith [min_le_left (c - b₀) (a₁ - c)], by linarith [min_le_right (c - b₀) (a₁ - c)]⟩
  obtain ⟨γ, R, κ, δ, hγ, hR, hκ, hδ, hRμ, hRκ, hback, hgraph⟩ :=
    P₀.exists_bump σ hy₀ hiso 1 hμ₀
  set z := y₀.2 + P₀.shift y₀ with hz
  let P : Push 2 r := { P₀ with height := R, contDiff_height := hR }
  have hκμ : κ ≤ μ := by
    obtain ⟨-, hS, hev, -⟩ := hgraph z (by simpa [sideSq] using hκ) fun i _ => by simpa using hδ
    exact le_of_bump (S := fun y => y.2 + P₀.shift y) hS hev hRμ
  obtain ⟨ρ, hρ, hρδ, hρI⟩ : ∃ ρ, 0 < ρ ∧ ρ < δ ∧
      (σ.I 1).a 0 (ExtSimplex.vertex 0) ≤ z 1 - ρ ∧
        z 1 + ρ ≤ (σ.I 1).b 0 (ExtSimplex.vertex 0) := by
    obtain ⟨h₁, h₂⟩ : (σ.I 1).a 0 (ExtSimplex.vertex 0) < z 1 ∧
        z 1 < (σ.I 1).b 0 (ExtSimplex.vertex 0) := by
      simp only [hz, Pi.add_apply, hη, add_zero]
      exact (σ.subset_box _ hy₀) 1
    have h := lt_min hδ (lt_min (sub_pos.2 h₁) (sub_pos.2 h₂))
    refine ⟨_, half_pos h, ?_, ?_, ?_⟩
    · linarith [min_le_left δ (min (z 1 - (σ.I 1).a 0 (ExtSimplex.vertex 0))
        ((σ.I 1).b 0 (ExtSimplex.vertex 0) - z 1))]
    · linarith [(min_le_right δ _).trans (min_le_left (z 1 - (σ.I 1).a 0 (ExtSimplex.vertex 0))
        ((σ.I 1).b 0 (ExtSimplex.vertex 0) - z 1))]
    · linarith [(min_le_right δ _).trans (min_le_right (z 1 - (σ.I 1).a 0 (ExtSimplex.vertex 0))
        ((σ.I 1).b 0 (ExtSimplex.vertex 0) - z 1))]
  let J₂ := bandInt (z 1) hρ
  have hlo : (p.1.1.1 1).a 0 (ExtSimplex.vertex 0) < b₀ := (p.1.1.1 1).lt _ _
  have hhi : a₁ < (p.1.1.1 1).b (Fin.last _) (ExtSimplex.vertex 0) := (p.1.1.1 1).lt _ _
  let triple : IntSimplex 2 0 := IntSimplex.ofEnds
    ![(p.1.1.1 1).a 0 (ExtSimplex.vertex 0), c - 11 / 16 * κ, a₁]
    ![b₀, c - 9 / 16 * κ, (p.1.1.1 1).b (Fin.last _) (ExtSimplex.vertex 0)]
    (fun j => by fin_cases j <;> simp <;> linarith)
    (Fin.monotone_iff_le_succ.2 fun j => by fin_cases j <;> simp <;> linarith)
    (Fin.monotone_iff_le_succ.2 fun j => by fin_cases j <;> simp <;> linarith)
  have hedge := isCell_edge (P := P) (c := c) (J₂ := J₂) hη hclosed hbetween hRμ hJ₀
    (Fin.forall_fin_two.2 ⟨Or.inl (show b₀ < c - μ by linarith),
      Or.inr (show c + μ < a₁ by linarith)⟩) hJ₂ hρI
  have hcut := isCell_triple (P := P) (c := c) (J₂ := J₂) (P₀ := p.1.1.1 0) (P₁ := triple)
    hη hclosed hbetween hRμ hJ₀ hρI (show b₀ < c - μ by linarith)
    (show c + μ < a₁ by linarith) fun y hy h₂ h₂' ha hb => by
      change c - 11 / 16 * κ ≤ c - R y at ha
      change c - R y ≤ c - 9 / 16 * κ at hb
      have hy' : ∀ i : Fin 2, 1 ≤ (i : ℕ) → |(y.2 + P₀.shift y) i - z i| < δ := fun i hi => by
        obtain rfl : i = 1 := Fin.ext (by omega)
        have e₁ : z 1 - ρ < y.2 1 := h₂
        have e₂ : y.2 1 < z 1 + ρ := h₂'
        simp only [Pi.add_apply, hη, add_zero]
        rw [abs_lt]
        constructor <;> linarith
      obtain ⟨hγy, hside⟩ := hback y hy hy' (by linarith)
      obtain ⟨-, -, hev, hV, -⟩ := hgraph _ hside hy'
      rw [hγy] at hev
      exact exists_mem_verticalSpace_height_ne_zero (P := P₀) hR hη hγy hev
        (by intro h; linarith) hV
  have hw₁ : ∀ s, ExtSimplex.stepTime (fun _ : Fin 1 => (1 : ℝ)) s ∈ ({1} : Set ℝ) :=
    fun s => ExtSimplex.stepTime_one s
  let cc : ((((freeBoundaryBord 2).obj (1 : ℕ)).curry _⦋1⦌).curry _⦋2⦌).Obj :=
    Push.cell hcut (fun _ : Fin 1 => 1) hw₁
  let g : Fin 3 → (arrowIndex 2 ⟶ FingerDisc.cutLevel) := fun j =>
    (consFunctor 2).map ((𝟙 _, stepVertex j) :
      ((⦋1⦌, zeroIndex 2) : SimplexCategory × _) ⟶ (⦋1⦌, (consFunctor 1).obj (⦋2⦌, zeroIndex 1)))
  let band := bandInt (c - 5 / 8 * κ) (show (0 : ℝ) < κ / 16 by linarith)
  have hI₁ : (fun i => (Snake.ints (K := FingerDisc.cutLevel) (p.1.1.1 0) triple J₂ i).reindex
      (g 1 i).toOrderHom) = Snake.ints (K := arrowIndex 2) (p.1.1.1 0) band J₂ := by
    funext i
    fin_cases i <;> refine Circle.int_ext fun j => ?_ <;> fin_cases j
    all_goals first
      | exact ⟨rfl, rfl⟩
      | exact ⟨show c - 11 / 16 * κ = c - 5 / 8 * κ - κ / 16 by ring,
          show c - 9 / 16 * κ = c - 5 / 8 * κ + κ / 16 by ring⟩
  obtain ⟨d, hd, hd'⟩ := exists_composite_strip (P := P) (outer := p.1.1.1 0) (J₁ := band)
    (J₂ := J₂) hκ hγ hback hgraph
    (fun a ha => by
      change c - 5 / 8 * κ - κ / 16 ≤ a ∧ a ≤ c - 5 / 8 * κ + κ / 16 at ha
      rw [abs_le]
      constructor <;> linarith [ha.1, ha.2])
    (fun v hv => by
      change z 1 - ρ ≤ v ∧ v ≤ z 1 + ρ at hv
      rw [abs_lt]
      constructor <;> linarith [hv.1, hv.2])
    (fun y hy => by
      obtain ⟨e, e'⟩ := hbetween y hy 1 (by simp)
      rw [one_mul] at e e'
      exact ⟨(hJ 0 (0 : Fin 2) (0 : Fin 2) rfl).2.trans_lt e,
        e'.trans_eq (hJ 0 (1 : Fin 2) (1 : Fin 2) rfl).1.symm⟩)
    (hI₁ ▸ hcut.reindex fun i => (g 1 i).toOrderHom) hw₁
  refine ⟨cc, d, ?_,
    ⟨(((freeBoundaryBord 2).map (SegalGamma.ofFun (m' := 0) ![0])).app
        (op (arrowIndex 2))).app (op ⦋0⦌) ((((freeBoundaryBord 2).obj (1 : ℕ)).map (g 0).op).app
          (op ⦋0⦌) cc), congrArg SSet.π₀.mk ?_⟩, ?_, hd'⟩
  · refine Eq.trans (congrArg SSet.π₀.mk ?_) ((π₀_mk_cell_eq hedge).symm.trans
      (congrArg SSet.π₀.mk (cell_zero_eq p hmem hedge _)))
    refine Eq.trans (Eq.trans ?_ (cell_reindex hcut _ hw₁
      fun i => (FingerDisc.longCut i).toOrderHom)) (cell_congr _ _ _ _ _ ?_)
    · rfl
    · rw [BdryChart.moving_one, BdryChart.moving_one]
      funext i
      fin_cases i <;> refine Circle.int_ext fun j => ?_ <;> fin_cases j <;> exact ⟨rfl, rfl⟩
  · refine Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun j => ?_)))
    refine Eq.trans (b := ∅) (Set.eq_empty_of_forall_notMem ?_)
      (Set.eq_empty_of_forall_notMem ?_).symm
    · rintro x ⟨⟨⟨-, y, a, hpt, -⟩, hx⟩, hbox⟩
      let I₃ := Snake.ints (K := FingerDisc.cutLevel) (p.1.1.1 0) triple J₂
      have h1' : x.1.1.2.1 1 < (BdryChart.moving I₃ I₃ (fun _ : Fin 1 => (1 : ℝ))
          1).b (0 : Fin 3) x.1.1.2.2 := (hbox 1).2
      have h1 : x.1.1.2.1 1 < b₀ := h1'.trans_eq ((BdryChart.moving_b I₃ I₃
        _ 1 (0 : Fin 3) _).trans (BdryChart.intB_self I₃ _ 1 (0 : Fin 3)))
      have h0 : 0 ≤ x.1.1.1 0 := hx
      rw [(congrArg Prod.fst hpt :)] at h0
      replace h1 := (congrFun (congrArg Prod.snd hpt :) 1).symm.trans_lt h1
      simp only [extendZeroProd, pos, ExtSimplex.stepTime_one, one_mul, one_smul, insertNth_one_eq,
        LinearMap.coe_mk, AddHom.coe_mk, extendZero, Fin.zero_eta,
        Fin.cons_zero, Matrix.cons_val_one, Matrix.cons_val_zero] at h0 h1
      have := hRκ (y.1.1, y.1.2.1)
      change 0 ≤ a - c + R (y.1.1, y.1.2.1) at h0
      linarith
    · intro x hx
      obtain ⟨β, -⟩ := Set.mem_iUnion.1 hx
      exact Fin.elim0 β
  · refine Eq.trans (congrArg SSet.π₀.mk ?_) hd.symm
    exact (cell_reindex hcut _ hw₁ fun i => (g 1 i).toOrderHom).trans
      (cell_congr _ _ _ _ _ (by rw [hI₁]))

end HigherFusion

end
