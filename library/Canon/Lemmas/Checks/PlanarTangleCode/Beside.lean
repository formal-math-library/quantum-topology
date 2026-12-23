/-
The code of two plane diagrams of tangles side by side.
-/
import Canon.Lemmas.Tangle.ElementaryDiagram
import Canon.Lemmas.Tangle.PlaneMove

/-!
# Codes side by side

If two raw codes are read off the plane diagrams of tangles of one height, the two codes side by
side are read off the diagram of the two tangles side by side.

## Main definition and result

* `Checks.PlanarTangleCode.beside`: a code with a second code to its right.
* `Checks.PlanarTangleCode.presents_beside`: it presents the tangles side by side.
-/

open Set TangleB Sum

namespace Checks.PlanarTangleCode

variable {a₁ b₁ a₂ b₂ k₁ l₁ k₂ l₂ : ℕ}

/-! ### The code -/

/-- The darts of two codes numbered together, those of the second after those of the first. -/
def besideDart (n₁ n₂ a₁ b₁ a₂ b₂ : ℕ) :
    ((Fin n₁ × ZMod 4) ⊕ (Fin a₁ ⊕ Fin b₁)) ⊕ ((Fin n₂ × ZMod 4) ⊕ (Fin a₂ ⊕ Fin b₂)) ≃
      (Fin (n₁ + n₂) × ZMod 4) ⊕ (Fin (a₁ + a₂) ⊕ Fin (b₁ + b₂)) :=
  (Equiv.sumSumSumComm _ _ _ _).trans
    (Equiv.sumCongr
      ((Equiv.sumProdDistrib _ _ _).symm.trans (Equiv.prodCongr finSumFinEquiv (Equiv.refl _)))
      ((Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)))

section Darts

variable {n₁ n₂ : ℕ}

/-- A dart at a crossing of the first code. -/
theorem besideDart_symm_castAdd (c : Fin n₁) (i : ZMod 4) :
    (besideDart n₁ n₂ a₁ b₁ a₂ b₂).symm (inl (c.castAdd n₂, i)) = inl (inl (c, i)) :=
  (Equiv.symm_apply_eq _).2 (by simp [besideDart])

/-- A dart at a crossing of the second code. -/
theorem besideDart_symm_natAdd (c : Fin n₂) (i : ZMod 4) :
    (besideDart n₁ n₂ a₁ b₁ a₂ b₂).symm (inl (c.natAdd n₁, i)) = inr (inl (c, i)) :=
  (Equiv.symm_apply_eq _).2 (by simp [besideDart])

/-- An end point of the first code on the bottom line. -/
theorem besideDart_symm_bot_castAdd (i : Fin a₁) :
    (besideDart n₁ n₂ a₁ b₁ a₂ b₂).symm (inr (inl (i.castAdd a₂))) = inl (inr (inl i)) :=
  (Equiv.symm_apply_eq _).2 (by simp [besideDart])

/-- An end point of the second code on the bottom line. -/
theorem besideDart_symm_bot_natAdd (i : Fin a₂) :
    (besideDart n₁ n₂ a₁ b₁ a₂ b₂).symm (inr (inl (i.natAdd a₁))) = inr (inr (inl i)) :=
  (Equiv.symm_apply_eq _).2 (by simp [besideDart])

/-- An end point of the first code on the top line. -/
theorem besideDart_symm_top_castAdd (i : Fin b₁) :
    (besideDart n₁ n₂ a₁ b₁ a₂ b₂).symm (inr (inr (i.castAdd b₂))) = inl (inr (inr i)) :=
  (Equiv.symm_apply_eq _).2 (by simp [besideDart])

/-- An end point of the second code on the top line. -/
theorem besideDart_symm_top_natAdd (i : Fin b₂) :
    (besideDart n₁ n₂ a₁ b₁ a₂ b₂).symm (inr (inr (i.natAdd b₁))) = inr (inr (inr i)) :=
  (Equiv.symm_apply_eq _).2 (by simp [besideDart])

end Darts

/-- The code `P₁` with the code `P₂` to its right. -/
def beside (P₁ : RawPD a₁ b₁) (P₂ : RawPD a₂ b₂) : RawPD (a₁ + a₂) (b₁ + b₂) where
  numCrossings := P₁.numCrossings + P₂.numCrossings
  edge d := besideDart _ _ a₁ b₁ a₂ b₂ (Sum.map P₁.edge P₂.edge ((besideDart _ _ _ _ _ _).symm d))
  edge_edge d := by
    rw [Equiv.symm_apply_apply, ← Equiv.eq_symm_apply]
    rcases (besideDart _ _ a₁ b₁ a₂ b₂).symm d with w | w
    · exact congrArg inl (P₁.edge_edge w)
    · exact congrArg inr (P₂.edge_edge w)
  edge_ne d := by
    rw [Ne, ← Equiv.eq_symm_apply]
    rcases (besideDart _ _ a₁ b₁ a₂ b₂).symm d with w | w
    · exact fun h => P₁.edge_ne w (inl_injective h)
    · exact fun h => P₂.edge_ne w (inr_injective h)
  oddOver := Fin.append P₁.oddOver P₂.oddOver
  loops := P₁.loops + P₂.loops

variable {P₁ : RawPD a₁ b₁} {P₂ : RawPD a₂ b₂} {o₁ : P₁.Orientation} {o₂ : P₂.Orientation}

/-- The place of a dart of two codes side by side in one of the two codes. -/
def besidePlace (P₁ : RawPD a₁ b₁) (P₂ : RawPD a₂ b₂) (d : (beside P₁ P₂).Dart) :
    P₁.Dart ⊕ P₂.Dart :=
  (besideDart P₁.numCrossings P₂.numCrossings a₁ b₁ a₂ b₂).symm d

/-- The arcs of two codes side by side are those of the two codes. -/
theorem besidePlace_edge (d : (beside P₁ P₂).Dart) :
    besidePlace P₁ P₂ ((beside P₁ P₂).edge d) = Sum.map P₁.edge P₂.edge (besidePlace P₁ P₂ d) :=
  Equiv.symm_apply_apply _ _

/-- Directions on two codes give directions on the two codes side by side. -/
def besideOrientation (o₁ : P₁.Orientation) (o₂ : P₂.Orientation) :
    (beside P₁ P₂).Orientation where
  out d := Sum.elim o₁.out o₂.out (besidePlace P₁ P₂ d)
  out_edge d := by
    rw [besidePlace_edge]
    rcases besidePlace P₁ P₂ d with w | w
    · exact o₁.out_edge w
    · exact o₂.out_edge w
  out_opp := by
    rintro ⟨c, i⟩
    induction c using Fin.addCases with
    | left c =>
      exact (congrArg (Sum.elim o₁.out o₂.out) (besideDart_symm_castAdd c (i + 2))).trans
        ((o₁.out_opp (c, i)).trans
          (congrArg (fun w => !Sum.elim o₁.out o₂.out w) (besideDart_symm_castAdd c i).symm))
    | right c =>
      exact (congrArg (Sum.elim o₁.out o₂.out) (besideDart_symm_natAdd c (i + 2))).trans
        ((o₂.out_opp (c, i)).trans
          (congrArg (fun w => !Sum.elim o₁.out o₂.out w) (besideDart_symm_natAdd c i).symm))
  loopDir := Fin.append o₁.loopDir o₂.loopDir

/-! ### The tangles -/

section Tensor

variable (T₁ : TangleB k₁ l₁) (T₂ : TangleB k₂ l₂) (h : T₁.height = T₂.height)

/-- The components of the left tangle. -/
theorem curve_tensor_left (x : Fin k₁ ⊕ Fin l₁) :
    (tensor T₁ T₂ h).curve (Sum.map (Fin.castAdd k₂) (Fin.castAdd l₂) x) = T₁.curve x := by
  rcases x with i | j
  · exact tensor_arc_castAdd T₁ T₂ h i
  · exact tensor_circle_castAdd T₁ T₂ h j

/-- The components of the right tangle. -/
theorem curve_tensor_right (x : Fin k₂ ⊕ Fin l₂) :
    (tensor T₁ T₂ h).curve (Sum.map (Fin.natAdd k₁) (Fin.natAdd l₁) x) =
      fun t => T₂.curve x t + (T₁.width, 0, 0) := by
  rcases x with i | j
  · exact tensor_arc_natAdd T₁ T₂ h i
  · exact tensor_circle_natAdd T₁ T₂ h j

/-- The points of a tangle lie over the inside of the width of its box. -/
theorem fst_mem_of_mem_carrier {k l : ℕ} (T : TangleB k l) {p : ℝ × ℝ × ℝ} (hp : p ∈ T.carrier) :
    0 < p.1 ∧ p.1 < T.width := by
  rcases hp with hp | hp
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
    exact T.arc_fst_mem_Ioo i ht
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
    exact T.circle_fst_mem_Ioo j t

/-- So do the crossings. -/
theorem fst_mem_of_mem_crossings {k l : ℕ} (T : TangleB k l) {c : ℝ × ℝ} (hc : c ∈ T.crossings) :
    0 < c.1 ∧ c.1 < T.width := by
  obtain ⟨p, hp, rfl⟩ := T.crossings_subset_image_proj hc
  exact fst_mem_of_mem_carrier T hp

/-- A point of the left tangle lies at a crossing if it does so in this tangle. -/
theorem proj_mem_crossings_left {p : ℝ × ℝ × ℝ} (hp : p ∈ T₁.carrier) :
    proj p ∈ (tensor T₁ T₂ h).crossings ↔ proj p ∈ T₁.crossings := by
  rw [(isTensor_tensor T₁ T₂ h).crossings_eq]
  refine ⟨fun hc => hc.resolve_right ?_, Or.inl⟩
  rintro ⟨c, hc, e⟩
  have h1 := (fst_mem_of_mem_carrier T₁ hp).2
  have h2 := (fst_mem_of_mem_crossings T₂ hc).1
  have h3 : c.1 + T₁.width = p.1 := congrArg Prod.fst e
  linarith

/-- A point of the right tangle lies at a crossing if it does so in this tangle. -/
theorem proj_mem_crossings_right {p : ℝ × ℝ × ℝ} (hp : p ∈ T₂.carrier) :
    proj (p + (T₁.width, 0, 0)) ∈ (tensor T₁ T₂ h).crossings ↔ proj p ∈ T₂.crossings := by
  rw [(isTensor_tensor T₁ T₂ h).crossings_eq, proj_add_width]
  refine ⟨fun hc => ?_, fun hc => Or.inr ⟨_, hc, rfl⟩⟩
  rcases hc with hc | ⟨c, hc, e⟩
  · have h1 := (fst_mem_of_mem_carrier T₂ hp).1
    have h2 : p.1 + T₁.width < T₁.width := (fst_mem_of_mem_crossings T₁ hc).2
    linarith
  · rwa [← add_right_cancel e]

end Tensor

/-! ### The diagram -/

/-- The darts of a crossing of the left code. -/
theorem besidePlace_left (c : P₁.Crossing) (i : ZMod 4) :
    besidePlace P₁ P₂ (inl (c.castAdd P₂.numCrossings, i)) = inl (inl (c, i)) :=
  besideDart_symm_castAdd c i

/-- The darts of a crossing of the right code. -/
theorem besidePlace_right (c : P₂.Crossing) (i : ZMod 4) :
    besidePlace P₁ P₂ (inl (c.natAdd P₁.numCrossings, i)) = inr (inl (c, i)) :=
  besideDart_symm_natAdd c i

/-- The left end points on the bottom line. -/
theorem besidePlace_bot_left (i : Fin a₁) :
    besidePlace P₁ P₂ (inr (inl (i.castAdd a₂))) = inl (inr (inl i)) :=
  besideDart_symm_bot_castAdd i

/-- The right end points on the bottom line. -/
theorem besidePlace_bot_right (i : Fin a₂) :
    besidePlace P₁ P₂ (inr (inl (i.natAdd a₁))) = inr (inr (inl i)) :=
  besideDart_symm_bot_natAdd i

/-- The left end points on the top line. -/
theorem besidePlace_top_left (i : Fin b₁) :
    besidePlace P₁ P₂ (inr (inr (i.castAdd b₂))) = inl (inr (inr i)) :=
  besideDart_symm_top_castAdd i

/-- The right end points on the top line. -/
theorem besidePlace_top_right (i : Fin b₂) :
    besidePlace P₁ P₂ (inr (inr (i.natAdd b₁))) = inr (inr (inr i)) :=
  besideDart_symm_top_natAdd i

/-- The end points of the left tangle. -/
theorem endPoint_tensor_left (T₁ : TangleB k₁ l₁) (T₂ : TangleB k₂ l₂) (h : T₁.height = T₂.height)
    (e : Fin k₁ × Bool) :
    (tensor T₁ T₂ h).endPoint (e.1.castAdd k₂, e.2) = T₁.endPoint e :=
  congrFun (tensor_arc_castAdd T₁ T₂ h e.1) _

/-- The end points of the right tangle. -/
theorem endPoint_tensor_right (T₁ : TangleB k₁ l₁) (T₂ : TangleB k₂ l₂)
    (h : T₁.height = T₂.height) (e : Fin k₂ × Bool) :
    (tensor T₁ T₂ h).endPoint (e.1.natAdd k₁, e.2) = T₂.endPoint e + (T₁.width, 0, 0) :=
  congrFun (tensor_arc_natAdd T₁ T₂ h e.1) _

/-- A component with a new number has the same kind. -/
theorem sameParam_map {k l k' l' : ℕ} (f : Fin k → Fin k') (g : Fin l → Fin l')
    (x : Fin k ⊕ Fin l) (s t : ℝ) : SameParam (Sum.map f g x) s t ↔ SameParam x s t := by
  cases x <;> exact Iff.rfl

/-- A function on `Fin (m + n)` is strictly increasing if it is so on both parts and smaller on
the first one. -/
theorem strictMono_fin_add {m n : ℕ} {f : Fin (m + n) → ℝ}
    (h₁ : StrictMono fun i : Fin m => f (i.castAdd n))
    (h₂ : StrictMono fun i : Fin n => f (i.natAdd m))
    (h : ∀ i j, f (Fin.castAdd n i) < f (Fin.natAdd m j)) : StrictMono f := by
  intro i j hij
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j => exact h₁ (show i < j from hij)
    | right j => exact h i j
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      have h3 : m + (i : ℕ) < j := hij
      omega
    | right j =>
      have h3 : m + (i : ℕ) < m + j := hij
      exact h₂ (show (i : ℕ) < j by omega)

/-- **Codes side by side present tangles side by side.** -/
theorem presents_beside {T₁ : TangleB k₁ l₁} {T₂ : TangleB k₂ l₂} (h₁ : P₁.Presents o₁ T₁)
    (h₂ : P₂.Presents o₂ T₂) (h : T₁.height = T₂.height) :
    (beside P₁ P₂).Presents (besideOrientation o₁ o₂) (tensor T₁ T₂ h) := by
  obtain ⟨g₁, comp₁, par₁, m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈, m₉, m₁₀, m₁₁, m₁₂, m₁₃, m₁₄⟩ := h₁
  obtain ⟨g₂, comp₂, par₂, r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈, r₉, r₁₀, r₁₁, r₁₂, r₁₃, r₁₄⟩ := h₂
  let C : P₁.Dart ⊕ P₂.Dart → Fin (k₁ + k₂) ⊕ Fin (l₁ + l₂) :=
    Sum.elim (fun w => Sum.map (Fin.castAdd k₂) (Fin.castAdd l₂) (comp₁ w))
      fun w => Sum.map (Fin.natAdd k₁) (Fin.natAdd l₁) (comp₂ w)
  let p : P₁.Dart ⊕ P₂.Dart → ℝ := Sum.elim par₁ par₂
  let T := tensor T₁ T₂ h
  have hcl : ∀ w : P₁.Dart, T.curve (C (inl w)) = T₁.curve (comp₁ w) :=
    fun w => curve_tensor_left T₁ T₂ h _
  have hcr : ∀ w : P₂.Dart, T.curve (C (inr w)) =
      fun t => T₂.curve (comp₂ w) t + (T₁.width, 0, 0) := fun w => curve_tensor_right T₁ T₂ h _
  have hder : ∀ (w : P₂.Dart) (s : ℝ), deriv (T.curve (C (inr w))) s =
      deriv (T₂.curve (comp₂ w)) s := fun w s => by rw [hcr, deriv_add_const]
  have hmem₁ : ∀ w, T₁.curve (comp₁ w) (par₁ w) ∈ T₁.carrier :=
    fun w => T₁.curve_mem_carrier _ fun _ _ => m₂ w
  have hmem₂ : ∀ w, T₂.curve (comp₂ w) (par₂ w) ∈ T₂.carrier :=
    fun w => T₂.curve_mem_carrier _ fun _ _ => r₂ w
  -- the end points on one face
  have face : ∀ {m n : ℕ} (q₁ : Fin m → P₁.Dart) (q₂ : Fin n → P₂.Dart)
      (q : Fin (m + n) → (beside P₁ P₂).Dart)
      (_ : ∀ i, besidePlace P₁ P₂ (q (Fin.castAdd n i)) = inl (q₁ i))
      (_ : ∀ i, besidePlace P₁ P₂ (q (Fin.natAdd m i)) = inr (q₂ i)) (z : ℝ)
      (_ : ∀ i, ∃ e : Fin k₁ × Bool, comp₁ (q₁ i) = inl e.1 ∧
        par₁ (q₁ i) = (if e.2 then 1 else 0) ∧ o₁.out (q₁ i) = !e.2 ∧ (T₁.endPoint e).2.2 = z)
      (_ : StrictMono fun i => (T₁.curve (comp₁ (q₁ i)) (par₁ (q₁ i))).1)
      (_ : ∀ e, (T₁.endPoint e).2.2 = z →
        ∃ i, T₁.curve (comp₁ (q₁ i)) (par₁ (q₁ i)) = T₁.endPoint e)
      (_ : ∀ i, ∃ e : Fin k₂ × Bool, comp₂ (q₂ i) = inl e.1 ∧
        par₂ (q₂ i) = (if e.2 then 1 else 0) ∧ o₂.out (q₂ i) = !e.2 ∧ (T₂.endPoint e).2.2 = z)
      (_ : StrictMono fun i => (T₂.curve (comp₂ (q₂ i)) (par₂ (q₂ i))).1)
      (_ : ∀ e, (T₂.endPoint e).2.2 = z →
        ∃ i, T₂.curve (comp₂ (q₂ i)) (par₂ (q₂ i)) = T₂.endPoint e),
      (∀ i, ∃ e : Fin (k₁ + k₂) × Bool, C (besidePlace P₁ P₂ (q i)) = inl e.1 ∧
        p (besidePlace P₁ P₂ (q i)) = (if e.2 then 1 else 0) ∧
        (besideOrientation o₁ o₂).out (q i) = !e.2 ∧ (T.endPoint e).2.2 = z) ∧
      (StrictMono fun i =>
        (T.curve (C (besidePlace P₁ P₂ (q i))) (p (besidePlace P₁ P₂ (q i)))).1) ∧
      ∀ e, (T.endPoint e).2.2 = z →
        ∃ i, T.curve (C (besidePlace P₁ P₂ (q i))) (p (besidePlace P₁ P₂ (q i))) =
          T.endPoint e := by
    intro m n q₁ q₂ q hq₁ hq₂ z A₁ B₁ E₁ A₂ B₂ E₂
    refine ⟨fun i => ?_, strictMono_fin_add ?_ ?_ fun i j => ?_, ?_⟩
    · show ∃ e : Fin (k₁ + k₂) × Bool, _ ∧ _ ∧
        Sum.elim o₁.out o₂.out (besidePlace P₁ P₂ (q i)) = !e.2 ∧ _
      induction i using Fin.addCases with
      | left i =>
        obtain ⟨e, h1, h2, h3, h4⟩ := A₁ i
        refine ⟨(e.1.castAdd k₂, e.2), ?_, ?_, ?_, ?_⟩
        · rw [hq₁]
          exact congrArg (Sum.map _ _) h1
        · rw [hq₁]
          exact h2
        · rw [hq₁]
          exact h3
        · rw [← h4]
          exact congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (endPoint_tensor_left T₁ T₂ h e)
      | right i =>
        obtain ⟨e, h1, h2, h3, h4⟩ := A₂ i
        refine ⟨(e.1.natAdd k₁, e.2), ?_, ?_, ?_, ?_⟩
        · rw [hq₂]
          exact congrArg (Sum.map _ _) h1
        · rw [hq₂]
          exact h2
        · rw [hq₂]
          exact h3
        · rw [← h4]
          exact (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (endPoint_tensor_right T₁ T₂ h e)).trans
            (add_zero _)
    · simp only [hq₁, hcl]
      exact B₁
    · simp only [hq₂, hcr]
      exact fun i j hij => add_lt_add_left (B₂ hij) _
    · simp only [hq₁, hq₂, hcl, hcr]
      have s := (fst_mem_of_mem_carrier T₁ (hmem₁ (q₁ i))).2
      have s' := (fst_mem_of_mem_carrier T₂ (hmem₂ (q₂ j))).1
      exact s.trans_le (le_add_of_nonneg_left s'.le)
    · rintro ⟨i, s⟩ hi
      induction i using Fin.addCases with
      | left i =>
        obtain ⟨j, hj⟩ := E₁ (i, s) (by
          rw [← hi]
          exact (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2)
            (endPoint_tensor_left T₁ T₂ h (i, s))).symm)
        refine ⟨j.castAdd n, ?_⟩
        rw [hq₁, hcl]
        exact hj.trans (endPoint_tensor_left T₁ T₂ h (i, s)).symm
      | right i =>
        obtain ⟨j, hj⟩ := E₂ (i, s) (by
          rw [← hi]
          exact ((congrArg (fun p : ℝ × ℝ × ℝ => p.2.2)
            (endPoint_tensor_right T₁ T₂ h (i, s))).trans (add_zero _)).symm)
        refine ⟨j.natAdd m, ?_⟩
        rw [hq₂, hcr]
        exact (congrArg (· + (T₁.width, 0, 0)) hj).trans
          (endPoint_tensor_right T₁ T₂ h (i, s)).symm
  refine ⟨(isTensor_tensor T₁ T₂ h).hasGenericProjection g₁ g₂,
    fun d => C (besidePlace P₁ P₂ d), fun d => p (besidePlace P₁ P₂ d),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨c, i⟩
    induction c using Fin.addCases with
    | left c =>
      show C (besidePlace P₁ P₂ (inl (c.castAdd _, i + 2))) = _ ∧
        p (besidePlace P₁ P₂ (inl (c.castAdd _, i + 2))) = _
      simp only [besidePlace_left]
      exact ⟨congrArg (Sum.map _ _) (m₁ (c, i)).1, (m₁ (c, i)).2⟩
    | right c =>
      show C (besidePlace P₁ P₂ (inl (c.natAdd _, i + 2))) = _ ∧
        p (besidePlace P₁ P₂ (inl (c.natAdd _, i + 2))) = _
      simp only [besidePlace_right]
      exact ⟨congrArg (Sum.map _ _) (r₁ (c, i)).1, (r₁ (c, i)).2⟩
  · intro d
    show p (besidePlace P₁ P₂ d) ∈ _
    rcases besidePlace P₁ P₂ d with w | w
    exacts [m₂ w, r₂ w]
  · intro c
    induction c using Fin.addCases with
    | left c =>
      simp only [besidePlace_left]
      rw [hcl, hcl]
      exact m₃ c
    | right c =>
      simp only [besidePlace_right]
      rw [hcr, hcr]
      refine ⟨fun e => (r₃ c).1 (add_right_cancel e), ?_⟩
      rw [proj_add_width, proj_add_width]
      exact congrArg (· + _) (r₃ c).2
  · intro c
    induction c using Fin.addCases with
    | left c =>
      simp only [besidePlace_left]
      rw [hcl, hcl]
      show Fin.append P₁.oddOver P₂.oddOver (c.castAdd _) = true ↔ _
      rw [Fin.append_left]
      exact m₄ c
    | right c =>
      simp only [besidePlace_right]
      rw [hcr, hcr]
      show Fin.append P₁.oddOver P₂.oddOver (c.natAdd _) = true ↔ _
      rw [Fin.append_right, r₄ c]
      simp [InFront, proj, p]
  · intro c
    show Sum.elim o₁.out o₂.out (besidePlace P₁ P₂ _) =
      Sum.elim o₁.out o₂.out (besidePlace P₁ P₂ _) ↔ _
    induction c using Fin.addCases with
    | left c =>
      simp only [besidePlace_left]
      rw [hcl, hcl]
      exact m₅ c
    | right c =>
      simp only [besidePlace_right]
      rw [hder, hder]
      exact r₅ c
  · rw [(isTensor_tensor T₁ T₂ h).crossings_eq]
    have hfl : ∀ c : P₁.Crossing, proj (T.curve (C (besidePlace P₁ P₂ (inl (c.castAdd _, 0))))
        (p (besidePlace P₁ P₂ (inl (c.castAdd _, 0))))) =
        proj (T₁.curve (comp₁ (inl (c, 0))) (par₁ (inl (c, 0)))) := fun c => by
      simp only [besidePlace_left]
      exact congrArg (fun γ => proj (γ (par₁ (inl (c, 0))))) (hcl _)
    have hfr : ∀ c : P₂.Crossing, proj (T.curve (C (besidePlace P₁ P₂ (inl (c.natAdd _, 0))))
        (p (besidePlace P₁ P₂ (inl (c.natAdd _, 0))))) =
        proj (T₂.curve (comp₂ (inl (c, 0))) (par₂ (inl (c, 0)))) + (T₁.width, 0) := fun c => by
      simp only [besidePlace_right]
      exact (congrArg (fun γ => proj (γ (par₂ (inl (c, 0))))) (hcr _)).trans (proj_add_width _ _)
    have key : ∀ (c : P₁.Crossing) (c' : P₂.Crossing),
        proj (T₁.curve (comp₁ (inl (c, 0))) (par₁ (inl (c, 0)))) ≠
          proj (T₂.curve (comp₂ (inl (c', 0))) (par₂ (inl (c', 0)))) + (T₁.width, 0) := by
      intro c c' e
      have s := (fst_mem_of_mem_carrier T₁ (hmem₁ (inl (c, 0)))).2
      have s' := (fst_mem_of_mem_carrier T₂ (hmem₂ (inl (c', 0)))).1
      exact (s.trans_le (le_add_of_nonneg_left s'.le)).ne (congrArg Prod.fst e)
    refine ⟨fun c _ => ?_, fun c _ c' _ e => ?_, ?_⟩
    · induction c using Fin.addCases with
      | left c =>
        exact Or.inl ((congrArg (· ∈ T₁.crossings) (hfl c)).mpr (m₆.mapsTo (mem_univ c)))
      | right c => exact Or.inr ⟨_, r₆.mapsTo (mem_univ c), (hfr c).symm⟩
    · induction c using Fin.addCases with
      | left c =>
        induction c' using Fin.addCases with
        | left c' =>
          exact congrArg _ (m₆.injOn (mem_univ c) (mem_univ c') ((hfl c).symm.trans
            (e.trans (hfl c'))))
        | right c' => exact absurd ((hfl c).symm.trans (e.trans (hfr c'))) (key c c')
      | right c =>
        induction c' using Fin.addCases with
        | left c' => exact absurd ((hfl c').symm.trans (e.symm.trans (hfr c))) (key c' c)
        | right c' =>
          exact congrArg _ (r₆.injOn (mem_univ c) (mem_univ c') (add_right_cancel
            ((hfr c).symm.trans (e.trans (hfr c')))))
    · rintro x (hx | ⟨x, hx, rfl⟩)
      · obtain ⟨c, -, rfl⟩ := m₆.surjOn hx
        exact ⟨c.castAdd _, mem_univ _, hfl c⟩
      · obtain ⟨c, -, rfl⟩ := r₆.surjOn hx
        exact ⟨c.natAdd _, mem_univ _, hfr c⟩
  · exact (face (fun i => inr (inl i)) (fun i => inr (inl i)) (fun i => inr (inl i))
      besidePlace_bot_left besidePlace_bot_right 0 m₇ m₈ m₉ r₇ r₈ r₉).1
  · exact (face (fun i => inr (inl i)) (fun i => inr (inl i)) (fun i => inr (inl i))
      besidePlace_bot_left besidePlace_bot_right 0 m₇ m₈ m₉ r₇ r₈ r₉).2.1
  · exact (face (fun i => inr (inl i)) (fun i => inr (inl i)) (fun i => inr (inl i))
      besidePlace_bot_left besidePlace_bot_right 0 m₇ m₈ m₉ r₇ r₈ r₉).2.2
  · exact (face (fun i => inr (inr i)) (fun i => inr (inr i)) (fun i => inr (inr i))
      besidePlace_top_left besidePlace_top_right T₁.height m₁₀ m₁₁ m₁₂
      (h ▸ r₁₀) r₁₁ (h ▸ r₁₂)).1
  · exact (face (fun i => inr (inr i)) (fun i => inr (inr i)) (fun i => inr (inr i))
      besidePlace_top_left besidePlace_top_right T₁.height m₁₀ m₁₁ m₁₂
      (h ▸ r₁₀) r₁₁ (h ▸ r₁₂)).2.1
  · exact (face (fun i => inr (inr i)) (fun i => inr (inr i)) (fun i => inr (inr i))
      besidePlace_top_left besidePlace_top_right T₁.height m₁₀ m₁₁ m₁₂
      (h ▸ r₁₀) r₁₁ (h ▸ r₁₂)).2.2
  · intro d hd
    simp only [besidePlace_edge]
    have hd' : Sum.elim o₁.out o₂.out (besidePlace P₁ P₂ d) = true := hd
    revert hd'
    rcases besidePlace P₁ P₂ d with w | w
    · intro hw
      obtain ⟨δ, hδ, e1, e2, e3⟩ := m₁₃ w hw
      refine ⟨δ, hδ, congrArg (Sum.map _ _) e1, (sameParam_map _ _ _ _ _).2 e2, fun θ hθ => ?_⟩
      rw [hcl, proj_mem_crossings_left]
      · exact e3 θ hθ
      · refine T₁.curve_mem_carrier _ fun i hi => ?_
        rw [hi] at e2
        have e2' : par₁ (P₁.edge w) = par₁ w + δ := e2
        exact ⟨add_nonneg (m₂ w).1 hθ.1.le,
          ((add_le_add_right hθ.2.le _).trans e2'.ge).trans (m₂ (P₁.edge w)).2⟩
    · intro hw
      obtain ⟨δ, hδ, e1, e2, e3⟩ := r₁₃ w hw
      refine ⟨δ, hδ, congrArg (Sum.map _ _) e1, (sameParam_map _ _ _ _ _).2 e2, fun θ hθ => ?_⟩
      rw [hcr, proj_mem_crossings_right]
      · exact e3 θ hθ
      · refine T₂.curve_mem_carrier _ fun i hi => ?_
        rw [hi] at e2
        have e2' : par₂ (P₂.edge w) = par₂ w + δ := e2
        exact ⟨add_nonneg (r₂ w).1 hθ.1.le,
          ((add_le_add_right hθ.2.le _).trans e2'.ge).trans (r₂ (P₂.edge w)).2⟩
  · show P₁.loops + P₂.loops = _
    rw [m₁₄, r₁₄, ← Nat.card_sum]
    refine Nat.card_congr ((Equiv.sumCongr (Equiv.subtypeEquivRight fun j => ?_)
      (Equiv.subtypeEquivRight fun j => ?_)).trans (Equiv.subtypeSum.symm.trans
        (finSumFinEquiv.subtypeEquiv fun _ => Iff.rfl)))
    · refine forall_congr' fun t => (not_congr (Iff.trans (iff_of_eq (congrArg
        (fun q => proj q ∈ T.crossings) (congrFun (tensor_circle_castAdd T₁ T₂ h j) t)))
        (proj_mem_crossings_left T₁ T₂ h (Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩))))).symm
    · refine forall_congr' fun t => (not_congr (Iff.trans (iff_of_eq (congrArg
        (fun q => proj q ∈ T.crossings) (congrFun (tensor_circle_natAdd T₁ T₂ h j) t)))
        (proj_mem_crossings_right T₁ T₂ h (Or.inr (mem_iUnion.2 ⟨j, t, rfl⟩))))).symm

end Checks.PlanarTangleCode
