import Canon.HigherCat.HomotopyPullback.Sanity
import Canon.HigherCat.SegalSpace
import Canon.Lemmas.HigherCat.SegalPasting

/-!
# Covers of simplices in a Segal space

Homotopy pullback squares paste and cancel. For a Segal space this turns the Segal squares into
two kinds of covers of a simplex by two faces along a common face: two overlapping intervals,
and the face opposite to an inner vertex with the triangle on that vertex and its neighbours.

## Main results

* `HigherCat.IsHomotopyPullback.paste_iff`
* `HigherCat.IsSegalSpace.isHomotopyPullback_overlap`,
  `HigherCat.IsSegalSpace.isHomotopyPullback_insert`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace HigherCat

/-- Pasting and cancellation: beside a homotopy pullback square a square is a homotopy pullback
square exactly when the composite square is one. -/
theorem IsHomotopyPullback.paste_iff {W X Y B R Z : SSet.{u}} [SSet.KanComplex X]
    [SSet.KanComplex Y] [SSet.KanComplex B] [SSet.KanComplex R] [SSet.KanComplex Z]
    {a : W ⟶ X} {t : W ⟶ Y} {f : X ⟶ B} {yB : Y ⟶ B} {yR : Y ⟶ R} {h : B ⟶ Z} {k : R ⟶ Z}
    (hY : IsHomotopyPullback yB yR h k) (w : a ≫ f = t ≫ yB) :
    IsHomotopyPullback a (t ≫ yR) (f ≫ h) k ↔ IsHomotopyPullback a t f yB := by
  have w' : a ≫ f ≫ h = (t ≫ yR) ≫ k := by rw [reassoc_of% w, hY.w, Category.assoc]
  have := kanComplex_hoPullback h k
  have := kanComplex_hoPullback f (𝟙 B)
  have hT := isWeakEquivalence_hoPullback_map (α := 𝟙 X) (β := hoPullback.lift hY.w)
    (isWeakEquivalence_id X) hY.isWeakEquivalence_lift (f' := f) (g' := yB) (f := f)
    (g := hoPullback.fst h k ≫ 𝟙 B) (by simp) (by simp)
  let s : X ⟶ hoPullback f (𝟙 B) := hoPullback.lift (a := 𝟙 X) (b := f) (by simp)
  have hU := isWeakEquivalence_hoPullback_map (α := s) (β := 𝟙 R)
    (isWeakEquivalence_hoPullback_lift_id f)
    (isWeakEquivalence_id R) (f' := f ≫ h) (g' := k) (f := hoPullback.snd f (𝟙 B) ≫ h)
    (g := k) (by simp [s]) (by simp)
  have e : hoPullback.lift w ≫ hoPullback.map (𝟙 X) (hoPullback.lift hY.w) (𝟙 B) (by simp)
        (by simp) ≫ hoPullback.assocHom f (𝟙 B) h k =
      hoPullback.lift w' ≫ hoPullback.map s (𝟙 R) (𝟙 Z) (by simp [s]) (by simp) := by
    refine hoPullback.hom_ext ?_ ?_ ?_
    · refine hoPullback.hom_ext ?_ ?_ ?_ <;> simp [hoPullback.assocHom, s, w]
    · simp [hoPullback.assocHom]
    · simp [hoPullback.assocHom, reassoc_of% w]
  have hTA := hT.comp (isWeakEquivalence_hoPullback_assocHom f (𝟙 B) h k)
  refine ⟨fun H => .of_isWeakEquivalence_lift w ?_, fun H => .of_isWeakEquivalence_lift w' ?_⟩
  · exact IsWeakEquivalence.of_comp_right hTA (e ▸ H.isWeakEquivalence_lift.comp hU)
  · exact IsWeakEquivalence.of_comp_right hU (e.symm ▸ H.isWeakEquivalence_lift.comp hTA)

open SimplexCategory

variable {S : SimplicialObject SSet.{u}}

/-- The vertices of an interval. -/
theorem val_subinterval_apply {n : ℕ} (j l : ℕ) (h : j + l ≤ n) (i : Fin (l + 1)) :
    ((subinterval j l h i : Fin (n + 1)) : ℕ) = i + j :=
  rfl

/-- Operators with the same vertices give equal maps. -/
theorem map_op_eq_of_val {a b : ℕ} {f g : ⦋a⦌ ⟶ ⦋b⦌}
    (h : ∀ i : Fin (a + 1), (f i : ℕ) = (g i : ℕ)) : S.map f.op = S.map g.op := by
  rw [show f = g from SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => Fin.ext (h i)))]

/-- The two ways of reading the vertices of an operator. -/
theorem toOrderHom_eq_hom {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    Hom.toOrderHom f i = (f i : Fin (n + 1)) :=
  rfl

/-- The vertex of a constant operator. -/
theorem val_constVertex_apply {n : ℕ} (c : Fin (n + 1)) (i : Fin 1) :
    ((SimplexCategory.const ⦋0⦌ ⦋n⦌ c i : Fin (n + 1)) : ℕ) = c :=
  rfl

/-- The Segal square at a level of a given length. -/
theorem IsSegalSpace.isHomotopyPullback_segal (hS : IsSegalSpace S) {m n N : ℕ} (h : N = m + n) :
    IsHomotopyPullback (S.map (subinterval (n := N) 0 m (by omega)).op)
      (S.map (subinterval (n := N) m n (by omega)).op)
      (S.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (S.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) := by
  subst h
  exact hS.2 m n

/-- In a Segal space two overlapping intervals cover their union. -/
theorem IsSegalSpace.isHomotopyPullback_overlap (hS : IsSegalSpace S) (p q r : ℕ) :
    IsHomotopyPullback (S.map (subinterval (n := p + q + r) 0 (p + q) (by omega)).op)
      (S.map (subinterval (n := p + q + r) p (q + r) (by omega)).op)
      (S.map (subinterval (n := p + q) p q (by omega)).op)
      (S.map (subinterval (n := q + r) 0 q (by omega)).op) := by
  have := hS.1 (p + q)
  have := hS.1 (q + r)
  have := hS.1 q
  have := hS.1 r
  have := hS.1 0
  refine ((hS.2 q r).paste_iff ?_).1 ?_
  · rw [← Functor.map_comp, ← op_comp, ← Functor.map_comp, ← op_comp]
    refine map_op_eq_of_val fun i => ?_
    simp only [ConcreteCategory.comp_apply, val_subinterval_apply]
    omega
  · rw [← Functor.map_comp, ← op_comp, ← Functor.map_comp, ← op_comp]
    convert hS.2 (p + q) r using 1
    all_goals
      refine map_op_eq_of_val fun i => ?_
      simp [val_subinterval_apply, val_constVertex_apply, toOrderHom_eq_hom]
      try omega

/-- In a Segal space the face opposite to an inner vertex and the triangle on that vertex and
its neighbours cover the simplex. -/
theorem IsSegalSpace.isHomotopyPullback_insert (hS : IsSegalSpace S) {n : ℕ} (i : Fin n) :
    IsHomotopyPullback (S.δ i.castSucc.succ)
      (S.map (mkOfLeComp i.castSucc.castSucc i.castSucc.succ i.succ.succ
        i.castSucc.castSucc_le_succ (by simp [Fin.le_def])).op)
      (S.map (mkOfLe i.castSucc i.succ i.castSucc_le_succ).op) (S.δ (1 : Fin 3)) := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨r, rfl⟩ : ∃ r, n = i + 1 + r := ⟨n - (i + 1), by omega⟩
  have := fun m => hS.1 m
  have δv : ∀ {m : ℕ} (c : Fin (m + 2)) (j : Fin (m + 1)),
      ((SimplexCategory.δ c j : Fin (m + 2)) : ℕ) = if (j : ℕ) < (c : ℕ) then (j : ℕ) else j + 1 :=
    fun c j => by
      change (c.succAbove j : ℕ) = _
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      split_ifs <;> simp
  -- the face of the front part
  let cW : Fin (i + 1 + r + 2) := ⟨i + 1, by omega⟩
  let cF : Fin (i + 1 + 2) := ⟨i + 1, by omega⟩
  have w₁ : S.map (subinterval (n := i + 1 + r + 1) 0 (i + 2) (by omega)).op ≫ S.δ cF =
      S.δ cW ≫ S.map (subinterval (n := i + 1 + r) 0 (i + 1) (by omega)).op := by
    simp only [SimplicialObject.δ, ← Functor.map_comp, ← op_comp]
    refine map_op_eq_of_val fun j => ?_
    simp only [ConcreteCategory.comp_apply, val_subinterval_apply, δv, cW, cF, Nat.add_zero]
    rcases Nat.lt_or_ge (j : ℕ) (i + 1) with h | h
    · simp [h]
    · simp [Nat.not_lt.2 h]
  have h₁ := (isHomotopyPullback_flip_iff _ _ _ _).1 (((hS.2 (i + 1) r).paste_iff w₁).1 (by
    convert hS.isHomotopyPullback_segal (N := i + 1 + r + 1) (m := i + 2) (n := r) (by omega) using 1
    all_goals
      simp only [SimplicialObject.δ, ← Functor.map_comp, ← op_comp]
      refine map_op_eq_of_val fun j => ?_
      simp [val_subinterval_apply, val_constVertex_apply, toOrderHom_eq_hom, δv, cW, cF]
      try split_ifs
      all_goals omega))
  -- the last triangle of the front part
  have w₂ : S.map (subinterval (n := i + 2) i 2 le_rfl).op ≫ S.δ (1 : Fin 3) =
      S.δ cF ≫ S.map (subinterval (n := i + 1) i 1 le_rfl).op := by
    simp only [SimplicialObject.δ, ← Functor.map_comp, ← op_comp]
    refine map_op_eq_of_val fun j => ?_
    simp only [ConcreteCategory.comp_apply, val_subinterval_apply, δv, cF, Fin.val_one]
    fin_cases j <;> simp ; all_goals omega
  have h₂ := (isHomotopyPullback_flip_iff _ _ _ _).1
    ((((isHomotopyPullback_flip_iff _ _ _ _).1 (hS.2 i 1)).paste_iff w₂).1 (by
      convert (isHomotopyPullback_flip_iff _ _ _ _).1
        (hS.isHomotopyPullback_segal (N := i + 2) (m := i) (n := 2) rfl) using 1
      all_goals
        simp only [SimplicialObject.δ, ← Functor.map_comp, ← op_comp]
        refine map_op_eq_of_val fun j => ?_
        simp [val_subinterval_apply, val_constVertex_apply, toOrderHom_eq_hom, δv, cF]
        try split_ifs
        all_goals omega))
  have h := (h₂.paste_iff h₁.w).2 h₁
  convert h using 1
  all_goals
    simp only [SimplicialObject.δ, ← Functor.map_comp, ← op_comp]
    refine map_op_eq_of_val fun j => ?_
    have hv : ∀ {m N : ℕ} (g : Fin (m + 1) →o Fin (N + 1)) (k : Fin (m + 1)),
        ((mkHom g : ⦋m⦌ ⟶ ⦋N⦌) k : Fin (N + 1)) = g k := fun _ _ => rfl
    simp only [ConcreteCategory.comp_apply, val_subinterval_apply, δv, cW, mkOfLe, mkOfLeComp,
      hv]
    first
      | (fin_cases j <;> simp <;> omega)
      | simp

end HigherCat
