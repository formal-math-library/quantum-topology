import Canon.Lemmas.ComplementaryLemmas.KilledLoop.Composition
import Canon.Lemmas.FoundationalLemmas.SmashProduct.ConstantLoop

/-!
# Natural composition with an arrow that kills a loop

In the infinity-category `X A` let simplices `σ g` be given whose first edge is the arrow from `0`
to `1` and whose face `0` is `g`, for all simplices `g` of the space of maps from `1` to `2`. If
`σ g` is natural in `g`, then all elements of `A` on its face `1` are zero. So composition with the
arrow is constant, and for `A` nontrivial it is no equivalence.

## Main results

* `ComplementaryLemmas.KilledLoop.not_exists_natural_fillers`: no equivalence between the spaces of maps
  is composition with the arrow naturally in the simplex.
-/

universe u

open CategoryTheory Simplicial SSet Opposite

namespace ComplementaryLemmas.KilledLoop

variable {A : Type u} [AddCommGroup A] {n : ℕ}

/-- There is at most one map between two objects. -/
instance (a b : Fin 3) : Subsingleton ((homL (X A) (pt A a) (pt A b) : SSet.{u}) _⦋0⦌) where
  allEq g h := by
    have hg := mem_homL_iff.1 g.2
    have hh := mem_homL_iff.1 h.2
    refine Subtype.ext (Simplex.ext (fun i => ?_) fun p q =>
      (Simplex.val_one _ p q).trans (Simplex.val_one _ p q).symm)
    induction i using Fin.cases with
    | zero => exact hg.1.trans hh.1.symm
    | succ i => exact (hg.2.1 i).trans (hh.2.1 i).symm

section Fillers

variable {S : SSet.{u}} (σ : S ⟶ (SimplexCategory.addBottom ⋙ SimplexCategory.addBottom).op ⋙ X A)

theorem one_le_succ_succ (i : Fin (n + 1)) : (1 : Fin (n + 3)) ≤ i.succ.succ := by
  simp [Fin.le_def]

/-- The elements on the triangles with the corners `0` and `1` come from the vertices. -/
theorem val_natural (g : S _⦋n⦌) (i : Fin (n + 1)) :
    Simplex.val (n := n + 2) (σ.app (op ⦋n⦌) g) (Fin.zero_le 1) (one_le_succ_succ i) =
      Simplex.val (n := 2) (σ.app (op ⦋0⦌) (S.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op g))
        (Fin.zero_le 1) (one_le_succ_succ 0) :=
  (congrArg (fun s : Simplex A 2 => s.val (Fin.zero_le 1) (one_le_succ_succ 0))
    (ConcreteCategory.congr_hom (σ.naturality (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op) g)).symm

/-- The elements on the other triangles at the vertex `0` are zero. -/
theorem val_eq_zero_of_natural [Subsingleton (S _⦋0⦌)] (g : S _⦋n⦌)
    (h : (X A).map (SimplexCategory.mkOfLe 0 1 (Fin.zero_le _)).op
      (show (X A) _⦋n + 2⦌ from σ.app (op ⦋n⦌) g) = arrow A)
    {i j : Fin (n + 1)} (hij : i ≤ j) :
    Simplex.val (n := n + 2) (σ.app (op ⦋n⦌) g) (Fin.zero_le i.succ.succ)
      (Fin.succ_le_succ_iff.2 (Fin.succ_le_succ_iff.2 hij)) = 0 := by
  have h₀ : Simplex.obj (n := n + 2) (σ.app (op ⦋n⦌) g) 0 = 0 :=
    congrArg (fun s : Simplex A 1 => s.obj 0) h
  have h₁ : Simplex.obj (n := n + 2) (σ.app (op ⦋n⦌) g) 1 = 1 :=
    congrArg (fun s : Simplex A 1 => s.obj 1) h
  have h₂ := (val_natural σ g i).trans ((congrArg (fun v => Simplex.val (n := 2) (σ.app (op ⦋0⦌) v)
    (Fin.zero_le 1) (one_le_succ_succ 0)) (Subsingleton.elim _ _)).trans (val_natural σ g j).symm)
  have h₃ := Simplex.assoc (n := n + 2) (σ.app (op ⦋n⦌) g) (Fin.zero_le 1) (one_le_succ_succ i)
    (Fin.succ_le_succ_iff.2 (Fin.succ_le_succ_iff.2 hij))
  rw [h₀, h₁, h₂, restrict, if_pos ⟨rfl, one_ne_zero⟩, zero_add] at h₃
  exact add_eq_left.1 h₃

end Fillers

/-- A simplex of maps all of whose elements are zero is degenerate. -/
theorem eq_map_const {a b : Fin 3} {g : (homL (X A) (pt A a) (pt A b) : SSet.{u}) _⦋n⦌}
    (v : (homL (X A) (pt A a) (pt A b) : SSet.{u}) _⦋0⦌)
    (h : ∀ {i j : Fin (n + 1)} (p : i ≤ j),
      Simplex.val (n := n + 1) g.1 (Fin.zero_le i.succ) (Fin.succ_le_succ_iff.2 p) = 0) :
    g = (homL (X A) (pt A a) (pt A b) : SSet.{u}).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op v := by
  have hg := mem_homL_iff.1 g.2
  have hv := mem_homL_iff.1 v.2
  refine Subtype.ext (Simplex.ext (fun i => ?_) fun {i j k} p q => Eq.trans ?_
    (Simplex.val_one v.1 _ _).symm)
  · induction i using Fin.cases with
    | zero => exact hg.1.trans hv.1.symm
    | succ i => exact (hg.2.1 i).trans (hv.2.1 _).symm
  · by_cases hi : i = 0
    · subst hi
      induction j using Fin.cases with
      | zero => exact Simplex.val_refl_left _ _
      | succ j =>
        induction k using Fin.cases with
        | zero => exact absurd q (not_le.2 (Fin.succ_pos j))
        | succ k => exact h (Fin.succ_le_succ_iff.1 q)
    · exact val_eq_zero g.2 p q hi

section Loops

variable (A) in
/-- The map from `0` to `2`. -/
def vertex : (homL (X A) (pt A 0) (pt A 2) : SSet.{u}) _⦋0⦌ :=
  ⟨Simplex.flat (n := 1) ⟨![0, 2], by decide⟩,
    mem_homL_iff.2 ⟨rfl, fun i => by fin_cases i; rfl, fun _ _ => rfl⟩⟩

/-- The triangle with the corners `0`, `2` and `2` and a given element. -/
def loopSimplex (t : A) : Simplex A 2 :=
  .ofStrict ⟨Fin.cases 0 fun _ => 2, by decide⟩
    (fun {i j k} _ _ => if i < j ∧ j < k then t else 0)
    (fun _ => if_neg fun h => lt_irrefl _ h.1) (fun _ => if_neg fun h => lt_irrefl _ h.2)
    (fun {i j k l} _ _ _ => by omega)

theorem loopSimplex_mem (t : A) :
    loopSimplex t ∈ (homL (X A) (pt A 0) (pt A 2)).obj (op ⦋1⦌) :=
  mem_homL_iff.2 ⟨rfl, fun _ => rfl, fun {i j k} p q => if_neg fun h => by
    have h₁ := Fin.succ_lt_succ_iff.1 h.1
    have h₂ := Fin.succ_lt_succ_iff.1 h.2
    omega⟩

/-- The loop with a given element at the map from `0` to `2`. -/
def loop (t : A) : Edge (vertex A) (vertex A) :=
  .mk ⟨loopSimplex t, loopSimplex_mem t⟩ (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- The element of a loop. -/
def element (e : (homL (X A) (pt A 0) (pt A 2) : SSet.{u}) _⦋1⦌) : Multiplicative A :=
  .ofAdd (Simplex.val (n := 2) (i := 0) (j := 1) (k := 2) e.1 (by simp) (by simp))

/-- The elements of the edges of a triangle of maps. -/
theorem val_add_val_triangle (t : (homL (X A) (pt A 0) (pt A 2) : SSet.{u}) _⦋2⦌) :
    Simplex.val (n := 3) (i := 0) (j := 2) (k := 3) t.1 (by decide) (by decide) +
      Simplex.val (n := 3) (i := 0) (j := 1) (k := 2) t.1 (by decide) (by decide) =
      Simplex.val (n := 3) (i := 0) (j := 1) (k := 3) t.1 (by decide) (by decide) :=
  (add_comm _ _).trans (val_add_val t.2 (by decide) (by decide) (by decide))

variable (A) in
/-- The functor from the homotopy category of the maps from `0` to `2` that reads off elements. -/
def elementFunctor :
    ((truncation 2).obj (homL (X A) (pt A 0) (pt A 2) : SSet.{u})).HomotopyCategory ⥤
      SingleObj (Multiplicative A) :=
  Truncated.HomotopyCategory.lift (fun _ => SingleObj.star _) (fun e => element e.edge)
    (fun x => congrArg Multiplicative.ofAdd (Simplex.val_one x.1 _ _))
    (fun {_ _ _ e₀₁ e₁₂ e₀₂} t => by
      rw [← t.d₀, ← t.d₁, ← t.d₂]
      exact congrArg Multiplicative.ofAdd (val_add_val_triangle t.simplex))

theorem elementFunctor_map_loop (t : A) :
    (elementFunctor A).map (Truncated.HomotopyCategory.homMk (loop t).toTruncated) =
      Multiplicative.ofAdd t :=
  Category.id_comp (X := SingleObj.star (Multiplicative A)) (Multiplicative.ofAdd t)

end Loops

/-- No equivalence from the maps from `1` to `2` to the maps from `0` to `2` is composition with the
arrow from `0` to `1` naturally in the simplex. -/
theorem not_exists_natural_fillers [Nontrivial A] :
    ¬ ∃ (φ : ((⊤ : (homL (X A) (pt A 1) (pt A 2) : SSet.{u}).Subcomplex) : SSet.{u}) ⟶
          (⊤ : (homL (X A) (pt A 0) (pt A 2) : SSet.{u}).Subcomplex))
        (σ : ((⊤ : (homL (X A) (pt A 1) (pt A 2) : SSet.{u}).Subcomplex) : SSet.{u}) ⟶
          (SimplexCategory.addBottom ⋙ SimplexCategory.addBottom).op ⋙ X A),
      IsCategoricalEquivalence φ ∧
        ∀ (n : ℕ) (g : ((⊤ : (homL (X A) (pt A 1) (pt A 2) : SSet.{u}).Subcomplex) :
          SSet.{u}) _⦋n⦌),
            (X A).map (SimplexCategory.mkOfLe (n := n + 2) 0 1 (Fin.zero_le _)).op
              (σ.app (op ⦋n⦌) g) = arrow A ∧
            (X A).δ (n := n + 1) 0 (σ.app (op ⦋n⦌) g) = g.1.1 ∧
              (X A).δ (n := n + 1) 1 (σ.app (op ⦋n⦌) g) = (φ.app _ g).1.1 := by
  rintro ⟨φ, σ, hφ, h⟩
  obtain ⟨t, ht⟩ := exists_ne (0 : A)
  have : Subsingleton (((⊤ : (homL (X A) (pt A 1) (pt A 2) : SSet.{u}).Subcomplex) :
      SSet.{u}) _⦋0⦌) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  have hv : φ ≫ (Subcomplex.topIso _).hom = const (vertex A) := by
    ext ⟨n⟩ g
    induction n using SimplexCategory.rec with | _ n
    refine eq_map_const (vertex A) fun {i j} p => ?_
    obtain ⟨h₀, -, h₁⟩ := h n g
    exact (congrArg (fun s : Simplex A (n + 1) => s.val (Fin.zero_le i.succ)
      (Fin.succ_le_succ_iff.2 p)) h₁).symm.trans (val_eq_zero_of_natural σ g h₀ p)
  have hc : IsCategoricalEquivalence (φ ≫ (Subcomplex.topIso _).hom) := fun B =>
    isEquivalence_hoEHomMap_comp _ _ B (hφ B) (isEquivalence_hoEHomMap_of_isIso _ B)
  rw [hv] at hc
  have he := congrArg (elementFunctor A).map
    (FoundationalLemmas.SmashProduct.eq_id_of_isCategoricalEquivalence_const hc
      (Truncated.HomotopyCategory.homMk (loop t).toTruncated))
  exact ht (((elementFunctor_map_loop t).symm.trans he).trans ((elementFunctor A).map_id _))

end ComplementaryLemmas.KilledLoop
