import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Quasicategory

/-!
# An infinity-category with an arrow that kills a loop

Let `A` be an abelian group. The 2-category `Pt A` has the objects `0 < 1 < 2`, one 1-cell from `a`
to `b` for `a ≤ b`, and the elements of `A` as the 2-cells from each 1-cell to itself. Composition
of 2-cells with the 1-cell from `0` to another object kills them, every other composition keeps
them.

The nerve `X A` of this 2-category is an infinity-category. An `n`-simplex is a rising list of
`n + 1` objects with an element of `A` for every triangle, zero if two neighbouring corners are
equal, and subject to one equation for every tetrahedron.

## Main definitions

* `ComplementaryLemmas.KilledLoop.Simplex A n`: the `n`-simplices.
* `ComplementaryLemmas.KilledLoop.X A`: the simplicial set they form.

## Main results

* `X A` is a quasicategory: it is a retract of the Duskin nerve of `Pt A`.
-/

universe u

open CategoryTheory Simplicial SSet Bicategory

namespace ComplementaryLemmas.KilledLoop

/-- Precomposition with the 1-cell from `a` to `b` on 2-cells: it kills them if `a` is the first
object and `b` is another one. -/
def restrict {A : Type u} [Zero A] (a b : Fin 3) (t : A) : A := if a = 0 ∧ b ≠ 0 then 0 else t

section

variable {A : Type u} [AddCommGroup A]

@[simp]
theorem restrict_zero (a b : Fin 3) : restrict a b (0 : A) = 0 := by
  simp [restrict]

theorem restrict_add (a b : Fin 3) (s t : A) :
    restrict a b (s + t) = restrict a b s + restrict a b t := by
  unfold restrict; split_ifs <;> simp

@[simp]
theorem restrict_self (a : Fin 3) (t : A) : restrict a a t = t := by
  simp +contextual [restrict]

theorem restrict_restrict {a b c : Fin 3} (h : a ≤ b) (h' : b ≤ c) (t : A) :
    restrict a b (restrict b c t) = restrict a c t := by
  unfold restrict
  split_ifs <;> first | rfl | omega

end

/-- The objects of the 2-category: the numbers `0 < 1 < 2`. -/
structure Pt (A : Type u) where
  /-- The number of the object. -/
  val : Fin 3

/-- There is one 1-cell from `a` to `b` if `a ≤ b`, and none otherwise. -/
structure Arr {A : Type u} (a b : Pt A) : Type where
  /-- The numbers do not fall. -/
  le : a.val ≤ b.val

variable {A : Type u} [AddCommGroup A]

/-- The 2-cells are the elements of `A`. -/
instance (a b : Pt A) : Category.{u} (Arr a b) where
  Hom _ _ := A
  id _ := (0 : A)
  comp s t := (s + t : A)
  id_comp s := zero_add (s : A)
  comp_id s := add_zero (s : A)
  assoc s t r := add_assoc (s : A) t r

instance : Bicategory.{u, 0} (Pt A) where
  Hom := Arr
  id a := ⟨le_refl a.val⟩
  comp p q := ⟨p.le.trans q.le⟩
  whiskerLeft {a b _} _ _ _ t := restrict a.val b.val t
  whiskerRight t _ := t
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  whiskerLeft_id _ _ := restrict_zero _ _
  whiskerLeft_comp _ _ _ _ _ _ := restrict_add _ _ _ _
  comp_whiskerLeft p q _ _ t := (restrict_restrict p.le q.le t).symm.trans
    ((zero_add (M := A) _).trans (add_zero (M := A) _)).symm
  whisker_exchange _ _ := add_comm (G := A) _ _
  pentagon _ _ _ _ := (congrArg (fun t : A => (0 : A) + (0 + t)) (restrict_zero _ _)).trans
    (zero_add (M := A) _)
  triangle _ _ := (congrArg (fun t : A => (0 : A) + t) (restrict_zero _ _)).trans
    (zero_add (M := A) _)

variable (A) in
/-- The `n`-simplices. -/
structure Simplex (n : ℕ) where
  /-- The object at a vertex. -/
  obj : Fin (n + 1) →o Fin 3
  /-- The 2-cell on a triangle. -/
  val {i j k : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ k) : A
  val_refl_left {i j : Fin (n + 1)} (h : i ≤ j) : val (le_refl i) h = 0
  val_refl_right {i j : Fin (n + 1)} (h : i ≤ j) : val h (le_refl j) = 0
  /-- The equation of a tetrahedron. -/
  assoc {i j k l : Fin (n + 1)} (h₁ : i ≤ j) (h₂ : j ≤ k) (h₃ : k ≤ l) :
    val h₁ h₂ + val (h₁.trans h₂) h₃ =
      restrict (obj i) (obj j) (val h₂ h₃) + val h₁ (h₂.trans h₃)

/-- Simplices with the same objects and elements are equal. -/
theorem Simplex.ext {n : ℕ} {s t : Simplex A n} (h : ∀ i, s.obj i = t.obj i)
    (h' : ∀ {i j k : Fin (n + 1)} (p : i ≤ j) (q : j ≤ k), s.val p q = t.val p q) : s = t := by
  obtain ⟨o, v, _, _, _⟩ := s
  obtain ⟨o', v', _, _, _⟩ := t
  obtain rfl : o = o' := OrderHom.ext _ _ (funext h)
  obtain rfl : @v = @v' := by
    funext i j k p q
    exact h' p q
  rfl

/-- The restriction of a simplex. -/
@[simps]
def Simplex.comap {m n : ℕ} (f : Fin (m + 1) →o Fin (n + 1)) (s : Simplex A n) : Simplex A m where
  obj := s.obj.comp f
  val h h' := s.val (f.monotone h) (f.monotone h')
  val_refl_left h := s.val_refl_left (f.monotone h)
  val_refl_right h := s.val_refl_right (f.monotone h)
  assoc h₁ h₂ h₃ := s.assoc (f.monotone h₁) (f.monotone h₂) (f.monotone h₃)

variable (A) in
/-- The simplicial set. -/
def X : SSet.{u} where
  obj n := Simplex A n.unop.len
  map f := ↾Simplex.comap f.unop.toOrderHom

open Published2.DuskinNerve ComparisonTheorems.TCPresentation stdSimplex

/-- A simplex as a simplex of the Duskin nerve. -/
def Simplex.data {n : ℕ} (s : Simplex A n) : SimplexData n (Pt A) where
  obj i := ⟨s.obj i⟩
  map h := ⟨s.obj.monotone h⟩
  comp h h' := ⟨s.val h h', (-s.val h h' : A), add_neg_cancel (G := A) _, neg_add_cancel (G := A) _⟩
  map_refl _ := rfl
  comp_refl_left h := (s.val_refl_left h).trans (zero_add (M := A) _).symm
  comp_refl_right h := (s.val_refl_right h).trans (zero_add (M := A) _).symm
  assoc h₁ h₂ h₃ _ _ _ := (s.assoc h₁ h₂ h₃).trans (zero_add (M := A) _).symm

variable (A) in
/-- The simplicial set lies in the Duskin nerve. -/
def toDuskin : X A ⟶ duskinNerve (Pt A) where
  app _ := ↾fun s => (Simplex.data s).toDiagram
  naturality _ _ _ := rfl

/-- The element on a triangle depends only on the simplex. -/
theorem comp_hom_eq {K : SSet.{u}} (D : Diagram K (Pt A)) {x y z x' y' z' : K _⦋0⦌} {e : Edge x y}
    {f : Edge y z} {g : Edge x z} {e' : Edge x' y'} {f' : Edge y' z'} {g' : Edge x' z'}
    {t : Edge.CompStruct e f g} {t' : Edge.CompStruct e' f' g'} (h : t.simplex = t'.simplex) :
    ((D.comp t).hom : A) = (D.comp t').hom := by
  obtain rfl := src_eq_of_edge_eq (edge₀₁_eq_of_simplex_eq h)
  obtain rfl := tgt_eq_of_edge_eq (edge₀₁_eq_of_simplex_eq h)
  obtain rfl := tgt_eq_of_edge_eq (edge₁₂_eq_of_simplex_eq h)
  obtain rfl : e = e' := Edge.ext (edge₀₁_eq_of_simplex_eq h)
  obtain rfl : f = f' := Edge.ext (edge₁₂_eq_of_simplex_eq h)
  obtain rfl : g = g' := Edge.ext (edge₀₂_eq_of_simplex_eq h)
  obtain rfl : t = t' := Edge.CompStruct.ext h
  rfl

/-- The simplex that a simplex of the Duskin nerve is. -/
def Simplex.ofDiagram {n : ℕ} (D : Diagram (Δ[n] : SSet.{u}) (Pt A)) : Simplex A n where
  obj := ⟨fun i => (D.obj (obj₀Equiv.symm i)).val, fun _ _ h => Arr.le (D.map (stdEdge h))⟩
  val h h' := (D.comp (stdTriangle h h')).hom
  val_refl_left h := ((comp_hom_eq D (t := stdTriangle (le_refl _) h) (t' := .idComp (stdEdge h))
    (by ext k; fin_cases k <;> rfl)).trans (D.comp_idComp _)).trans (zero_add (M := A) 0)
  val_refl_right h := ((comp_hom_eq D (t := stdTriangle h (le_refl _)) (t' := .compId (stdEdge h))
    (by ext k; fin_cases k <;> rfl)).trans (D.comp_compId _)).trans (zero_add (M := A) 0)
  assoc h₁ h₂ h₃ := (D.comp_assoc (stdTriangle h₂ h₃) (stdTriangle (h₁.trans h₂) h₃)
    (stdTriangle h₁ (h₂.trans h₃)) (stdTriangle h₁ h₂) (stdTetrahedron h₁ h₂ h₃)
    (by ext k; fin_cases k <;> rfl) (by ext k; fin_cases k <;> rfl)
    (by ext k; fin_cases k <;> rfl) (by ext k; fin_cases k <;> rfl)).trans (zero_add (M := A) _)

variable (A) in
/-- The Duskin nerve, read off. -/
def ofDuskin : duskinNerve (Pt A) ⟶ X A where
  app _ := ↾Simplex.ofDiagram
  naturality _ _ f := by
    refine ConcreteCategory.hom_ext _ _ fun D => Simplex.ext (fun i => ?_) fun p q => ?_
    · exact congrArg (fun x => Pt.val (Diagram.obj D x))
        (stdSimplex.ext _ _ fun k => by fin_cases k; rfl)
    · exact comp_hom_eq D (t := (stdTriangle p q).map (stdSimplex.map f.unop))
        (t' := stdTriangle (f.unop.toOrderHom.monotone p) (f.unop.toOrderHom.monotone q))
        (stdSimplex.ext _ _ fun k => by fin_cases k <;> rfl)

/-- Reading off a simplex gives it back. -/
theorem toDuskin_ofDuskin : toDuskin A ≫ ofDuskin A = 𝟙 (X A) := by
  ext n s
  exact Simplex.ext (fun _ => rfl) fun _ _ => rfl

instance : Quasicategory (X A) where
  hornFilling' n i σ h₀ hn := by
    obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling h₀ hn (σ ≫ toDuskin A)
    exact ⟨τ ≫ ofDuskin A, by
      rw [← Category.assoc, ← hτ, Category.assoc, toDuskin_ofDuskin, Category.comp_id]⟩

end ComplementaryLemmas.KilledLoop
