import Canon.Bridge.Proofs.InfinityCat.DerivedStable.SquareData

/-!
# Universal data and the tail of a square

If morphisms out of the last corner of square data are the five families on the first corner, its
two neighbours and the two cells, the square of the data is a universal cocone on its span.  A
second square with the same first sides then has a tail: the cycle between the last corners that
carries the first data to the second.  The second square is a pushout square exactly when the edge
of this cycle is invertible.

## Main definitions and results

* `InfinityCat.DGNerve.SquareData.IsUniversal`.
* `InfinityCat.DGNerve.SquareData.exists_tail`.
-/

universe w v u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.DGNerve.SquareData

open EnrichedDGCategory Simplex

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C] {P : Set C}
  {a b c d₀ d : C} {D₀ : SquareData k a b c d₀} {D : SquareData k a b c d}
  {z₀ z : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ (objectsIn k P : SSet.{max u v})}

/-- Morphisms out of the last corner into the class are the five families. -/
structure IsUniversal (D : SquareData k a b c d₀) (P : Set C) : Prop where
  eq_zero {V : C} (_ : V ∈ P) (r : ℤ) (ψ : (hom (k := k) d₀ V).X r) :
    comp (k := k) r 0 r (add_zero r) ψ D.diag = 0 →
    comp (k := k) r 0 r (add_zero r) ψ D.right = 0 →
    comp (k := k) r 0 r (add_zero r) ψ D.bottom = 0 →
    comp (k := k) r 1 (r + 1) rfl ψ D.upperCell = 0 →
    comp (k := k) r 1 (r + 1) rfl ψ D.lowerCell = 0 → ψ = 0
  exists_comp_eq {V : C} (_ : V ∈ P) (r : ℕ) (φ₀ : (hom (k := k) a V).X (r : ℤ))
    (φ₁ : (hom (k := k) b V).X (r : ℤ)) (φ₂ : (hom (k := k) c V).X (r : ℤ))
    (η₁ η₂ : (hom (k := k) a V).X ((r + 1 : ℕ) : ℤ)) :
    ∃ ψ : (hom (k := k) d₀ V).X (r : ℤ),
      comp (k := k) (r : ℤ) 0 (r : ℤ) (add_zero _) ψ D.diag = φ₀ ∧
      comp (k := k) (r : ℤ) 0 (r : ℤ) (add_zero _) ψ D.right = φ₁ ∧
      comp (k := k) (r : ℤ) 0 (r : ℤ) (add_zero _) ψ D.bottom = φ₂ ∧
      comp (k := k) (r : ℤ) 1 ((r + 1 : ℕ) : ℤ) (by omega) ψ D.upperCell = η₁ ∧
      comp (k := k) (r : ℤ) 1 ((r + 1 : ℕ) : ℤ) (by omega) ψ D.lowerCell = η₂

/-- A chain without interior entries. -/
theorem isChain_elim0 {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) :
    IsChain i j (Fin.elim0 : Fin 0 → Fin (n + 1)) :=
  ⟨h, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩

/-- The five simplices of the cocone of a square, read off the data. -/
theorem IsValuesOf.cells (h : D.IsValuesOf z) :
    (z.app _ (cornerExtend.app (op ⦋0⦌) (spanVertex 0 0))).1 =
        D.upper.map (SimplexCategory.δ 1).toOrderHom ∧
      (z.app _ (cornerExtend.app (op ⦋0⦌) (spanVertex 1 0))).1 =
        D.upper.map (SimplexCategory.δ 0).toOrderHom ∧
      (z.app _ (cornerExtend.app (op ⦋0⦌) (spanVertex 0 1))).1 =
        D.lower.map (SimplexCategory.δ 0).toOrderHom ∧
      (z.app _ (cornerExtend.app (op ⦋1⦌) spanEdge₁)).1 = D.upper ∧
      (z.app _ (cornerExtend.app (op ⦋1⦌) spanEdge₂)).1 = D.lower := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← h.upper_eq]
    refine Eq.trans ?_ (congrArg Subtype.val (NatTrans.naturality_apply z
      (SimplexCategory.δ 1).op (unitSquareTriangle 1 0).simplex))
    refine congrArg (fun x => (z.app (op ⦋1⦌) x).1) (Prod.ext ?_ ?_) <;>
      exact SSet.stdSimplex.ext _ _ fun r => by fin_cases r <;> rfl
  · rw [← h.upper_eq]
    refine Eq.trans ?_ (congrArg Subtype.val (NatTrans.naturality_apply z
      (SimplexCategory.δ 0).op (unitSquareTriangle 1 0).simplex))
    refine congrArg (fun x => (z.app (op ⦋1⦌) x).1) (Prod.ext ?_ ?_) <;>
      exact SSet.stdSimplex.ext _ _ fun r => by fin_cases r <;> rfl
  · rw [← h.lower_eq]
    refine Eq.trans ?_ (congrArg Subtype.val (NatTrans.naturality_apply z
      (SimplexCategory.δ 0).op (unitSquareTriangle 0 1).simplex))
    refine congrArg (fun x => (z.app (op ⦋1⦌) x).1) (Prod.ext ?_ ?_) <;>
      exact SSet.stdSimplex.ext _ _ fun r => by fin_cases r <;> rfl
  · rw [← h.upper_eq]
    refine congrArg (fun x => (z.app (op ⦋2⦌) x).1) (Prod.ext ?_ ?_) <;>
      exact SSet.stdSimplex.ext _ _ fun r => by fin_cases r <;> rfl
  · rw [← h.lower_eq]
    refine congrArg (fun x => (z.app (op ⦋2⦌) x).1) (Prod.ext ?_ ?_) <;>
      exact SSet.stdSimplex.ext _ _ fun r => by fin_cases r <;> rfl

/-- The values on the five cells, between given objects. -/
theorem IsValuesOf.values (h : D.IsValuesOf z) :
    HEq ((z.app _ (cornerExtend.app (op ⦋0⦌) (spanVertex 0 0))).1.rawValue 0 0 (Fin.last 1)
        (midChain 0)) D.diag ∧
      HEq ((z.app _ (cornerExtend.app (op ⦋0⦌) (spanVertex 1 0))).1.rawValue 0 0 (Fin.last 1)
        (midChain 0)) D.right ∧
      HEq ((z.app _ (cornerExtend.app (op ⦋0⦌) (spanVertex 0 1))).1.rawValue 0 0 (Fin.last 1)
        (midChain 0)) D.bottom ∧
      HEq ((z.app _ (cornerExtend.app (op ⦋1⦌) spanEdge₁)).1.rawValue 1 0 (Fin.last 2)
        (midChain 1)) D.upperCell ∧
      HEq ((z.app _ (cornerExtend.app (op ⦋1⦌) spanEdge₂)).1.rawValue 1 0 (Fin.last 2)
        (midChain 1)) D.lowerCell := by
  obtain ⟨h₀, h₁, h₂, e₁, e₂⟩ := h.cells
  exact ⟨(rawValue_heq h₀ rfl rfl rfl fun _ => rfl).trans
      (heq_of_eq (rawValue_eq (D.upper.map _) (isChain_midChain 0))),
    (rawValue_heq h₁ rfl rfl rfl fun _ => rfl).trans
      (heq_of_eq (rawValue_eq (D.upper.map _) (isChain_midChain 0))),
    (rawValue_heq h₂ rfl rfl rfl fun _ => rfl).trans
      (heq_of_eq (rawValue_eq (D.lower.map _) (isChain_midChain 0))),
    (rawValue_heq e₁ rfl rfl rfl fun _ => rfl).trans
      (heq_of_eq (rawValue_eq D.upper (isChain_midChain 1))),
    (rawValue_heq e₂ rfl rfl rfl fun _ => rfl).trans
      (heq_of_eq (rawValue_eq D.lower (isChain_midChain 1)))⟩

/-- Composites with corresponding legs. -/
theorem comp_congr {U U' W V : C} (hU : U = U') {p q n : ℤ} (h : p + q = n)
    (ψ : (hom (k := k) W V).X p) {l : (hom (k := k) U W).X q} {l' : (hom (k := k) U' W).X q}
    (hl : HEq l l') :
    HEq (comp (k := k) p q n h ψ l) (comp (k := k) p q n h ψ l') := by
  subst hU
  rw [eq_of_heq hl]

/-- Zero morphisms out of equal objects. -/
theorem eq_zero_congr {U U' V : C} (hU : U = U') {q : ℤ} {x : (hom (k := k) U V).X q}
    {x' : (hom (k := k) U' V).X q} (h : HEq x x') (hx : x = 0) : x' = 0 := by
  subst hU
  exact (eq_of_heq h).symm.trans hx

/-- Universal data give a universal cocone. -/
theorem IsValuesOf.isUniversal (h : D₀.IsValuesOf z₀) (hD : D₀.IsUniversal P) :
    (squareCocone z₀).IsUniversal P := by
  obtain rfl := h.obj₁₁
  obtain ⟨v₀, v₁, v₂, w₁, w₂⟩ := h.values
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := h.cells
  have o₀ : ((squareCocone z₀).simplex (spanVertex 0 0)).obj 0 = a :=
    congrFun (congrArg Simplex.obj c₀) 0
  have o₁ : ((squareCocone z₀).simplex (spanVertex 1 0)).obj 0 = b :=
    congrFun (congrArg Simplex.obj c₁) 0
  have o₂ : ((squareCocone z₀).simplex (spanVertex 0 1)).obj 0 = c :=
    congrFun (congrArg Simplex.obj c₂) 0
  have o₃ : ((squareCocone z₀).simplex spanEdge₁).obj 0 = a :=
    congrFun (congrArg Simplex.obj c₃) 0
  have o₄ : ((squareCocone z₀).simplex spanEdge₂).obj 0 = a :=
    congrFun (congrArg Simplex.obj c₄) 0
  have l₀ : HEq ((squareCocone z₀).leg (spanVertex 0 0)) D₀.diag :=
    (valueAt_heq _ _ _ _).trans v₀
  have l₁ : HEq ((squareCocone z₀).leg (spanVertex 1 0)) D₀.right :=
    (valueAt_heq _ _ _ _).trans v₁
  have l₂ : HEq ((squareCocone z₀).leg (spanVertex 0 1)) D₀.bottom :=
    (valueAt_heq _ _ _ _).trans v₂
  have l₃ : HEq ((squareCocone z₀).leg spanEdge₁) D₀.upperCell :=
    (valueAt_heq _ _ _ _).trans w₁
  have l₄ : HEq ((squareCocone z₀).leg spanEdge₂) D₀.lowerCell :=
    (valueAt_heq _ _ _ _).trans w₂
  refine TopCocone.isUniversal_of_cells _ (fun {V} hV r ψ hv h₃ h₄ => ?_)
    fun {V} hV r φ₀ φ₁ φ₂ η₁ η₂ => ?_
  · exact hD.eq_zero hV r ψ
      (eq_zero_congr o₀ (comp_congr o₀ _ ψ l₀) (hv 0 0 _))
      (eq_zero_congr o₁ (comp_congr o₁ _ ψ l₁) (hv 1 0 _))
      (eq_zero_congr o₂ (comp_congr o₂ _ ψ l₂) (hv 0 1 _))
      (eq_zero_congr o₃ (comp_congr o₃ _ ψ l₃) h₃)
      (eq_zero_congr o₄ (comp_congr o₄ _ ψ l₄) h₄)
  · obtain ⟨ψ, e₀, e₁, e₂, e₃, e₄⟩ := hD.exists_comp_eq hV r
      (cast (by rw [o₀]) φ₀) (cast (by rw [o₁]) φ₁) (cast (by rw [o₂]) φ₂)
      (cast (by rw [o₃]) η₁) (cast (by rw [o₄]) η₂)
    exact ⟨ψ, eq_of_heq ((comp_congr o₀ _ ψ l₀).trans ((heq_of_eq e₀).trans (cast_heq _ _))),
      eq_of_heq ((comp_congr o₁ _ ψ l₁).trans ((heq_of_eq e₁).trans (cast_heq _ _))),
      eq_of_heq ((comp_congr o₂ _ ψ l₂).trans ((heq_of_eq e₂).trans (cast_heq _ _))),
      eq_of_heq ((comp_congr o₃ _ ψ l₃).trans ((heq_of_eq e₃).trans (cast_heq _ _))),
      eq_of_heq ((comp_congr o₄ _ ψ l₄).trans ((heq_of_eq e₄).trans (cast_heq _ _)))⟩

/-- **The tail of data with the same first sides as universal data.** -/
theorem exists_tail [Quasicategory (objectsIn k P : SSet.{max u v})] (ha : a ∈ P) (hb : b ∈ P)
    (hc : c ∈ P) (hd₀ : d₀ ∈ P) (hD₀ : D₀.IsUniversal P) (h : D.IsValuesOf z)
    (htop : D₀.top = D.top) (hleft : D₀.left = D.left) :
    ∃ (ψ : (hom (k := k) d₀ d).X 0) (e : (objectsIn k P : SSet.{max u v}) _⦋1⦌)
      (h₀ : Simplex.obj e.1 0 = d₀) (h₁ : Simplex.obj e.1 1 = d),
      e.1.valueAt 0 h₀ h₁ Fin.elim0 = ψ ∧
      comp (k := k) 0 0 0 (add_zero _) ψ D₀.diag = D.diag ∧
      comp (k := k) 0 0 0 (add_zero _) ψ D₀.right = D.right ∧
      comp (k := k) 0 0 0 (add_zero _) ψ D₀.bottom = D.bottom ∧
      comp (k := k) 0 1 1 (zero_add _) ψ D₀.upperCell = D.upperCell ∧
      comp (k := k) 0 1 1 (zero_add _) ψ D₀.lowerCell = D.lowerCell ∧
      (IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ↔
        SSet.IsInvertibleEdge (X := (objectsIn k P : SSet.{max u v})) e) := by
  obtain ⟨z₀, hz₀⟩ := D₀.exists_square ha hb hc hd₀
  obtain ⟨e, U, V, hU, hV, hU', hV', hval, hiff⟩ :=
    exists_squareTail (hz₀.isUniversal hD₀) (span_eq hz₀ h htop hleft).symm
  obtain rfl : d₀ = U := hz₀.obj₁₁.symm.trans hU'
  obtain rfl : d = V := h.obj₁₁.symm.trans hV'
  obtain ⟨v₀, v₁, v₂, w₁, w₂⟩ := h.values
  obtain ⟨u₀, u₁, u₂, x₁, x₂⟩ := hz₀.values
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := hz₀.cells
  refine ⟨_, e, hU, hV, rfl, ?_, ?_, ?_, ?_, ?_, hiff⟩
  · exact eq_of_heq ((comp_congr (congrFun (congrArg Simplex.obj c₀) 0) _ _
      ((valueAt_heq _ _ _ _).trans u₀)).symm.trans ((hval 0 (spanVertex 0 0)).symm.trans v₀))
  · exact eq_of_heq ((comp_congr (congrFun (congrArg Simplex.obj c₁) 0) _ _
      ((valueAt_heq _ _ _ _).trans u₁)).symm.trans ((hval 0 (spanVertex 1 0)).symm.trans v₁))
  · exact eq_of_heq ((comp_congr (congrFun (congrArg Simplex.obj c₂) 0) _ _
      ((valueAt_heq _ _ _ _).trans u₂)).symm.trans ((hval 0 (spanVertex 0 1)).symm.trans v₂))
  · exact eq_of_heq ((comp_congr (congrFun (congrArg Simplex.obj c₃) 0) _ _
      ((valueAt_heq _ _ _ _).trans x₁)).symm.trans ((hval 1 spanEdge₁).symm.trans w₁))
  · exact eq_of_heq ((comp_congr (congrFun (congrArg Simplex.obj c₄) 0) _ _
      ((valueAt_heq _ _ _ _).trans x₂)).symm.trans ((hval 1 spanEdge₂).symm.trans w₂))

end InfinityCat.DGNerve.SquareData
