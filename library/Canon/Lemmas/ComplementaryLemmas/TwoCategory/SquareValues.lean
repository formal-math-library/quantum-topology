import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Squares

/-!
# Values of squares

The values of a square in an (∞,2)-category on strings of 1-morphisms are natural. A square in `S`
without vertical 1-morphisms is the same as a string of 1-morphisms, and a square in an
(∞,2)-category without 2-morphisms is determined by its values on strings of 1-morphisms.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

namespace ComplementaryLemmas.TwoCategory

variable (S : SimplicialObject SSet.{u}) {K : SSet.{u}} {m n p q : SimplexCategory}

theorem squareValue_map {p' : SimplexCategory} (s : GraySimplex m n p ⦋0⦌) (θ : p' ⟶ p) :
    squareValue S s ≫ S.map θ.op = squareValue S (s.restrict θ) := by
  have h := Enriched.FunctorCategory.enrichedHom_condition SSet.{u} (gray.obj (m, n)) S θ.op
  have h₁ := eHomWhiskerLeft_evalAt (A := (gray.obj (m, n)).obj (op p)) (S.map θ.op) ⟨s⟩
  have h₂ := eHomWhiskerRight_evalAt ((gray.obj (m, n)).map θ.op) (S.obj (op p')) ⟨s⟩
  exact (congrArg (fun φ => (SimplicialObject.strictMaps (gray.obj (m, n)) S).isoCore.ι ≫
      Enriched.FunctorCategory.enrichedHomπ SSet.{u} (gray.obj (m, n)) S (op p) ≫ φ) h₁.symm).trans
    ((congrArg (fun φ => (SimplicialObject.strictMaps (gray.obj (m, n)) S).isoCore.ι ≫
      φ ≫ SSet.evalAt (K := (gray.obj (m, n)).obj (op p)) _ ⟨s⟩) h).trans
    (congrArg (fun φ => (SimplicialObject.strictMaps (gray.obj (m, n)) S).isoCore.ι ≫
      Enriched.FunctorCategory.enrichedHomπ SSet.{u} (gray.obj (m, n)) S (op p') ≫ φ) h₂))

variable {S} in
theorem squares_map_squareValue {T : SimplicialObject SSet.{u}} (φ : S ⟶ T)
    (s : GraySimplex m n p ⦋0⦌) :
    (squares.map φ).app (op m, op n) ≫ squareValue T s = squareValue S s ≫ φ.app (op p) := by
  let _ := Enriched.FunctorCategory.enrichedOrdinaryCategory (V := SSet.{u}) (C := SSet.{u})
    (J := SimplexCategoryᵒᵖ)
  have h := eHomWhiskerLeft_π (gray.obj (m, n)) φ (op p)
  have h' := eHomWhiskerLeft_evalAt (A := (gray.obj (m, n)).obj (op p)) (φ.app (op p)) ⟨s⟩
  exact (congrArg (fun ψ => (SimplicialObject.strictMaps (gray.obj (m, n)) S).isoCore.ι ≫
      ψ ≫ SSet.evalAt (K := (gray.obj (m, n)).obj (op p)) _ ⟨s⟩) h).trans
    (congrArg (fun ψ => (SimplicialObject.strictMaps (gray.obj (m, n)) S).isoCore.ι ≫
      Enriched.FunctorCategory.enrichedHomπ SSet.{u} (gray.obj (m, n)) S (op p) ≫ ψ) h')

namespace GraySimplex

theorem height_eq_zero (s : GraySimplex ⦋0⦌ n p q) (l : Fin (q.len + 1)) (c : ⦋0⦌ ⟶ ⦋1⦌)
    (hc : c.toOrderHom 0 = 1) : s.height l c = s.col.toOrderHom 0 :=
  (s.height_le l c 0 (by rwa [Subsingleton.elim (α := Fin 1) (s.row.toOrderHom 0) 0])).antisymm
    (s.col_zero_le l c)

theorem height_eq_last (s : GraySimplex ⦋0⦌ n p q) (l : Fin (q.len + 1)) (c : ⦋0⦌ ⟶ ⦋1⦌)
    (hc : c.toOrderHom 0 = 0) : s.height l c = s.col.toOrderHom (Fin.last p.len) :=
  (s.le_col_last l c).antisymm (s.le_height l c _
    (by rwa [Subsingleton.elim (α := Fin 1) (s.row.toOrderHom (Fin.last p.len)) 0]))

/-- In `[0] ⊛ [n]` there are only the 1-morphisms of `[n]`. -/
theorem ext_zero {s t : GraySimplex ⦋0⦌ n p q} (h : s.col = t.col) : s = t := by
  refine GraySimplex.ext (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
    Subsingleton.elim (α := Fin 1) _ _))) h (funext fun l => funext fun c => ?_)
  rcases Fin.exists_fin_two.1 ⟨c.toOrderHom 0, rfl⟩ with hc | hc
  · rw [s.height_eq_last l c hc, t.height_eq_last l c hc, h]
  · rw [s.height_eq_zero l c hc, t.height_eq_zero l c hc, h]

variable (m n) in
/-- The string of all `n` horizontal 1-morphisms in the first row of `[m] ⊛ [n]`. -/
def chain : GraySimplex m n n ⦋0⦌ where
  row := SimplexCategory.const n m 0
  col := 𝟙 n
  height _ c := if c.toOrderHom 0 = 1 then 0 else Fin.last n.len
  height_mono _ c c' h := by
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact Fin.zero_le _
    · have := h 0
      rw [‹c'.toOrderHom 0 = 1›] at this
      exact absurd ((Fin.le_last _).antisymm this) h₁
    · exact le_rfl
  height_anti _ _ _ _ := le_rfl
  col_zero_le _ _ := Fin.zero_le _
  le_col_last _ _ := Fin.le_last _
  height_le _ c a h := by
    rw [if_pos (show c.toOrderHom 0 = 1 from h)]
    exact Fin.zero_le _
  le_height _ c a h := by
    rw [if_neg fun h' => Fin.zero_ne_one ((show c.toOrderHom 0 = 0 from h).symm.trans h')]
    exact Fin.le_last _

end GraySimplex

/-- A square without vertical 1-morphisms is determined by its string of horizontal ones. -/
theorem squares_hom_ext_zero {f g : K ⟶ (squares.obj S).obj (op ⦋0⦌, op n)}
    (h : f ≫ squareValue S (GraySimplex.chain ⦋0⦌ n) =
      g ≫ squareValue S (GraySimplex.chain ⦋0⦌ n)) : f = g := by
  refine (cancel_mono (SimplicialObject.strictMaps (gray.obj (⦋0⦌, n)) S).isoCore.ι).1 ?_
  refine strictMaps_hom_ext _ _ fun p q x k => ?_
  obtain ⟨s⟩ := x
  have hs : s = ((GraySimplex.chain ⦋0⦌ n).restrict s.col).reindex
      (SimplexCategory.const q.unop ⦋0⦌ 0) :=
    GraySimplex.ext_zero (Category.comp_id _).symm
  have h' := congrArg (fun φ => (φ ≫ S.map s.col.op).app q k) h
  simp only [Category.assoc, squareValue_map] at h'
  rw [hs]
  exact h'

/-- A square in an (∞,2)-category without 2-morphisms is determined by its values on strings. -/
theorem squares_hom_ext_discrete (X : SSet.{u})
    {f g : K ⟶ (squares.obj (X ⋙ Functor.const SimplexCategoryᵒᵖ)).obj (op m, op n)}
    (h : ∀ (p : SimplexCategory) (s : GraySimplex m n p ⦋0⦌),
      f ≫ squareValue (X ⋙ Functor.const SimplexCategoryᵒᵖ) s =
        g ≫ squareValue (X ⋙ Functor.const SimplexCategoryᵒᵖ) s) : f = g := by
  refine (cancel_mono (SimplicialObject.strictMaps (gray.obj (m, n))
    (X ⋙ Functor.const SimplexCategoryᵒᵖ)).isoCore.ι).1 ?_
  refine strictMaps_hom_ext _ _ fun p q x k => ?_
  have key : ∀ φ : (gray.obj (m, n)).obj p ⊗ K ⟶ (X ⋙ Functor.const SimplexCategoryᵒᵖ).obj p,
      φ.app q (x, k) = φ.app (op ⦋0⦌)
        (((gray.obj (m, n)).obj p).map (SimplexCategory.const ⦋0⦌ q.unop 0).op x,
          K.map (SimplexCategory.const ⦋0⦌ q.unop 0).op k) :=
    fun φ => by
      have h₀ := ConcreteCategory.congr_hom
        (φ.naturality (Y := op ⦋0⦌) (SimplexCategory.const ⦋0⦌ q.unop 0).op)
        ((x, k) : ((gray.obj (m, n)).obj p).obj q × K.obj q)
      exact h₀.symm
  rw [key, key]
  obtain ⟨s⟩ := x
  exact congrArg (fun φ => φ.app (op ⦋0⦌) (K.map (SimplexCategory.const ⦋0⦌ q.unop 0).op k))
    (h p.unop (s.reindex (SimplexCategory.const ⦋0⦌ q.unop 0)))

end ComplementaryLemmas.TwoCategory
