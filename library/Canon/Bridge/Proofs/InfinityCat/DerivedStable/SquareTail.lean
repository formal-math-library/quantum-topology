import Canon.Bridge.Proofs.InfinityCat.DerivedStable.Comparison
import Canon.Bridge.Proofs.InfinityCat.DerivedStable.SquareVertex
import Canon.Lemmas.InfinityCat.DerivedCategory.FilteredHomology.CoconeFiltration
import Canon.Lemmas.InfinityCat.Stable.SpanCells

/-!
# Squares under a square with universal last corner

A cocone on the span of the square is universal as soon as morphisms out of its apex are the
families on the three vertices and the two edges.  If the last corner of a square has this
property, a further square with the same span has a tail, an edge between the last corners whose
value composes with the legs of the first square to those of the second, and the second square is a
pushout square exactly when this edge is invertible.

## Main results

* `InfinityCat.DGNerve.TopCocone.isUniversal_of_cells`
* `InfinityCat.DGNerve.exists_squareTail`
-/

universe w v u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.DGNerve

open EnrichedDGCategory Simplex

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C] {P : Set C}

/-- **Universality on the span is tested on five cells.** -/
theorem TopCocone.isUniversal_of_cells {q : (squareSpan : SSet.{max u v}) ⟶ dgNerve k C} {T : C}
    (c : TopCocone q T)
    (hinj : ∀ {V : C}, V ∈ P → ∀ (r : ℤ) (ψ : (hom (k := k) T V).X r),
      (∀ i j h, comp (k := k) r 0 r (add_zero r) ψ (c.leg (spanVertex i j h)) = 0) →
      comp (k := k) r 1 (r + 1) rfl ψ (c.leg spanEdge₁) = 0 →
      comp (k := k) r 1 (r + 1) rfl ψ (c.leg spanEdge₂) = 0 → ψ = 0)
    (hsurj : ∀ {V : C}, V ∈ P → ∀ (r : ℕ)
      (φ₀ : (hom (k := k) ((c.simplex (spanVertex 0 0)).obj 0) V).X (r : ℤ))
      (φ₁ : (hom (k := k) ((c.simplex (spanVertex 1 0)).obj 0) V).X (r : ℤ))
      (φ₂ : (hom (k := k) ((c.simplex (spanVertex 0 1)).obj 0) V).X (r : ℤ))
      (η₁ : (hom (k := k) ((c.simplex spanEdge₁).obj 0) V).X ((r + 1 : ℕ) : ℤ))
      (η₂ : (hom (k := k) ((c.simplex spanEdge₂).obj 0) V).X ((r + 1 : ℕ) : ℤ)),
      ∃ ψ, comp (k := k) (r : ℤ) 0 (r : ℤ) (add_zero _) ψ (c.leg (spanVertex 0 0)) = φ₀ ∧
        comp (k := k) (r : ℤ) 0 (r : ℤ) (add_zero _) ψ (c.leg (spanVertex 1 0)) = φ₁ ∧
        comp (k := k) (r : ℤ) 0 (r : ℤ) (add_zero _) ψ (c.leg (spanVertex 0 1)) = φ₂ ∧
        comp (k := k) (r : ℤ) 1 ((r + 1 : ℕ) : ℤ) (by omega) ψ (c.leg spanEdge₁) = η₁ ∧
        comp (k := k) (r : ℤ) 1 ((r + 1 : ℕ) : ℤ) (by omega) ψ (c.leg spanEdge₂) = η₂) :
    c.IsUniversal P := by
  refine ⟨fun {V} hV r ψ h => hinj hV r ψ (fun i j hij => h 0 _ r (add_zero r))
    (h 1 _ _ rfl) (h 1 _ _ rfl), fun {V} hV r φ hφ => ?_⟩
  obtain ⟨ψ, h₀, h₁, h₂, e₁, e₂⟩ := hsurj hV r (φ 0 (spanVertex 0 0)) (φ 0 (spanVertex 1 0))
    (φ 0 (spanVertex 0 1)) (φ 1 spanEdge₁) (φ 1 spanEdge₂)
  refine ⟨ψ, squareSpan_induction (fun a κ hκ => ?_) h₀ h₁ h₂ e₁ e₂⟩
  rw [c.leg_eq_zero κ hκ, map_zero, hφ a κ hκ]

/-- A square as a vertex of the slim slice under a given span. -/
def spanSliceVertexOf {p : (squareSpan : SSet.{max u v}) ⟶ (objectsIn k P : SSet.{max u v})}
    (z : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ (objectsIn k P : SSet.{max u v}))
    (hz : squareSpan.ι ≫ z = p) : (slimSlice p) _⦋0⦌ :=
  ⟨(spanSliceVertex z).1, by subst hz; exact (spanSliceVertex z).2⟩

variable {z₀ z : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ (objectsIn k P : SSet.{max u v})}

/-- The cocone of a square. -/
abbrev squareCocone (z₀ : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ (objectsIn k P : SSet.{max u v})) :
    TopCocone ((squareSpan.ι ≫ z₀) ≫ (objectsIn k P).ι)
      (((z₀.app _ (unitSquareVertex 1 1)).1 : Simplex k C 0).obj 0) :=
  TopCocone.ofVertex (spanSliceVertex z₀)

/-- **The tail of a square.**  Under a square with universal last corner, a square with the same
span has a tail, and it is a pushout square exactly when the tail is invertible. -/
theorem exists_squareTail [Quasicategory (objectsIn k P : SSet.{max u v})]
    (hc : (squareCocone z₀).IsUniversal P) (hz : squareSpan.ι ≫ z = squareSpan.ι ≫ z₀) :
    ∃ (e : (objectsIn k P : SSet.{max u v}) _⦋1⦌) (U V : C)
      (hU : Simplex.obj e.1 0 = U) (hV : Simplex.obj e.1 1 = V)
      (hU' : (((z₀.app _ (unitSquareVertex 1 1)).1 : Simplex k C 0).obj 0) = U),
      (((z.app _ (unitSquareVertex 1 1)).1 : Simplex k C 0).obj 0) = V ∧
      (∀ (a : ℕ) (κ : (squareSpan : SSet.{max u v}) _⦋a⦌),
        HEq ((((slimSlice.family (spanSliceVertex z)).app (op ⦋a⦌) κ).1 : Simplex k C (a + 1)).rawValue
            a 0 (Fin.last _) (midChain a))
          (comp (k := k) ((0 : ℕ) : ℤ) a (a : ℤ) (zero_add _) (e.1.valueAt 0 hU hV Fin.elim0)
            (((squareCocone z₀).simplex κ).valueAt a (i := 0) (j := Fin.last _) rfl
              (((squareCocone z₀).last κ).trans hU') (midChain a)))) ∧
      (IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ↔
        SSet.IsInvertibleEdge (X := (objectsIn k P : SSet.{max u v})) e) := by
  let T := (((z₀.app _ (unitSquareVertex 1 1)).1 : Simplex k C 0).obj 0)
  have hT : T ∈ P := (mem_objectsIn_iff _).1 (z₀.app _ (unitSquareVertex 1 1)).2 0
  let s := spanSliceVertexOf z hz
  obtain ⟨y, hy⟩ := exists_isTail hc s
  have hV : y.obj 1 = ((z.app _ (unitSquareVertex 1 1)).1 : Simplex k C 0).obj 0 :=
    congrFun (congrArg Simplex.obj hy.2.1) 0
  refine ⟨hy.edge hT, T, _, hy.1, hV, rfl, rfl, fun a κ => ?_, ?_⟩
  · let z' : Simplex k C (a + 0 + 1) := ((slimSlice.family s).app (op ⦋a⦌) κ).1
    have hd : IsStrictChain (n := 1) 0 (Fin.succ 0) (Fin.succ ∘ (Fin.elim0 : Fin 0 → Fin 1)) :=
      ⟨Fin.succ_pos _, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩
    have hth := hy.2.2 a κ
    have hi : z'.obj (joinLeft a 0 0) = ((squareCocone z₀).simplex κ).obj 0 :=
      congrFun (congrArg Simplex.obj hth.map_left) 0
    have hj : z'.obj (joinRight a 0 0) = ((z.app _ (unitSquareVertex 1 1)).1 : Simplex k C 0).obj 0 :=
      (congrFun (congrArg Simplex.obj hth.map_right) 0).trans hV
    have key := TopCocone.valueAt_of_isThrough hth hy.1 0 Fin.elim0 hd hV hi hj
    refine HEq.trans ?_ ((valueAt_heq (m := 0 + a) z' hi hj (fullTuple (n := 0) a Fin.elim0)).symm.trans
      ((heq_of_eq key).trans ?_))
    · refine rawValue_heq rfl (Nat.zero_add a).symm rfl (Fin.ext rfl) fun t => Fin.ext ?_
      show (t : ℕ) + 1 = ((if h : (t : ℕ) < a then joinLeft a 0 ⟨t + 1, by omega⟩
        else joinRight a 0 (Fin.elim0 ⟨(t : ℕ) - a, by omega⟩)).val)
      rw [dif_pos t.isLt]
      rfl
    · refine comp_heq rfl rfl rfl rfl rfl _ _ ?_ HEq.rfl
      exact (valueAt_heq _ _ _ _).trans ((rawValue_heq rfl rfl rfl (Fin.ext rfl)
        fun t => t.elim0).trans (valueAt_heq _ _ _ _).symm)
  · rw [isPushoutSquare_iff_spanSliceVertex,
      ← isStronglyInitial_collapseMap_iff_isInvertibleEdge hc hT hy]
    have : ∀ {p} (h : squareSpan.ι ≫ z = p),
        (IsStronglyInitial ((slimSlice.collapseMap (squareSpan.ι ≫ z)).app _ (spanSliceVertex z)) ↔
          IsStronglyInitial ((slimSlice.collapseMap p).app _ (spanSliceVertexOf z h))) := by
      rintro p rfl
      rfl
    exact this hz

end InfinityCat.DGNerve
