import Canon.AlgebraicTopology.Quasicategory.Cosmos.Limits.Widening.ExplicitCone
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex

/-!
# The square is the cone on the span

The square `Δ¹ × Δ¹` is the nerve of the poset `[1] × [1]`. Its three corners other than `(1, 1)`
form the span `Λ[2, 0]`, and every chain in `[1] × [1]` is a chain in the span followed by a run
of `(1, 1)`s, which is a simplex of the cone on the span with cone point `(1, 1)`. This gives an
isomorphism from the cone written out by hand, `SSet.SquareCone.coneIsoSquare`, and with
`SSet.ExplicitCone.rightConeIso` the isomorphism `Δ¹ × Δ¹ ≅ Λ[2, 0] ⋆ Δ⁰` of
`SSet.SquareCone.square_iso_join`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

namespace SSet.SquareCone

open InfinityCat.ConeSimplex

/-- The corner of the square at a vertex of the span. -/
def corner : Fin 3 → Fin 2 × Fin 2 := ![(0, 0), (1, 0), (0, 1)]

/-- The vertex of the span at a corner of the square; the corner `(1, 1)` gets the value `0`. -/
def cornerInv (x : Fin 2 × Fin 2) : Fin 3 :=
  if x = (1, 0) then 1 else if x = (0, 1) then 2 else 0

theorem corner_le : ∀ a b : Fin 3, a ≤ b → ¬(a = 1 ∧ b = 2) → corner a ≤ corner b := by decide

theorem corner_injective : Function.Injective corner := by decide

theorem corner_ne : ∀ a : Fin 3, corner a ≠ (1, 1) := by decide

theorem corner_cornerInv : ∀ x : Fin 2 × Fin 2, x ≠ (1, 1) → corner (cornerInv x) = x := by decide

theorem cornerInv_le : ∀ x y : Fin 2 × Fin 2, x ≤ y → y ≠ (1, 1) → cornerInv x ≤ cornerInv y := by
  decide

theorem cornerInv_not : ∀ x y : Fin 2 × Fin 2, x ≤ y → y ≠ (1, 1) →
    ¬(cornerInv x = 1 ∧ cornerInv y = 2) ∧ ¬(cornerInv x = 2 ∧ cornerInv y = 1) := by decide

theorem le_top' : ∀ x : Fin 2 × Fin 2, x ≤ (1, 1) := by decide

theorem eq_top_of_le : ∀ x y : Fin 2 × Fin 2, x ≤ y → x = (1, 1) → y = (1, 1) := by decide

/-- The span `Λ[2, 0]` in the square: the vertex `0` goes to `(0, 0)`, the vertex `1` to `(1, 0)`
and the vertex `2` to `(0, 1)`. -/
def spanToSquare : (Λ[2, 0] : SSet.{0}) ⟶ nerve (ULift.{0} (Fin 2 × Fin 2)) where
  app n := ↾fun s =>
    (show Monotone fun k => (ULift.up (corner (stdSimplex.asOrderHom s.1 k)) : ULift.{0} _) from
      fun k l h => corner_le _ _ ((stdSimplex.asOrderHom s.1).monotone h) fun hkl =>
        s.2 (Set.eq_univ_of_forall fun m => by
          fin_cases m; exacts [Or.inr rfl, Or.inl ⟨k, hkl.1⟩, Or.inl ⟨l, hkl.2⟩])).functor
  naturality _ _ _ := rfl

/-- The cone on the span, mapped to the square: the cone point goes to `(1, 1)`. -/
def coneToSquare :
    InfinityCat.rightCone (Λ[2, 0] : SSet.{0}) ⟶ nerve (ULift.{0} (Fin 2 × Fin 2)) :=
  InfinityCat.coneExtension spanToSquare (ULift.up (1, 1)) fun _ => le_top' _

theorem coneToSquare_none (n : SimplexCategoryᵒᵖ) (k : Fin (n.unop.len + 1)) :
    ((coneToSquare.app n none).obj k).down = (1, 1) := rfl

theorem coneToSquare_some (n : SimplexCategoryᵒᵖ)
    (s : {s : Fin (n.unop.len + 1) × (Λ[2, 0] : SSet.{0}).obj (op n.unop) //
      IsConstantAfter (Λ[2, 0] : SSet.{0}) s.1 s.2}) (k : Fin (n.unop.len + 1)) :
    ((coneToSquare.app n (some s)).obj k).down =
      if k ≤ s.1.1 then corner (stdSimplex.asOrderHom s.1.2.1 k) else (1, 1) := by
  change (if k ≤ s.1.1 then _ else _ : ULift.{0} (Fin 2 × Fin 2)).down = _
  split_ifs <;> rfl

theorem apply_min {n : SimplexCategoryᵒᵖ} {i : Fin (n.unop.len + 1)}
    {τ : (Λ[2, 0] : SSet.{0}).obj (op n.unop)}
    (h : IsConstantAfter (Λ[2, 0] : SSet.{0}) i τ) (k : Fin (n.unop.len + 1)) :
    stdSimplex.asOrderHom τ.1 (min k i) = stdSimplex.asOrderHom τ.1 k :=
  congrArg (fun x : (Λ[2, 0] : SSet.{0}).obj (op n.unop) => stdSimplex.asOrderHom x.1 k) h

theorem coneToSquare_app_injective (n : SimplexCategoryᵒᵖ) :
    Function.Injective (coneToSquare.app n) := by
  intro s s' h
  have hk : ∀ k, ((coneToSquare.app n s).obj k).down = ((coneToSquare.app n s').obj k).down :=
    fun k => by rw [h]
  rcases s with _ | s <;> rcases s' with _ | s'
  · rfl
  · have h0 := hk 0
    rw [coneToSquare_none, coneToSquare_some, if_pos (Fin.zero_le _)] at h0
    exact absurd h0.symm (corner_ne _)
  · have h0 := hk 0
    rw [coneToSquare_none, coneToSquare_some, if_pos (Fin.zero_le _)] at h0
    exact absurd h0 (corner_ne _)
  · obtain ⟨⟨i, τ⟩, hτ⟩ := s
    obtain ⟨⟨i', τ'⟩, hτ'⟩ := s'
    simp only [coneToSquare_some] at hk
    have hi : i = i' := by
      refine le_antisymm ?_ ?_
      · by_contra hle
        have := hk i
        rw [if_pos le_rfl, if_neg hle] at this
        exact corner_ne _ this
      · by_contra hle
        have := hk i'
        rw [if_pos le_rfl, if_neg hle] at this
        exact corner_ne _ this.symm
    subst hi
    refine congrArg some (Subtype.ext (Prod.ext rfl (Subtype.ext (stdSimplex.objEquiv.injective
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_)))))))
    have := hk (min k i)
    rw [if_pos (min_le_right k i), if_pos (min_le_right k i)] at this
    exact (apply_min hτ k).symm.trans ((corner_injective this).trans (apply_min hτ' k))

theorem coneToSquare_app_surjective (n : SimplexCategoryᵒᵖ) :
    Function.Surjective (coneToSquare.app n) := by
  intro t
  have mono : ∀ {k l : Fin (n.unop.len + 1)}, k ≤ l → (t.obj k).down ≤ (t.obj l).down :=
    fun h => (t.map (homOfLE h)).le
  by_cases hall : ∀ k, (t.obj k).down = (1, 1)
  · exact ⟨none, nerve.ext_of_isThin (funext fun k => ULift.ext _ _ (hall k).symm)⟩
  · rw [not_forall] at hall
    have hS : (Finset.univ.filter fun k => (t.obj k).down ≠ (1, 1)).Nonempty :=
      hall.imp fun k hk => Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩
    obtain ⟨i, hi⟩ : ∃ i, i = (Finset.univ.filter fun k => (t.obj k).down ≠ (1, 1)).max' hS :=
      ⟨_, rfl⟩
    have hit : (t.obj i).down ≠ (1, 1) := by
      rw [hi]
      exact (Finset.mem_filter.1 (Finset.max'_mem _ hS)).2
    have hle : ∀ k, k ≤ i → (t.obj k).down ≠ (1, 1) := fun k hk h =>
      hit (eq_top_of_le _ _ (mono hk) h)
    have hgt : ∀ k, ¬ k ≤ i → (t.obj k).down = (1, 1) := fun k hk => by
      by_contra h
      exact hk (hi ▸ Finset.le_max' _ k (Finset.mem_filter.2 ⟨Finset.mem_univ k, h⟩))
    let g : Fin (n.unop.len + 1) →o Fin 3 :=
      ⟨fun k => cornerInv (t.obj (min k i)).down, fun k l hkl =>
        cornerInv_le _ _ (mono (min_le_min_right i hkl)) (hle _ (min_le_right l i))⟩
    have hx : (stdSimplex.objMk g : (Δ[2] : SSet.{0}).obj n) ∈ (horn 2 0).obj n := by
      intro huniv
      have h1 : (1 : Fin 3) ∈ Set.range (stdSimplex.asOrderHom (stdSimplex.objMk g :
          (Δ[2] : SSet.{0}).obj n)) ∪ {0} := huniv ▸ Set.mem_univ _
      have h2 : (2 : Fin 3) ∈ Set.range (stdSimplex.asOrderHom (stdSimplex.objMk g :
          (Δ[2] : SSet.{0}).obj n)) ∪ {0} := huniv ▸ Set.mem_univ _
      rcases h1 with ⟨k, hk⟩ | h1
      · rcases h2 with ⟨l, hl⟩ | h2
        · rcases le_total k l with hkl | hkl
          · exact (cornerInv_not _ _ (mono (min_le_min_right i hkl))
              (hle _ (min_le_right l i))).1 ⟨hk, hl⟩
          · exact (cornerInv_not _ _ (mono (min_le_min_right i hkl))
              (hle _ (min_le_right k i))).2 ⟨hl, hk⟩
        · exact absurd h2 (by decide)
      · exact absurd h1 (by decide)
    refine ⟨some ⟨(i, ⟨stdSimplex.objMk g, hx⟩), ?_⟩, ?_⟩
    · refine Subtype.ext (stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_))))
      change cornerInv (t.obj (min (min k i) i)).down = cornerInv (t.obj (min k i)).down
      rw [min_eq_left (min_le_right k i)]
    · refine nerve.ext_of_isThin (funext fun k => ULift.ext _ _ ?_)
      rw [coneToSquare_some]
      by_cases hk : k ≤ i
      · rw [if_pos hk]
        change corner (cornerInv (t.obj (min k i)).down) = _
        rw [min_eq_left hk, corner_cornerInv _ (hle k hk)]
      · rw [if_neg hk, hgt k hk]

instance : IsIso coneToSquare := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact fun n => (isIso_iff_bijective _).2
    ⟨coneToSquare_app_injective n, coneToSquare_app_surjective n⟩

/-- The cone on the span `Λ[2, 0]`, written out explicitly, is the square `Δ¹ × Δ¹`. -/
noncomputable def coneIsoSquare :
    InfinityCat.rightCone (Λ[2, 0] : SSet.{0}) ≅ (Δ[1] ⊗ Δ[1] : SSet.{0}) :=
  asIso coneToSquare ≪≫ (prodStdSimplex.isoNerve 1 1).symm

/-- The square `Δ¹ × Δ¹` is the join `Λ[2, 0] ⋆ Δ⁰` of the span with a point. -/
theorem square_iso_join :
    Nonempty ((Δ[1] ⊗ Δ[1] : SSet.{0}) ≅ SSet.join.obj ((Λ[2, 0] : SSet.{0}), Δ[0])) :=
  ⟨(SSet.ExplicitCone.rightConeIso _ ≪≫ coneIsoSquare).symm⟩

end SSet.SquareCone
