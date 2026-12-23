import Canon.Other.Proofs.HigherCategory.SegalSpace.Basic
import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Space
import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal

/-!
# Simplicial sets as discrete simplicial spaces

A simplicial set with the strict Segal condition, such as the nerve of a category, is a Segal
space with discrete levels. Its invertible edges are seen on simplices, and it is complete when
these are all degenerate.
-/

universe w

open CategoryTheory Simplicial Opposite

namespace Canon

theorem frontIncl_eq' (m l : ℕ) :
    SimplicialSpace.frontIncl m l = SimplexCategory.subinterval 0 m (by omega) := by
  ext i
  simp [SimplicialSpace.frontIncl, SimplexCategory.subinterval]
  rfl

theorem backIncl_eq' (m l : ℕ) :
    SimplicialSpace.backIncl m l = SimplexCategory.subinterval m l le_rfl := by
  ext i
  simp [SimplicialSpace.backIncl, SimplexCategory.subinterval]
  exact Nat.add_comm _ _

/-- Two simplices meeting at a vertex glue uniquely in a strictly Segal simplicial set. -/
theorem existsUnique_glue' {S : SSet.{w}} [S.IsStrictSegal] {m l : ℕ} (a : S _⦋m⦌) (b : S _⦋l⦌)
    (h : S.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op a =
      S.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ 0).op b) :
    ∃! d, S.map (SimplicialSpace.frontIncl m l).op d = a ∧
      S.map (SimplicialSpace.backIncl m l).op d = b := by
  rw [frontIncl_eq', backIncl_eq']
  let sx := SSet.StrictSegal.ofIsStrictSegal S
  let p : SSet.Path S (m + l) :=
    { vertex := fun i ↦ if hi : (i : ℕ) ≤ m then (S.spine m a).vertex ⟨i, by omega⟩
        else (S.spine l b).vertex ⟨i - m, by omega⟩
      arrow := fun i ↦ if hi : (i : ℕ) < m then (S.spine m a).arrow ⟨i, hi⟩
        else (S.spine l b).arrow ⟨i - m, by omega⟩
      arrow_src := fun i ↦ by
        by_cases hi : (i : ℕ) < m
        · refine (congrArg (S.δ (1 : Fin 2)) (dif_pos hi)).trans (Eq.trans ?_
            (dif_pos (by simpa using hi.le)).symm)
          exact (S.spine m a).arrow_src ⟨i, hi⟩
        · refine (congrArg (S.δ (1 : Fin 2)) (dif_neg hi)).trans ?_
          refine ((S.spine l b).arrow_src ⟨i - m, by omega⟩).trans ?_
          by_cases hi' : (i : ℕ) ≤ m
          · refine Eq.trans ?_ (dif_pos (by simpa using hi')).symm
            have hm : (i : ℕ) = m := le_antisymm hi' (not_lt.1 hi)
            refine ((congrArg (S.spine l b).vertex (Fin.ext (by simp [hm]))).trans h.symm).trans ?_
            exact congrArg (S.spine m a).vertex (Fin.ext (by simp [hm]))
          · refine Eq.trans ?_ (dif_neg (show ¬ ((i.castSucc : ℕ) ≤ m) from hi')).symm
            rfl
      arrow_tgt := fun i ↦ by
        by_cases hi : (i : ℕ) < m
        · refine (congrArg (S.δ (0 : Fin 2)) (dif_pos hi)).trans (Eq.trans ?_
            (dif_pos (by simpa using hi)).symm)
          exact (S.spine m a).arrow_tgt ⟨i, hi⟩
        · refine (congrArg (S.δ (0 : Fin 2)) (dif_neg hi)).trans (Eq.trans ?_
            (dif_neg (by simp; omega)).symm)
          refine ((S.spine l b).arrow_tgt ⟨i - m, by omega⟩).trans ?_
          congr 1
          ext; simp; omega }
  have h₁ : ∀ d, S.spine (m + l) d = p →
      S.map (SimplexCategory.subinterval 0 m (by omega)).op d = a := fun d hd ↦ by
    apply sx.spineInjective
    refine (SSet.spine_map_subinterval _ _ _ _ _ _).trans ?_
    rw [hd]
    refine SSet.Path.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · exact (dif_pos (by simp; omega)).trans (by simp [SSet.StrictSegal.spineEquiv])
    · exact (dif_pos (by simp)).trans (by simp [SSet.StrictSegal.spineEquiv])
  have h₂ : ∀ d, S.spine (m + l) d = p →
      S.map (SimplexCategory.subinterval m l le_rfl).op d = b := fun d hd ↦ by
    apply sx.spineInjective
    refine (SSet.spine_map_subinterval _ _ _ _ _ _).trans ?_
    rw [hd]
    refine SSet.Path.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · by_cases hi : (i : ℕ) = 0
      · refine (dif_pos (show m + (i : ℕ) ≤ m by omega)).trans ?_
        obtain rfl : i = 0 := Fin.ext hi
        exact (congrArg (S.spine m a).vertex (Fin.ext (by simp))).trans h
      · refine (dif_neg (show ¬ m + (i : ℕ) ≤ m by omega)).trans ?_
        exact congrArg (S.spine l b).vertex (Fin.ext (by simp))
    · refine (dif_neg (by simp)).trans ?_
      exact congrArg (S.spine l b).arrow (Fin.ext (by simp))
  obtain ⟨d, hd⟩ := (SSet.IsStrictSegal.segal (X := S) (m + l)).2 p
  refine ⟨d, ⟨h₁ d hd, h₂ d hd⟩, fun e he ↦ ?_⟩
  apply (SSet.IsStrictSegal.segal (X := S) (m + l)).1
  rw [hd]
  have e₁ := (SSet.spine_map_subinterval S (m + l) 0 m (by omega) e).symm.trans
    (congrArg (S.spine m) he.1)
  have e₂ := (SSet.spine_map_subinterval S (m + l) m l le_rfl e).symm.trans
    (congrArg (S.spine l) he.2)
  refine SSet.Path.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · change _ = dite _ _ _
    split_ifs with hi
    · exact (congrArg (S.spine _ e).vertex (Fin.ext (by simp))).trans
        (SSet.Path.congr_vertex e₁ ⟨i, by omega⟩)
    · exact (congrArg (S.spine _ e).vertex (Fin.ext (by simp; omega))).trans
        (SSet.Path.congr_vertex e₂ ⟨i - m, by omega⟩)
  · change _ = dite _ _ _
    split_ifs with hi
    · exact (congrArg (S.spine _ e).arrow (Fin.ext (by simp))).trans
        (SSet.Path.congr_arrow e₁ ⟨i, hi⟩)
    · exact (congrArg (S.spine _ e).arrow (Fin.ext (by simp; omega))).trans
        (SSet.Path.congr_arrow e₂ ⟨i - m, by omega⟩)

/-- A simplicial set with the strict Segal condition is a Segal space with discrete levels. -/
theorem isSegalSpace_discreteSpace' (S : SSet.{w}) [S.IsStrictSegal] :
    SimplicialSpace.IsSegalSpace (discreteSpace S) where
  isKan _ := kanComplex_discreteSSet _
  segal m l :=
    isHomotopyPullback_discrete _ fun a b h ↦ existsUnique_glue' (S := S) (m := m) (l := l) a b h

/-- In a discrete simplicial space invertibility of an edge is seen on simplices. -/
theorem isInvertibleEdge_discreteSpace_iff' (S : SSet.{w}) (f : S _⦋1⦌) :
    (SimplicialSpace.IsInvertibleEdge (discreteSpace S)) f ↔
      (∃ (s : S _⦋2⦌) (z : S _⦋0⦌), S.δ 2 s = f ∧ S.δ 1 s = S.σ 0 z) ∧
        ∃ (t : S _⦋2⦌) (z : S _⦋0⦌), S.δ 0 t = f ∧ S.δ 1 t = S.σ 0 z := by
  constructor
  · rintro ⟨⟨s, z, h₁, h₂⟩, t, z', h₃, h₄⟩
    exact ⟨⟨s, z, eq_of_π₀_mk_eq h₁, eq_of_π₀_mk_eq h₂⟩, t, z', eq_of_π₀_mk_eq h₃,
      eq_of_π₀_mk_eq h₄⟩
  · rintro ⟨⟨s, z, h₁, h₂⟩, t, z', h₃, h₄⟩
    exact ⟨⟨s, z, congrArg _ h₁, congrArg _ h₂⟩, t, z', congrArg _ h₃, congrArg _ h₄⟩

/-- In a discrete simplicial space the space of invertible edges is the set of invertible
edges. -/
theorem mem_invertibleEdges_discreteSpace_iff' (S : SSet.{w}) (l : SimplexCategoryᵒᵖ)
    (f : S _⦋1⦌) :
    f ∈ (SimplicialSpace.invertibleEdges (discreteSpace S)).obj l ↔
      (SimplicialSpace.IsInvertibleEdge (discreteSpace S)) f := by
  constructor
  · intro h
    obtain ⟨g, hg, hg'⟩ := h 0
    obtain rfl : g = f := eq_of_π₀_mk_eq (T := S _⦋1⦌) hg
    exact hg'
  · exact fun h i ↦ ⟨f, rfl, h⟩

/-- In a complete discrete Segal space every invertible edge is degenerate. -/
theorem exists_σ_eq_of_isCompleteSegalSpace' {S : SSet.{w}}
    (h : SimplicialSpace.IsCompleteSegalSpace (discreteSpace S)) {f : S _⦋1⦌}
    (hf : SimplicialSpace.IsInvertibleEdge (discreteSpace S) f) : ∃ z, S.σ 0 z = f := by
  obtain ⟨c, hc⟩ := h.complete.bijective_mapπ₀.2
    (SSet.π₀.mk ⟨f, (mem_invertibleEdges_discreteSpace_iff' S _ f).2 hf⟩)
  obtain ⟨z, rfl⟩ := c.mk_surjective
  refine ⟨z, eq_of_π₀_mk_eq (T := S _⦋1⦌) ?_⟩
  have := congrArg (SSet.mapπ₀ (SimplicialSpace.invertibleEdges (discreteSpace S)).ι) hc
  rw [← SSet.mapπ₀_comp_apply, SSet.mapπ₀_mk] at this
  exact this.trans (SSet.mapπ₀_mk _ _)

/-- A discrete Segal space in which every invertible edge is degenerate is complete. -/
theorem isCompleteSegalSpace_discreteSpace' {S : SSet.{w}}
    (hS : SimplicialSpace.IsSegalSpace (discreteSpace S))
    (h : ∀ f, SimplicialSpace.IsInvertibleEdge (discreteSpace S) f → ∃ z, S.σ 0 z = f) :
    SimplicialSpace.IsCompleteSegalSpace (discreteSpace S) := by
  refine { hS with complete := ?_ }
  have : IsIso (SimplicialSpace.toInvertibleEdges (discreteSpace S)) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro l
    rw [isIso_iff_bijective]
    refine ⟨fun x y hxy ↦ ?_, fun g ↦ ?_⟩
    · have := congrArg (fun u ↦ S.δ (0 : Fin 2) u.1) hxy
      have e : ∀ z, S.δ (0 : Fin 2) (S.σ (0 : Fin 1) z) = z := fun z ↦
        ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self S (i := (0 : Fin 1))) z
      exact (e x).symm.trans (this.trans (e y))
    · obtain ⟨z, hz⟩ := h g.1 ((mem_invertibleEdges_discreteSpace_iff' S l g.1).1 g.2)
      exact ⟨z, Subtype.ext hz⟩
  exact IsWeakEquivalence.of_isIso _

/-- A discrete Segal space is complete exactly when every invertible edge is degenerate. -/
theorem isCompleteSegalSpace_discreteSpace_iff' (S : SSet.{w}) [S.IsStrictSegal] :
    (SimplicialSpace.IsCompleteSegalSpace (discreteSpace S)) ↔
      ∀ f, (SimplicialSpace.IsInvertibleEdge (discreteSpace S)) f → ∃ z, S.σ 0 z = f :=
  ⟨fun h _ hf ↦ exists_σ_eq_of_isCompleteSegalSpace' h hf,
    isCompleteSegalSpace_discreteSpace' (isSegalSpace_discreteSpace' S)⟩

end Canon
