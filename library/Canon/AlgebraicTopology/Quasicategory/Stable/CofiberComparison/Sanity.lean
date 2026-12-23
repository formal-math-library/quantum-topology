import Canon.AlgebraicTopology.Quasicategory.Stable.CofiberComparison
import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.InfinityCat.PrRLimits.InitialHom
import Canon.Lemmas.InfinityCat.Stable.CofibreArrows
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner

/-!
# Tests for the map out of a cofibre given by a square

Two maps have a null-homotopy of their composite exactly when it factors through a zero object. In a
stable ∞-category every square with zero lower left corner gives a map out of the cofibre of its upper
side, unique up to equivalence. It is invertible exactly for the pushout squares.
-/

section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet InfinityCat
open InfinityFoundations
open SSet.Truncated (HomotopyCategory)

namespace ComplementaryLemmas.IsCofiberComparison

variable {X Y : SSet.{u}}

/-- Equivalences of the homotopy category are the invertible edges. -/
theorem isEquivalenceEdge_iff [Quasicategory X] (s : X _⦋1⦌) :
    IsEquivalenceEdge s ↔ X.IsInvertibleEdge s :=
  (isInvertibleEdge_iff_isIso_homMk (Edge.mk' s)).symm

/-- Maps keep invertible edges. -/
theorem isInvertibleEdge_app (f : X ⟶ Y) {s : X _⦋1⦌} (hs : X.IsInvertibleEdge s) :
    Y.IsInvertibleEdge (f.app _ s) :=
  hs.elim fun I => ⟨(I.map f).ofEq rfl⟩

/-- Coexact triangles, read on maps out of the square. -/
theorem isCoexactTriangle_iff (z : Δ[1] ⊗ Δ[1] ⟶ X) :
    IsCoexactTriangle X (homVertexEquiv _ X z) ↔ IsZeroVertex X (z.app _ (unitSquareVertex 0 1)) ∧
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  have e : homOfVertex (homVertexEquiv _ X z) = z := (homVertexEquiv _ X).symm_apply_apply z
  rw [IsCoexactTriangle, squareCorner, e]

/-- The three corners of the span of the square. -/
theorem mem_squareSpan {i j : Fin 2} (h : ¬(i = 1 ∧ j = 1)) :
    unitSquareVertex.{u} i j ∈ squareSpan.obj _ := by
  rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
  · exact Or.inl fun _ => rfl
  · rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl
    · exact Or.inr fun _ => rfl
    · exact absurd ⟨rfl, rfl⟩ h

/-- A coexact triangle is an initial extension of its span. -/
theorem isInitialOver_of_isCoexactTriangle [Quasicategory X]
    {P : ((ihom (Δ[1] ⊗ Δ[1])).obj X) _⦋0⦌} (hP : IsCoexactTriangle X P) :
    IsInitialOver ((MonoidalClosed.pre squareSpan.ι).app X) P := by
  obtain ⟨z, rfl⟩ := (homVertexEquiv _ X).surjective P
  exact isInitialExtension_squareSpan_of_isPushoutSquare z ((isCoexactTriangle_iff z).1 hP).2

/-- Every square with zero lower left corner has a map out of the cofibre of its upper side. -/
theorem exists_of_isZeroVertex (hX : IsStableCategory X)
    (F : ((ihom (Δ[1] ⊗ Δ[1])).obj X) _⦋0⦌) (hF : IsZeroVertex X (squareCorner X F 0 1)) :
    ∃ s, IsCofiberComparison X F s := by
  have := hX.quasicategory
  obtain ⟨f, rfl⟩ := (homVertexEquiv _ X).surjective F
  rw [squareCorner, show homOfVertex (homVertexEquiv _ X f) = f from
    (homVertexEquiv _ X).symm_apply_apply f] at hF
  obtain ⟨z, hz, hz₀, hpo⟩ := exists_nullPushout hX ((unitSquareEdge 0 0 1 0).map f)
  obtain ⟨b, hb⟩ := exists_invertible_span hz₀ hF hz.symm
  obtain ⟨t, ht⟩ := (isInitialExtension_squareSpan_of_isPushoutSquare z hpo).exists_edge
    (z' := homVertexEquiv _ X f) (Edge.mk b.edge (b.src_eq.trans (pre_app_homVertexEquiv _ _).symm)
      (b.tgt_eq.trans (pre_app_homVertexEquiv _ _).symm))
  refine ⟨_, _, t, (isCoexactTriangle_iff z).2 ⟨hz₀, hpo⟩, fun i j hij => ?_, rfl⟩
  · rw [isEquivalenceEdge_iff]
    let v : (squareSpan : SSet.{u}) _⦋0⦌ := ⟨_, mem_squareSpan hij⟩
    exact cast (congrArg X.IsInvertibleEdge ((congrArg ((evalAt X v).app _) ht).symm.trans
      (congrArg (fun f : _ ⟶ X => f.app _ t.edge) (pre_comp_evalAt squareSpan.ι v))))
      (isInvertibleEdge_app (evalAt X v) hb)

/-- On the span the map of squares is invertible. -/
theorem isInvertibleEdge_restrict [Quasicategory X] {P F : ((ihom (Δ[1] ⊗ Δ[1])).obj X) _⦋0⦌}
    (t : Edge P F) (ht : ∀ i j : Fin 2, ¬(i = 1 ∧ j = 1) →
      IsEquivalenceEdge ((evalAt X (unitSquareVertex i j)).app _ t.edge)) :
    ((ihom (squareSpan : SSet.{u})).obj X).IsInvertibleEdge
      (t.map ((MonoidalClosed.pre squareSpan.ι).app X)).edge :=
  isInvertibleEdge_of_components _ fun k => by
    rw [Edge.map_edge, ← NatTrans.comp_app_apply, pre_comp_evalAt]
    refine cast (congrArg (fun v => X.IsInvertibleEdge ((evalAt X v).app _ t.edge))
      (eq_unitSquareVertex k.1).symm) ((isEquivalenceEdge_iff _).1 (ht _ _ fun h => ?_))
    rcases k.2 with h' | h'
    · exact absurd ((h' 0).symm.trans h.1) (by decide)
    · exact absurd ((h' 0).symm.trans h.2) (by decide)

/-- **The map out of the cofibre is invertible exactly for the pushout squares.** -/
theorem isEquivalenceEdge_iff_isCoexactTriangle [Quasicategory X]
    {F : ((ihom (Δ[1] ⊗ Δ[1])).obj X) _⦋0⦌} {s : X _⦋1⦌} (h : IsCofiberComparison X F s) :
    IsEquivalenceEdge s ↔ IsCoexactTriangle X F := by
  obtain ⟨P, t, hP, ht, rfl⟩ := h
  obtain ⟨f, rfl⟩ := (homVertexEquiv _ X).surjective F
  obtain ⟨p, rfl⟩ := (homVertexEquiv _ X).surjective P
  constructor
  · intro hs
    obtain ⟨I⟩ := nonempty_invStruct_of_edge t (isInvertibleEdge_of_components t fun k => by
      rw [eq_unitSquareVertex k, ← isEquivalenceEdge_iff]
      exact if h : _ then by rwa [h.1, h.2] else ht _ _ h)
    obtain ⟨hp₀, hpo⟩ := (isCoexactTriangle_iff p).1 hP
    refine (isCoexactTriangle_iff f).2 ⟨?_, isPushoutSquare_of_invertible I.inv
      ⟨I.invStructInv.ofEq rfl⟩ hpo⟩
    have e (z : Δ[1] ⊗ Δ[1] ⟶ X) : (evalAt X (unitSquareVertex 0 1)).app _ (homVertexEquiv _ X z) =
        z.app _ (unitSquareVertex 0 1) := (evalAt_app_eq_homOfVertex_app _ _).trans
      (congrArg (fun g : _ ⟶ X => g.app _ (unitSquareVertex 0 1))
        ((homVertexEquiv _ X).symm_apply_apply z))
    exact e f ▸ isZeroVertex_of_iso (@asIso _ _ _ _ _ ((isInvertibleEdge_iff_isIso_homMk
      (t.map (evalAt X (unitSquareVertex 0 1)))).1 ((isEquivalenceEdge_iff _).1
        (ht 0 1 (by decide))))) ((e p).symm ▸ hp₀)
  · intro hF
    obtain ⟨I⟩ := nonempty_invStruct_of_edge _ (isInvertibleEdge_restrict t ht)
    exact (isEquivalenceEdge_iff _).2 (isInvertibleEdge_app _
      ((isInitialOver_of_isCoexactTriangle hP).isInvertibleEdge
        (isInitialOver_of_isCoexactTriangle hF) t I))

/-- **The map out of the cofibre is unique**: two such maps for the same square differ by an
equivalence of the cofibres. -/
theorem exists_compStruct [Quasicategory X] {F : ((ihom (Δ[1] ⊗ Δ[1])).obj X) _⦋0⦌}
    {s s' : X _⦋1⦌} (h : IsCofiberComparison X F s) (h' : IsCofiberComparison X F s') :
    ∃ (a a' c : X _⦋0⦌) (e : Edge a a') (p : Edge a c) (p' : Edge a' c), p.edge = s ∧
      p'.edge = s' ∧ IsEquivalenceEdge e.edge ∧ Nonempty (Edge.CompStruct e p' p) := by
  obtain ⟨P, t, hP, ht, rfl⟩ := h
  obtain ⟨P', t', hP', ht', rfl⟩ := h'
  let π := (MonoidalClosed.pre squareSpan.ι).app X
  obtain ⟨α', hα, hα'⟩ := (isInvertibleEdge_iff_isIso_homMk (t.map π)).1
    (isInvertibleEdge_restrict t ht)
  obtain ⟨β', hβ, hβ'⟩ := (isInvertibleEdge_iff_isIso_homMk (t'.map π)).1
    (isInvertibleEdge_restrict t' ht')
  obtain ⟨ε, hε⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk (t.map π).toTruncated ≫ β')
  obtain ⟨E, hE⟩ := (isInitialOver_of_isCoexactTriangle hP).exists_edge_lift ε
  obtain rfl : E.map π = ε := Edge.ext hE
  obtain ⟨I⟩ := nonempty_invStruct_of_isIso_homMk (E.map π)
    ⟨HomotopyCategory.homMk (t'.map π).toTruncated ≫ α', by
      rw [hε, Category.assoc, reassoc_of% hβ', hα], by
      rw [hε, Category.assoc, reassoc_of% hα', hβ]⟩
  obtain ⟨σ⟩ := (TwoCells.nonempty_compStruct_iff (E.map π) (t'.map π) (t.map π)).2
    (by rw [hε, Category.assoc, hβ', Category.comp_id])
  obtain ⟨τ⟩ := (isInitialOver_of_isCoexactTriangle hP).nonempty_compStruct E t' t σ
  let v := evalAt X (unitSquareVertex 1 1)
  exact ⟨_, _, _, E.map v, t.map v, t'.map v, rfl, rfl, (isEquivalenceEdge_iff _).2
    (isInvertibleEdge_app v ((isInitialOver_of_isCoexactTriangle hP).isInvertibleEdge
      (isInitialOver_of_isCoexactTriangle hP') E I)), ⟨τ.map v⟩⟩

/-- The value of a diagram at a vertex is natural in the target. -/
theorem map_app_evalAt {K : SSet.{u}} (G : X ⟶ Y) (v : K _⦋0⦌) {n : SimplexCategoryᵒᵖ}
    (x : ((ihom K).obj X).obj n) :
    (evalAt Y v).app _ (((ihom K).map G).app _ x) = G.app _ ((evalAt X v).app _ x) := by
  have h : (ihom K).map G ≫ evalAt Y v = evalAt X v ≫ G := by
    rw [comp_evalAt, ← Category.id_comp ((ihom K).map G), MonoidalClosed.uncurry_natural_right,
      MonoidalClosed.uncurry_id_eq_ev, ← Category.assoc]
    rfl
  exact congrArg (fun f : _ ⟶ Y => f.app _ x) h

/-- Exact functors keep coexact triangles. -/
theorem isCoexactTriangle_map {G : X ⟶ Y} (hG : IsExactFunctor G)
    (P : ((ihom (Δ[1] ⊗ Δ[1])).obj X) _⦋0⦌) (hP : IsCoexactTriangle X P) :
    IsCoexactTriangle Y (((ihom _).map G).app _ P) := by
  have h := hG.2 ((unitSquareTriangle 0 1).map (homOfVertex P))
    ((unitSquareTriangle 1 0).map (homOfVertex P)) hP.2
  rw [IsCoexactTriangle, squareCorner, homOfVertex_map]
  exact ⟨hG.1 _ hP.1, (NerveSquare.isPushoutSquare_congr
    (σ₁ := (unitSquareTriangle 0 1).map (homOfVertex P ≫ G))
    (σ₂ := (unitSquareTriangle 1 0).map (homOfVertex P ≫ G)) rfl rfl).2.2.1 h⟩

/-- **Exact functors keep the map out of the cofibre.** -/
theorem map [Quasicategory X] [Quasicategory Y] {G : X ⟶ Y} (hG : IsExactFunctor G)
    {F : ((ihom (Δ[1] ⊗ Δ[1])).obj X) _⦋0⦌} {s : X _⦋1⦌} (h : IsCofiberComparison X F s) :
    IsCofiberComparison Y (((ihom _).map G).app _ F) (G.app _ s) := by
  obtain ⟨P, t, hP, ht, rfl⟩ := h
  refine ⟨_, t.map ((ihom _).map G), isCoexactTriangle_map hG P hP, fun i j hij => ?_,
    map_app_evalAt G (unitSquareVertex 1 1) t.edge⟩
  exact cast (congrArg IsEquivalenceEdge (map_app_evalAt G (unitSquareVertex i j) t.edge).symm)
    ((isEquivalenceEdge_iff _).2 (isInvertibleEdge_app G ((isEquivalenceEdge_iff _).1 (ht i j hij))))

end ComplementaryLemmas.IsCofiberComparison

namespace ComplementaryLemmas.IsNullHomotopy

variable {X : SSet.{u}} {a b c : X _⦋0⦌}

/-- The corners of a null-homotopy of the composite of two maps. -/
theorem corner_eq {F : ((ihom (Δ[1] ⊗ Δ[1])).obj X) _⦋0⦌} {f : Edge a b} {g : Edge b c}
    (h : IsNullHomotopy X F f g) :
    squareCorner X F 0 0 = a ∧ squareCorner X F 1 0 = b ∧ squareCorner X F 1 1 = c :=
  ⟨(Edge.src_eq _).symm.trans ((congrArg (X.δ 1) h.1).trans f.src_eq),
    (Edge.tgt_eq _).symm.trans ((congrArg (X.δ 0) h.1).trans f.tgt_eq),
    (Edge.tgt_eq _).symm.trans ((congrArg (X.δ 0) h.2.1).trans g.tgt_eq)⟩

/-- **A null-homotopy exists** exactly when the composite factors through a zero object. -/
theorem exists_iff [Quasicategory X] (f : Edge a b) (g : Edge b c) :
    (∃ F, IsNullHomotopy X F f g) ↔ ∃ (z : X _⦋0⦌) (p : hoObj a ⟶ hoObj z) (q : hoObj z ⟶ hoObj c),
      IsZeroVertex X z ∧
        p ≫ q = HomotopyCategory.homMk f.toTruncated ≫ HomotopyCategory.homMk g.toTruncated := by
  constructor
  · rintro ⟨F, hF⟩
    obtain ⟨rfl, rfl, rfl⟩ := hF.corner_eq
    obtain ⟨hf, hg, hz⟩ := hF
    obtain rfl := Edge.ext hf
    obtain rfl := Edge.ext hg
    exact ⟨_, _, _, hz, ((TwoCells.nonempty_compStruct_iff _ _ _).1
      ⟨(unitSquareTriangle 0 1).map (homOfVertex F)⟩).trans ((TwoCells.nonempty_compStruct_iff _ _ _).1
        ⟨(unitSquareTriangle 1 0).map (homOfVertex F)⟩).symm⟩
  · rintro ⟨z, p, q, hz, h⟩
    obtain ⟨f₀, rfl⟩ := TwoCells.exists_homMk_eq p
    obtain ⟨g₀, rfl⟩ := TwoCells.exists_homMk_eq q
    obtain ⟨k, hk⟩ := TwoCells.exists_homMk_eq
      (HomotopyCategory.homMk f₀.toTruncated ≫ HomotopyCategory.homMk g₀.toTruncated)
    obtain ⟨τ₁⟩ := (TwoCells.nonempty_compStruct_iff f₀ g₀ k).2 hk.symm
    obtain ⟨τ₂⟩ := (TwoCells.nonempty_compStruct_iff f g k).2 (h.symm.trans hk.symm)
    obtain ⟨w, h₁, h₂⟩ := exists_square_map τ₁ τ₂
    refine ⟨homVertexEquiv _ X w, ?_⟩
    rw [IsNullHomotopy, squareCorner, show homOfVertex (homVertexEquiv _ X w) = w from
      (homVertexEquiv _ X).symm_apply_apply w]
    refine ⟨?_, ?_, ?_⟩
    · rw [← τ₂.d₂, ← h₂]
      exact ((unitSquareTriangle 1 0).map w).d₂.symm
    · rw [← τ₂.d₀, ← h₂]
      exact ((unitSquareTriangle 1 0).map w).d₀.symm
    · exact (NerveSquare.isPushoutSquare_congr (τ₁ := (unitSquareTriangle 0 1).map w)
        (τ₂ := (unitSquareTriangle 1 0).map w) h₁ h₂).2.1 ▸ hz

end ComplementaryLemmas.IsNullHomotopy

end
