import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.PinnedTriangle

/-!
# Adjoints in the homotopy fibre at the diagonal

Let `s : Y ⟶ X` have a section `Δ` such that the edges of `Y` over the diagonal with degenerate
image have adjoints of the same kind.  The paths of `X` from images of points of `Y` are
equivalent to `Y`, so the units and counits lift to them, keeping the marks; in the pinned
homotopy fibre over a point, an edge starting at the diagonal is therefore a left and a right
adjoint.

## Main results

* `HigherCat.Bridge.marksOf_adjunction`
* `HigherCat.Bridge.hasAdjointCells_pinned_pairFibre`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

variable {W : SimplicialObject (SimplicialObject SSet.{u})}

/-- The marks of an edge of a simplex are those of its two vertices. -/
theorem marksOf_edgeOf {N : ℕ} (ω : levelPoint (pinned W) N) {i k : Fin (N + 1)} (hik : i ≤ k) :
    marksOf (edgeOf (pinned W) ω i k) 0 = marksOf ω i ∧
      marksOf (edgeOf (pinned W) ω i k) 1 = marksOf ω k := by
  refine ⟨(marksOf_levelMap _ ω _).trans (congrArg (marksOf ω) rfl),
    (marksOf_levelMap _ ω _).trans (congrArg (marksOf ω) ?_)⟩
  exact sup_eq_right.2 hik

/-- Forgetting marks commutes with maps on points. -/
theorem mapPoint_pinnedι_pinnedMap {W' : SimplicialObject (SimplicialObject SSet.{u})}
    (φ : W ⟶ W') {N : ℕ} (x : levelPoint (pinned W) N) :
    mapPoint (pinnedι W') (mapPoint (pinnedMap φ) x) = mapPoint φ (mapPoint (pinnedι W) x) :=
  congrArg (fun t => mapPoint t x) (pinnedMap_comp_pinnedι φ)

/-- An adjunction has two marks in alternation. -/
theorem marksOf_adjunction (hW : ∀ a, IsSegalSpace (W.obj a))
    (hW' : ∀ b, IsSegalSpace (W ⋙ (evaluation _ _).obj b)) (h : IsPinned (pinned W))
    {ω : levelPoint (pinned W) 4}
    (a : h.Cell (edgeOf (pinned W) ω 1 2) (edgeOf (pinned W) ω 3 4))
    (b : h.Cell (edgeOf (pinned W) ω 0 1) (edgeOf (pinned W) ω 2 3)) (q : Fin 5) :
    marksOf ω q = ![marksOf ω 2, marksOf ω 1, marksOf ω 2, marksOf ω 1, marksOf ω 2] q := by
  have key : ∀ {i k : Fin 5} (_ : h.Cell (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ i) ω)
      (levelMap (SimplexCategory.const ⦋0⦌ ⦋4⦌ k) ω)), marksOf ω i = marksOf ω k := by
    intro i k f
    have e := congrFun (marksOf_eq_of_π₀_eq ((isMarked_pinned hW hW').π₀_eq_of_cell f)) 0
    rwa [marksOf_levelMap, marksOf_levelMap] at e
  fin_cases q
  · exact key (h.startCell (by decide) (by decide) b)
  · rfl
  · rfl
  · exact (key (h.startCell (by decide) (by decide) a)).symm
  · exact (key (h.endCell (by decide) (by decide) a)).symm

variable {X Y : SimplicialObject (SimplicialObject SSet.{u})} (s : Y ⟶ X)

/-- The start of a path and its end have images in one path component. -/
theorem π₀_mapPoint_pairFst {a : ℕ} (z : levelPoint (pairTotal s) a) :
    SSet.π₀.mk (mapPoint s (mapPoint (pairFst s) z)) =
      SSet.π₀.mk (mapPoint (pairProj s) z) :=
  hoPullback.π₀_mk_app_fst_eq ((s.app (op ⦋a⦌)).app (op ⦋0⦌))
    (𝟙 ((X.obj (op ⦋a⦌)).obj (op ⦋0⦌))) z

/-- The end of the inclusion is the point. -/
theorem mapPoint_pairProj_pairIncl (y : levelPoint X 0) {a : ℕ}
    (z : levelPoint (pairFibre s y) a) :
    mapPoint (pairProj s) (mapPoint (pairIncl s y) z) = pointSimplex a y :=
  (congrArg (fun t => mapPoint t z) (pairIncl_comp_pairProj s y)).trans
    (basePoint_app_zero y a _)

variable {s}

/-- The end of a lift of a pinned edge with degenerate image has degenerate underlying edge. -/
theorem isFreeDegenerate_pairProj {e : levelPoint (pinned Y) 1}
    {e' : levelPoint (pinned (pairTotal s)) 1}
    (he : SSet.π₀.mk (mapPoint (pinnedMap (pairFst s)) e') = SSet.π₀.mk e)
    (hd : IsFreeDegenerate (mapPoint s (mapPoint (pinnedι Y) e))) :
    IsFreeDegenerate (mapPoint (pinnedι X) (mapPoint (pinnedMap (pairProj s)) e')) := by
  obtain ⟨z, hz⟩ := hd
  refine ⟨z, Eq.trans ?_ hz⟩
  rw [mapPoint_pinnedι_pinnedMap]
  refine (π₀_mapPoint_pairFst s _).symm.trans (π₀_mapPoint_eq s ?_)
  rw [← mapPoint_pinnedι_pinnedMap]
  exact π₀_mapPoint_eq _ he

variable (hX : ∀ a, IsSegalSpace (X.obj a)) (hX' : ∀ b, IsSegalSpace (X ⋙ (evaluation _ _).obj b))
  (hY : ∀ a, IsSegalSpace (Y.obj a)) (hY' : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

include hX hY in
/-- The paths are equivalent to their starts. -/
theorem isWeakEquivalence_pairFst (a b : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (((pairFst s).app a).app b) := by
  have := (hX a).kanComplex_obj b
  have := (hY a).kanComplex_obj b
  exact isWeakEquivalence_hoPullback_fst_of_isIso ((s.app a).app b) (𝟙 ((X.obj a).obj b))

include hX hY in
/-- A point of the pinned paths is determined up to paths by its marks and its start. -/
theorem π₀_eq_of_pairFst {a : ℕ} {x x' : levelPoint (pinned (pairTotal s)) a}
    (hm : marksOf x = marksOf x')
    (e : SSet.π₀.mk (mapPoint (pinnedMap (pairFst s)) x) =
      SSet.π₀.mk (mapPoint (pinnedMap (pairFst s)) x')) :
    SSet.π₀.mk x = SSet.π₀.mk x' := by
  have hQ := isSegalSpace_pairTotal_row (s := s) hX hY
  have := (isSegalSpace_pinned_row hY (op ⦋a⦌)).kanComplex_obj (op ⦋0⦌)
  have := (isSegalSpace_marksRow (pairTotal s) (op ⦋a⦌)).kanComplex_obj (op ⦋0⦌)
  have := (isSegalSpace_marksRow Y (op ⦋a⦌)).kanComplex_obj (op ⦋0⦌)
  exact π₀_eq_of_discrete _ (isWeakEquivalence_marksRowMap Y (op ⦋a⦌) (op ⦋0⦌))
    (isHomotopyPullback_pinnedMap hY hQ (isWeakEquivalence_pairFst hX hY) (op ⦋a⦌) (op ⦋0⦌))
    e (congrArg SSet.π₀.mk hm)

/-- An edge of the pinned homotopy fibre at the diagonal satisfies the hypotheses on the edges of
`Y` with adjoints. -/
theorem isFreeDegenerate_pairFst {Δ : X ⟶ Y} (y : levelPoint X 0)
    (o : levelPoint (pairFibre s y) 0)
    (ho : mapPoint (pairIncl s y) o = mapPoint (Δ ≫ pairLift s) y)
    (c : levelPoint (pinned (pairFibre s y)) 1)
    (hc : SSet.π₀.mk (startOf c) = SSet.π₀.mk (markedPoint o)) :
    IsFreeDegenerate (mapPoint s (mapPoint (pinnedι Y)
        (mapPoint (pinnedMap (pairFst s)) (mapPoint (pinnedMap (pairIncl s y)) c)))) ∧
      ∃ w : levelPoint X 0, SSet.π₀.mk (levelMap (SimplexCategory.δ (1 : Fin 2))
        (mapPoint (pinnedι Y) (mapPoint (pinnedMap (pairFst s))
          (mapPoint (pinnedMap (pairIncl s y)) c)))) = SSet.π₀.mk (mapPoint Δ w) := by
  have hι : mapPoint (pinnedι Y)
      (mapPoint (pinnedMap (pairFst s)) (mapPoint (pinnedMap (pairIncl s y)) c)) =
      mapPoint (pairFst s) (mapPoint (pairIncl s y) (mapPoint (pinnedι (pairFibre s y)) c)) := by
    rw [mapPoint_pinnedι_pinnedMap, mapPoint_pinnedι_pinnedMap]
  refine ⟨⟨y, ?_⟩, y, ?_⟩
  · rw [hι, π₀_mapPoint_pairFst, mapPoint_pairProj_pairIncl]
  · have hs : SSet.π₀.mk (mapPoint (pinnedι (pairFibre s y)) (startOf c)) = SSet.π₀.mk o :=
      (π₀_mapPoint_eq (pinnedι (pairFibre s y)) hc).trans
        (congrArg SSet.π₀.mk (mapPoint_pinnedι_markedPoint o))
    have hΔ : mapPoint (pairFst s) (mapPoint (pairIncl s y) o) = mapPoint Δ y := by
      rw [ho]
      exact congrArg (fun t => mapPoint (Δ ≫ t) y) (pairLift_comp_pairFst s) |>.trans
        (by rw [Category.comp_id])
    have hθ : levelMap (SimplexCategory.δ (1 : Fin 2)) (mapPoint (pinnedι Y)
          (mapPoint (pinnedMap (pairFst s)) (mapPoint (pinnedMap (pairIncl s y)) c))) =
        mapPoint (pairFst s) (mapPoint (pairIncl s y)
          (mapPoint (pinnedι (pairFibre s y)) (startOf c))) := by
      rw [hι, levelMap_mapPoint (pairFst s), levelMap_mapPoint (pairIncl s y),
        levelMap_mapPoint (pinnedι (pairFibre s y)), startOf,
        show SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) by decide]
    rw [hθ, ← hΔ]
    exact π₀_mapPoint_eq (pairFst s) (π₀_mapPoint_eq (pairIncl s y) hs)

include hX hY hY' in
/-- Units and counits with the triangle identities lift to the pinned paths, keeping two marks. -/
theorem exists_pairTotal_lift (hW : IsPinned (pinned (pairTotal s))) (h : IsPinned (pinned Y))
    {ω : levelPoint (pinned Y) 4}
    {a : h.Cell (edgeOf (pinned Y) ω 1 2) (edgeOf (pinned Y) ω 3 4)}
    {b : h.Cell (edgeOf (pinned Y) ω 0 1) (edgeOf (pinned Y) ω 2 3)} [IsIso a] [IsIso b]
    {η : h.Cell (edgeOf (pinned Y) ω 1 1) (edgeOf (pinned Y) ω 1 3)}
    {ε : h.Cell (edgeOf (pinned Y) ω 0 2) (edgeOf (pinned Y) ω 2 2)}
    (hd : h.IsTriangleData a b η ε) (u v : levelPoint (pairTotal s) 0)
    (hu : mapPoint (pairFst s) u = marksOf ω 1) (hv : mapPoint (pairFst s) v = marksOf ω 2) :
    ∃ (Ω : levelPoint (pinned (pairTotal s)) 4)
      (A : hW.Cell (edgeOf (pinned (pairTotal s)) Ω 1 2) (edgeOf (pinned (pairTotal s)) Ω 3 4))
      (B : hW.Cell (edgeOf (pinned (pairTotal s)) Ω 0 1) (edgeOf (pinned (pairTotal s)) Ω 2 3))
      (_ : IsIso A) (_ : IsIso B)
      (Η : hW.Cell (edgeOf (pinned (pairTotal s)) Ω 1 1) (edgeOf (pinned (pairTotal s)) Ω 1 3))
      (Ε : hW.Cell (edgeOf (pinned (pairTotal s)) Ω 0 2) (edgeOf (pinned (pairTotal s)) Ω 2 2)),
      hW.IsTriangleData A B Η Ε ∧ marksOf Ω = ![v, u, v, u, v] ∧
        ∀ i k, SSet.π₀.mk (mapPoint (pinnedMap (pairFst s))
          (edgeOf (pinned (pairTotal s)) Ω i k)) = SSet.π₀.mk (edgeOf (pinned Y) ω i k) := by
  obtain ⟨Ω, A, B, hA, hB, Η, Ε, hD, hΩ, eΩ⟩ := exists_isTriangleData_lift hY
    (isSegalSpace_pairTotal_row hX hY) (isWeakEquivalence_pairFst hX hY) hW h hd u v fun q => by
      rw [marksOf_adjunction hY hY' h a b q, ← hu, ← hv]
      fin_cases q <;> rfl
  exact ⟨Ω, A, B, hA, hB, Η, Ε, hD, hΩ, fun i k =>
    (congrArg SSet.π₀.mk (IsPinned.mapPoint_edgeOf _ Ω i k)).trans
      (IsMarked.π₀_levelMap_eq _ eΩ)⟩

include hX hY in
/-- An edge of the pinned paths with the marks and, up to paths, the start of another is the other
up to paths. -/
theorem π₀_edgeOf_eq_of_pairFst {N : ℕ} {Ω : levelPoint (pinned (pairTotal s)) N}
    {i k : Fin (N + 1)} (hik : i ≤ k) {jc : levelPoint (pinned (pairTotal s)) 1}
    (hi : marksOf Ω i = marksOf jc 0) (hk : marksOf Ω k = marksOf jc 1)
    (e : SSet.π₀.mk (mapPoint (pinnedMap (pairFst s)) (edgeOf (pinned (pairTotal s)) Ω i k)) =
      SSet.π₀.mk (mapPoint (pinnedMap (pairFst s)) jc)) :
    SSet.π₀.mk (edgeOf (pinned (pairTotal s)) Ω i k) = SSet.π₀.mk jc := by
  refine π₀_eq_of_pairFst hX hY (funext fun v => ?_) e
  fin_cases v
  · exact (marksOf_edgeOf Ω hik).1.trans hi
  · exact (marksOf_edgeOf Ω hik).2.trans hk

include hX hX' in
/-- An edge of the pinned paths whose marks lie over the point and whose start has degenerate
image has a triangle over it with degenerate long side. -/
theorem exists_pairProj_triangle (y : levelPoint X 0) {e : levelPoint (pinned Y) 1}
    {Ω : levelPoint (pinned (pairTotal s)) 4} {i k : Fin 5} (hik : i ≤ k)
    (he : SSet.π₀.mk (mapPoint (pinnedMap (pairFst s)) (edgeOf (pinned (pairTotal s)) Ω i k)) =
      SSet.π₀.mk e)
    (hd : IsFreeDegenerate (mapPoint s (mapPoint (pinnedι Y) e)))
    (hi : mapPoint (pairProj s) (marksOf Ω i) = y) (hk : mapPoint (pairProj s) (marksOf Ω k) = y) :
    ∃ t : levelPoint (pinned X) 2, SSet.π₀.mk (edgeOf (pinned X) t 0 1) =
        SSet.π₀.mk (mapPoint (pinnedMap (pairProj s)) (edgeOf (pinned (pairTotal s)) Ω i k)) ∧
      SSet.π₀.mk (edgeOf (pinned X) t 0 2) = SSet.π₀.mk (pointSimplex 1 (markedPoint y)) := by
  refine exists_triangle_of_isFreeDegenerate hX hX' _ y (fun v => ?_)
    (isFreeDegenerate_pairProj he hd)
  rw [marksOf_mapPoint]
  fin_cases v
  · exact (congrArg (mapPoint (pairProj s)) (marksOf_edgeOf Ω hik).1).trans hi
  · exact (congrArg (mapPoint (pairProj s)) (marksOf_edgeOf Ω hik).2).trans hk

include hX hX' hY hY' in
/-- Over the diagonal, edges of the pinned homotopy fibre have adjoints. -/
theorem hasAdjointCells_pinned_pairFibre {Δ : X ⟶ Y} (hΔ : Δ ≫ s = 𝟙 X)
    (H : HasDiagonalAdjoints s Δ) (y : levelPoint X 0) (o : levelPoint (pairFibre s y) 0)
    (ho : mapPoint (pairIncl s y) o = mapPoint (Δ ≫ pairLift s) y)
    (c : levelPoint (pinned (pairFibre s y)) 1)
    (hc : SSet.π₀.mk (startOf c) = SSet.π₀.mk (markedPoint o)) :
    HasAdjointCells (pinned (pairFibre s y)) c := by
  have hB := isBasedFibre_pinned y hX hX' hY hY' Δ hΔ o ho
  have hW' := (isMarked_pinned hY hY').isPinned
  let jc := mapPoint (pinnedMap (pairIncl s y)) c
  let q₀ := mapPoint (pinnedMap (pairFst s)) jc
  obtain ⟨h₁, h₂⟩ := isFreeDegenerate_pairFst y o ho c hc
  obtain ⟨⟨ω, a, b, _, _, η, ε, hd, e₁₂, d₂₃⟩, ω', a', b', _, _, η', ε', hd', e₂₃, d₁₂⟩ :=
    H hW' q₀ h₁ h₂
  have hy : ∀ v, mapPoint (pairProj s) (marksOf jc v) = y := fun v =>
    (congrArg (mapPoint (pairProj s)) (marksOf_mapPoint c v)).trans
      ((mapPoint_pairProj_pairIncl s y _).trans (IsBasedFibre.pointSimplex_zero y))
  constructor
  · have m₁ := congrFun (marksOf_eq_of_π₀_eq e₁₂) (0 : Fin 2)
    have m₂ := congrFun (marksOf_eq_of_π₀_eq e₁₂) (1 : Fin 2)
    rw [(marksOf_edgeOf ω (by decide)).1] at m₁
    rw [(marksOf_edgeOf ω (by decide)).2] at m₂
    obtain ⟨Ω, A, B, _, _, Η, Ε, hD, hΩ, image⟩ := exists_pairTotal_lift hX hY hY'
      hB.markedQ.isPinned hW' hd (marksOf jc 0) (marksOf jc 1)
      ((marksOf_mapPoint jc 0).symm.trans m₁.symm) ((marksOf_mapPoint jc 1).symm.trans m₂.symm)
    have e := π₀_edgeOf_eq_of_pairFst hX hY (by decide) (congrFun hΩ 1) (congrFun hΩ 2)
      ((image 1 2).trans e₁₂)
    obtain ⟨t, t₂, t₁⟩ := exists_pairProj_triangle hX hX' y (by decide) (image 2 3) d₂₃
      ((congrArg _ (congrFun hΩ 2)).trans (hy 1)) ((congrArg _ (congrFun hΩ 3)).trans (hy 0))
    exact hB.exists_rightAdjoint hD c e hc t t₂ t₁
  · have m₁ := congrFun (marksOf_eq_of_π₀_eq e₂₃) (0 : Fin 2)
    have m₂ := congrFun (marksOf_eq_of_π₀_eq e₂₃) (1 : Fin 2)
    rw [(marksOf_edgeOf ω' (by decide)).1] at m₁
    rw [(marksOf_edgeOf ω' (by decide)).2] at m₂
    obtain ⟨Ω, A, B, _, _, Η, Ε, hD, hΩ, image⟩ := exists_pairTotal_lift hX hY hY'
      hB.markedQ.isPinned hW' hd' (marksOf jc 1) (marksOf jc 0)
      ((marksOf_mapPoint jc 1).symm.trans
        (m₂.symm.trans (marksOf_adjunction hY hY' hW' a' b' 3)))
      ((marksOf_mapPoint jc 0).symm.trans m₁.symm)
    have e := π₀_edgeOf_eq_of_pairFst hX hY (by decide) (congrFun hΩ 2) (congrFun hΩ 3)
      ((image 2 3).trans e₂₃)
    obtain ⟨t, t₂, t₁⟩ := exists_pairProj_triangle hX hX' y (by decide) (image 1 2) d₁₂
      ((congrArg _ (congrFun hΩ 1)).trans (hy 1)) ((congrArg _ (congrFun hΩ 2)).trans (hy 0))
    exact hB.exists_leftAdjoint hD c e hc t t₂ t₁

end HigherCat.Bridge
