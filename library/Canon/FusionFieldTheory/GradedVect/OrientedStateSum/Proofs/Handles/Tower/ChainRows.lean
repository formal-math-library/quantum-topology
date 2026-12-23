/-
The rows of pinned edges of a step of the chains of the levels.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Assembly.LevelChains
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.StepRows
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Reversed
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.SlabSteps
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.StepRow
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.StepValue

/-!
# The rows of the steps of the chains

The row of a step of a tower in a model has empty outer vertices and outer sides joined to
degenerate arrows.  So it gives two rows of pinned edges with a cell between them that is
invertible on both outer sides, and in the loops at the empty slices the long side of this cell
is the morphism of the step, up to one isomorphism at each end.

## Main definitions

* `FusionFieldTheory.Handles.Tower.StepRows`: the rows of pins of a row read as a given morphism.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_rows_of_stepVertex`: the rows of a step.
* `FusionFieldTheory.Handles.Tower.LevelChains.exists_reversedStepRows`: **the rows of a step of
  the chain of minus the height.**
* `FusionFieldTheory.Handles.Tower.LevelChains.exists_forwardStepRows`: **the rows of a step of
  the chain of the height.**
-/

open Bundle Set CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  HigherBord HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace Surface.StandardModel
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable (pt isMarked_cells objMark placeInv)
open scoped ContDiff

noncomputable section

namespace FusionFieldTheory.Handles.Tower

open CosliceTwo SimplexFamily Stabilise

/-- The leg of empty slices. -/
abbrev sliceLeg (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) :=
  (curryMap (closedCells.ofZero 1 (n := 2) A)).app (op ⦋0⦌)

section Abstract

variable {X : NUpleSimplicialSpace.{0} 2} (hX : IsCompleteNFoldSegal X)
  {F : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {l : F ⟶ X.curry _⦋0⦌}
  {c : (Functor.const _).obj Δ[0] ⟶ F} {u : X.Obj}
  (hu : c ≫ l = X.objPoint u ≫ (curryMap (𝟙 X)).app (op ⦋0⦌))

/-- The rows of pins of a row `R`, whose long sides are read in the loops as the morphism `f`. -/
structure StepRows (R : ((X.curry _⦋3⦌).obj (op bandIndex)) _⦋0⦌) {a b : hoCat (legsHom l l)}
    (f : a ⟶ b) where
  /-- The pins of the row. -/
  Q : VertexPaths (Y := X.cells 1) (N := op ⦋3⦌) (a := op ⦋1⦌)
    (((placeInv X (op ⦋3⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) R)
  /-- The long side of the first row. -/
  t₁ : pt hX u ⟶ pt hX u
  /-- The long side of the second row. -/
  t₂ : pt hX u ⟶ pt hX u
  /-- The long side of the first row as an arrow at the object. -/
  θ₁ : (⟨(ofPoint (edgeSource (pinned (X.cells 1) _⦋3⦌)
      (HigherCat.Bridge.pinPoint Q))).edge (by decide : (0 : Fin 4) ≤ 3)⟩ :
    HoPoint ((isMarked_cells hX).isPinned.segal 1)) ≅ t₁.point
  /-- The long side of the second row as an arrow at the object. -/
  θ₂ : (⟨(ofPoint (edgeTarget (pinned (X.cells 1) _⦋3⦌)
      (HigherCat.Bridge.pinPoint Q))).edge (by decide : (0 : Fin 4) ≤ 3)⟩ :
    HoPoint ((isMarked_cells hX).isPinned.segal 1)) ≅ t₂.point
  /-- The long side of the cell between the rows. -/
  σt : t₁ ⟶ t₂
  /-- The first long side in the loops. -/
  κ₁ : (legsLoops hX hu).obj t₁ ≅ a
  /-- The second long side in the loops. -/
  κ₂ : (legsLoops hX hu).obj t₂ ≅ b
  mark_zero : Q.mark (0 : Fin 4) = objMark X u
  mark_three : Q.mark (3 : Fin 4) = objMark X u
  isIso_first : IsIso ((rowCells hX Q).at_ (by decide : (0 : Fin 4) ≤ 1))
  isIso_last : IsIso ((rowCells hX Q).at_ (by decide : (2 : Fin 4) ≤ 3))
  square : θ₁.hom ≫ σt = (rowCells hX Q).at_ (by decide : (0 : Fin 4) ≤ 3) ≫ θ₂.hom
  reading : (legsLoops hX hu).map σt ≫ κ₂.hom = κ₁.hom ≫ f
  /-- The long sides are the edges of the rows: their comparisons only rename these. -/
  edges : (∃ e, θ₁ = eqToIso e) ∧ ∃ e, θ₂ = eqToIso e
  /-- The outer pins run on the leg, and both long sides are read in the loops along the straight
  path which moves the side along them. -/
  straight : ∃ (ρ₀ ρ₃ : Δ[1] ⟶ F.obj (op bandIndex))
    (w₀ : (SSet.const (rowSide R (by decide : (0 : Fin 4) ≤ 3)) : Δ[0] ⟶ _) ≫
      X.ends.app (op bandIndex) = pathSpace.ofHom (lift ρ₀ ρ₃ ≫
        (l ⊗ₘ l).app (op bandIndex)) ≫ pathSpace.ev _ 0),
    Q.path (0 : Fin 4) = ρ₀ ≫ l.app _ ≫ (placeInv X (op ⦋0⦌)).app (op ⦋1⦌) ∧
    Q.path (3 : Fin 4) = ρ₃ ≫ l.app _ ≫ (placeInv X (op ⦋0⦌)).app (op ⦋1⦌) ∧
    IsReadAlong (arrLoopsIso hX hu)
      (straightPath (rowSide R (by decide : (0 : Fin 4) ≤ 3)) (lift ρ₀ ρ₃) w₀ :
        Δ[1] ⟶ (legsHom l l).zeroSlice _⦋1⦌) 0 κ₁ ∧
    IsReadAlong (arrLoopsIso hX hu)
      (straightPath (rowSide R (by decide : (0 : Fin 4) ≤ 3)) (lift ρ₀ ρ₃) w₀ :
        Δ[1] ⟶ (legsHom l l).zeroSlice _⦋1⦌) 1 κ₂

include hu in
/-- **The rows of a row with vertices on a contractible leg**, with an edge read as the long side
in the loops. -/
theorem exists_stepRows_of_contractible (kF : ∀ K, SSet.KanComplex (F.obj K))
    (cF : ∀ K, IsWeakEquivalence (toUnit (F.obj K)))
    (R : ((X.curry _⦋3⦌).obj (op bandIndex)) _⦋0⦌)
    (hv : ∀ v : Fin 4, v = 0 ∨ v = 3 → ∃ z : (F.obj (op bandIndex)) _⦋0⦌,
      (l.app (op bandIndex)).app (op ⦋0⦌) z = rowVertex R v)
    (Γ₁ Γ₃ : Δ[1] ⟶ (X.curry _⦋1⦌).obj (op bandIndex))
    (hΓ₁ : intervalVertex 0 ≫ Γ₁ = SSet.const (rowSide R (by decide : (0 : Fin 4) ≤ 1)))
    (hΓ₃ : intervalVertex 0 ≫ Γ₃ = SSet.const (rowSide R (by decide : (2 : Fin 4) ≤ 3)))
    (c₁ c₃ : ((X.curry _⦋1⦌).obj (op (zeroIndex 1))) _⦋0⦌)
    (hc₁ : intervalVertex 1 ≫ Γ₁ =
      SSet.const (((X.curry _⦋1⦌).map (toZero bandIndex).op).app (op ⦋0⦌) c₁))
    (hc₃ : intervalVertex 1 ≫ Γ₃ =
      SSet.const (((X.curry _⦋1⦌).map (toZero bandIndex).op).app (op ⦋0⦌) c₃))
    {Z : NUpleSimplicialSpace.{0} 1} (S : Z ⟶ legsHom l l) (o : (Z.zeroSlice _⦋1⦌) _⦋0⦌)
    {x x' : Z.Obj} (hx : edgeSource Z.zeroSlice o = Z.objZero x)
    (hx' : edgeTarget Z.zeroSlice o = Z.objZero x')
    {side : ((X.curry _⦋1⦌).obj (op bandIndex)) _⦋0⦌}
    (hside : rowSide R (by decide : (0 : Fin 4) ≤ 3) = side)
    (ho : ∀ v z hy, (S.app (op bandIndex)).app (op ⦋0⦌) o =
      hoPullback.vertex (f := X.ends.app (op bandIndex))
        (g := (l ⊗ₘ l).app (op bandIndex)) side (v, z) hy) :
    Nonempty (StepRows hX hu R ((hoCat.map S).map (hoCat.homOfEdge o hx hx'))) := by
  let K : (Fin 1 → SimplexCategory)ᵒᵖ := op bandIndex
  have hb : (SSet.const (SSet.yonedaEquiv (c.app K)) : Δ[0] ⟶ F.obj K) = c.app K :=
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)
  have := kF K
  obtain ⟨z₀, hz₀⟩ := hv 0 (Or.inl rfl)
  obtain ⟨z₃, hz₃⟩ := hv 3 (Or.inr rfl)
  obtain ⟨ρ₀, hρ₀, hρ₀'⟩ :=
    exists_path_of_isWeakEquivalence_toUnit (cF K) z₀ (SSet.yonedaEquiv (c.app K))
  obtain ⟨ρ₃, hρ₃, hρ₃'⟩ :=
    exists_path_of_isWeakEquivalence_toUnit (cF K) z₃ (SSet.yonedaEquiv (c.app K))
  subst hside
  obtain ⟨Q, t₁, t₂, θ₁, θ₂, σt, hQ₀, hQ₃, hi₁, hi₃, hσt, hθ, hloops⟩ :=
    exists_stepRows hX hu R ρ₀ ρ₃ hz₀ hz₃ hρ₀ hρ₃ (hρ₀'.trans hb) (hρ₃'.trans hb) Γ₁ Γ₃
      hΓ₁ hΓ₃ c₁ c₃ hc₁ hc₃
  obtain ⟨κ₁, κ₂, hκ, w₀, k₁, k₂⟩ := hloops S o hx hx' (ho z₀ z₃)
  exact ⟨⟨Q, t₁, t₂, θ₁, θ₂, σt, κ₁, κ₂, hQ₀.1, hQ₃.1, hi₁, hi₃, hσt, hκ, hθ,
    ρ₀, ρ₃, w₀, hQ₀.2, hQ₃.2, k₁, k₂⟩⟩

/-- The image of a point under a map equal to another. -/
theorem app_eq_of_map_eq {U V : NUpleSimplicialSpace.{0} 1} {f g : U ⟶ V} (h : f = g)
    {K : (Fin 1 → SimplexCategory)ᵒᵖ} {x : (U.obj K) _⦋0⦌} {y : (V.obj K) _⦋0⦌}
    (hx : (f.app K).app (op ⦋0⦌) x = y) : (g.app K).app (op ⦋0⦌) x = y := by
  subst h
  exact hx

end Abstract

variable {X : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (α : PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3 ⟶ A)
  (hA : IsCompleteNFoldSegal (closedCells 1 (n := 2) A))
  {u : (closedCells 1 (n := 2) A).Obj}
  {c : (Functor.const _).obj Δ[0] ⟶ (onesCells 1 (n := 2) (A.obj (0 : ℕ))).curry _⦋0⦌}
  (hu : c ≫ sliceLeg A = (closedCells 1 (n := 2) A).objPoint u ≫
    (curryMap (𝟙 (closedCells 1 (n := 2) A))).app (op ⦋0⦌))
  (kA : ∀ K, SSet.KanComplex (((onesCells 1 (n := 2) (A.obj (0 : ℕ))).curry _⦋0⦌).obj K))
  (cA : ∀ K, IsWeakEquivalence
    (toUnit (((onesCells 1 (n := 2) (A.obj (0 : ℕ))).curry _⦋0⦌).obj K)))
  (p : closedCells 2 (n := 1) A = legsHom (sliceLeg A) (sliceLeg A))
  {S : closedCells 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3) ⟶
    legsHom (sliceLeg A) (sliceLeg A)} (hS : closedCellsMap 2 (n := 1) α ≫ eqToHom p = S)

include kA cA hS in
/-- **The rows of a step.** When the function has no critical point in the band outside the slab,
the row of the step gives two rows of pinned edges, and the morphism of the step is read as their
long sides in the loops. -/
theorem exists_rows_of_stepVertex {T : EuclideanSpace ℝ (Fin 3) → ℝ} (hT : ContDiff ℝ ∞ T)
    {r : ℝ} {hr : 0 < r} (hr1 : r ≤ 1) {ks : Fin 2 → ℝ} {hks : Monotone ks}
    (hK : IsCompact {q | T q ∈ Icc (ks 0 - r) (ks 1 + r)})
    (hregion : ∀ q, T q ∈ Icc (ks 0 - r) (ks 1 + r) → |q 0| < 2 ∧ |q 1| < 2) {a b : ℝ}
    (hends : ∀ q, T q ∈ Icc (ks 0 - r) (ks 1 + r) → |q 0 - a| ≤ r ∨ |q 0 - b| ≤ r →
      fderiv ℝ T q (EuclideanSpace.single 1 1) ≠ 0 ∨ fderiv ℝ T q (EuclideanSpace.single 2 1) ≠ 0)
    (hout : ∀ q, T q ∈ Icc (ks 0 - r) (ks 1 + r) → q 0 ≤ a + r ∨ b - r ≤ q 0 →
      fderiv ℝ T q ≠ 0)
    {hxs : Monotone ![-4, a, b, 4]}
    {e : C({q : EuclideanSpace ℝ (Fin 3) // ks 0 - r < T q ∧ T q < ks 1 + r},
      OrthonormalFrameB 3 E)}
    {s : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
      (op stepIndex)) _⦋0⦌}
    (hsI : s.1.1 = stepIntervals _ hxs ks hks hr) (hsG : s.1.2 0 = heightGraph T e)
    {x x' : (closedCells 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)).Obj}
    {q : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
      (op (loopIndex 2 ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))))) _⦋0⦌}
    (hq : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map stepFace.op).app
      (op ⦋0⦌) s = q)
    (hqf : closedCells.HasUnitFaces 2 (n := 1) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)
      ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) q)
    (hs : edgeSource (closedCells 2 (n := 1)
        (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)).zeroSlice
        (loopedCell _ ⦋1⦌ q hqf) = NUpleSimplicialSpace.objZero _ x)
    (ht : edgeTarget (closedCells 2 (n := 1)
        (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)).zeroSlice
        (loopedCell _ ⦋1⦌ q hqf) = NUpleSimplicialSpace.objZero _ x') :
    ∃ (h : closedCells.HasUnitFaces 1 (n := 2) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)
        ((consFunctor 1).obj (⦋3⦌, bandIndex))
        ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map rowFace.op).app
          (op ⦋0⦌) s)),
      Nonempty (StepRows hA hu (rowCell α h)
        ((hoCat.map S).map (loopedHom q hqf hs ht))) := by
  refine (exists_stepRow α hr1 hregion hsI hsG).elim fun R hR => hR.elim fun h hR' => ?_
  have hR := hR'.1
  subst hR
  have htri := hR'.2.1
  have hvert := hR'.2.2.2
  refine (exists_stepCut α hT hr hr1 hks hK hregion hends hout hxs e hsI hsG).elim fun htc hC =>
    hC.elim fun c₁ hC => hC.elim fun c₃ hC => hC.elim fun Γ₁ hC => hC.elim fun Γ₃ hC =>
      hC.elim fun ρ₀ hC => hC.elim fun ρ₃ hC => ?_
  have hΓ₁ := hC.2.1
  have hΓ₃ := hC.2.2.1
  have hc₁ := hC.2.2.2.1
  have hc₃ := hC.2.2.2.2.1
  have hside : ∀ {v w : Fin 4} (hvw : v ≤ w) (d : ⦋2⦌ ⟶ ⦋3⦌) (i : Fin 3),
      (SimplexCategory.δ i ≫ d).toOrderHom 0 = v → (SimplexCategory.δ i ≫ d).toOrderHom 1 = w →
      rowSide (rowCell α h) hvw =
        (((closedCells 1 (n := 2) A).curry.δ i).app (op bandIndex)).app (op ⦋0⦌)
          (triangleCell α (htc d)) := fun hvw d i h₀ h₁ =>
    (rowSide_eq_δ_map (rowCell α h) hvw d i h₀ h₁).trans (congrArg
      ((((closedCells 1 (n := 2) A).curry.δ i).app (op bandIndex)).app (op ⦋0⦌)) (htri d (htc d)))
  subst hq
  have k1 := fun
      (v z : (((onesCells 1 (n := 2) (A.obj (0 : ℕ))).curry _⦋0⦌).obj (op bandIndex)) _⦋0⦌)
      hy => app_eq_of_map_eq hS (comp_eqToHom_app_of_heq (closedCellsMap 2 (n := 1) α) p
        (heq_loopedCell_longSide α (htc (SimplexCategory.δ 2)) hqf v z hy))
  exact ⟨h, exists_stepRows_of_contractible hA hu kA cA (rowCell α h) hvert Γ₁ Γ₃
    (hΓ₁.trans (congrArg SSet.const (hside _ (SimplexCategory.δ 2) 2 rfl rfl).symm))
    (hΓ₃.trans (congrArg SSet.const (hside _ (SimplexCategory.δ 0) 0 rfl rfl).symm))
    c₁ c₃ hc₁ hc₃ S (loopedCell _ ⦋1⦌ _ hqf) hs ht
    (hside _ (SimplexCategory.δ 2) 1 rfl rfl) k1⟩

namespace LevelChains

variable {X₂ Q₂ : Type} [TopologicalSpace X₂] {E₂ : X₂ → Type} [∀ x, NormedAddCommGroup (E₂ x)]
  [∀ x, InnerProductSpace ℝ (E₂ x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E₂)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E₂] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E₂]
  {Q₃ : Type} {φ : Q₂ → OrthonormalFrameB 2 E₂} {φ' : Q₃ → OrthonormalFrameB 3 E}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E₂ × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E}
  {hΦ : IsStabilisingIso Φ} {g : ℕ} {σ : Equiv.Perm (Fin g)} {lam : Fin g → ℝ}
  {d : Fin (g + 1) → ℝ} {η : ℝ} {M : SlabMargins σ lam d η} (L : LevelChains φ φ' hΦ M)

include kA cA hS in
/-- **The rows of a step of the chain of minus the height.** The step of the slab `i` is cut at
the ends of the slab, and the morphism of the step in the reversed chain is read as the long sides
of its rows. -/
theorem exists_reversedStepRows (i : Fin g)
    (hk : (σ i).succ.succ.rev ≤ (σ i).castSucc.succ.rev) :
    ∃ (hks : Monotone ![-L.ts (σ i).succ.succ, -L.ts (σ i).castSucc.succ])
      (e' : C({q : EuclideanSpace ℝ (Fin 3) //
        -L.ts (σ i).succ.succ - L.ε < -height g lam q ∧
        -height g lam q < -L.ts (σ i).castSucc.succ + L.ε}, OrthonormalFrameB 3 E))
      (s : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
        (op stepIndex)) _⦋0⦌),
      s.1.1 = stepIntervals _ (monotone_slabValues i) _ hks L.pos ∧
      s.1.2 0 = heightGraph (fun q => -height g lam q) e' ∧
      (∀ q h, e' ⟨q, h⟩ = L.F₀ q) ∧
      ∃ h, Nonempty (StepRows hA hu (rowCell (s := s) α h)
        ((hoCat.map S).map (L.a' _ _ hk))) := by
  have hlam : ∀ j, 0 ≤ lam j := fun j => (M.lam_pos j).le
  have hks : Monotone ![-L.ts (σ i).succ.succ, -L.ts (σ i).castSucc.succ] := by
    refine Fin.monotone_iff_le_succ.2 fun j => ?_
    fin_cases j
    exact neg_le_neg (L.mono (Fin.succ_le_succ_iff.2 (σ i).castSucc_le_succ))
  obtain ⟨e', s, hsI, hsG, he, -, hface⟩ := exists_reversedStepVertex hlam M.last M.regular
    M.slice M.region L.mono L.pos L.le_eta L.le_one L.succ_eq _ L.t'_intervals L.t'_graph (σ i) i
    (monotone_slabValues i) hks
  obtain ⟨hK, hreg', hends, hout⟩ := reversedSlab_conditions hlam M.strictMono.monotone M.last
    L.le_eta M.slice M.region i (σ i) (M.outer i)
  rw [← L.succ_eq, ← L.succ_eq] at hK hreg' hends hout
  obtain ⟨hs, ht, hak⟩ := L.a'_eq _ _ hk
  refine ⟨hks, e', s, hsI, hsG, fun q h => (he q ⟨?_, ?_⟩ h).symm, ?_⟩
  · have := L.mono (Fin.le_last (σ i).succ.succ)
    rw [Fin.rev_zero]
    linarith [h.1]
  · have := L.mono (Fin.zero_le (σ i).castSucc.succ)
    rw [Fin.rev_last]
    linarith [h.2]
  rw [hak]
  exact exists_rows_of_stepVertex α hA hu kA cA p hS (contDiff_height hlam).neg L.le_one hK hreg'
    hends hout hsI hsG (q := chainFace (SimplexCategory.mkOfLe _ _ hk) L.t') hface _ hs ht

include kA cA hS in
/-- **The rows of a step of the chain of the height.** The step of the slab `i` is cut at the ends
of the slab, and the morphism of the step in the chain is read as the long sides of its rows. -/
theorem exists_forwardStepRows (i : Fin g)
    (hk : (σ i).castSucc.succ ≤ (σ i).succ.succ) :
    ∃ (hks : Monotone ![L.ts (σ i).castSucc.succ, L.ts (σ i).succ.succ])
      (e' : C({q : EuclideanSpace ℝ (Fin 3) // L.ts (σ i).castSucc.succ - L.ε < height g lam q ∧
        height g lam q < L.ts (σ i).succ.succ + L.ε}, OrthonormalFrameB 3 E))
      (s : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
        (op stepIndex)) _⦋0⦌),
      s.1.1 = stepIntervals _ (monotone_slabValues i) _ hks L.pos ∧
      s.1.2 0 = heightGraph (height g lam) e' ∧
      (∀ q h, e' ⟨q, h⟩ = L.F₀ q) ∧
      ∃ h, Nonempty (StepRows hA hu (rowCell (s := s) α h)
        ((hoCat.map S).map (L.a _ _ hk))) := by
  have hlam : ∀ j, 0 ≤ lam j := fun j => (M.lam_pos j).le
  have hks : Monotone ![L.ts (σ i).castSucc.succ, L.ts (σ i).succ.succ] := by
    refine Fin.monotone_iff_le_succ.2 fun j => ?_
    fin_cases j
    exact L.mono hk
  obtain ⟨e', s, hsI, hsG, he, -, hface⟩ := exists_stepVertex hlam M.last M.regular M.slice
    M.region L.mono L.pos L.le_eta L.le_one L.succ_eq _ L.t_intervals L.t_graph (σ i) i
    (monotone_slabValues i) hks
  obtain ⟨hK, hreg', hends, hout⟩ := slab_conditions hlam M.strictMono.monotone M.last
    L.le_eta M.slice M.region i (σ i) (M.outer i)
  rw [← L.succ_eq, ← L.succ_eq] at hK hreg' hends hout
  obtain ⟨hs, ht, hak⟩ := L.a_eq _ _ hk
  refine ⟨hks, e', s, hsI, hsG, fun q h => (he q ⟨?_, ?_⟩ h).symm, ?_⟩
  · linarith [h.1, L.mono (Fin.zero_le (σ i).castSucc.succ)]
  · linarith [h.2, L.mono (Fin.le_last (σ i).succ.succ)]
  rw [hak]
  exact exists_rows_of_stepVertex α hA hu kA cA p hS (contDiff_height hlam) L.le_one hK hreg'
    hends hout hsI hsG (q := chainFace (SimplexCategory.mkOfLe _ _ hk) L.t) hface _ hs ht

end LevelChains

end FusionFieldTheory.Handles.Tower
