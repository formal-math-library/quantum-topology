/-
The levels of the standard tower as surfaces in space.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.LevelComparison
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.BandInstances
import Canon.Lemmas.FusionFieldTheory.Closed.LevelSurface

/-!
# The levels of the standard tower

A level of the height of the tower, with the margin and the radius of its chain, satisfies the
hypotheses of the shift to a level, for the height and for minus the height at the place of the
level in the reversed chain: it is a closed oriented surface in space, positive with the gradient,
whose reflection in `z` is positive with the gradient of minus the height, and both lie between
the first two intervals of the chains with the same coordinates of the plane.

## Main results

* `FusionFieldTheory.Handles.Tower.level_band`: the band round a level of a chain.
* `FusionFieldTheory.Handles.Tower.exists_standardLevel`: **the surface of a level.**
* `FusionFieldTheory.Handles.Tower.exists_isLevelShift`,
  `FusionFieldTheory.Handles.Tower.exists_standardShifts`: **the shifts to the two chains**, and
  so the comparison of their objects at each level.
* `FusionFieldTheory.Handles.Tower.exists_isRetimedShift`: a shift along a given band.

## Main definitions

* `FusionFieldTheory.Handles.Tower.IsLevelShift`: a shift of a surface to an object at a level.
* `FusionFieldTheory.Handles.Tower.IsRetimedShift`: a shift along a retiming and a given edge.
-/

open Bundle BordismB Module Set Function CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace Surface.StandardModel
open scoped Manifold ContDiff Gradient

noncomputable section

namespace FusionFieldTheory.Handles.Tower

variable {g : ℕ} {lam : Fin g → ℝ} {c : Fin (g + 1) → ℝ} {η r : ℝ} {ts : Fin (g + 2) → ℝ}

/-- **The band round a level of a chain.** It is compact, between the outer intervals and regular,
for the height and for minus the height at minus the level. -/
theorem level_band (hlam : ∀ i, 0 ≤ lam i) (hlast : c (Fin.last g) = 0)
    (hreg : ∀ k q, height g lam q ≤ η → |height g lam q - c k| ≤ η →
      fderiv ℝ (height g lam) q ≠ 0)
    (hregion : ∀ q, height g lam q ≤ η → |q 0| < 2 ∧ |q 1| < 2)
    (hts : Monotone ts) (hrη : r ≤ η) (hsucc : ∀ k, ts k.succ = c k) (k : Fin (g + 1)) :
    (IsCompact {q | height g lam q ∈ Icc (ts k.succ - r) (ts k.succ + r)} ∧
      IsCompact {q | -height g lam q ∈ Icc (-ts k.succ - r) (-ts k.succ + r)}) ∧
      ∀ q, (|height g lam q - ts k.succ| ≤ r ∨ |-height g lam q - -ts k.succ| ≤ r) →
        (|q 0| < 2 ∧ |q 1| < 2) ∧ fderiv ℝ (height g lam) q ≠ 0 ∧
          fderiv ℝ (fun q => -height g lam q) q ≠ 0 := by
  have hlast' : ts (Fin.last (g + 1)) = 0 :=
    (congrArg ts (Fin.succ_last g)).symm.trans ((hsucc _).trans hlast)
  have hT := (contDiff_height hlam).continuous
  refine ⟨⟨(isCompact_height_le hlam (ts k.succ + r)).of_isClosed_subset
      (isClosed_Icc.preimage hT) fun q hq => hq.2,
    (isCompact_height_le hlam (ts k.succ + r)).of_isClosed_subset
      (isClosed_Icc.preimage hT.neg) fun q hq => by
        show height g lam q ≤ ts k.succ + r
        linarith [hq.1]⟩, fun q hq => ?_⟩
  have hq' : |height g lam q - ts k.succ| ≤ r := hq.elim id fun h => by
    rwa [neg_sub_neg, abs_sub_comm] at h
  have hle : height g lam q ≤ η := by
    linarith [(abs_le.1 hq').2, hts (Fin.le_last k.succ)]
  have hd := hreg k q hle (by rw [← hsucc]; exact hq'.trans hrη)
  refine ⟨hregion q hle, hd, ?_⟩
  rw [fderiv_fun_neg]
  exact neg_ne_zero.2 hd

/-- **The surface of a level of the standard tower.** See the module's doc. -/
theorem exists_standardLevel (hlam : ∀ i, 0 ≤ lam i) (hlast : c (Fin.last g) = 0)
    (hreg : ∀ k q, height g lam q ≤ η → |height g lam q - c k| ≤ η →
      fderiv ℝ (height g lam) q ≠ 0)
    (hregion : ∀ q, height g lam q ≤ η → |q 0| < 2 ∧ |q 1| < 2)
    (hts : Monotone ts) (hr : 0 < r) (hrη : r ≤ η) (hr1 : r ≤ 1) (hsucc : ∀ k, ts k.succ = c k)
    (k : Fin (g + 1)) :
    ∃ (L : ClosedOrientedManifold 2) (Ψ : L.carrier → EuclideanSpace ℝ (Fin 3)),
      ContMDiff (𝓡 2) (𝓡 3) ∞ Ψ ∧ Function.Injective Ψ ∧
      (∀ x, Function.Injective (mfderiv (𝓡 2) (𝓡 3) Ψ x)) ∧
      range Ψ = {q | height g lam q = ts k.succ} ∧
      (∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
        b.orientation = L.orientation.toFun x → 0 < (Matrix.of fun i j : Fin 3 => (![
          mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 0)),
          mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 1)),
          ∇ (height g lam) (Ψ x)] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det) ∧
      (ContMDiff (𝓡 2) (𝓡 3) ∞ (reflectZ ∘ Ψ) ∧ Function.Injective (reflectZ ∘ Ψ) ∧
        (∀ x, Function.Injective (mfderiv (𝓡 2) (𝓡 3) (reflectZ ∘ Ψ) x)) ∧
        range (reflectZ ∘ Ψ) = {q | -height g lam q = -ts k.succ.rev.rev} ∧
        (∀ x, (planeCoords (reflectZ (Ψ x))).2 = (planeCoords (Ψ x)).2) ∧
        ∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
          b.orientation = L.orientation.toFun x → 0 < (Matrix.of fun i j : Fin 3 => (![
            mfderiv (𝓡 2) (𝓡 3) (reflectZ ∘ Ψ) x (b (Fin.cast finrank_euclideanSpace_fin.symm 0)),
            mfderiv (𝓡 2) (𝓡 3) (reflectZ ∘ Ψ) x (b (Fin.cast finrank_euclideanSpace_fin.symm 1)),
            ∇ (fun q => -height g lam q) (reflectZ (Ψ x))] :
              Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det) ∧
      ∀ (x : L.carrier) (I : ∀ l : Fin 3, IntSimplex (surfaceSteps l) 0),
        (I = fun l => (chainIntervals ts hts hr l).reindex
          (loopIndexMap 2 (vertexIndex k.succ) l).toOrderHom) →
        ((I 0).b 0 (ExtSimplex.vertex 0) < (planeCoords (Ψ x)).2 0 ∧
            (planeCoords (Ψ x)).2 0 < (I 0).a (Fin.last _) (ExtSimplex.vertex 0)) ∧
          (I 1).b 0 (ExtSimplex.vertex 0) < (planeCoords (Ψ x)).2 1 ∧
            (planeCoords (Ψ x)).2 1 < (I 1).a (Fin.last _) (ExtSimplex.vertex 0) := by
  obtain ⟨⟨hK, -⟩, hband⟩ := level_band hlam hlast hreg hregion hts hrη hsucc k
  have hon : ∀ q, height g lam q = ts k.succ → |height g lam q - ts k.succ| ≤ r := fun q hq => by
    simpa [hq] using hr.le
  obtain ⟨L, Ψ, hΨ, hΨi, hΨd, hΨr, hor⟩ := exists_levelSurface (contDiff_height hlam)
    (hK.of_isClosed_subset (isClosed_eq (contDiff_height hlam).continuous continuous_const)
      fun q (hq : _ = _) => ⟨by linarith, by linarith⟩)
    fun q hq => (hband q (Or.inl (hon q hq))).2.1
  refine ⟨L, Ψ, hΨ, hΨi, hΨd, hΨr, hor, ?_, fun x I hI => ?_⟩
  · rw [Fin.rev_rev]
    exact level_reflect (contDiff_height hlam) (height_reflectZ g lam) hΨ hΨi hΨd hΨr hor
  · obtain ⟨⟨h0, h1⟩, -⟩ := hband (Ψ x) (Or.inl (hon _ (hΨr.le (mem_range_self x))))
    rw [abs_lt] at h0 h1
    subst hI
    exact ⟨⟨show -4 + r < Ψ x 1 by linarith [h1.1], show Ψ x 1 < 4 - r by linarith [h1.2]⟩,
      show -4 + r < Ψ x 0 by linarith [h0.1], show Ψ x 0 < 4 - r by linarith [h0.2]⟩

section Shift

variable {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup 3) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
  {pr : Q → X} {φ : Q → OrthonormalFrameB 3 E}

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E] in
/-- An edge of closed cells with given cell has the faces given by its ends. -/
theorem spatial_eq_of_toCell {σ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌}
    {γ : Δ[1] ⟶ (closedCells 2 (n := 1) (oriented E)).obj (op (zeroIndex 1))}
    (hγ : γ ≫ closedCells.toCell 2 (n := 1) (oriented E) (zeroIndex 1) =
      SSet.yonedaEquiv.symm σ) {i : Fin 2}
    {p : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
    {hp : closedCells.HasUnitFaces 2 (oriented E) (zeroIndex 1) p}
    (h : intervalVertex i ≫ γ = SSet.const (surfaceObj p hp)) :
    StableStrTuple.spatial (fun _ : Fin 1 => i) σ = p := by
  have hi : (intervalVertex i : (Δ[0] : SSet.{0}) ⟶ Δ[1]) =
      SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_map]
    rfl
  have e : intervalVertex i ≫ SSet.yonedaEquiv.symm σ = SSet.const p := by
    rw [← hγ, ← Category.assoc, h, SSet.const_comp]
    exact congrArg SSet.const (closedCells.toCell_ofCell 2 (n := 1) (oriented E) _ p hp)
  rw [hi, SSet.yonedaEquiv_symm_naturality_left, SSet.yonedaEquiv_symm_zero] at e
  exact eq_of_const_eq e

variable (φ) in
/-- The isomorphism `s` shifts the surface `q`, in coordinates `e`, to the object `x` of a level
`c` of the height `T`, in coordinates `Ψ`: its inverse is the closed cell of an edge that retimes
the height over the band of radius `ρ` to a vertex that is the surface of `Ψ`, followed by that of
the band of a moving embedding of this surface which fixes the coordinates of the plane, with
intervals that mix those of the two surfaces. -/
def IsLevelShift {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (o : Manifold.Orientation (𝓡 2) S)
    (T : EuclideanSpace ℝ (Fin 3) → ℝ) (c ρ : ℝ) (Ψ : S → EuclideanSpace ℝ (Fin 3))
    {r : ℕ} (e : S → (Fin r → ℝ) × (Fin 2 → ℝ))
    {q : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
    {hq : closedCells.HasUnitFaces 2 (oriented E) (zeroIndex 1) q}
    {x : (closedCells 2 (n := 1) (oriented E)).Obj}
    (s : hoCat.mk (surfaceObj q hq) ≅ hoCat.mk x) : Prop :=
  ∃ (p : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌)
    (hp : IsSurface φ p o fun y => planeCoords (Ψ y))
    (σ₁ σ₂ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌) (h₁ : IsBetween σ₁)
    (h₂ : IsBetween σ₂) (R : ℕ) (H : (Fin 1 → ℝ) → S → (Fin R → ℝ) × (Fin 2 → ℝ))
    (g : (Fin 1 → ℝ) × (S × ℝ) → X) (A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g q))
    (h₁₀ : intervalVertex 0 ≫ familyLift 2 (oriented E) (zeroIndex 1) _
      (hasUnitFaceFamily_of_between h₁) = SSet.const x)
    (h₁₁ : intervalVertex 1 ≫ familyLift 2 (oriented E) (zeroIndex 1) _
      (hasUnitFaceFamily_of_between h₁) = SSet.const (surfaceObj p hp.hasUnitFaces))
    (h₂₀ : intervalVertex 0 ≫ familyLift 2 (oriented E) (zeroIndex 1) _
      (hasUnitFaceFamily_of_between h₂) = SSet.const (surfaceObj p hp.hasUnitFaces))
    (h₂₁ : intervalVertex 1 ≫ familyLift 2 (oriented E) (zeroIndex 1) _
      (hasUnitFaceFamily_of_between h₂) = SSet.const (surfaceObj q hq)),
    s.inv = pathHom _ h₁₀ h₁₁ ≫ pathHom _ h₂₀ h₂₁ ∧
    (∀ z ∈ GraphInf.support (EuclideanSpace ℝ (Fin 3)) E (σ₁.1.2 0), ∃ y : Total 1 3 1,
      z = y.toInf ∧ |T (heightSpace 1 y.toAmbient) - c| < ρ) ∧
    (∀ t, (σ₁.1.1 2).a 0 (timePoint t) = c - ρ ∧
      (σ₁.1.1 2).b (Fin.last _) (timePoint t) = c + ρ) ∧
    (∀ t (z : EuclideanSpace ℝ (Fin 3)), |z 0| < 2 → |z 1| < 2 →
      ((σ₁.1.1 0).b 0 (timePoint t) < z 1 ∧ z 1 < (σ₁.1.1 0).a (Fin.last _) (timePoint t)) ∧
        (σ₁.1.1 1).b 0 (timePoint t) < z 0 ∧ z 0 < (σ₁.1.1 1).a (Fin.last _) (timePoint t)) ∧
    (σ₂.1.1 = fun i => mixIntervals (p.1.1 i) (q.1.1 i)) ∧
    (∃ f : C(EuclideanSpace ℝ (Fin 3), OrthonormalFrameB 3 E),
      (∀ z, ∃ w : PositiveFrame φ, ∀ i,
        (⟨(f z).proj, (f z).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E) =
          ⟨w.proj, w.vec i⟩) ∧
      σ₁.1.2 0 = retimeGraph T c σ₁.1.1 f) ∧
    IsBand φ o σ₂.1.1 (fun t y => withHeight R (H t y.1,
      (1 - y.2) * (σ₂.1.1 2).a 0 (timePoint t) +
        y.2 * (σ₂.1.1 2).b (Fin.last _) (timePoint t))) g A ∧
    σ₂.1.2 0 = bandGraph (fun t y => withHeight R (H t y.1,
      (1 - y.2) * (σ₂.1.1 2).a 0 (timePoint t) +
        y.2 * (σ₂.1.1 2).b (Fin.last _) (timePoint t))) g A ∧
    (∀ t y, (H t y).2 = (e y).2) ∧
    (∀ y, extendZeroProd R 2 (H (fun _ => 0) y) = extendZeroProd 1 2 (planeCoords (Ψ y))) ∧
    ∀ y, extendZeroProd R 2 (H (fun _ => 1) y) = extendZeroProd r 2 (e y)

variable (E) in
/-- The isomorphism `s` shifts the surface `q` to the object `x` of a level `c` of the height `T`
along a vertex `p` with the intervals `I`: its inverse is the closed cell of the edge that retimes
the height with the frames `f`, followed by that of an edge with mixed intervals that has the
property `P`. -/
def IsRetimedShift (T : EuclideanSpace ℝ (Fin 3) → ℝ) (c : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → OrthonormalFrameB 3 E)
    (I : ∀ k : Fin 3, IntSimplex (surfaceSteps k) 0)
    (P : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌ → Prop)
    {q : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
    {hq : closedCells.HasUnitFaces 2 (oriented E) (zeroIndex 1) q}
    {x : (closedCells 2 (n := 1) (oriented E)).Obj}
    (s : hoCat.mk (surfaceObj q hq) ≅ hoCat.mk x) : Prop :=
  ∃ (p : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌)
    (hp : closedCells.HasUnitFaces 2 (oriented E) (zeroIndex 1) p)
    (σ₁ σ₂ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌) (h₁ : IsBetween σ₁)
    (h₂ : IsBetween σ₂)
    (h₁₀ : intervalVertex 0 ≫ familyLift 2 (oriented E) (zeroIndex 1) _
      (hasUnitFaceFamily_of_between h₁) = SSet.const x)
    (h₁₁ : intervalVertex 1 ≫ familyLift 2 (oriented E) (zeroIndex 1) _
      (hasUnitFaceFamily_of_between h₁) = SSet.const (surfaceObj p hp))
    (h₂₀ : intervalVertex 0 ≫ familyLift 2 (oriented E) (zeroIndex 1) _
      (hasUnitFaceFamily_of_between h₂) = SSet.const (surfaceObj p hp))
    (h₂₁ : intervalVertex 1 ≫ familyLift 2 (oriented E) (zeroIndex 1) _
      (hasUnitFaceFamily_of_between h₂) = SSet.const (surfaceObj q hq)),
    s.inv = pathHom _ h₁₀ h₁₁ ≫ pathHom _ h₂₀ h₂₁ ∧ p.1.1 = I ∧
    σ₁.1.1 = (fun k => (p.1.1 k).segment (p.1.1 k)) ∧ σ₁.1.2 0 = retimeGraph T c σ₁.1.1 f ∧
    σ₂.1.1 = (fun k => mixIntervals (p.1.1 k) (q.1.1 k)) ∧ P σ₂

/-- **A shift along a band.** A band of moving embeddings, with the property `P`, from the
product of a level of a chain to a surface with its coordinates of the plane gives a shift of that
surface to the object of the chain at the level. -/
theorem exists_isRetimedShift
    {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    {o : Manifold.Orientation (𝓡 2) S}
    {T : EuclideanSpace ℝ (Fin 3) → ℝ} (hT : ContDiff ℝ ∞ T) {m : ℕ} {ts : Fin (m + 1) → ℝ}
    (hts : Monotone ts) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (i : Fin (m + 1))
    (hK : IsCompact {q | T q ∈ Icc (ts i - ρ) (ts i + ρ)})
    (hband : ∀ q, |T q - ts i| ≤ ρ → (|q 0| < 2 ∧ |q 1| < 2) ∧ fderiv ℝ T q ≠ 0)
    {P₀ : EuclideanSpace ℝ (Fin 3) → Prop} (f : C(EuclideanSpace ℝ (Fin 3), OrthonormalFrameB 3 E))
    (hP : ∀ q, |T q - ts i| < ρ → P₀ q)
    (hf : ∀ q, ∃ y : PositiveFrame φ, ∀ i,
      (⟨(f q).proj, (f q).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E) = ⟨y.proj, y.vec i⟩)
    {t : (((oriented E).obj (1 : ℕ)).obj
      (op (loopIndex 2 ((consFunctor 0).obj (⦋m⦌, zeroIndex 0))))) _⦋0⦌}
    (htI : t.1.1 = chainIntervals ts hts hρ)
    (htG : t.1.2 0 = heightGraph T
      (f.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(Subtype P₀, EuclideanSpace ℝ (Fin 3)))))
    (ht : closedCells.HasUnitFaces 2 (n := 1) (oriented E)
      ((consFunctor 0).obj (⦋m⦌, zeroIndex 0)) t)
    {x : (closedCells 2 (n := 1) (oriented E)).Obj}
    (hx : ((closedCells 2 (n := 1) (oriented E)).zeroSlice.map
        (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op).app (op ⦋0⦌) (loopedCell (oriented E) ⦋m⦌ t ht) =
      (closedCells 2 (n := 1) (oriented E)).objZero x)
    {Ψ : S → EuclideanSpace ℝ (Fin 3)}
    (hΨ : ContMDiff (𝓡 2) (𝓡 3) ∞ Ψ) (hΨi : Function.Injective Ψ)
    (hΨd : ∀ x, Function.Injective (mfderiv (𝓡 2) (𝓡 3) Ψ x))
    (hΨr : range Ψ = {q | T q = ts i})
    (hor : ∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
      b.orientation = o.toFun x → 0 < (Matrix.of fun i j : Fin 3 => (![
        mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 0)),
        mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 1)),
        ∇ T (Ψ x)] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det)
    {r : ℕ} {e : S → (Fin r → ℝ) × (Fin 2 → ℝ)}
    {q : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
    (hq : IsSurface φ q o e)
    (P : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌ → Prop)
    (hsecond : ∀ p, IsSurface φ p o (fun y => planeCoords (Ψ y)) →
      p.1.1 = (fun k => (chainIntervals ts hts hρ k).reindex
        (loopIndexMap 2 (vertexIndex i) k).toOrderHom) →
      p.1.2 0 = levelProductGraph T (ts i) p.1.1 (fun q w => w.1 + w.2 • ∇ T q)
        (f.comp (⟨Subtype.val, continuous_subtype_val⟩ :
          C(Subtype (fun q => P₀ q), EuclideanSpace ℝ (Fin 3)))) →
      ∃ (σ₂ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌) (R : ℕ)
        (H : (Fin 1 → ℝ) → S → (Fin R → ℝ) × (Fin 2 → ℝ)) (g : (Fin 1 → ℝ) × (S × ℝ) → X)
        (A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g q)),
        IsBetween σ₂ ∧ (σ₂.1.1 = fun k => mixIntervals (p.1.1 k) (q.1.1 k)) ∧
        IsBand φ o σ₂.1.1 (fun t y => withHeight R (H t y.1,
          (1 - y.2) * (σ₂.1.1 2).a 0 (timePoint t) +
            y.2 * (σ₂.1.1 2).b (Fin.last _) (timePoint t))) g A ∧
        σ₂.1.2 0 = bandGraph (fun t y => withHeight R (H t y.1,
          (1 - y.2) * (σ₂.1.1 2).a 0 (timePoint t) +
            y.2 * (σ₂.1.1 2).b (Fin.last _) (timePoint t))) g A ∧
        (∀ t y, (H t y).2 = (e y).2) ∧
        (∀ y, extendZeroProd R 2 (H (fun _ => 0) y) = extendZeroProd 1 2 (planeCoords (Ψ y))) ∧
        (∀ y, extendZeroProd R 2 (H (fun _ => 1) y) = extendZeroProd r 2 (e y)) ∧
        (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)).δ 1 σ₂ = p ∧
        (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)).δ 0 σ₂ = q ∧ P σ₂) :
    ∃ s : hoCat.mk (surfaceObj q hq.hasUnitFaces) ≅ hoCat.mk x,
      IsLevelShift φ o T (ts i) ρ Ψ e s ∧
      IsRetimedShift E T (ts i) f (fun k => (chainIntervals ts hts hρ k).reindex
        (loopIndexMap 2 (vertexIndex i) k).toOrderHom) P s := by
  obtain ⟨p, hp, σ₁, γ₁, hpI, hpG, -, h₁, hσI, hσf, hS, hγ₁, -, a₀, a₁⟩ :=
    exists_levelPath hT hts hρ hρ1 i hK (fun z hz => (hband z hz).1) (fun z hz => (hband z hz).2)
      _ hP (fun z => hf z.1) htI htG ht hx hΨ hΨi hΨd hΨr hor
  obtain ⟨σ₂, R, H, g, A, h₂, hσ₂I, hB, hG, hplane, hH₀, hH₁, d₁, d₀, hP₂⟩ := hsecond p hp hpI hpG
  obtain ⟨γ₂, hγ₂, -, b₀, b₁⟩ :=
    exists_closedPath_of_avoids h₂.avoidsIntervals hp.hasUnitFaces hq.hasUnitFaces d₁ d₀
  have hx' := eq_ofCell_vertex ht hx
  rw [hx'] at a₀
  have e₁₀ := intervalVertex_comp_familyLift_symm (hasUnitFaceFamily_of_between h₁) 0
    (spatial_eq_of_toCell hγ₁ a₀) (ht.map_loopIndexMap (vertexIndex i))
  have e₁₁ := intervalVertex_comp_familyLift_symm (hasUnitFaceFamily_of_between h₁) 1
    (spatial_eq_of_toCell hγ₁ a₁) hp.hasUnitFaces
  have e₂₀ := intervalVertex_comp_familyLift_symm (hasUnitFaceFamily_of_between h₂) 0
    (spatial_eq_of_toCell hγ₂ b₀) hp.hasUnitFaces
  have e₂₁ := intervalVertex_comp_familyLift_symm (hasUnitFaceFamily_of_between h₂) 1
    (spatial_eq_of_toCell hγ₂ b₁) hq.hasUnitFaces
  have e₁₀' := e₁₀.trans (congrArg SSet.const hx'.symm)
  have := isIso_pathHom _ e₁₀' e₁₁
  have := isIso_pathHom _ e₂₀ e₂₁
  have hI : ∀ (k : Fin 3) (s : ExtSimplex 1),
      (σ₁.1.1 k).a 0 s = (chainIntervals ts hts hρ k).a
          ((loopIndexMap 2 (vertexIndex i) k).toOrderHom 0) (ExtSimplex.vertex 0) ∧
      (σ₁.1.1 k).a (Fin.last _) s = (chainIntervals ts hts hρ k).a
          ((loopIndexMap 2 (vertexIndex i) k).toOrderHom (Fin.last _)) (ExtSimplex.vertex 0) ∧
      (σ₁.1.1 k).b 0 s = (chainIntervals ts hts hρ k).b
          ((loopIndexMap 2 (vertexIndex i) k).toOrderHom 0) (ExtSimplex.vertex 0) ∧
      (σ₁.1.1 k).b (Fin.last _) s = (chainIntervals ts hts hρ k).b
          ((loopIndexMap 2 (vertexIndex i) k).toOrderHom (Fin.last _)) (ExtSimplex.vertex 0) :=
    fun k s => by
      rw [hσI, hpI]
      exact ⟨(segment_self_apply _ _ s).1, (segment_self_apply _ _ s).1,
        (segment_self_apply _ _ s).2, (segment_self_apply _ _ s).2⟩
  exact ⟨(asIso (pathHom _ e₁₀' e₁₁ ≫ pathHom _ e₂₀ e₂₁)).symm, ⟨p, hp, σ₁, σ₂, h₁, h₂, R, H,
    g, A, e₁₀', e₁₁, e₂₀, e₂₁, rfl, hS, fun s => ⟨(hI 2 _).1, (hI 2 _).2.2.2⟩,
    fun s z hx hy => by
      rw [(hI 0 _).2.1, (hI 0 _).2.2.1, (hI 1 _).2.1, (hI 1 _).2.2.1]
      rw [abs_lt] at hx hy
      exact ⟨⟨show -4 + ρ < z 1 by linarith [hy.1], show z 1 < 4 - ρ by linarith [hy.2]⟩,
        show -4 + ρ < z 0 by linarith [hx.1], show z 0 < 4 - ρ by linarith [hx.2]⟩,
    hσ₂I, ⟨f, hf, hσf f fun _ => rfl⟩, hB, hG, hplane, hH₀, hH₁⟩,
    p, hp.hasUnitFaces, σ₁, σ₂, h₁, h₂, e₁₀', e₁₁, e₂₀, e₂₁, rfl, hpI, hσI, hσf f fun _ => rfl,
    hσ₂I, hP₂⟩

/-- **A shift exists** from a surface with the coordinates of the plane of a level to the object
of a chain at that level. -/
theorem exists_isLevelShift
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
    {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    {o : Manifold.Orientation (𝓡 2) S}
    {T : EuclideanSpace ℝ (Fin 3) → ℝ} (hT : ContDiff ℝ ∞ T) {m : ℕ} {ts : Fin (m + 1) → ℝ}
    (hts : Monotone ts) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (i : Fin (m + 1))
    (hK : IsCompact {q | T q ∈ Icc (ts i - ρ) (ts i + ρ)})
    (hband : ∀ q, |T q - ts i| ≤ ρ → (|q 0| < 2 ∧ |q 1| < 2) ∧ fderiv ℝ T q ≠ 0)
    {P : EuclideanSpace ℝ (Fin 3) → Prop} (f : C(EuclideanSpace ℝ (Fin 3), OrthonormalFrameB 3 E))
    (hP : ∀ q, |T q - ts i| < ρ → P q)
    (hf : ∀ q, ∃ y : PositiveFrame φ, ∀ i,
      (⟨(f q).proj, (f q).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E) = ⟨y.proj, y.vec i⟩)
    {t : (((oriented E).obj (1 : ℕ)).obj
      (op (loopIndex 2 ((consFunctor 0).obj (⦋m⦌, zeroIndex 0))))) _⦋0⦌}
    (htI : t.1.1 = chainIntervals ts hts hρ)
    (htG : t.1.2 0 = heightGraph T
      (f.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(Subtype P, EuclideanSpace ℝ (Fin 3)))))
    (ht : closedCells.HasUnitFaces 2 (n := 1) (oriented E)
      ((consFunctor 0).obj (⦋m⦌, zeroIndex 0)) t)
    {x : (closedCells 2 (n := 1) (oriented E)).Obj}
    (hx : ((closedCells 2 (n := 1) (oriented E)).zeroSlice.map
        (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op).app (op ⦋0⦌) (loopedCell (oriented E) ⦋m⦌ t ht) =
      (closedCells 2 (n := 1) (oriented E)).objZero x)
    {Ψ : S → EuclideanSpace ℝ (Fin 3)}
    (hΨ : ContMDiff (𝓡 2) (𝓡 3) ∞ Ψ) (hΨi : Function.Injective Ψ)
    (hΨd : ∀ x, Function.Injective (mfderiv (𝓡 2) (𝓡 3) Ψ x))
    (hΨr : range Ψ = {q | T q = ts i})
    (hor : ∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
      b.orientation = o.toFun x → 0 < (Matrix.of fun i j : Fin 3 => (![
        mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 0)),
        mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 1)),
        ∇ T (Ψ x)] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det)
    {r : ℕ} {e : S → (Fin r → ℝ) × (Fin 2 → ℝ)}
    {q : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
    (hq : IsSurface φ q o e) (h2 : ∀ y, (e y).2 = (planeCoords (Ψ y)).2) :
    ∃ s : hoCat.mk (surfaceObj q hq.hasUnitFaces) ≅ hoCat.mk x,
      IsLevelShift φ o T (ts i) ρ Ψ e s := by
  obtain ⟨s, hs, -⟩ := exists_isRetimedShift hT hts hρ hρ1 i hK hband f hP hf htI htG ht hx hΨ
    hΨi hΨd hΨr hor hq (fun _ => True) fun p hp _ _ => by
      obtain ⟨σ₂, R, H, g₀, A₀, γ₂, h₂, hσ₂I, hG, hH, hHi, hbdd, hbtw, hplane, hH₀, hH₁, hA, hfr,
        hγ₂, -, b₀, b₁⟩ := exists_fixedPlanePath hφ hp hq h2
      obtain ⟨g, A, hB, hBG⟩ := exists_isBand_productGraph hH hHi hbdd σ₂.1.1 hbtw hA hfr
      exact ⟨σ₂, R, H, g, A, h₂, hσ₂I, hB, hG.trans hBG.symm,
        fun t y => (hplane t y).trans (h2 y).symm, hH₀, hH₁,
        (congrArg (fun k => StableStrTuple.spatial k σ₂) (funext fun k => by
          fin_cases k
          rfl)).trans (spatial_eq_of_toCell hγ₂ b₀),
        (congrArg (fun k => StableStrTuple.spatial k σ₂) (funext fun k => by
          fin_cases k
          rfl)).trans (spatial_eq_of_toCell hγ₂ b₁), trivial⟩
  exact ⟨s, hs⟩

/-- **The shifts to the two chains.** Let frames on space be given, the two chains of the tower
with these frames, and a surface in space that is a level and positive with the gradient. An
object that is this surface, with the same coordinates of the plane, is shifted to the objects of
both chains at that level, to the reversed one along the reflection of `z`. -/
theorem exists_standardShifts
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
    (hlam : ∀ i, 0 ≤ lam i) (hlast : c (Fin.last g) = 0)
    (hreg : ∀ k q, height g lam q ≤ η → |height g lam q - c k| ≤ η →
      fderiv ℝ (height g lam) q ≠ 0)
    (hregion : ∀ q, height g lam q ≤ η → |q 0| < 2 ∧ |q 1| < 2)
    (hts : Monotone ts) (hr : 0 < r) (hrη : r ≤ η) (hr1 : r ≤ 1) (hsucc : ∀ k, ts k.succ = c k)
    (F₀ : C(EuclideanSpace ℝ (Fin 3), OrthonormalFrameB 3 E))
    (hF₀ : ∀ z, ∃ y : PositiveFrame φ, ∀ i,
      (⟨(F₀ z).proj, (F₀ z).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E) =
        ⟨y.proj, y.vec i⟩)
    {t t' : (((oriented E).obj (1 : ℕ)).obj
      (op (loopIndex 2 ((consFunctor 0).obj (⦋g + 1⦌, zeroIndex 0))))) _⦋0⦌}
    (htI : t.1.1 = chainIntervals ts hts hr)
    (htG : t.1.2 0 = heightGraph (height g lam) (F₀.comp (⟨Subtype.val, continuous_subtype_val⟩ :
      C({q : EuclideanSpace ℝ (Fin 3) // ts 0 - r < height g lam q ∧
        height g lam q < ts (Fin.last (g + 1)) + r}, EuclideanSpace ℝ (Fin 3)))))
    (ht : closedCells.HasUnitFaces 2 (n := 1) (oriented E)
      ((consFunctor 0).obj (⦋g + 1⦌, zeroIndex 0)) t)
    (htI' : t'.1.1 = chainIntervals (fun j => -ts j.rev) (monotone_neg_rev hts) hr)
    (htG' : t'.1.2 0 = heightGraph (fun q => -height g lam q)
      (F₀.comp (⟨Subtype.val, continuous_subtype_val⟩ :
        C({q : EuclideanSpace ℝ (Fin 3) // -ts (Fin.rev 0) - r < -height g lam q ∧
          -height g lam q < -ts (Fin.rev (Fin.last (g + 1))) + r}, EuclideanSpace ℝ (Fin 3)))))
    (ht' : closedCells.HasUnitFaces 2 (n := 1) (oriented E)
      ((consFunctor 0).obj (⦋g + 1⦌, zeroIndex 0)) t')
    {x y : Fin (g + 2) → (closedCells 2 (n := 1) (oriented E)).Obj}
    (hx : ∀ i, ((closedCells 2 (n := 1) (oriented E)).zeroSlice.map
        (SimplexCategory.const ⦋0⦌ ⦋g + 1⦌ i).op).app (op ⦋0⦌)
          (loopedCell (oriented E) ⦋g + 1⦌ t ht) =
      (closedCells 2 (n := 1) (oriented E)).objZero (x i))
    (hy : ∀ i, ((closedCells 2 (n := 1) (oriented E)).zeroSlice.map
        (SimplexCategory.const ⦋0⦌ ⦋g + 1⦌ i).op).app (op ⦋0⦌)
          (loopedCell (oriented E) ⦋g + 1⦌ t' ht') =
      (closedCells 2 (n := 1) (oriented E)).objZero (y i))
    (k : Fin (g + 1)) {L : ClosedOrientedManifold 2} {Ψ : L.carrier → EuclideanSpace ℝ (Fin 3)}
    (hΨ : ContMDiff (𝓡 2) (𝓡 3) ∞ Ψ) (hΨi : Function.Injective Ψ)
    (hΨd : ∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡 3) Ψ z))
    (hΨr : range Ψ = {q | height g lam q = ts k.succ})
    (hor : ∀ z (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) z)),
      b.orientation = L.orientation.toFun z → 0 < (Matrix.of fun i j : Fin 3 => (![
        mfderiv (𝓡 2) (𝓡 3) Ψ z (b (Fin.cast finrank_euclideanSpace_fin.symm 0)),
        mfderiv (𝓡 2) (𝓡 3) Ψ z (b (Fin.cast finrank_euclideanSpace_fin.symm 1)),
        ∇ (height g lam) (Ψ z)] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det)
    {n : ℕ} {e : L.carrier → (Fin n → ℝ) × (Fin 2 → ℝ)}
    {q : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
    (hq : IsSurface φ q L.orientation e) (h2 : ∀ z, (e z).2 = (planeCoords (Ψ z)).2) :
    ∃ (s : hoCat.mk (surfaceObj q hq.hasUnitFaces) ≅ hoCat.mk (x k.succ))
      (s' : hoCat.mk (surfaceObj q hq.hasUnitFaces) ≅ hoCat.mk (y k.succ.rev)),
      IsLevelShift φ L.orientation (height g lam) (ts k.succ) r Ψ e s ∧
      IsLevelShift φ L.orientation (fun q => -height g lam q) (-ts k.succ.rev.rev) r
        (reflectZ ∘ Ψ) e s' := by
  obtain ⟨⟨hK, hK'⟩, hband⟩ := level_band hlam hlast hreg hregion hts hrη hsucc k
  have hT := contDiff_height (g := g) hlam
  obtain ⟨hΨ', hΨi', hΨd', hΨr', hplane, hor'⟩ :=
    level_reflect hT (height_reflectZ g lam) hΨ hΨi hΨd hΨr hor
  have h0 := hts (Fin.zero_le k.succ)
  have h1 := hts (Fin.le_last k.succ)
  obtain ⟨s, hs⟩ := exists_isLevelShift hφ hT hts hr hr1 k.succ hK
    (fun z hz => ⟨(hband z (Or.inl hz)).1, (hband z (Or.inl hz)).2.1⟩) F₀
    (fun z hz => ⟨by linarith [(abs_lt.1 hz).1], by linarith [(abs_lt.1 hz).2]⟩)
    hF₀ htI htG ht (hx k.succ) hΨ hΨi hΨd hΨr hor hq h2
  obtain ⟨s', hs'⟩ := exists_isLevelShift hφ (T := fun z => -height g lam z) hT.neg
    (monotone_neg_rev hts) hr hr1 k.succ.rev (by rw [Fin.rev_rev]; exact hK')
    (fun z hz => by
      rw [Fin.rev_rev] at hz
      exact ⟨(hband z (Or.inr hz)).1, (hband z (Or.inr hz)).2.2⟩) F₀
    (fun z hz => by
      rw [Fin.rev_rev, abs_lt] at hz
      rw [Fin.rev_zero, Fin.rev_last]
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    hF₀ htI' htG' ht' (hy k.succ.rev) hΨ' hΨi' hΨd'
    (by rw [Fin.rev_rev]; exact hΨr') hor' hq fun z => (h2 z).trans (hplane z).symm
  exact ⟨s, s', hs, hs'⟩

end Shift

end FusionFieldTheory.Handles.Tower
