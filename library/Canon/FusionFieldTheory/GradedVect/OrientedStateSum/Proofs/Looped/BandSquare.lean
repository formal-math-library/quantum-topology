/-
Squares of bands give commuting squares of paths.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.BandFamilies
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.ShiftSquare

/-!
# Squares of bands

A band over the plane of parameters gives, pulled back along the affine map of the vertices of the
tetrahedron to the corners of the square, a simplex whose faces are its restrictions to the four
lines of the sides.  So the morphisms of the paths of these restrictions commute.

## Main definitions and results

* `FusionFieldTheory.IsBandRestriction I J g A c σ`: `σ` is the band restricted along `c`.
* `FusionFieldTheory.squareSide`: the four lines.
* `FusionFieldTheory.pathHom_comp_pathHom_bandSquare`: **the square commutes.**
-/

open Bundle Module Set CategoryTheory Opposite Simplicial MonoidalCategory
  CartesianMonoidalCategory HigherBord HigherCat HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

/-- The affine map of the tetrahedron to the square that sends the vertices to the corners. -/
def squareProjection (t : Fin 3 → ℝ) : Fin 2 → ℝ :=
  ![weight ![0, 1, 0, 1] (timePoint t), weight ![0, 0, 1, 1] (timePoint t)]

/-- It is smooth. -/
theorem contDiff_squareProjection : ContDiff ℝ ∞ squareProjection :=
  contDiff_pi.2 fun i => by
    fin_cases i
    exacts [contDiff_weight _, contDiff_weight _]

/-- The side of the square over which the coordinate `i` has the value `e`. -/
def squareSide (i : Fin 2) (e : ℝ) (v : Fin 1 → ℝ) : Fin 2 → ℝ :=
  fun j => if j = i then e else v 0

/-- The sides are smooth. -/
theorem contDiff_squareSide (i : Fin 2) (e : ℝ) : ContDiff ℝ ∞ (squareSide i e) :=
  contDiff_pi.2 fun j => by
    by_cases h : j = i
    · simp only [squareSide, h, if_true]
      exact contDiff_const
    · simp only [squareSide, h, if_false]
      exact contDiff_apply ℝ ℝ (0 : Fin 1)

variable {X Q : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {r l m : ℕ}

/-- A simplex is the band restricted along a smooth map of the parameters: its intervals are
pulled back and its graph is that of the restriction. -/
def IsBandRestriction (I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) l)
    (J : (Fin l → ℝ) → S × ℝ → (Fin r → ℝ) × (Fin 3 → ℝ)) (g : (Fin l → ℝ) × (S × ℝ) → X)
    (A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g q)) (c : (Fin m → ℝ) → Fin l → ℝ)
    (σ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋m⦌) : Prop :=
  ∃ hc : ContDiff ℝ ∞ c, σ.1.1 = comapIntervals I c hc ∧
    σ.1.2 0 = bandGraph (fun t => J (c t)) (fun q => g (c q.1, q.2)) fun q => A (c q.1, q.2)

variable {I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) l}
  {J : (Fin l → ℝ) → S × ℝ → (Fin r → ℝ) × (Fin 3 → ℝ)} {g : (Fin l → ℝ) × (S × ℝ) → X}
  {A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g q)}

/-- Restrictions of one band along one map are equal. -/
theorem IsBandRestriction.unique {c c' : (Fin m → ℝ) → Fin l → ℝ}
    {σ σ' : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋m⦌}
    (h : IsBandRestriction I J g A c σ) (h' : IsBandRestriction I J g A c' σ') (e : c = c') :
    σ = σ' := by
  subst e
  obtain ⟨_, hI, hG⟩ := h
  obtain ⟨_, hI', hG'⟩ := h'
  refine Subtype.ext (Prod.ext (hI.trans hI'.symm) (funext fun β => ?_))
  obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
  exact hG.trans hG'.symm

/-- A simplex with the intervals and the graph of a band is its restriction along the
identity. -/
theorem isBandRestriction_id {σ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋l⦌}
    (hI : σ.1.1 = I) (hG : σ.1.2 0 = bandGraph J g A) : IsBandRestriction I J g A id σ := by
  refine ⟨contDiff_id, hI.trans (funext fun i => ?_), hG⟩
  refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
  all_goals simp [comapIntervals, timePoint_tail]

/-- The faces of a restriction are restrictions. -/
theorem IsBandRestriction.spatial {c : (Fin m → ℝ) → Fin l → ℝ}
    {σ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋m⦌}
    (h : IsBandRestriction I J g A c σ) {n : ℕ} (f : Fin (n + 1) → Fin (m + 1)) :
    IsBandRestriction I J g A (c ∘ vertexMap f) (StableStrTuple.spatial f σ) := by
  obtain ⟨hc, hI, hG⟩ := h
  refine ⟨hc.comp (contDiff_vertexMap f), ?_, ?_⟩
  · refine ((congrArg (fun I i => (I i).spatial f) hI).trans
      (spatial_eq_comapIntervals _ f)).trans ?_
    exact comapIntervals_comapIntervals _ _ _ _ _
  · exact (congrArg (GraphInf.map f ⁻¹' ·) hG).trans (preimage_bandGraph f _ _ _)

/-- The morphisms of paths with the same corners commute when they are the closed cells of a band
over the square restricted to the sides. -/
theorem pathHom_comp_pathHom_bandSquare {φ : Q → OrthonormalFrameB 3 E}
    [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [TopologicalSpace Q]
    [MulAction (Matrix.rotationGroup 3) Q]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E]
    {o : Manifold.Orientation (𝓡 2) S} {I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) 2}
    {J : (Fin 2 → ℝ) → S × ℝ → (Fin r → ℝ) × (Fin 3 → ℝ)} {g : (Fin 2 → ℝ) × (S × ℝ) → X}
    {A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E (g q)} (h : IsBand φ o I J g A)
    {σl σt σq σr : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌}
    (hσl : IsBandRestriction I J g A (squareSide 0 0) σl)
    (hσt : IsBandRestriction I J g A (squareSide 1 1) σt)
    (hσq : IsBandRestriction I J g A (squareSide 1 0) σq)
    (hσr : IsBandRestriction I J g A (squareSide 0 1) σr)
    {γl γt γq γr : Δ[1] ⟶ (closedCells 2 (n := 1) (oriented E)).obj (op (zeroIndex 1))}
    (hγl : ∀ hu, γl = familyLift 2 (n := 1) (oriented E) (zeroIndex 1)
      (SSet.yonedaEquiv.symm σl) hu)
    (hγt : ∀ hu, γt = familyLift 2 (n := 1) (oriented E) (zeroIndex 1)
      (SSet.yonedaEquiv.symm σt) hu)
    (hγq : ∀ hu, γq = familyLift 2 (n := 1) (oriented E) (zeroIndex 1)
      (SSet.yonedaEquiv.symm σq) hu)
    (hγr : ∀ hu, γr = familyLift 2 (n := 1) (oriented E) (zeroIndex 1)
      (SSet.yonedaEquiv.symm σr) hu)
    {a b c d : (closedCells 2 (n := 1) (oriented E)).Obj}
    (hl₀ : intervalVertex 0 ≫ γl = SSet.const a) (hl₁ : intervalVertex 1 ≫ γl = SSet.const c)
    (ht₀ : intervalVertex 0 ≫ γt = SSet.const c) (ht₁ : intervalVertex 1 ≫ γt = SSet.const d)
    (hq₀ : intervalVertex 0 ≫ γq = SSet.const a) (hq₁ : intervalVertex 1 ≫ γq = SSet.const b)
    (hr₀ : intervalVertex 0 ≫ γr = SSet.const b) (hr₁ : intervalVertex 1 ≫ γr = SSet.const d) :
    pathHom γq hq₀ hq₁ ≫ pathHom γr hr₀ hr₁ = pathHom γl hl₀ hl₁ ≫ pathHom γt ht₀ ht₁ := by
  obtain ⟨τ, hI, hG, hb⟩ := (h.comap contDiff_squareProjection).exists_simplex
  have hτ : IsBandRestriction I J g A squareProjection τ := ⟨contDiff_squareProjection, hI, hG⟩
  have side : ∀ (i : Fin 2) (e : Fin 2) (f : (⦋1⦌ : SimplexCategory) ⟶ ⦋3⦌)
      {σ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌}
      (_ : IsBandRestriction I J g A (squareSide i (e : ℕ)) σ)
      (_ : ∀ k : Fin 2, (![0, 1, 0, 1] : Fin 4 → ℝ) (f.toOrderHom k) =
        if (0 : Fin 2) = i then ((e : ℕ) : ℝ) else ((k : ℕ) : ℝ))
      (_ : ∀ k : Fin 2, (![0, 0, 1, 1] : Fin 4 → ℝ) (f.toOrderHom k) =
        if (1 : Fin 2) = i then ((e : ℕ) : ℝ) else ((k : ℕ) : ℝ))
      {γ : Δ[1] ⟶ (closedCells 2 (n := 1) (oriented E)).obj (op (zeroIndex 1))}
      (_ : ∀ hu, γ = familyLift 2 (n := 1) (oriented E) (zeroIndex 1)
        (SSet.yonedaEquiv.symm σ) hu),
      SSet.stdSimplex.map f ≫ familyLift 2 (n := 1) (oriented E) (zeroIndex 1) _
        (hasUnitFaceFamily_of_between hb) = γ := by
    intro i e f σ hσ h₁ h₂ γ hγ
    have e' : StableStrTuple.spatial f.toOrderHom τ = σ := by
      refine (hτ.spatial f.toOrderHom).unique hσ (funext fun v => funext fun j => ?_)
      have hw : ∀ d : Fin 4 → ℝ, weight d (timePoint (vertexMap f.toOrderHom v)) =
          weight (d ∘ f.toOrderHom) (timePoint v) := fun d => by
        rw [timePoint_vertexMap]
        exact weight_map d _ _
      have hd : ∀ {d : Fin 2 → ℝ} {j : Fin 2},
          (∀ k : Fin 2, d k = if j = i then ((e : ℕ) : ℝ) else ((k : ℕ) : ℝ)) →
          weight d (timePoint v) = squareSide i (e : ℕ) v j := fun {d j} hd => by
        by_cases hj : j = i
        · rw [show d = fun _ => ((e : ℕ) : ℝ) from funext fun k => (hd k).trans (if_pos hj),
            weight_const, squareSide, if_pos hj]
        · rw [show d = ![0, 1] from funext fun k => (hd k).trans ((if_neg hj).trans
            (by fin_cases k <;> simp)), weight_zero_one, squareSide, if_neg hj]
      fin_cases j
      · exact (hw _).trans (hd h₁)
      · exact (hw _).trans (hd h₂)
    have hτu : HasUnitFaceFamily 2 (oriented E) (zeroIndex 1)
        (SSet.yonedaEquiv.symm (StableStrTuple.spatial f.toOrderHom τ)) := by
      have := (hasUnitFaceFamily_of_between hb).comp (SSet.stdSimplex.map f)
      rwa [SSet.yonedaEquiv_symm_naturality_left] at this
    exact (map_comp_familyLift _ f e' (e' ▸ hτu)).trans (hγ _).symm
  refine pathHom_comp_pathHom_of_square
    (squareToTetrahedron ≫
      familyLift 2 (n := 1) (oriented E) (zeroIndex 1) _ (hasUnitFaceFamily_of_between hb))
    ?_ ?_ ?_ ?_ hl₀ hl₁ ht₀ ht₁ hq₀ hq₁ hr₀ hr₁
  all_goals rw [← Category.assoc]
  · rw [(lift_comp_squareToTetrahedron 0).1]
    exact side 0 0 _ (by simpa using hσl) (by intro k; fin_cases k <;> simp [squareVertex])
      (by intro k; fin_cases k <;> simp [squareVertex]) hγl
  · rw [(lift_comp_squareToTetrahedron 1).2]
    exact side 1 1 _ (by simpa using hσt) (by intro k; fin_cases k <;> simp [squareVertex])
      (by intro k; fin_cases k <;> simp [squareVertex]) hγt
  · rw [(lift_comp_squareToTetrahedron 0).2]
    exact side 1 0 _ (by simpa using hσq) (by intro k; fin_cases k <;> simp [squareVertex])
      (by intro k; fin_cases k <;> simp [squareVertex]) hγq
  · rw [(lift_comp_squareToTetrahedron 1).1]
    exact side 0 1 _ (by simpa using hσr) (by intro k; fin_cases k <;> simp [squareVertex])
      (by intro k; fin_cases k <;> simp [squareVertex]) hγr

end FusionFieldTheory
