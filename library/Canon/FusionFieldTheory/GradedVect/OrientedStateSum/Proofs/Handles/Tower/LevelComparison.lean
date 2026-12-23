/-
Levels of a height and of minus the height as stabilised planar surfaces.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.LevelObjects
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Reversed
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.PlanarSeam
import Canon.Lemmas.Surface.StandardSmooth

/-!
# Comparing the surfaces of the levels

The surface of a level is the stabilisation of a planar surface with the same coordinates, and
two surfaces with the same orientation and coordinates `(y, x)` of the plane are joined by a path
of closed cells that leaves these coordinates fixed. When the height is even in `z`, the
reflection of `z` makes a level of the height one of minus the height with the same coordinates
of the plane and the same orientation, so this also compares the levels of a chain and of its
reverse.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_fixedPlanePath`: **the path with the plane fixed.**
* `FusionFieldTheory.Handles.Tower.exists_planarSurface`: the planar surface.
* `FusionFieldTheory.Handles.Tower.level_reflect`: **the reflected level.**
* `FusionFieldTheory.Handles.Tower.height_reflectZ`: the heights of the towers are even in `z`.
-/

open Bundle Module Set Function CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff Gradient

noncomputable section

namespace FusionFieldTheory.Handles.Tower

variable {X X₂ Q Q₂ : Type} [TopologicalSpace X] [TopologicalSpace X₂]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  {φ : Q → OrthonormalFrameB 3 E}
  {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {o : Manifold.Orientation (𝓡 2) S} {r r' : ℕ}
  {e : S → (Fin r → ℝ) × (Fin 2 → ℝ)} {e' : S → (Fin r' → ℝ) × (Fin 2 → ℝ)}

/-- **The path with the plane fixed.** Two objects that are one oriented surface, with the same
coordinates of the plane at every point, are joined by a product with a moving embedding that
fixes these coordinates, and so by a path of closed cells. -/
theorem exists_fixedPlanePath [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 3) Q]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E] {pr : Q → X}
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr φ)
    {p p' : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
    (hp : IsSurface φ p o e) (hp' : IsSurface φ p' o e') (h2 : ∀ x, (e' x).2 = (e x).2) :
    ∃ (σ : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌) (R : ℕ)
      (H : (Fin 1 → ℝ) → S → (Fin R → ℝ) × (Fin 2 → ℝ)) (g : (Fin 1 → ℝ) × S × ℝ → X)
      (A : ∀ q, ((Fin R → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E (g q))
      (γ : Δ[1] ⟶ (closedCells 2 (n := 1) (oriented E)).obj (op (zeroIndex 1))),
      IsBetween σ ∧ (σ.1.1 = fun i => mixIntervals (p.1.1 i) (p'.1.1 i)) ∧
      σ.1.2 0 = productGraph H σ.1.1 g A ∧
      ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) 𝓘(ℝ, (Fin R → ℝ) × (Fin 2 → ℝ)) ∞
        (fun z : (Fin 1 → ℝ) × S => H z.1 z.2) ∧
      (∀ t, Function.Injective (H t)) ∧
      Bornology.IsBounded (range fun z : (Fin 1 → ℝ) × S => (H z.1 z.2).1) ∧
      (∀ t x, ∀ i : Fin 3, (i : ℕ) < 2 →
        (σ.1.1 i).b 0 (timePoint t) < (withHeight R (H t x, 0)).2 i ∧
          (withHeight R (H t x, 0)).2 i < (σ.1.1 i).a (Fin.last _) (timePoint t)) ∧
      (∀ t x, (H t x).2 = (e x).2) ∧
      (∀ x, extendZeroProd R 2 (H (fun _ => 0) x) = extendZeroProd r 2 (e x)) ∧
      (∀ x, extendZeroProd R 2 (H (fun _ => 1) x) = extendZeroProd r' 2 (e' x)) ∧
      Continuous (fun w : ((Fin 1 → ℝ) × S × ℝ) × (((Fin R → ℝ) × (Fin 2 → ℝ)) × ℝ) =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (g w.1) (A w.1 w.2)) ∧
      (∀ t c, IsFraming φ o (H t) (fun x => g (t, x, c)) fun x => A (t, x, c)) ∧
      γ ≫ closedCells.toCell 2 (n := 1) (oriented E) (zeroIndex 1) = SSet.yonedaEquiv.symm σ ∧
      (∀ hu, γ = familyLift 2 (n := 1) (oriented E) (zeroIndex 1) (SSet.yonedaEquiv.symm σ) hu) ∧
      intervalVertex 0 ≫ γ = SSet.const (surfaceObj p hp.hasUnitFaces) ∧
      intervalVertex 1 ≫ γ = SSet.const (surfaceObj p' hp'.hasUnitFaces) := by
  obtain ⟨σ, R, H, g, A, h₀, h₁, hσ, hσI, hH, hHi, hbdd, hbtw, hG, hH₀, hH₁, hplane, hA, hfr⟩ :=
    exists_edge_of_isSurface hφ hp hp' (Diffeomorph.refl (𝓡 2) S ∞)
      (Manifold.Orientation.Preserves.id o)
  obtain ⟨γ, hγ, hγl, hγ₀, hγ₁⟩ :=
    exists_closedPath_of_avoids hσ.avoidsIntervals hp.hasUnitFaces hp'.hasUnitFaces h₀ h₁
  refine ⟨σ, R, H, g, A, γ, hσ, hσI, hG, hH, hHi, hbdd, hbtw, fun t x => ?_, hH₀, hH₁, hA, hfr,
    hγ, hγl, hγ₀, hγ₁⟩
  rw [hplane, Diffeomorph.coe_refl, id_eq, h2, ← add_smul, sub_add_cancel, one_smul]

omit [T2Space S] [CompactSpace S] in
/-- **A planar vertex stabilises to its surface.** A planar vertex with the given intervals that
is the embedded oriented surface, structured by linear maps sending positive bases to positive
frames, is closed, and its stabilisation is the surface as an object in the same coordinates. -/
theorem stabilise_planarVertex
    {E₂ : X₂ → Type} [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace ℝ (E₂ x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E₂)]
    [FiberBundle (EuclideanSpace ℝ (Fin 2)) E₂] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E₂]
    {φ₂ : Q₂ → OrthonormalFrameB 2 E₂} {u : Q₂ → Q}
    {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E₂ × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E}
    (hΦ : Stabilise.IsStabilisingIso Φ)
    (hframe : ∀ q, Stabilise.IsStabilisedFrame Φ (φ₂ q) (φ (u q)))
    (o : Manifold.Orientation (𝓡 2) S)
    (he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e) (hinj : Function.Injective e)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x))
    (I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) 0)
    (p₀ : (((planar E₂).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌)
    (hIJ : ∀ i : Fin (0 + 2), p₀.1.1 i ≍ I (Fin.castSucc i))
    (hbtw : ∀ x i, (p₀.1.1 i).b 0 (ExtSimplex.vertex 0) < (e x).2 i ∧
      (e x).2 i < (p₀.1.1 i).a (Fin.last _) (ExtSimplex.vertex 0))
    (hsupp : GraphInf.support (EuclideanSpace ℝ (Fin 2)) E₂ (p₀.1.2 0) =
      range fun x => Total.toInf ((e x).1, (e x).2, ExtSimplex.vertex (0 : Fin 1)))
    {g : S → X₂} (hg : Continuous g) (A : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E₂ (g x))
    (hA : Continuous fun z : S × ((Fin r → ℝ) × (Fin 2 → ℝ)) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (g z.1) (A z.1 z.2))
    (hpos : ∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
      b.orientation = o.toFun x → ∃ y : PositiveFrame φ₂, ∀ i,
        (⟨g x, A x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x
          (b (Fin.cast finrank_euclideanSpace_fin.symm i)))⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 2)) E₂) = ⟨y.proj, y.vec i⟩)
    (hmem : ∀ x v, ((Total.toInf ((e x).1, (e x).2, ExtSimplex.vertex (0 : Fin 1)),
        extendZeroProd r 2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x v)),
      (⟨g x, A x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x v)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 2)) E₂)) ∈ p₀.1.2 0) :
    ∃ q : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌,
      closedCells.HasUnitFaces 2 (n := 0) (planar E₂) (zeroIndex 0) p₀ ∧
      (Stabilise.stabiliseLevel hΦ).app (op ⦋0⦌) p₀ = q ∧ IsSurface φ q o e ∧
      q.1.1 = prodIntervals (k := surfaceSteps) (fun i : Fin 2 => I i.castSucc) ∧
      q.1.2 0 = Stabilise.stabiliseGraph Φ (p₀.1.2 0) := by
  obtain ⟨p', hp, hpI, hpG⟩ := exists_tuple_heq
    (k' := fun i : Fin 2 => surfaceSteps i.castSucc) (funext fun i => by fin_cases i <;> rfl)
    (fun i => I i.castSucc) p₀ hIJ
  refine ⟨_, hasUnitFaces_of_avoids (k := 2) (K := zeroIndex 0) fun y hy i hi j => ?_,
    Stabilise.stabiliseLevel_app hΦ p₀ p' hp,
    Stabilise.isSurface_stabiliseTuple hΦ hframe he hinj hd p' (fun x i => ?_)
      (by rw [congrFun hpG 0]; exact hsupp) hg A hA hpos
      (fun x v => by rw [congrFun hpG 0]; exact hmem x v),
    congrArg (fun J => prodIntervals (k := surfaceSteps) J) hpI,
    congrArg (fun G => Stabilise.stabiliseGraph Φ G) (congrFun hpG 0)⟩
  · obtain ⟨x, rfl⟩ := hsupp.le hy
    obtain ⟨h0, h1⟩ := hbtw x i
    rcases (show (j : ℕ) = 0 ∨ (j : ℕ) = 1 by
      have : (j : ℕ) < 1 + 1 := lt_of_lt_of_eq j.2 (by fin_cases i <;> rfl)
      omega) with hj | hj
    · obtain rfl : j = 0 := Fin.ext hj
      exact Or.inr h0.le
    · obtain rfl : j = Fin.last _ := Fin.ext (hj.trans (by fin_cases i <;> rfl))
      exact Or.inl h1.le
  · rw [hpI]
    have key : ∀ {k : ℕ} (J J' : IntSimplex k 0) (z : ℝ), J = J' →
        J.b 0 (ExtSimplex.vertex 0) < z ∧ z < J.a (Fin.last _) (ExtSimplex.vertex 0) →
        J'.b 0 (ExtSimplex.vertex 0) < z ∧ z < J'.a (Fin.last _) (ExtSimplex.vertex 0) :=
      fun _ _ _ h h' => h ▸ h'
    fin_cases i
    · exact key _ _ _ (eq_of_heq (hIJ 0)) (hbtw x 0)
    · exact key _ _ _ (eq_of_heq (hIJ 1)) (hbtw x 1)

/-- **The planar surface.** An embedded oriented surface between the first two intervals of a
level is a closed planar surface, structured by linear maps sending positive bases to positive
frames, whose stabilisation is the surface as an object in the same coordinates. -/
theorem exists_planarSurface
    {E₂ : X₂ → Type} [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace ℝ (E₂ x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E₂)]
    [FiberBundle (EuclideanSpace ℝ (Fin 2)) E₂] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E₂]
    [TopologicalSpace Q₂] [MulAction (Matrix.rotationGroup 2) Q₂]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E₂]
    {pr₂ : Q₂ → X₂} {φ₂ : Q₂ → OrthonormalFrameB 2 E₂} {u : Q₂ → Q}
    {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E₂ × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E}
    (hφ₂ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
      Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr₂ φ₂)
    (hΦ : Stabilise.IsStabilisingIso Φ)
    (hframe : ∀ q, Stabilise.IsStabilisedFrame Φ (φ₂ q) (φ (u q)))
    (o : Manifold.Orientation (𝓡 2) S)
    (he : ContMDiff (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) ∞ e) (hinj : Function.Injective e)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x))
    (I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) 0)
    (hI : ∀ x, ((I 0).b 0 (ExtSimplex.vertex 0) < (e x).2 0 ∧
        (e x).2 0 < (I 0).a (Fin.last _) (ExtSimplex.vertex 0)) ∧
      (I 1).b 0 (ExtSimplex.vertex 0) < (e x).2 1 ∧
        (e x).2 1 < (I 1).a (Fin.last _) (ExtSimplex.vertex 0)) :
    ∃ (p₀ : (((planar E₂).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌)
      (q : (((oriented E).obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌),
      closedCells.HasUnitFaces 2 (n := 0) (planar E₂) (zeroIndex 0) p₀ ∧
      (Stabilise.stabiliseLevel hΦ).app (op ⦋0⦌) p₀ = q ∧ IsSurface φ q o e ∧
      (∀ i : Fin (0 + 2), p₀.1.1 i ≍ I (Fin.castSucc i)) ∧
      (∀ x i, (p₀.1.1 i).b 0 (ExtSimplex.vertex 0) < (e x).2 i ∧
        (e x).2 i < (p₀.1.1 i).a (Fin.last _) (ExtSimplex.vertex 0)) ∧
      GraphInf.support (EuclideanSpace ℝ (Fin 2)) E₂ (p₀.1.2 0) =
        (range fun x => Total.toInf ((e x).1, (e x).2, ExtSimplex.vertex (0 : Fin 1))) ∧
      ∃ (g : S → X₂) (A : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E₂ (g x)), Continuous g ∧
        Continuous (fun z : S × ((Fin r → ℝ) × (Fin 2 → ℝ)) =>
          TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (g z.1) (A z.1 z.2)) ∧
        (∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
          b.orientation = o.toFun x → ∃ y : PositiveFrame φ₂, ∀ i,
            (⟨g x, A x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x
              (b (Fin.cast finrank_euclideanSpace_fin.symm i)))⟩ :
                TotalSpace (EuclideanSpace ℝ (Fin 2)) E₂) = ⟨y.proj, y.vec i⟩) ∧
        ∀ x v, ((Total.toInf ((e x).1, (e x).2, ExtSimplex.vertex (0 : Fin 1)),
            extendZeroProd r 2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x v)),
          (⟨g x, A x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin r → ℝ) × (Fin 2 → ℝ)) e x v)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 2)) E₂)) ∈ p₀.1.2 0 := by
  let J : ∀ i : Fin (0 + 2), IntSimplex (loopIndex 2 (zeroIndex 0) i).len 0 := fun i =>
    match i with
    | 0 => I 0
    | 1 => I 1
  have hJ : ∀ x (i : Fin (0 + 2)), (J i).b 0 (ExtSimplex.vertex 0) < (e x).2 i ∧
      (e x).2 i < (J i).a (Fin.last _) (ExtSimplex.vertex 0) := fun x i => by
    fin_cases i
    exacts [(hI x).1, (hI x).2]
  obtain ⟨p₀, g, A, hp₀I, hsupp, hg, hA, hpos, hmem⟩ := Stabilise.exists_surfaceVertex hφ₂ o he
    hinj hd (k := fun i : Fin (0 + 2) => (loopIndex 2 (zeroIndex 0) i).len)
    (funext fun i => by fin_cases i <;> rfl) J hJ
  have hIJ : ∀ i : Fin (0 + 2), p₀.1.1 i ≍ I (Fin.castSucc i) := fun i => by
    rw [hp₀I]
    fin_cases i <;> rfl
  have hbtw : ∀ x i, (p₀.1.1 i).b 0 (ExtSimplex.vertex 0) < (e x).2 i ∧
      (e x).2 i < (p₀.1.1 i).a (Fin.last _) (ExtSimplex.vertex 0) := fun x i => hp₀I ▸ hJ x i
  obtain ⟨q, hu, hq, hqs, -, -⟩ :=
    stabilise_planarVertex hΦ hframe o he hinj hd I p₀ hIJ hbtw hsupp hg A hA hpos hmem
  exact ⟨p₀, q, hu, hq, hqs, hIJ, hbtw, hsupp, g, A, hg, hA, hpos, hmem⟩

/-- The reflection of `z` in space. -/
abbrev reflectZ : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Surface.coordFlip ![false, false, true]

/-- The heights of the towers are even in `z`. -/
theorem height_reflectZ (g : ℕ) (lam : Fin g → ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    height g lam (reflectZ q) = height g lam q := by
  simp [height, Surface.coordFlip_apply]

omit [T2Space S] [CompactSpace S] in
/-- **The reflected level.** If the height is even in `z`, an oriented surface that is a level,
positive with the gradient, is after the reflection of `z` the opposite level of minus the
height, positive with the gradient of that, with the same coordinates of the plane. -/
theorem level_reflect {T : EuclideanSpace ℝ (Fin 3) → ℝ} (hT : ContDiff ℝ ∞ T)
    (heven : ∀ q, T (reflectZ q) = T q) {c : ℝ} {Ψ : S → EuclideanSpace ℝ (Fin 3)}
    (hΨ : ContMDiff (𝓡 2) (𝓡 3) ∞ Ψ) (hΨi : Function.Injective Ψ)
    (hΨd : ∀ x, Function.Injective (mfderiv (𝓡 2) (𝓡 3) Ψ x)) (hΨr : range Ψ = {q | T q = c})
    (hor : ∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
      b.orientation = o.toFun x → 0 < (Matrix.of fun i j : Fin 3 => (![
        mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 0)),
        mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 1)),
        ∇ T (Ψ x)] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det) :
    ContMDiff (𝓡 2) (𝓡 3) ∞ (reflectZ ∘ Ψ) ∧ Function.Injective (reflectZ ∘ Ψ) ∧
      (∀ x, Function.Injective (mfderiv (𝓡 2) (𝓡 3) (reflectZ ∘ Ψ) x)) ∧
      range (reflectZ ∘ Ψ) = {q | -T q = -c} ∧
      (∀ x, (planeCoords (reflectZ (Ψ x))).2 = (planeCoords (Ψ x)).2) ∧
      ∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
        b.orientation = o.toFun x → 0 < (Matrix.of fun i j : Fin 3 => (![
          mfderiv (𝓡 2) (𝓡 3) (reflectZ ∘ Ψ) x (b (Fin.cast finrank_euclideanSpace_fin.symm 0)),
          mfderiv (𝓡 2) (𝓡 3) (reflectZ ∘ Ψ) x (b (Fin.cast finrank_euclideanSpace_fin.symm 1)),
          ∇ (fun q => -T q) (reflectZ (Ψ x))] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det := by
  let R : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (reflectZ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
  have hd : ∀ x v, mfderiv (𝓡 2) (𝓡 3) (reflectZ ∘ Ψ) x v = R (mfderiv (𝓡 2) (𝓡 3) Ψ x v) :=
    fun x v => mfderiv_continuousLinearMap_comp R (hΨ.mdifferentiableAt (by simp)) v
  have hinv : ∀ q, reflectZ (reflectZ q) = q := fun q => by
    ext i
    fin_cases i <;> simp [Surface.coordFlip_apply]
  have hgrad : ∀ q, ∇ (fun q => -T q) (reflectZ q) = -reflectZ (∇ T q) := fun q => by
    have h1 : fderiv ℝ T q = (fderiv ℝ T (reflectZ q)).comp R := by
      have := ((hT.differentiable (by simp) (reflectZ q)).hasFDerivAt.comp q R.hasFDerivAt).fderiv
      rwa [show T ∘ reflectZ = T from funext heven] at this
    refine ext_inner_right ℝ fun v => ?_
    rw [gradient, InnerProductSpace.toDual_symm_apply, fderiv_fun_neg, inner_neg_left,
      ← hinv v, LinearIsometryEquiv.inner_map_map, gradient, InnerProductSpace.toDual_symm_apply,
      h1]
    simp [R, hinv]
  refine ⟨R.contMDiff.comp hΨ, reflectZ.injective.comp hΨi, fun x v w h => hΨd x ?_, ?_,
    fun x => ?_, fun x b hb => ?_⟩
  · rw [hd, hd] at h
    exact reflectZ.injective h
  · ext q
    constructor
    · rintro ⟨x, rfl⟩
      exact congrArg Neg.neg ((heven _).trans (hΨr.le (mem_range_self x)))
    · intro hq
      obtain ⟨x, hx⟩ := hΨr.ge (show T (reflectZ q) = c from (heven q).trans (neg_injective hq))
      exact ⟨x, (congrArg reflectZ hx).trans (hinv q)⟩
  · funext i
    fin_cases i <;> simp [planeCoords, Surface.coordFlip_apply]
  · have key : ∀ u v w : EuclideanSpace ℝ (Fin 3),
        (Matrix.of fun i j : Fin 3 => (![u, v, w] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det =
          (Matrix.of fun i j : Fin 3 => (![reflectZ u, reflectZ v, -reflectZ w] :
            Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det := fun u v w => by
      rw [Matrix.det_fin_three, Matrix.det_fin_three]
      simp [Surface.coordFlip_apply]
    refine ((hor x b hb).trans_eq (key _ _ _)).trans_eq ?_
    rw [hd, hd, hgrad]
    rfl

end FusionFieldTheory.Handles.Tower
