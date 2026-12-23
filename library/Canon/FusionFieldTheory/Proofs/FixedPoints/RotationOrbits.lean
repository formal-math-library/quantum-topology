/-
The orbits of the singular simplices of `SO(n)` in those of `SO(n + 1)`.
-/
import Canon.CobordismGeneral.Slices.Proofs.DirectionsSphere
import Canon.CobordismGeneral.Slices.Proofs.SphereBundle
import Canon.FusionFieldTheory.GradedVect.Proofs.Stabilisation.Group
import Canon.Lemmas.CobordismLow.Equivariant.SingularOrbits
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.FusionFieldTheory.Proofs.FixedPoints.SimplyConnected

/-!
# Rotations of one dimension less

The singular simplices of `SO(n)` act freely by left multiplication on those of `SO(n + 1)`, and
commute with right multiplication. The last row identifies the orbits with the singular simplices
of the sphere of directions, so they form a Kan complex that fills the boundaries of edges and
triangles when `n ≥ 2`.

* `FusionFieldTheory.rotationLeftModObj`: the action.
* `FusionFieldTheory.rotationOrbitMap`: the map of orbits to the sphere, an isomorphism
  (`FusionFieldTheory.isIso_rotationOrbitMap`).
* `FusionFieldTheory.kanComplex_rotationOrbits`, `FusionFieldTheory.exists_filler_rotationOrbits`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Matrix CobordismGeneral.Slices FusionFieldTheory.Stabilisation

noncomputable section

namespace FusionFieldTheory

variable (n : ℕ)

/-- The simplices of `SO(n)` act on those of `SO(n + 1)` by left multiplication. -/
@[reducible] def rotationLeftModObj : ModObj (ContinuousMap.yonedaPresheaf extSimplexTop
    (Matrix.rotationGroup n)) (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup (n
        + 1))) where
  smul :=
    { app := fun c => ↾fun x =>
        (⟨fun s => rotationHom n ((show C(ExtSimplex c.unop.len, rotationGroup n) from x.1) s) *
            (show C(ExtSimplex c.unop.len, rotationGroup (n + 1)) from x.2) s,
          ((rotationHom n).continuous.comp (ContinuousMap.continuous _)).mul
            (ContinuousMap.continuous _)⟩ : C(ExtSimplex c.unop.len, rotationGroup (n + 1)))
      naturality := fun c d θ => rfl }
  one_smul := by
    ext c x
    refine ContinuousMap.ext fun s => ?_
    change rotationHom n 1 * _ = _
    rw [map_one, one_mul]
    rfl
  mul_smul := by
    ext c x
    refine ContinuousMap.ext fun s => ?_
    change rotationHom n (_ * _) * _ = rotationHom n _ * (rotationHom n _ * _)
    rw [map_mul, mul_assoc]
    rfl

/-- The left action commutes with right multiplication. -/
theorem rotationLeftModObj_mulApp (c : SimplexCategoryᵒᵖ) (h : (ContinuousMap.yonedaPresheaf
    extSimplexTop (Matrix.rotationGroup n)).obj c)
    (x g : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup (n + 1))).obj c) :
    letI := rotationLeftModObj n
    smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup n))
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup (n + 1))) h (mulApp
            (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup (n + 1))) x g) =
      mulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup (n + 1))) (smulApp
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup n))
              (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup (n + 1))) h x) g :=
  ContinuousMap.ext fun _ => (mul_assoc _ _ _).symm

/-- Bordering is injective. -/
theorem rotationHom_injective : Function.Injective (rotationHom n) := fun g h e => by
  have e' : borderOne g.1.1 = borderOne h.1.1 :=
    congrArg (fun x : rotationGroup (n + 1) => x.1.1) e
  refine Subtype.ext (Subtype.ext (Matrix.ext fun i j => ?_))
  simpa using congrFun (congrFun e' i.castSucc) j.castSucc

/-- The left action is free. -/
theorem rotationLeftModObj_injective (c : SimplexCategoryᵒᵖ) (x : (ContinuousMap.yonedaPresheaf
    extSimplexTop (Matrix.rotationGroup (n + 1))).obj c) :
    letI := rotationLeftModObj n
    Function.Injective fun h : (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup
        n)).obj c => smulApp (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup n))
            (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup (n + 1))) h x := by
  intro a b e
  let _ := rotationLeftModObj n
  exact ContinuousMap.ext fun s => rotationHom_injective n
    (mul_right_cancel (congrArg (fun f : C(ExtSimplex c.unop.len, rotationGroup (n + 1)) => f s) e))

/-- A rotation as a stable frame. -/
def rotationFrame : C(rotationGroup (n + 1), StableFrames n) :=
  ⟨fun g => g.1, continuous_subtype_val⟩

/-- The map of the orbits to the singular simplices of the directions, by the last row. -/
def rotationOrbitMap :
    letI := rotationLeftModObj n
    orbitSSet (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup n))
        (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup (n + 1))) ⟶
      ContinuousMap.yonedaPresheaf extSimplexTop (Directions n) :=
  letI := rotationLeftModObj n
  { app := fun c => ↾Quot.lift
      (fun p : C(ExtSimplex c.unop.len, rotationGroup (n + 1)) =>
        (StableFrames.direction.comp (rotationFrame n)).comp p)
      (by
        rintro p _ ⟨h, rfl⟩
        refine ContinuousMap.ext fun s => ?_
        exact (StableFrames.direction_smul (Matrix.rotationGroup.inclusion n
          ((show C(ExtSimplex c.unop.len, rotationGroup n) from h) s))
            (rotationFrame n
              ((show C(ExtSimplex c.unop.len, rotationGroup (n + 1)) from p) s))).symm)
    naturality := fun c d θ => by
      ext x
      induction x using Quot.ind with
      | _ p => rfl }

variable {n}

/-- The determinant of a stable frame squares to one. -/
theorem det_mul_det_stableFrames (A : StableFrames n) : A.matrix.det * A.matrix.det = 1 := by
  have h := congrArg Matrix.det A.matrix_mul_transpose
  rwa [det_mul, det_transpose, det_one] at h

/-- A diagonal matrix with first entry of square one and the others one is orthogonal. -/
theorem diagonal_update_mem (hn : 0 < n) {d : ℝ} (hd : d * d = 1) :
    Matrix.diagonal (Function.update (1 : Fin n → ℝ) ⟨0, hn⟩ d) ∈
      Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  by_cases hi : i = ⟨0, hn⟩
  · rw [hi, Function.update_self, hd]
  · rw [Function.update_of_ne hi, Pi.one_apply, one_mul]

/-- **The orbits are the singular simplices of the sphere of directions.** -/
theorem isIso_rotationOrbitMap (hn : 0 < n) :
    letI := rotationLeftModObj n
    IsIso (rotationOrbitMap n) := by
  let _ := rotationLeftModObj n
  rw [NatTrans.isIso_iff_isIso_app]
  refine fun c => (isIso_iff_bijective _).2 ⟨fun x y e => ?_, fun f => ?_⟩
  · induction x using Quot.ind with
    | _ p =>
      induction y using Quot.ind with
      | _ q =>
        let p' : C(ExtSimplex c.unop.len, rotationGroup (n + 1)) := p
        let q' : C(ExtSimplex c.unop.len, rotationGroup (n + 1)) := q
        obtain ⟨g, hg⟩ := CobordismLow.exists_continuous_smul_eq
          (isPrincipalBundle_direction (n := n)) ((rotationFrame n).comp p')
          ((rotationFrame n).comp q')
          fun z => congrArg (fun f : C(ExtSimplex c.unop.len, Directions n) => f z) e
        have hdet : ∀ z, g z ∈ Matrix.rotationGroup n := fun z => by
          have h := congrArg (fun A : StableFrames n => A.matrix.det) (hg z)
          simp only [StableFrames.matrix_smul, det_mul, det_borderOne] at h
          have hp : ((rotationFrame n) (p' z)).matrix.det = 1 := (p' z).2
          have hq : ((rotationFrame n) (q' z)).matrix.det = 1 := (q' z).2
          rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, hp, hq, mul_one] at h
          exact h
        let h : C(ExtSimplex c.unop.len, rotationGroup n) :=
          ⟨fun z => ⟨g z, hdet z⟩, g.continuous.subtype_mk _⟩
        exact Quot.sound ⟨h, ContinuousMap.ext fun z => Subtype.ext (hg z)⟩
  · have : ∀ b : Directions n, ∃ e : Bundle.Trivialization (Matrix.orthogonalGroup (Fin n) ℝ)
        (StableFrames.direction (n := n)), b ∈ e.baseSet := fun b =>
      let ⟨e, he, _⟩ := isPrincipalBundle_direction (n := n) b
      ⟨e, he⟩
    obtain ⟨τ, hτ⟩ := CobordismLow.exists_extSimplex_lift this
      (show C(ExtSimplex c.unop.len, Directions n) from f)
    let d : C(ExtSimplex c.unop.len, ℝ) := ⟨fun s => (τ s).matrix.det,
      Continuous.matrix_det (StableFrames.continuous_matrix.comp τ.continuous)⟩
    let r : C(ExtSimplex c.unop.len, Matrix.orthogonalGroup (Fin n) ℝ) :=
      ⟨fun s => ⟨_, diagonal_update_mem hn (det_mul_det_stableFrames (τ s))⟩,
        Continuous.subtype_mk (Continuous.matrix_diagonal
          ((continuous_const (y := (1 : Fin n → ℝ))).update _ d.continuous)) _⟩
    let p : C(ExtSimplex c.unop.len, StableFrames n) :=
      ⟨fun s => r s • τ s, r.continuous.smul τ.continuous⟩
    have hp : ∀ s, (show Matrix.orthogonalGroup (Fin (n + 1)) ℝ from p s) ∈
        Matrix.rotationGroup (n + 1) := fun s => by
      change (borderOne (Matrix.diagonal _) * (τ s).matrix).det = 1
      rw [det_mul, det_borderOne, det_diagonal,
        Finset.prod_update_of_mem (Finset.mem_univ _)]
      simp [det_mul_det_stableFrames]
    let p' : C(ExtSimplex c.unop.len, rotationGroup (n + 1)) :=
      ⟨fun s => ⟨p s, hp s⟩, p.continuous.subtype_mk _⟩
    exact ⟨Quot.mk _ p', ContinuousMap.ext fun s =>
      (StableFrames.direction_smul (r s) (τ s)).trans (hτ s)⟩

/-- The orbits form a Kan complex. -/
theorem kanComplex_rotationOrbits (hn : 0 < n) :
    letI := rotationLeftModObj n
    SSet.KanComplex (orbitSSet (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup
        n)) (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup (n + 1)))) :=
  letI := rotationLeftModObj n
  haveI := isIso_rotationOrbitMap hn
  kanComplex_of_isIso (rotationOrbitMap n)

/-- For `n ≥ 2` the orbits fill the boundaries of edges and triangles. -/
theorem exists_filler_rotationOrbits (hn : 2 ≤ n) (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 2) :
    letI := rotationLeftModObj n
    ∀ F : (∂Δ[k] : SSet.{0}) ⟶ orbitSSet (ContinuousMap.yonedaPresheaf extSimplexTop
        (Matrix.rotationGroup n)) (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup
            (n + 1))),
      ∃ g : Δ[k] ⟶ orbitSSet (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup n))
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.rotationGroup (n + 1))), ∂Δ[k].ι ≫ g
              = F := by
  let _ := rotationLeftModObj n
  intro F
  have := isIso_rotationOrbitMap (n := n) (by omega)
  have := EuclideanSpace.simplyConnectedSpace_sphere hn
  have : SimplyConnectedSpace (Directions n) :=
    (directionsHomeomorph n).toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨g, hg⟩ := exists_boundary_filler_of_simplyConnected k hk hk' (F ≫ rotationOrbitMap n)
  exact ⟨g ≫ inv (rotationOrbitMap n), by rw [← Category.assoc, hg, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id]⟩

end FusionFieldTheory
