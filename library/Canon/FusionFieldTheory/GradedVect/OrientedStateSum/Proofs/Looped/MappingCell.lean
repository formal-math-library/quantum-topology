/-
The cell of a bordism under a diffeomorphism, through a motion of planar surfaces.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.PlanarSeam
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.SeamPath
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.SurfaceMotion

/-!
# The cell of a bordism composed with a diffeomorphism

A diffeomorphism of closed oriented surfaces that preserves the orientations is realised by a
motion of the planar surfaces, which moves each point to its image.  Stabilised and conjugated by
the shifts to the middles of the seams, its morphism carries the cell of a bordism to the cell of
the bordism composed with the diffeomorphism.

## Main results

* `FusionFieldTheory.exists_mappingEdge`: the motion and the equation of cells.
-/

open Bundle Module Set CategoryTheory Opposite Simplicial BordismB HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped Manifold ContDiff

noncomputable section

namespace FusionFieldTheory

variable {X X' Q Q' : Type} [TopologicalSpace X] [TopologicalSpace X']
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  [TopologicalSpace Q] [MulAction (Matrix.rotationGroup 2) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  [TopologicalSpace Q'] [MulAction (Matrix.rotationGroup 3) Q']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E']
  {pr : Q → X} {φ : Q → OrthonormalFrameB 2 E} {pr' : Q' → X'}
  {φ' : Q' → OrthonormalFrameB 3 E'} {u : Q → Q'}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
  {L L' : ClosedOrientedManifold 2} {r r' : ℕ}
  {e : L.carrier → (Fin r → ℝ) × (Fin 2 → ℝ)} {e' : L'.carrier → (Fin r' → ℝ) × (Fin 2 → ℝ)}
  {p₀ p₀' : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
  {g : L.carrier → X'} {A : ∀ x, ((Fin r → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E' (g x)}
  {g' : L'.carrier → X'} {A' : ∀ x, ((Fin r' → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E' (g' x)}
  {p p' : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
  {s s' : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌}

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E'] in
/-- Stabilisation commutes with passing to the ends of an edge. -/
theorem spatial_stabiliseLevel (hΦ : Stabilise.IsStabilisingIso Φ)
    (q : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋1⦌) (i : Fin 2) :
    StableStrTuple.spatial (fun _ : Fin 1 => i) ((Stabilise.stabiliseLevel hΦ).app (op ⦋1⦌) q) =
      (Stabilise.stabiliseLevel hΦ).app (op ⦋0⦌)
        (StableStrTuple.spatial (fun _ : Fin 1 => i) q) := by
  have := ConcreteCategory.congr_hom ((Stabilise.stabiliseLevel hΦ).naturality
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) q
  exact this.symm

/-- **The cell of a bordism composed with a diffeomorphism**: a motion of the planar surfaces
along the diffeomorphism gives, stabilised and conjugated by the shifts, the morphism to follow
the cell of the bordism with. -/
theorem exists_mappingEdge (hΦ : Stabilise.IsStabilisingIso Φ)
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 2 :
      Matrix.rotationGroup 2 →* Matrix.orthogonalGroup (Fin 2) ℝ) pr φ)
    (hφ' : IsClassifyingReduction (Matrix.rotationGroup.inclusion 3 :
      Matrix.rotationGroup 3 →* Matrix.orthogonalGroup (Fin 3) ℝ) pr' φ')
    (hframe : ∀ q, Stabilise.IsStabilisedFrame Φ (φ q) (φ' (u q)))
    (h : IsPlanarSeam Φ φ φ' L.orientation e p₀ g A p s)
    (h' : IsPlanarSeam Φ φ φ' L'.orientation e' p₀' g' A' p' s')
    (hp : closedCells.HasUnitFaces 2 (oriented E') (zeroIndex 1) p)
    (hp' : closedCells.HasUnitFaces 2 (oriented E') (zeroIndex 1) p')
    (ψ : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier)
    (hψ : L.orientation.Preserves L'.orientation ψ) :
    ∃ (σ : Δ[1] ⟶ ((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0))))
      (hσ : HasUnitFaceFamily 2 (planar E) (zeroIndex 0) σ)
      (_ : StableStrTuple.spatial (fun _ : Fin 1 => (0 : Fin 2)) (SSet.yonedaEquiv σ) = p₀)
      (_ : StableStrTuple.spatial (fun _ : Fin 1 => (1 : Fin 2)) (SSet.yonedaEquiv σ) = p₀')
      (Φm : C(ℝ × L.carrier, TotalInf 2 1)),
      Function.Injective Φm ∧
      GraphInf.support (EuclideanSpace ℝ (Fin 2)) E ((SSet.yonedaEquiv σ).1.2 0) = range Φm ∧
      (∀ t y, (Φm (t, y)).2.2.1 1 = t) ∧
      (∀ y, atVertex (Φm (0, y)) =
        Total.toInf ((e y).1, (e y).2, ExtSimplex.vertex (0 : Fin 1))) ∧
      (∀ y, atVertex (Φm (1, y)) =
        Total.toInf ((e' (ψ y)).1, (e' (ψ y)).2, ExtSimplex.vertex (0 : Fin 1))) ∧
      ∃ (h₀ : intervalVertex 0 ≫ familyLift 2 (oriented E') (zeroIndex 1)
          (σ ≫ Stabilise.stabiliseLevel hΦ) (Stabilise.hasUnitFaceFamily_stabiliseLevel hΦ hσ) =
          SSet.const (surfaceObj ((Stabilise.stabiliseLevel hΦ).app (op ⦋0⦌) p₀)
            (Stabilise.hasUnitFaces_stabiliseLevel hΦ h.hasUnitFaces_planar)))
        (h₁ : intervalVertex 1 ≫ familyLift 2 (oriented E') (zeroIndex 1)
          (σ ≫ Stabilise.stabiliseLevel hΦ) (Stabilise.hasUnitFaceFamily_stabiliseLevel hΦ hσ) =
          SSet.const (surfaceObj ((Stabilise.stabiliseLevel hΦ).app (op ⦋0⦌) p₀')
            (Stabilise.hasUnitFaces_stabiliseLevel hΦ h'.hasUnitFaces_planar))),
        ∀ (f : ClosedOrientedManifold.empty 2 ⟶ L) a a',
          IsLowerCell (x := surfaceObj p hp) φ' e g A f a →
          IsLowerCell (x := surfaceObj p' hp') φ' e' g' A'
            (f ≫ (ClosedOrientedManifold.isoOfDiffeo ψ hψ).hom) a' →
          a' = a ≫ inv (shiftHom hΦ h hp) ≫
            pathHom (familyLift 2 (oriented E') (zeroIndex 1) (σ ≫ Stabilise.stabiliseLevel hΦ)
              (Stabilise.hasUnitFaceFamily_stabiliseLevel hΦ hσ)) h₀ h₁ ≫
            shiftHom hΦ h' hp' := by
  obtain ⟨⟨he, hinj, hd, he0⟩, ⟨hI, hsupp⟩, ⟨g₀, A₀, hg₀, hA₀, hpos₀, hmem₀, hval₀⟩, -,
    ⟨hpI, hpG, -⟩, hsI, hsG, hsb⟩ := id h
  obtain ⟨⟨he', hinj', hd', he0'⟩, ⟨hI', hsupp'⟩, ⟨g₁, A₁, hg₁, hA₁, hpos₁, hmem₁, hval₁⟩, -,
    ⟨hpI', hpG', -⟩, hsI', hsG', hsb'⟩ := id h'
  obtain ⟨σ, R, H, gm, Am, hu, hσ₀, hσ₁, hσG, hH, hHi, hbdd, hσI, -, hH2, hP₀, hP₁, hgm, hAm,
      hpos, Φm, hΦi, hΦr, hΦt, hΦ₀, hΦ₁⟩ :=
    Stabilise.exists_surfaceMotion hφ he hinj hd he' hinj' hd'
      (fun x i => hI ▸ between_planarSeamIntervals (he0 x) i)
      (fun x i => hI' ▸ between_planarSeamIntervals (he0' x) i)
      hsupp hsupp' hg₀ A₀ hA₀ hpos₀ hmem₀ hg₁ A₁ hA₁ hpos₁ hmem₁ ψ hψ
  obtain ⟨gt, At, hgt, hAt, hfr, hval, hstab⟩ :=
    Stabilise.exists_framing_family hΦ hframe hgm Am hAm hpos
  have hH0 : ∀ t x, (H t x).2 = 0 := fun t x => by
    obtain ⟨c, -, hc⟩ := hH2 t x
    simp only [hc, he0, he0', smul_zero, add_zero]
  have hbtw : ∀ t x i, |(H t x).2 i| < 1 := fun t x i => by
    simp only [hH0, Pi.zero_apply, abs_zero, zero_lt_one]
  have hHd : ∀ t x, Function.Injective
      (mfderiv (𝓡 2) 𝓘(ℝ, (Fin R → ℝ) × (Fin 2 → ℝ)) (H t) x) := fun t x =>
    (injective_iff_map_eq_zero _).2 fun v hv => ((hfr t).eq_zero x v 0 (by
      rw [hv]
      exact map_zero _)).1
  refine ⟨σ, hu, hσ₀, hσ₁, Φm, hΦi, hΦr, hΦt, hΦ₀, hΦ₁,
    intervalVertex_comp_familyLift _ ((Category.assoc _ _ _).symm.trans
      ((eq_whisker ((intervalVertex_comp_eq_spatial σ 0).trans (congrArg SSet.const hσ₀)) _).trans
        (SSet.const_comp _ _))) _,
    intervalVertex_comp_familyLift _ ((Category.assoc _ _ _).symm.trans
      ((eq_whisker ((intervalVertex_comp_eq_spatial σ 1).trans (congrArg SSet.const hσ₁)) _).trans
        (SSet.const_comp _ _))) _, fun f a a' ha ha' => ?_⟩
  -- the stabilised edge
  let sl := (Stabilise.stabiliseLevel hΦ).app (op ⦋1⦌) (SSet.yonedaEquiv σ)
  have hid : ∀ I, movingGraph H gt At ![0, 1] I =
      productGraph H I (fun q => gt (q.1, q.2.1)) fun q => At (q.1, q.2.1) := by
    have key : ∀ (w : (Fin 1 → ℝ) → Fin 1 → ℝ), w = id → ∀ I,
        productGraph (fun v => H (w v)) I (fun q => gt (w q.1, q.2.1))
            (fun q => At (w q.1, q.2.1)) =
          productGraph H I (fun q => gt (q.1, q.2.1)) fun q => At (q.1, q.2.1) := by
      rintro _ rfl _
      rfl
    exact key _ (funext fun v => funext fun i => (weight_zero_one v).trans
      (congrArg v (Subsingleton.elim _ _)))
  obtain ⟨hlI, hlG⟩ := stabiliseLevel_data hΦ (SSet.yonedaEquiv σ) (fun _ => 0) fun i => by
    rw [hσI, hI, hI']
    dsimp only
    rw [Stabilise.plateauIntervals_self]
    fin_cases i <;> rfl
  rw [hσG, hstab (shiftedIntervals fun _ => 0) shiftedIntervals_zero, ← hid] at hlG
  have hsl : SSet.yonedaEquiv.symm sl = σ ≫ Stabilise.stabiliseLevel hΦ :=
    SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans (SSet.yonedaEquiv_comp _ _).symm)
  -- the edge in the seam
  obtain ⟨sr, hrI, hrG, hrb⟩ :=
    exists_movingSimplex hH hHi hbdd hbtw hgt hAt hfr (fun _ => 1) ![0, 1]
  -- the ends of the family
  have hend : ∀ (i : Fin 2) (b : ℝ), ((![0, 1] : Fin 2 → ℝ) i = b) →
      ∀ {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {k : ℕ}
        {f : S → (Fin k → ℝ) × (Fin 2 → ℝ)} {gf : S → X'}
        {Af : ∀ x, ((Fin k → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E' (gf x)}
        {q : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌},
      StableStrTuple.spatial (fun _ : Fin 1 => i) sl = q →
      q.1.2 0 = movingGraph (fun _ => f) (fun z => gf z.2) (fun z => Af z.2) (fun _ => 0)
        (shiftedIntervals fun _ => 0) →
      ∀ {l : ℕ} (I : ∀ j : Fin 3, IntSimplex (surfaceSteps j) l),
        movingGraph H gt At (fun _ => b) I =
          movingGraph (fun _ => f) (fun z => gf z.2) (fun z => Af z.2) (fun _ => 0) I := by
    intro i b hb S _ _ k f gf Af q hq hqG
    refine movingGraph_congr (I₀ := shiftedIntervals fun _ => 0) ?_
    refine Eq.trans (Eq.symm ?_) ((congrArg (fun z => z.1.2 0) hq).trans hqG)
    refine (congrArg (GraphInf.map _ ⁻¹' ·) hlG).trans ((preimage_movingGraph _ _ _).trans ?_)
    rw [spatial_shiftedIntervals]
    exact congrArg (fun d => movingGraph H gt At d _) (funext fun _ => hb)
  have hnat := spatial_stabiliseLevel hΦ (SSet.yonedaEquiv σ)
  have e₀ := fun {l : ℕ} (I : ∀ j : Fin 3, IntSimplex (surfaceSteps j) l) =>
    hend 0 0 rfl ((hnat 0).trans (congrArg _ hσ₀)) (h.stabilised hΦ).2 I
  have e₁ := fun {l : ℕ} (I : ∀ j : Fin 3, IntSimplex (surfaceSteps j) l) =>
    hend 1 1 rfl ((hnat 1).trans (congrArg _ hσ₁)) (h'.stabilised hΦ).2 I
  have hr : ∀ (i : Fin 2) (q : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌),
      q.1.1 = seamSurfaceIntervals →
      q.1.2 0 = movingGraph H gt At (fun _ => (![0, 1] : Fin 2 → ℝ) i)
        (shiftedIntervals fun _ => 1) →
      StableStrTuple.spatial (fun _ : Fin 1 => i) sr = q := by
    intro i q hqI hqG
    have hI₁ := ((congrArg (fun (I : ∀ j : Fin 3, IntSimplex (surfaceSteps j) 1) j =>
      (I j).spatial fun _ : Fin 1 => i) hrI).trans (spatial_shiftedIntervals _ _))
    refine Subtype.ext (Prod.ext ((hI₁.trans shiftedIntervals_one).trans hqI.symm)
      (funext fun β => ?_))
    obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
    refine ((congrArg (GraphInf.map _ ⁻¹' ·) hrG).trans (preimage_movingGraph _ _ _)).trans ?_
    rw [spatial_shiftedIntervals, hqG]
    rfl
  have hr₀ := hr 0 p hpI ((hpG.trans (by rw [shiftedIntervals_one]; rfl)).trans (e₀ _).symm)
  have hr₁ := hr 1 p' hpI' ((hpG'.trans (by rw [shiftedIntervals_one]; rfl)).trans (e₁ _).symm)
  have hrh := hasUnitFaceFamily_of_between hrb
  have k₀ := intervalVertex_comp_familyLift_symm hrh 0 hr₀ hp
  have k₁ := intervalVertex_comp_familyLift_symm hrh 1 hr₁ hp'
  -- the cell along the edge in the seam
  have hcell : a ≫ pathHom (familyLift 2 (oriented E') (zeroIndex 1) _ hrh) k₀ k₁ = a' := by
    refine IsLowerCell.comp_pathHom_familyLift hφ' he he' hp hp' hpI' hpG' ψ hψ H hH hHi hHd hH0
      gt At hgt hAt hfr (fun v hv y => ⟨(hP₀ v hv y).1, fun w c => ?_⟩)
      (fun v hv y => ⟨(hP₁ v hv y).1, fun w c => ?_⟩) _ hrh (fun i => ?_) ?_ ha ha' k₀ k₁
    · exact ((hval _ _ c).trans (congrArg (fun z => Φ (z, c)) ((hP₀ v hv y).2 w))).trans
        (hval₀ _ _ c).symm
    · exact ((hval _ _ c).trans (congrArg (fun z => Φ (z, c)) ((hP₁ v hv y).2 w))).trans
        (hval₁ _ _ c).symm
    · rw [Equiv.apply_symm_apply, hrI, ← shiftedIntervals_one]
      exact (congrFun (spatial_shiftedIntervals (fun _ : Fin 1 => (1 : ℝ))
        fun _ : Fin 2 => (0 : Fin 1)) i).symm
    · rw [Equiv.apply_symm_apply, hrG, hid, ← shiftedIntervals_one]
      exact congrArg (fun I => productGraph H I (fun q => gt (q.1, q.2.1))
        fun q => At (q.1, q.2.1))
        (spatial_shiftedIntervals (fun _ : Fin 1 => (1 : ℝ)) fun _ : Fin 2 => (0 : Fin 1)).symm
  -- the square
  have hl : HasUnitFaceFamily 2 (oriented E') (zeroIndex 1) (SSet.yonedaEquiv.symm sl) :=
    (congrArg _ hsl).mpr (Stabilise.hasUnitFaceFamily_stabiliseLevel hΦ hu)
  have hl₀ := intervalVertex_comp_familyLift_symm hl 0 ((hnat 0).trans (congrArg _ hσ₀))
    (Stabilise.hasUnitFaces_stabiliseLevel hΦ h.hasUnitFaces_planar)
  have hl₁ := intervalVertex_comp_familyLift_symm hl 1 ((hnat 1).trans (congrArg _ hσ₁))
    (Stabilise.hasUnitFaces_stabiliseLevel hΦ h'.hasUnitFaces_planar)
  have hsq : shiftHom hΦ h hp ≫ pathHom (familyLift 2 (oriented E') (zeroIndex 1) _ hrh) k₀ k₁ =
      pathHom (familyLift 2 (oriented E') (zeroIndex 1) _ hl) hl₀ hl₁ ≫ shiftHom hΦ h' hp' :=
    pathHom_comp_pathHom_shift hH hHi hbdd hbtw hgt hAt hfr hlI hlG hrI hrG hsI
      (hsG.trans (e₀ _).symm) hsI' (hsG'.trans (e₁ _).symm) hl
      (hasUnitFaceFamily_of_between hsb') (hasUnitFaceFamily_of_between hsb) hrh hl₀ hl₁
      (intervalVertex_comp_familyLift_symm _ 0 (h'.ends hΦ).1 _)
      (intervalVertex_comp_familyLift_symm _ 1 (h'.ends hΦ).2 _)
      (intervalVertex_comp_familyLift_symm _ 0 (h.ends hΦ).1 _)
      (intervalVertex_comp_familyLift_symm _ 1 (h.ends hΦ).2 _) k₀ k₁
  rw [← hcell]
  refine congrArg (a ≫ ·) ?_
  rw [IsIso.eq_inv_comp, hsq]
  refine congrArg (· ≫ shiftHom hΦ h' hp') ?_
  clear hsq
  revert hl hl₀ hl₁
  rw [hsl]
  intros
  rfl

end FusionFieldTheory
