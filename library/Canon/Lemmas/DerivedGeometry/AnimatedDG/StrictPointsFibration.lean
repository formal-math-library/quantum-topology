import Canon.Lemmas.DerivedGeometry.AnimatedDG.StrictPointsCells
import Canon.Lemmas.DerivedGeometry.AnimatedDG.StrictPointsSkeleta
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Restriction of strict families to a subcomplex is a Kan fibration

Over a `ℚ`-algebra strict families of points on a subcomplex of the shape, with a compatible horn
of families on the whole shape, extend one nondegenerate simplex at a time: at a simplex the
values of the variables are cycles prescribed on a horn in one simplex and on the boundary of the
other.

* `DerivedGeometry.fibration_strictPointsRestrict`: the theorem.
-/

universe u

open CategoryTheory Opposite Simplicial SSet.modelCategoryQuillen HomotopicalAlgebra

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {K : SSet.{u}} {p : K ⟶ nerve (PolynomialAlgebraCat k)}
  {S : CommDGAlgCat.{u} k} {m : ℕ} {v : Fin (m + 2)}

variable (S) in
/-- The restriction of strict families to a face of a simplex, on simplicial algebras. -/
abbrev facesCycleMap {m : ℕ} (j : Fin (m + 2)) :
    cycleAlgebra ((tensorForms S).obj (op ⦋m + 1⦌)) ⟶ cycleAlgebra ((tensorForms S).obj (op ⦋m⦌)) :=
  cycleAlgebraMap ((tensorForms S).map (SimplexCategory.δ j).op)

variable [Algebra ℚ k]

/-- A point at a nondegenerate simplex with prescribed faces and restrictions to a horn. -/
theorem exists_point_horn_boundary {N : ℕ}
    {y : Fin (m + 2) → PointsFamily p (cycleAlgebra ((tensorForms S).obj (op ⦋m⦌)))}
    (hy : ∀ {e : SimplexCategoryᵒᵖ} (σ : K.obj e) (z : (diagramSource p σ).Ring),
      IsHorn (A := fstCyclesGroup S e) v fun j => (y j).point σ z)
    (c : PointsFamilyOn p (K.skeleton N) (cycleAlgebra ((tensorForms S).obj (op ⦋m + 1⦌))))
    (hcy : ∀ j, j ≠ v →
      PointsFamily.postcomp (facesCycleMap S j) c = (y j).restrict (K.skeleton N).ι)
    (τ : K.nonDegenerate N) :
    ∃ g : (diagramSource p τ.1).Ring →ₐ[k] biCycles S (op ⦋m + 1⦌) (op ⦋N⦌),
      (∀ j, j ≠ v → (restrictFst (SimplexCategory.δ j).op (op ⦋N⦌)).comp g = (y j).point τ.1) ∧
        ∀ {l : SimplexCategoryᵒᵖ} (θ : op ⦋N⦌ ⟶ l) (h : K.map θ τ.1 ∈ (K.skeleton N).obj l),
          (restrictSnd (op ⦋m + 1⦌) θ).comp g =
            (c.value (K.map θ τ.1) h).comp (diagramTransition p θ τ.1) := by
  let a := diagramSource p τ.1
  cases N with
  | zero =>
    choose z hz using fun i : Fin a.arity =>
      (show ∃ z : biCycles S (op ⦋m + 1⦌) (op ⦋0⦌), ∀ j, j ≠ v →
          restrictFst (SimplexCategory.δ j).op (op ⦋0⦌) z = (y j).point τ.1 (MvPolynomial.X i) from
        exists_horn_eq (hy τ.1 (MvPolynomial.X i)))
    refine ⟨MvPolynomial.aeval z, fun j hj => MvPolynomial.algHom_ext fun i => ?_, fun θ h => ?_⟩
    · exact (congrArg (restrictFst (SimplexCategory.δ j).op _) (MvPolynomial.aeval_X z i)).trans
        (hz i j hj)
    · have e : K.map θ τ.1 ∈ (⊥ : K.Subcomplex).obj _ := SSet.skeleton_zero (X := K) ▸ h
      exact e.elim
  | succ M =>
    let δ (l : Fin (M + 2)) : op ⦋M + 1⦌ ⟶ op ⦋M⦌ := (SimplexCategory.δ l).op
    let x (l : Fin (M + 2)) : a.Ring →ₐ[k] biCycles S (op ⦋m + 1⦌) (op ⦋M⦌) :=
      (c.value (K.map (δ l) τ.1) (SSet.mem_skeleton _ _ (by omega))).comp
        (diagramTransition p (δ l) τ.1)
    have hx : ∀ z, IsSphere (A := sndCyclesGroup S (op ⦋m + 1⦌)) fun l => x l z := by
      intro z
      cases M with
      | zero => trivial
      | succ r =>
        intro i j hij
        have h₁ := c.map_comp_transition (δ j.succ) (SimplexCategory.δ i).op τ.1
          (SSet.mem_skeleton _ _ (by omega)) (SSet.mem_skeleton _ _ (by omega))
        have h₂ := c.map_comp_transition (δ i.castSucc) (SimplexCategory.δ j).op τ.1
          (SSet.mem_skeleton _ _ (by omega)) (SSet.mem_skeleton _ _ (by omega))
        exact AlgHom.congr_fun (h₁.trans ((c.value_transition_congr
          (congrArg Quiver.Hom.op (SimplexCategory.δ_comp_δ hij)) τ.1 _ _).trans h₂.symm)) z
    have hxy : ∀ j, j ≠ v → ∀ l, (restrictFst (SimplexCategory.δ j).op (op ⦋M⦌)).comp (x l) =
        (restrictSnd (op ⦋m⦌) (δ l)).comp ((y j).point τ.1) := by
      intro j hj l
      have h := congrArg (fun f => f.comp (diagramTransition p (δ l) τ.1))
        (congrArg (fun d => PointsFamilyOn.value d (K.map (δ l) τ.1)
          (SSet.mem_skeleton _ _ (by omega))) (hcy j hj))
      exact h.trans ((y j).map_point (δ l) τ.1).symm
    choose z hz₁ hz₂ using fun i : Fin a.arity =>
      exists_cycle_horn_boundary v (hy τ.1 (MvPolynomial.X i)) (hx (MvPolynomial.X i))
        fun j hj l => AlgHom.congr_fun (hxy j hj l) (MvPolynomial.X i)
    refine ⟨MvPolynomial.aeval z, fun j hj => MvPolynomial.algHom_ext fun i => ?_, fun θ h => ?_⟩
    · exact (congrArg (restrictFst (SimplexCategory.δ j).op _) (MvPolynomial.aeval_X z i)).trans
        (hz₁ i j hj)
    · refine c.map_comp_of_faces τ _ (fun M' hM' l => ?_) θ h
      obtain rfl : M' = M := by omega
      simp only [eqToHom_refl, Category.comp_id]
      exact MvPolynomial.algHom_ext fun i =>
        (congrArg (restrictSnd _ (δ l)) (MvPolynomial.aeval_X z i)).trans (hz₂ i l)

/-- A family on a subcomplex and a horn of families on the whole shape that restrict to its faces
have a common extension. -/
theorem exists_horn_lift (A : K.Subcomplex)
    {y : Fin (m + 2) → PointsFamily p (cycleAlgebra ((tensorForms S).obj (op ⦋m⦌)))}
    (hy : ∀ {e : SimplexCategoryᵒᵖ} (σ : K.obj e) (z : (diagramSource p σ).Ring),
      IsHorn (A := fstCyclesGroup S e) v fun j => (y j).point σ z)
    (a : PointsFamilyOn p A (cycleAlgebra ((tensorForms S).obj (op ⦋m + 1⦌))))
    (hay : ∀ j, j ≠ v → PointsFamily.postcomp (facesCycleMap S j) a = (y j).restrict A.ι) :
    ∃ c : PointsFamily p (cycleAlgebra ((tensorForms S).obj (op ⦋m + 1⦌))),
      c.restrict A.ι = a ∧ ∀ j, j ≠ v → c.postcomp (facesCycleMap S j) = y j := by
  obtain ⟨c, hc⟩ := PointsFamily.exists_of_skeleta
    (P := fun N (c : PointsFamilyOn p (K.skeleton N)
        (cycleAlgebra ((tensorForms S).obj (op ⦋m + 1⦌)))) =>
      (∀ {n : SimplexCategoryᵒᵖ} (σ : K.obj n) (hσ : σ ∈ (K.skeleton N).obj n)
        (ha : σ ∈ A.obj n), c.value σ hσ = a.value σ ha) ∧
      ∀ j, j ≠ v → PointsFamily.postcomp (facesCycleMap S j) c = (y j).restrict (K.skeleton N).ι)
    (fun c => ⟨fun {n} σ hσ ha => False.elim
      (show σ ∈ (⊥ : K.Subcomplex).obj n from SSet.skeleton_zero (X := K) ▸ hσ),
      fun j _ => PointsFamily.ext (funext fun n => funext fun σ => False.elim
        (show σ.1 ∈ (⊥ : K.Subcomplex).obj n from SSet.skeleton_zero (X := K) ▸ σ.2))⟩)
    (fun N c hc => by
      obtain ⟨hca, hcy⟩ := hc
      have key : ∀ τ : K.nonDegenerate N,
          ∃ g : (diagramSource p τ.1).Ring →ₐ[k] biCycles S (op ⦋m + 1⦌) (op ⦋N⦌),
            (∀ j, j ≠ v →
              (restrictFst (SimplexCategory.δ j).op (op ⦋N⦌)).comp g = (y j).point τ.1) ∧
            (∀ {l : SimplexCategoryᵒᵖ} (θ : op ⦋N⦌ ⟶ l)
              (h : K.map θ τ.1 ∈ (K.skeleton N).obj l),
                (restrictSnd (op ⦋m + 1⦌) θ).comp g =
                  (c.value (K.map θ τ.1) h).comp (diagramTransition p θ τ.1)) ∧
            ∀ ha : τ.1 ∈ A.obj _, g = a.value τ.1 ha := by
        intro τ
        by_cases ha : τ.1 ∈ A.obj _
        · refine ⟨a.value τ.1 ha, fun j hj => ?_, fun θ h => ?_, fun _ => rfl⟩
          · exact congrArg (fun d => PointsFamilyOn.value d τ.1 ha) (hay j hj)
          · refine (a.map_value θ τ.1 ha).trans ?_
            rw [hca _ h (A.map θ ha)]
        · obtain ⟨g, h₁, h₂⟩ := exists_point_horn_boundary hy c hcy τ
          exact ⟨g, h₁, h₂, fun h => absurd h ha⟩
      choose g hg₁ hg₂ hg₃ using key
      obtain ⟨c', hc', hg⟩ :=
        PointsFamilyOn.exists_extension c g fun τ {l} θ h => hg₂ τ θ h
      refine ⟨c', hc', fun {n} σ hσ ha => ?_, fun j hj => ?_⟩
      · refine c'.agree_skeleton_succ a (fun σ hσ ha => ?_) (fun τ ha => (hg τ).trans (hg₃ τ ha))
          σ hσ ha
        exact (congrArg (fun d => PointsFamilyOn.value d σ hσ) hc').trans (hca σ hσ ha)
      · refine PointsFamilyOn.ext_skeleton ?_ fun τ => ?_
        · exact (congrArg (PointsFamily.postcomp (facesCycleMap S j)) hc').trans (hcy j hj)
        · exact (congrArg (restrictFst (SimplexCategory.δ j).op _).comp (hg τ)).trans
            (hg₁ τ j hj))
  refine ⟨c, PointsFamily.ext (funext fun n => funext fun σ => ?_), fun j hj =>
    PointsFamily.ext (funext fun n => funext fun σ => ?_)⟩
  · exact (hc (n.unop.len + 1)).1 σ.1
      (SSet.mem_skeleton (X := K) (i := n.unop.len) σ.1 (Nat.lt_succ_self _)) σ.2
  · exact congrArg (fun d => PointsFamilyOn.value d σ
      (SSet.mem_skeleton (X := K) (i := n.unop.len) σ (Nat.lt_succ_self _)))
      ((hc (n.unop.len + 1)).2 j hj)

/-- **Restriction of strict families to a subcomplex is a Kan fibration.** -/
theorem fibration_strictPointsRestrict (A : K.Subcomplex) :
    Fibration (strictPointsRestrict (p := p) (S := S) A.ι) := by
  rw [fibration_iff]
  intro _ _ f hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨m, ⟨v⟩⟩ := hf
  constructor
  intro b t sq
  let y (j : Fin (m + 2)) : (strictPoints p S).obj (op ⦋m⦌) :=
    if hj : j ≠ v then SSet.yonedaEquiv (SSet.horn.ι v j hj ≫ b) else
      SSet.yonedaEquiv (SSet.horn.ι v _ (exists_ne v).choose_spec ≫ b)
  have hyj (j : Fin (m + 2)) (hj : j ≠ v) :
      y j = SSet.yonedaEquiv (SSet.horn.ι v j hj ≫ b) := dif_pos hj
  obtain ⟨c, hca, hcy⟩ := exists_horn_lift (v := v) A (y := y)
    (fun {e} σ z => by
      cases m with
      | zero => trivial
      | succ r =>
        intro i j hij hj hi
        have h : SSet.stdSimplex.δ i ≫ SSet.horn.ι v j.succ hj ≫ b =
            SSet.stdSimplex.δ j ≫ SSet.horn.ι v i.castSucc hi ≫ b := by
          rw [← Category.assoc, ← Category.assoc]
          congr 1
          rw [← cancel_mono (SSet.horn.{u} (r + 2) v).ι, Category.assoc, Category.assoc,
            SSet.horn.ι_ι, SSet.horn.ι_ι]
          exact SSet.stdSimplex.δ_comp_δ hij
        have h' := congrArg SSet.yonedaEquiv h
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp,
          ← hyj _ hj, ← hyj _ hi] at h'
        exact congrArg (fun c : (strictPoints p S).obj (op ⦋r⦌) =>
          DFunLike.coe (F := (diagramSource p σ).Ring →ₐ[k] biCycles S (op ⦋r⦌) e)
            (PointsFamily.point c σ) z) h')
    (SSet.yonedaEquiv t) (fun j hj => by
      rw [hyj j hj]
      have h := congrArg SSet.yonedaEquiv (congrArg (SSet.horn.ι v j hj ≫ ·) sq.w)
      simp only [← Category.assoc, SSet.horn.ι_ι] at h
      rw [SSet.yonedaEquiv_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at h
      exact h.symm)
  let c' : (strictPoints p S).obj (op ⦋m + 1⦌) := c
  have hl : SSet.yonedaEquiv (SSet.yonedaEquiv.symm c') = c' := Equiv.apply_symm_apply _ _
  refine CommSq.HasLift.mk'
    { l := SSet.yonedaEquiv.symm c'
      fac_left := SSet.horn.hom_ext' fun j hj => SSet.yonedaEquiv.injective ?_
      fac_right := SSet.yonedaEquiv.injective ?_ }
  · rw [← Category.assoc, SSet.horn.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp, ← hyj j hj]
    refine (congrArg ((strictPoints p S).map (SimplexCategory.δ j).op) hl).trans ?_
    exact (strictPoints_map (SimplexCategory.δ j).op c').trans (hcy j hj)
  · rw [SSet.yonedaEquiv_comp]
    refine (congrArg ((strictPointsRestrict A.ι).app (op ⦋m + 1⦌)) hl).trans ?_
    exact (strictPointsRestrict_app A.ι c').trans hca

end DerivedGeometry
