import Canon.Lemmas.DerivedGeometry.AnimatedDG.StrictPointsFace
import Canon.Lemmas.DerivedGeometry.AnimatedDG.StrictPointsTop
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Strict families on a simplex and on a horn

Over a `ℚ`-algebra restriction of strict families from `Δⁿ⁺¹` to a horn at a vertex other than `0`
and to the face `0` are trivial Kan fibrations: a family is determined by the restriction and the
point at the top, whose values are cycles prescribed on the boundary of one simplex and on that
horn, or face, of the other.

* `DerivedGeometry.rlp_I_strictPointsRestrict_horn`: the horns.
* `DerivedGeometry.rlp_I_strictPointsRestrict_face`: the face `0`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet.modelCategoryQuillen

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {n : ℕ} {S : CommDGAlgCat.{u} k}
  {p : (Δ[n] : SSet.{u}) ⟶ nerve (PolynomialAlgebraCat k)} {A : (Δ[n] : SSet.{u}).Subcomplex}

/-- Lifting against the boundaries, given points at the top with the prescribed restrictions. -/
theorem rlp_I_strictPointsRestrict_of_top
    (hA : ∀ {l : SimplexCategoryᵒᵖ} (θ : op ⦋n⦌ ⟶ l), θ.unop.toOrderHom 0 ≠ 0 →
      (Δ[n] : SSet.{u}).map θ (topSimplex n) ∈ A.obj l)
    (h₀ : ∀ a : PointsFamilyOn p A (cycleAlgebra ((tensorForms S).obj (op ⦋0⦌))),
      ∃ g : (diagramSource p (topSimplex n)).Ring →ₐ[k] biCycles S (op ⦋0⦌) (op ⦋n⦌),
        ∀ {l : SimplexCategoryᵒᵖ} (θ : op ⦋n⦌ ⟶ l)
          (h : (Δ[n] : SSet.{u}).map θ (topSimplex n) ∈ A.obj l),
          (restrictSnd (op ⦋0⦌) θ).comp g =
            (a.value _ h).comp (diagramTransition p θ (topSimplex n)))
    (hs : ∀ (m : ℕ) (y : Fin (m + 2) → PointsFamily p (cycleAlgebra ((tensorForms S).obj (op ⦋m⦌))))
      (_ : ∀ z, IsSphere (A := fstCyclesGroup S (op ⦋n⦌)) fun j =>
        (y j).point (topSimplex n) z)
      (a : PointsFamilyOn p A (cycleAlgebra ((tensorForms S).obj (op ⦋m + 1⦌))))
      (_ : ∀ j, PointsFamily.postcomp
        (cycleAlgebraMap ((tensorForms S).map (SimplexCategory.δ j).op)) a = (y j).restrict A.ι),
      ∃ g : (diagramSource p (topSimplex n)).Ring →ₐ[k] biCycles S (op ⦋m + 1⦌) (op ⦋n⦌),
        (∀ j, (restrictFst (SimplexCategory.δ j).op (op ⦋n⦌)).comp g =
          (y j).point (topSimplex n)) ∧
        ∀ {l : SimplexCategoryᵒᵖ} (θ : op ⦋n⦌ ⟶ l)
          (h : (Δ[n] : SSet.{u}).map θ (topSimplex n) ∈ A.obj l),
          (restrictSnd (op ⦋m + 1⦌) θ).comp g =
            (a.value _ h).comp (diagramTransition p θ (topSimplex n))) :
    I.rlp (strictPointsRestrict (p := p) (S := S) A.ι) := by
  rintro _ _ _ ⟨m⟩
  constructor
  intro b t sq
  cases m with
  | zero =>
    obtain ⟨g, hg⟩ := h₀ (SSet.yonedaEquiv t)
    obtain ⟨c, hca, -⟩ := PointsFamilyOn.exists_extension_of_top hA _ g hg
    let c' : (strictPoints p S).obj (op ⦋0⦌) := c
    have hl : SSet.yonedaEquiv (SSet.yonedaEquiv.symm c') = c' := Equiv.apply_symm_apply _ _
    refine CommSq.HasLift.mk'
      { l := SSet.yonedaEquiv.symm c'
        fac_left := SSet.boundary.hom_ext₀
        fac_right := SSet.yonedaEquiv.injective ?_ }
    rw [SSet.yonedaEquiv_comp]
    refine (congrArg ((strictPointsRestrict A.ι).app (op ⦋0⦌)) hl).trans ?_
    exact (strictPointsRestrict_app A.ι c').trans hca
  | succ m =>
    let y (j : Fin (m + 2)) : (strictPoints p S).obj (op ⦋m⦌) :=
      SSet.yonedaEquiv (SSet.boundary.ι j ≫ b)
    have hay (j : Fin (m + 2)) : PointsFamily.postcomp
        (cycleAlgebraMap ((tensorForms S).map (SimplexCategory.δ j).op)) (SSet.yonedaEquiv t) =
          PointsFamily.restrict A.ι (y j) := by
      have h := congrArg SSet.yonedaEquiv (congrArg (SSet.boundary.ι j ≫ ·) sq.w)
      simp only [← Category.assoc, SSet.boundary.ι_ι] at h
      rw [SSet.yonedaEquiv_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at h
      exact h.symm
    obtain ⟨g, hgy, hg⟩ := hs m y (fun z => by
      cases m with
      | zero => trivial
      | succ r =>
        intro i j hij
        have h : SSet.stdSimplex.δ i ≫ SSet.boundary.ι j.succ ≫ b =
            SSet.stdSimplex.δ j ≫ SSet.boundary.ι i.castSucc ≫ b := by
          rw [← Category.assoc, ← Category.assoc]
          congr 1
          rw [← cancel_mono (SSet.boundary.{u} (r + 2)).ι, Category.assoc, Category.assoc,
            SSet.boundary.ι_ι, SSet.boundary.ι_ι]
          exact SSet.stdSimplex.δ_comp_δ hij
        have h' := congrArg SSet.yonedaEquiv h
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at h'
        exact congrArg (fun c : (strictPoints p S).obj (op ⦋r⦌) =>
          DFunLike.coe (F := (diagramSource p (topSimplex n)).Ring →ₐ[k]
            biCycles S (op ⦋r⦌) (op ⦋n⦌))
            (PointsFamily.point c (topSimplex n)) z) h') (SSet.yonedaEquiv t) hay
    obtain ⟨c, hca, hcg⟩ := PointsFamilyOn.exists_extension_of_top hA _ g hg
    have hcy (j : Fin (m + 2)) : PointsFamily.postcomp
        (cycleAlgebraMap ((tensorForms S).map (SimplexCategory.δ j).op)) c = y j := by
      refine PointsFamily.ext (funext fun l => funext fun σ => ?_)
      by_cases h : σ ∈ A.obj l
      · have e := congrArg (fun d : PointsFamilyOn p A _ => d.value σ h)
          (((PointsFamily.restrict_postcomp A.ι _ c).trans
            (congrArg (PointsFamily.postcomp _) hca)).trans (hay j))
        exact e
      · obtain ⟨θ, rfl⟩ : ∃ θ, (Δ[n] : SSet.{u}).map θ (topSimplex n) = σ :=
          ⟨_, map_operatorOf σ⟩
        have hθ : θ.unop.toOrderHom 0 = 0 := by
          by_contra h'
          exact h (hA θ h')
        have e := congrArg ((cycleAlgebra ((tensorForms S).obj (op ⦋m⦌))).map θ).hom.comp
          ((congrArg (restrictFst (SimplexCategory.δ j).op (op ⦋n⦌)).comp hcg).trans (hgy j))
        have e₁ := (PointsFamily.postcomp
          (cycleAlgebraMap ((tensorForms S).map (SimplexCategory.δ j).op)) c).map_point θ
            (topSimplex n)
        have e₂ := PointsFamily.map_point (y j) θ (topSimplex n)
        rw [diagramTransition_of_zero p θ _ hθ] at e₁ e₂
        exact comp_eqToHom_injective _ ((e₁.symm.trans e).trans e₂)
    let c' : (strictPoints p S).obj (op ⦋m + 1⦌) := c
    have hl : SSet.yonedaEquiv (SSet.yonedaEquiv.symm c') = c' := Equiv.apply_symm_apply _ _
    refine CommSq.HasLift.mk'
      { l := SSet.yonedaEquiv.symm c'
        fac_left := SSet.boundary.hom_ext fun j => SSet.yonedaEquiv.injective ?_
        fac_right := SSet.yonedaEquiv.injective ?_ }
    · rw [← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp]
      refine (congrArg ((strictPoints p S).map (SimplexCategory.δ j).op) hl).trans ?_
      exact (strictPoints_map (SimplexCategory.δ j).op c').trans (hcy j)
    · rw [SSet.yonedaEquiv_comp]
      refine (congrArg ((strictPointsRestrict A.ι).app (op ⦋m + 1⦌)) hl).trans ?_
      exact (strictPointsRestrict_app A.ι c').trans hca

theorem map_topSimplex_apply {l : ℕ} (θ : op ⦋n⦌ ⟶ op ⦋l⦌) (x : Fin (l + 1)) :
    ((Δ[n] : SSet.{u}).map θ (topSimplex n) : (Δ[n] : SSet.{u}) _⦋l⦌) x = θ.unop.toOrderHom x :=
  rfl

theorem restrictSnd_δ_σ {n : ℕ} (d : SimplexCategoryᵒᵖ) (z : biCycles S d (op ⦋n⦌)) :
    restrictSnd d (SimplexCategory.δ (0 : Fin (n + 2))).op
      (restrictSnd d (SimplexCategory.σ (0 : Fin (n + 1))).op z) = z := by
  rw [← restrictSnd_comp, ← op_comp, ← Fin.castSucc_zero, SimplexCategory.δ_comp_σ_self, op_id]
  exact ConcreteCategory.congr_hom ((cycleAlgebra _).map_id _) z

section

variable [Algebra ℚ k]

/-- Restriction of strict families to the face `0` is a trivial Kan fibration. -/
theorem rlp_I_strictPointsRestrict_face (p : (Δ[n + 1] : SSet.{u}) ⟶ nerve (PolynomialAlgebraCat k))
    (S : CommDGAlgCat.{u} k) :
    I.rlp (strictPointsRestrict (p := p) (S := S)
      (SSet.stdSimplex.face.{u} ({0}ᶜ : Finset (Fin (n + 2)))).ι) := by
  have hmem : ∀ {l : SimplexCategoryᵒᵖ} (θ : op ⦋n + 1⦌ ⟶ l),
      (Δ[n + 1] : SSet.{u}).map θ (topSimplex (n + 1)) ∈
        (SSet.stdSimplex.face.{u} ({0}ᶜ : Finset (Fin (n + 2)))).obj l ↔
          θ.unop.toOrderHom 0 ≠ 0 := by
    intro l θ
    induction l using Opposite.rec with | op l => ?_
    induction l using SimplexCategory.rec with | _ l => ?_
    rw [SSet.stdSimplex.mem_face_iff]
    simp only [map_topSimplex_apply, Finset.mem_compl, Finset.mem_singleton]
    exact ⟨fun h => h 0, fun h x hx => h (Fin.le_zero_iff.1
      (hx ▸ θ.unop.toOrderHom.monotone (Fin.zero_le x)))⟩
  let δ : op ⦋n + 1⦌ ⟶ op ⦋n⦌ := (SimplexCategory.δ (0 : Fin (n + 2))).op
  have hδ := (hmem δ).2 (Fin.succAbove_ne (0 : Fin (n + 2)) 0)
  have hθ : ∀ {l : SimplexCategoryᵒᵖ} (θ : op ⦋n + 1⦌ ⟶ l), θ.unop.toOrderHom 0 ≠ 0 →
      ∀ x, θ.unop.toOrderHom x ≠ 0 := fun θ h x hx =>
    h (Fin.le_zero_iff.1 (hx ▸ θ.unop.toOrderHom.monotone (Fin.zero_le x)))
  refine rlp_I_strictPointsRestrict_of_top (fun θ => (hmem θ).2) (fun a => ?_)
    (fun m y hy a hay => ?_)
  · refine ⟨(restrictSnd (op ⦋0⦌) (SimplexCategory.σ (0 : Fin (n + 1))).op).comp
      ((a.value _ hδ).comp (diagramTransition p δ _)), fun θ h => ?_⟩
    refine a.map_comp_of_δ _ 0 hδ (AlgHom.ext fun z => ?_) θ (hθ θ ((hmem θ).1 h)) h
    exact restrictSnd_δ_σ _ _
  · let x := (a.value _ hδ).comp (diagramTransition p δ _)
    have hxy : ∀ j, (restrictFst (SimplexCategory.δ j).op (op ⦋n⦌)).comp x =
        (restrictSnd (op ⦋m⦌) δ).comp ((y j).point (topSimplex (n + 1))) := fun j =>
      (congrArg (fun f => f.comp (diagramTransition p δ _))
        (congrArg (fun d : PointsFamilyOn p _ _ => d.value _ hδ) (hay j))).trans
          ((y j).map_point δ _).symm
    choose z hz₁ hz₂ using fun i : Fin (diagramSource p (topSimplex (n + 1))).arity =>
      exists_cycle_boundary_face (hy (MvPolynomial.X i)) (x := x (MvPolynomial.X i))
        fun j => AlgHom.congr_fun (hxy j) (MvPolynomial.X i)
    refine ⟨MvPolynomial.aeval z, fun j => MvPolynomial.algHom_ext fun i =>
      (congrArg (restrictFst (SimplexCategory.δ j).op _) (MvPolynomial.aeval_X z i)).trans
        (hz₁ i j), fun θ h => ?_⟩
    refine a.map_comp_of_δ _ 0 hδ (MvPolynomial.algHom_ext fun i => ?_) θ
      (hθ θ ((hmem θ).1 h)) h
    exact (congrArg (restrictSnd _ δ) (MvPolynomial.aeval_X z i)).trans (hz₂ i)

/-- **Restriction of strict families to a horn at a vertex other than `0` is a trivial Kan
fibration.** -/
theorem rlp_I_strictPointsRestrict_horn (p : (Δ[n + 1] : SSet.{u}) ⟶ nerve (PolynomialAlgebraCat k))
    (S : CommDGAlgCat.{u} k) {i : Fin (n + 2)} (hi : i ≠ 0) :
    I.rlp (strictPointsRestrict (p := p) (S := S) (SSet.horn.{u} (n + 1) i).ι) := by
  let δ (l : Fin (n + 2)) : op ⦋n + 1⦌ ⟶ op ⦋n⦌ := (SimplexCategory.δ l).op
  have hmem : ∀ {l : SimplexCategoryᵒᵖ} (θ : op ⦋n + 1⦌ ⟶ l),
      (Δ[n + 1] : SSet.{u}).map θ (topSimplex (n + 1)) ∈ (SSet.horn.{u} (n + 1) i).obj l ↔
        ∃ j, j ≠ i ∧ ∀ x, θ.unop.toOrderHom x ≠ j := by
    intro l θ
    induction l using Opposite.rec with | op l => ?_
    induction l using SimplexCategory.rec with | _ l => ?_
    rw [SSet.mem_horn_iff_notMem_range]
    simp [map_topSimplex_apply]
  have hδ : ∀ l, l ≠ i → (Δ[n + 1] : SSet.{u}).map (δ l) (topSimplex (n + 1)) ∈
      (SSet.horn.{u} (n + 1) i).obj _ := fun l hl =>
    (hmem (δ l)).2 ⟨l, hl, fun x => Fin.succAbove_ne l x⟩
  let x {d : SimplexCategoryᵒᵖ} (a : PointsFamilyOn p (SSet.horn.{u} (n + 1) i)
      (cycleAlgebra ((tensorForms S).obj d))) (z : (diagramSource p (topSimplex (n + 1))).Ring)
      (l : Fin (n + 2)) : biCycles S d (op ⦋n⦌) :=
    if hl : l ≠ i then (a.value _ (hδ l hl)).comp (diagramTransition p (δ l) _) z else 0
  have hx : ∀ {d : SimplexCategoryᵒᵖ} (a : PointsFamilyOn p (SSet.horn.{u} (n + 1) i)
      (cycleAlgebra ((tensorForms S).obj d))) z,
      IsHorn (A := sndCyclesGroup S d) i (x a z) := by
    intro d a z
    cases n with
    | zero => trivial
    | succ r =>
      intro a' b' hab hb ha
      rw [show x a z b'.succ = _ from dif_pos hb, show x a z a'.castSucc = _ from dif_pos ha]
      have hm : ∀ (j : Fin (r + 3)) (φ : op ⦋r + 1⦌ ⟶ op ⦋r⦌), j ≠ i →
          (Δ[r + 2] : SSet.{u}).map (δ j ≫ φ) (topSimplex (r + 2)) ∈
            (SSet.horn.{u} (r + 2) i).obj _ := fun j φ hj =>
        (hmem _).2 ⟨j, hj, fun x => Fin.succAbove_ne j _⟩
      have h₁ := a.map_comp_transition (δ b'.succ) (SimplexCategory.δ a').op (topSimplex (r + 2))
        (hδ _ hb) (hm _ _ hb)
      have h₂ := a.map_comp_transition (δ a'.castSucc) (SimplexCategory.δ b').op
        (topSimplex (r + 2)) (hδ _ ha) (hm _ _ ha)
      exact AlgHom.congr_fun (h₁.trans ((a.value_transition_congr
        (congrArg Quiver.Hom.op (SimplexCategory.δ_comp_δ hab)) _ _ _).trans h₂.symm)) z
  refine rlp_I_strictPointsRestrict_of_top
    (fun θ h => (hmem θ).2 ⟨0, hi.symm, fun x hx => h (Fin.le_zero_iff.1
      (hx ▸ θ.unop.toOrderHom.monotone (Fin.zero_le x)))⟩)
    (fun a => ?_) (fun m y hy a hay => ?_)
  · choose z hz using fun q : Fin (diagramSource p (topSimplex (n + 1))).arity =>
      (show ∃ z : biCycles S (op ⦋0⦌) (op ⦋n + 1⦌), ∀ l, l ≠ i →
          restrictSnd (op ⦋0⦌) (δ l) z = x a (MvPolynomial.X q) l from
        exists_horn_eq (hx a (MvPolynomial.X q)))
    refine ⟨MvPolynomial.aeval z, fun θ h => ?_⟩
    obtain ⟨l, hl, hθ⟩ := (hmem θ).1 h
    refine a.map_comp_of_δ _ l (hδ l hl) (MvPolynomial.algHom_ext fun q => ?_) θ hθ h
    exact (congrArg (restrictSnd _ (δ l)) (MvPolynomial.aeval_X z q)).trans
      ((hz q l hl).trans (dif_pos hl))
  · have hxy : ∀ j l, l ≠ i → ∀ z, restrictFst (SimplexCategory.δ j).op (op ⦋n⦌) (x a z l) =
        restrictSnd (op ⦋m⦌) (δ l) ((y j).point (topSimplex (n + 1)) z) := fun j l hl z =>
      (congrArg _ (dif_pos hl)).trans <| AlgHom.congr_fun
        ((congrArg (fun f => f.comp (diagramTransition p (δ l) _))
          (congrArg (fun d : PointsFamilyOn p _ _ => d.value _ (hδ l hl)) (hay j))).trans
            ((y j).map_point (δ l) _).symm) z
    choose z hz₁ hz₂ using fun q : Fin (diagramSource p (topSimplex (n + 1))).arity =>
      exists_cycle_boundary_horn i (hy (MvPolynomial.X q)) (hx a (MvPolynomial.X q))
        fun j l hl => hxy j l hl (MvPolynomial.X q)
    refine ⟨MvPolynomial.aeval z, fun j => MvPolynomial.algHom_ext fun q =>
      (congrArg (restrictFst (SimplexCategory.δ j).op _) (MvPolynomial.aeval_X z q)).trans
        (hz₁ q j), fun θ h => ?_⟩
    obtain ⟨l, hl, hθ⟩ := (hmem θ).1 h
    refine a.map_comp_of_δ _ l (hδ l hl) (MvPolynomial.algHom_ext fun q => ?_) θ hθ h
    exact (congrArg (restrictSnd _ (δ l)) (MvPolynomial.aeval_X z q)).trans
      ((hz₂ q l hl).trans (dif_pos hl))

end

end DerivedGeometry
