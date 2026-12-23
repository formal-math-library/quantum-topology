import Canon.Lemmas.DerivedGeometry.AnimatedDG.GeneratorValues
import Canon.Lemmas.DerivedGeometry.AnimatedDG.StrictPointsFibration
import Canon.Lemmas.DerivedGeometry.AnimatedDG.StrictPointsRelative

/-!
# Partial lifts along a cellular family

Let `c` be a cellular family of points in a semifree algebra `R`. A partial lift below a dimension
consists of values on the generators with given restrictions to the faces of `Δᵐ`, compatible with
the differential below the dimension, and of a strict family of dimension `m + 1` on the skeleton
with given faces other than the face `0`, whose face `0` is the image of `c`.

* `DerivedGeometry.CellularPoints.PartialLift`: partial lifts.
* `DerivedGeometry.CellularPoints.agree_of_variables`: the face `0` agrees on the skeleton.
* `DerivedGeometry.CellularPoints.exists_values`: values with given restrictions exist.
-/

universe u

open CategoryTheory Opposite Simplicial DirectSum MvPolynomial
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {K : SSet.{u}} {p : K ⟶ nerve (PolynomialAlgebraCat k)}
  {R S : CommDGAlgCat.{u} k} {m : ℕ}

/-- An operator into a lower dimension factors through a face. -/
theorem exists_eq_δ_comp {r : ℕ} (θ : op ⦋m + 1⦌ ⟶ op ⦋r⦌) (hr : r < m + 1) :
    ∃ (j : Fin (m + 2)) (φ : op ⦋m⦌ ⟶ op ⦋r⦌), θ = (SimplexCategory.δ j).op ≫ φ := by
  obtain ⟨j, φ, hφ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective θ.unop fun h => by
    have := Fintype.card_le_of_surjective _ h
    simp only [SimplexCategory.len_mk, Fintype.card_fin] at this
    omega
  exact ⟨j, φ.op, Quiver.Hom.unop_inj hφ⟩

/-- An element killed by the restriction to the boundary vanishes in all lower dimensions. -/
theorem map_eq_zero_of_boundaryRestriction {b : ((tensorForms S).obj (op ⦋m⦌)).obj.carrier}
    (hb : boundaryRestriction S m b = 0) {r : ℕ} (θ : op ⦋m⦌ ⟶ op ⦋r⦌) (hr : r < m) :
    ((tensorForms S).map θ).hom.toAlgHom b = 0 := by
  cases m with
  | zero => omega
  | succ n =>
    obtain ⟨j, φ, rfl⟩ := exists_eq_δ_comp θ hr
    have h : ((tensorForms S).map (SimplexCategory.δ j).op).hom.toAlgHom b = 0 := congrFun hb j
    rw [(tensorForms S).map_comp]
    exact (congrArg ((tensorForms S).map φ).hom.toAlgHom h).trans (map_zero _)

namespace CellularPoints

variable {c : PointsFamily p (cycleAlgebra R)} (hc : CellularPoints c)

/-- The value at a variable only involves the generators of degree at most its dimension. -/
theorem point_X_mem_below (n : ℕ) (τ : K.nonDegenerate n)
    (i : Fin (diagramSource p τ.1).arity) :
    formsCoefficients R n (c.point τ.1 (X i)).1 ∈ LinearMap.range
      (LinearMap.rTensor (PolynomialForm k n) (hc.gens.below (n + 1)).toSubmodule.subtype) := by
  obtain ⟨z, hz⟩ := hc.point_X_add_gen n τ i
  have hle : (hc.gens.below n).toSubmodule ≤ (hc.gens.below (n + 1)).toSubmodule :=
    fun _ hx => hc.gens.below_mono (Nat.le_succ n) hx
  have hgen : hc.gens.gen (hc.cell.symm ⟨n, τ, i⟩) ∈ (hc.gens.below (n + 1)).toSubmodule :=
    Algebra.subset_adjoin ⟨_, by
      show hc.gens.degree _ < n + 1
      rw [hc.degree_eq, Equiv.apply_symm_apply]
      exact Nat.lt_succ_self n, rfl⟩
  refine ⟨LinearMap.rTensor _ (Submodule.inclusion hle) z -
    (⟨_, hgen⟩ : (hc.gens.below (n + 1)).toSubmodule) ⊗ₜ[k] PolynomialForm.relativeClass k n, ?_⟩
  rw [map_sub, ← LinearMap.rTensor_comp_apply, Submodule.subtype_comp_inclusion, hz,
    LinearMap.rTensor_tmul]
  exact add_sub_cancel_right _ _

variable [Algebra ℚ k]

include hc in
/-- Values on generators and a strict family on a skeleton that agree at the variables of the
nondegenerate simplices agree everywhere on the skeleton. -/
theorem agree_of_variables {N : ℕ}
    {y : hc.gens.Index → ((tensorForms S).obj (op ⦋m⦌)).obj.carrier}
    (hy : ∀ i, y i ∈ ((tensorForms S).obj (op ⦋m⦌)).obj.deg (hc.gens.degree i : ℤ))
    (f : PointsFamilyOn p (K.skeleton N) (cycleAlgebra ((tensorForms S).obj (op ⦋m + 1⦌))))
    (hf : ∀ n (hn : n < N) (τ : K.nonDegenerate n) i,
      (restrictFst (SimplexCategory.δ (0 : Fin (m + 2))).op (op ⦋n⦌)
          (f.value τ.1 (SSet.mem_skeleton _ _ hn) (X i))).1 =
        hc.gens.valuesHom hy (op ⦋n⦌) (c.point τ.1 (X i)).1)
    {l : SimplexCategoryᵒᵖ} (σ : K.obj l) (hσ : σ ∈ (K.skeleton N).obj l)
    (z : (diagramSource p σ).Ring) :
    (restrictFst (SimplexCategory.δ (0 : Fin (m + 2))).op l (f.value σ hσ z)).1 =
      hc.gens.valuesHom hy l (c.point σ z).1 := by
  induction l using Opposite.rec with
  | op l =>
  induction l using SimplexCategory.rec with
  | _ l =>
  obtain ⟨n, φ, hφ, τ, rfl⟩ := K.exists_nonDegenerate σ
  obtain ⟨⟨s, hs⟩⟩ := isSplitEpi_of_epi φ
  have hτ : τ.1 ∈ (K.skeleton N).obj _ := by
    have e : K.map s.op (K.map φ.op τ.1) = τ.1 := by
      rw [← Functor.map_comp_apply, ← op_comp, hs, op_id, Functor.map_id_apply]
    exact e ▸ (K.skeleton N).map s.op hσ
  have hn := (K.mem_skeleton_obj_iff_of_nonDegenerate τ N).1 hτ
  have hτv : ∀ w, (restrictFst (SimplexCategory.δ (0 : Fin (m + 2))).op (op ⦋n⦌)
      (f.value τ.1 hτ w)).1 = hc.gens.valuesHom hy (op ⦋n⦌) (c.point τ.1 w).1 :=
    AlgHom.congr_fun (MvPolynomial.algHom_ext
      (f := (CommDGAlgCat.zeroCycles (biForms S (op ⦋m⦌) (op ⦋n⦌))).val.comp
        ((restrictFst (SimplexCategory.δ (0 : Fin (m + 2))).op (op ⦋n⦌)).comp (f.value τ.1 hτ)))
      (g := (hc.gens.valuesHom hy (op ⦋n⦌)).comp
        ((CommDGAlgCat.zeroCycles ((tensorForms R).obj (op ⦋n⦌))).val.comp (c.point τ.1)))
      fun i => hf n hn τ i)
  have h0 : φ.toOrderHom 0 = 0 :=
    PointsFamilyOn.toOrderHom_zero_of_surjective (SimplexCategory.epi_iff_surjective.1 hφ)
  obtain ⟨w, rfl⟩ : ∃ w, DFunLike.coe (F := (diagramSource p τ.1).Ring →ₐ[k]
      (diagramSource p (K.map φ.op τ.1)).Ring) (diagramTransition p φ.op τ.1) w = z := by
    have key : ∀ {a b : PolynomialAlgebraCat k} (e : a = b) (z : b.Ring),
        ∃ w, DFunLike.coe (F := a.Ring →ₐ[k] b.Ring) (eqToHom e : a ⟶ b) w = z := by
      rintro a _ rfl z
      exact ⟨z, rfl⟩
    rw [diagramTransition_of_zero p φ.op τ.1 h0]
    exact key _ z
  have hf' := AlgHom.congr_fun (f.map_value φ.op τ.1 hτ) w
  have hc' := AlgHom.congr_fun (c.map_point φ.op τ.1) w
  refine Eq.trans ?_ ((congrArg (fun v : (cycleAlgebra R).obj (op ⦋l⦌) =>
    hc.gens.valuesHom hy (op ⦋l⦌) v.1) hc').symm.trans rfl).symm |>.trans rfl
  refine ((congrArg (fun v => (restrictFst (SimplexCategory.δ (0 : Fin (m + 2))).op (op ⦋l⦌) v).1)
    hf'.symm).trans ?_)
  refine (congrArg Subtype.val (restrictFst_restrictSnd _ φ.op (f.value τ.1 hτ w))).trans ?_
  exact (congrArg ((tensorForms ((tensorForms S).obj (op ⦋m⦌))).map φ.op).hom.toAlgHom
    (hτv w)).trans (hc.gens.valuesHom_map hy φ.op _)

variable (g : ∀ (r : ℕ) (_ : op ⦋m⦌ ⟶ op ⦋r⦌), r < m → (R ⟶ (tensorForms S).obj (op ⦋r⦌)))
  (Y : Fin (m + 2) → PointsFamily p (cycleAlgebra ((tensorForms S).obj (op ⦋m⦌))))

/-- A lift below the dimension `N` with prescribed restrictions `g` and faces `Y`. -/
structure PartialLift (N : ℕ) where
  /-- The values on the generators. -/
  y : hc.gens.Index → ((tensorForms S).obj (op ⦋m⦌)).obj.carrier
  y_mem : ∀ i, y i ∈ ((tensorForms S).obj (op ⦋m⦌)).obj.deg (hc.gens.degree i : ℤ)
  y_map : ∀ (r : ℕ) (θ : op ⦋m⦌ ⟶ op ⦋r⦌) (hr : r < m) (i : hc.gens.Index),
    ((tensorForms S).map θ).hom.toAlgHom (y i) = (g r θ hr).hom.toAlgHom (hc.gens.gen i)
  d_y : ∀ i, hc.gens.degree i < N →
    ((tensorForms S).obj (op ⦋m⦌)).obj.d (y i) = hc.gens.extend y (R.obj.d (hc.gens.gen i))
  /-- The family on the skeleton. -/
  family : PointsFamilyOn p (K.skeleton N) (cycleAlgebra ((tensorForms S).obj (op ⦋m + 1⦌)))
  horn : ∀ j, j ≠ 0 →
    PointsFamily.postcomp (facesCycleMap S j) family = (Y j).restrict (K.skeleton N).ι
  top : ∀ n (hn : n < N) (τ : K.nonDegenerate n) i,
    (restrictFst (SimplexCategory.δ (0 : Fin (m + 2))).op (op ⦋n⦌)
        (family.value τ.1 (SSet.mem_skeleton _ _ hn) (X i))).1 =
      hc.gens.valuesHom y_mem (op ⦋n⦌) (c.point τ.1 (X i)).1

omit [Algebra ℚ k] in
include hc in
/-- Values on the generators with given compatible restrictions exist. -/
theorem exists_values
    (hg : ∀ (r r' : ℕ) (θ : op ⦋m⦌ ⟶ op ⦋r⦌) (φ : op ⦋r⦌ ⟶ op ⦋r'⦌) (hr : r < m) (hr' : r' < m),
      g r θ hr ≫ (tensorForms S).map φ = g r' (θ ≫ φ) hr') :
    ∃ y : hc.gens.Index → ((tensorForms S).obj (op ⦋m⦌)).obj.carrier,
      (∀ i, y i ∈ ((tensorForms S).obj (op ⦋m⦌)).obj.deg (hc.gens.degree i : ℤ)) ∧
        ∀ (r : ℕ) (θ : op ⦋m⦌ ⟶ op ⦋r⦌) (hr : r < m) (i : hc.gens.Index),
          ((tensorForms S).map θ).hom.toAlgHom (y i) = (g r θ hr).hom.toAlgHom (hc.gens.gen i) := by
  cases m with
  | zero => exact ⟨0, fun _ => zero_mem _, fun r _ hr => absurd hr (Nat.not_lt_zero r)⟩
  | succ r =>
    have key : ∀ i, ∃ b ∈ ((tensorForms S).obj (op ⦋r + 1⦌)).obj.deg (hc.gens.degree i : ℤ), ∀ j,
        ((tensorForms S).map (SimplexCategory.δ j : ⦋r⦌ ⟶ _).op).hom.toAlgHom b =
          (g r (SimplexCategory.δ j).op r.lt_succ_self).hom.toAlgHom (hc.gens.gen i) := by
      intro i
      let x (j : Fin (r + 2)) : PolynomialForm.formsTensor k S.obj.carrier _⦋r⦌ :=
        formsCoefficients S r
          ((g r (SimplexCategory.δ j).op r.lt_succ_self).hom.toAlgHom (hc.gens.gen i))
      obtain ⟨z, hz⟩ := PolynomialForm.exists_pullback_eq k S.obj.carrier (x := x) (by
        cases r with
        | zero => trivial
        | succ q =>
          intro a b hab
          refine (formsCoefficients_δ S a _).symm.trans
            (Eq.trans (congrArg (formsCoefficients S q) ?_) (formsCoefficients_δ S b _))
          have h₁ := hg (q + 1) q (SimplexCategory.δ b.succ).op (SimplexCategory.δ a).op
            (Nat.lt_succ_self _) (by omega)
          have h₂ := hg (q + 1) q (SimplexCategory.δ a.castSucc).op (SimplexCategory.δ b).op
            (Nat.lt_succ_self _) (by omega)
          have e : (SimplexCategory.δ b.succ).op ≫ (SimplexCategory.δ a).op =
              (SimplexCategory.δ a.castSucc).op ≫ (SimplexCategory.δ b).op := by
            rw [← op_comp, ← op_comp, SimplexCategory.δ_comp_δ hab]
          exact congrArg
            (fun f : R ⟶ (tensorForms S).obj (op ⦋q⦌) => f.hom.toAlgHom (hc.gens.gen i))
            (h₁.trans ((congrArg (fun θ => g q θ (by omega)) e).trans h₂.symm)))
      obtain ⟨w, rfl⟩ := (formsCoefficients S (r + 1)).surjective z
      refine ⟨(decompose ((tensorForms S).obj (op ⦋r + 1⦌)).obj.deg w (hc.gens.degree i : ℤ)).1,
        (decompose ((tensorForms S).obj (op ⦋r + 1⦌)).obj.deg w _).2, fun j => ?_⟩
      have h : ((tensorForms S).map (SimplexCategory.δ j).op).hom.toAlgHom w =
          (g r (SimplexCategory.δ j).op r.lt_succ_self).hom.toAlgHom (hc.gens.gen i) :=
        (formsCoefficients S r).injective ((formsCoefficients_δ S j w).trans (hz j))
      rw [CommDGAlgCat.map_decompose, h]
      exact decompose_of_mem_same _ ((g r _ _).hom.map_mem (hc.gens.gen_mem i))
    choose y hy hyj using key
    refine ⟨y, hy, fun q θ hq i => ?_⟩
    obtain ⟨j, φ, rfl⟩ := exists_eq_δ_comp θ hq
    rw [(tensorForms S).map_comp]
    refine (congrArg ((tensorForms S).map φ).hom.toAlgHom (hyj i j)).trans ?_
    exact congrArg (fun f : R ⟶ (tensorForms S).obj (op ⦋q⦌) => f.hom.toAlgHom (hc.gens.gen i))
      (hg r q (SimplexCategory.δ j).op φ r.lt_succ_self hq)

end CellularPoints

end DerivedGeometry
