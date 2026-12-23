import Canon.Bridge.Proofs.InfinityCat.SlimSlice.BoundaryValues
import Canon.Bridge.Proofs.InfinityCat.SlimSlice.Prism
import Canon.Bridge.Proofs.InfinityCat.SlimSlice.SecondStage

/-!
# Simplices of the fat slice lift to the slim slice up to homotopy

A simplex of the alternative slice under a diagram in a quasicategory whose boundary is the
collapse of a boundary of the slim slice has the apex and the boundary of a simplex of the slim
slice whose cylinder is homotopic to its own, keeping the ends and the boundary.  The simplex and
the two halves of the homotopy are read off a filling of the cylinders over the joins.

## Main results

* `InfinityCat.slimSlice.exists_lift`: the lift.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.slimSlice

open Canon.RelativeJoin CylinderHomotopy

variable {K Y : SSet.{u}} {p : K ⟶ Y} {n : ℕ} (s : (∂Δ[n] : SSet.{u}) ⟶ slimSlice p)
  (G : (K ⊗ Δ[n]) ⊗ Δ[1] ⟶ Y) (v : Δ[n] ⟶ Y) (h₀ : ι₀ ≫ G = fst K _ ≫ p)
  (h₁ : ι₁ ≫ G = snd K _ ≫ v)
  (hs : s ≫ collapseMap p = ∂Δ[n].ι ≫ altSlice.lift G v h₀ h₁)

/-- The diagram of the values on the boundary is the given one. -/
theorem boundaryData_diagram : (boundaryData s).diagram = p :=
  SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun κ ↦ by
    refine ((?_ : _ = boundaryValue s (a := a.unop) κ (𝟙 _ ≫ leftIncl n a.unop) ⟨0, fun t ↦
      left_ne_right _ _⟩).trans (boundaryValue_left s κ (𝟙 _) _)).trans (Y.map_id_apply _ _)
    rfl

include hs in
/-- Over the boundary the cylinder is the collapse of the given boundary. -/
theorem cylinder_eq_boundaryValue {a : SimplexCategory} (κ : K.obj (op a)) (σ : a ⟶ ⦋n⦌)
    (t : a ⟶ ⦋1⦌) (hσ : Misses σ) (h : MissesRight (collapse σ t)) :
    G.app (op a) ((κ, stdSimplex.objEquiv.symm σ), stdSimplex.objEquiv.symm t) =
      boundaryValue s κ (collapse σ t) h := by
  have hz : collapse (n := a.len) (𝟙 a) t ≫ joinMapRight a σ = collapse σ t :=
    (collapse_joinMapRight (m := a.len) σ (𝟙 a) t).trans
      (congrArg (collapse · t) (Category.id_comp σ))
  rw [boundaryValue_eq s κ _ h (l := a.len) σ hσ _ hz]
  have e := congrArg (fun f : (∂Δ[n] : SSet.{u}) ⟶ altSlice p ↦
    (f.app (op a) hσ.simplex).1.1.app (op a)
      ((κ, stdSimplex.objEquiv.symm (𝟙 a)), stdSimplex.objEquiv.symm t)) hs
  refine Eq.trans ?_ (e.symm.trans (cylinderMap_app (n := a.len) (s.app _ hσ.simplex) κ (𝟙 a) t))
  show G.app (op a) _ = G.app (op a) ((κ, ((SSet.yonedaEquiv (n := a)).symm
    (stdSimplex.objEquiv.symm σ : (Δ[n] : SSet.{u}).obj (op a))).app (op a)
      (stdSimplex.objEquiv.symm (𝟙 a))), stdSimplex.objEquiv.symm t)
  rw [SSet.yonedaEquiv_symm_app_objEquiv_symm, op_id]
  exact congrArg (fun z ↦ G.app (op a) ((κ, z), stdSimplex.objEquiv.symm t))
    ((Δ[n] : SSet.{u}).map_id_apply _ _).symm

/-- The data from which the joins are filled. -/
noncomputable def datum : Datum K Y n ⊥ where
  boundary := boundaryData s
  onPart :=
    { app := fun _ ↦ ↾fun κ ↦ (Set.notMem_empty _ κ.2).elim
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun κ ↦
        (Set.notMem_empty _ κ.2).elim }
  onPart_boundary κ _ _ := (Set.notMem_empty _ κ.2).elim
  apex := v
  cylinder := G
  ι₀_cylinder := h₀.trans (by rw [boundaryData_diagram])
  ι₁_cylinder := h₁
  cylinder_boundary κ σ t h hσ := cylinder_eq_boundaryValue s G v h₀ h₁ hs κ σ t hσ h
  cylinder_part κ _ _ := (Set.notMem_empty _ κ.2).elim

/-- A monotone map to `⦋1⦌` lying in the boundary is constant. -/
theorem exists_const_of_mem_boundary {a : SimplexCategory} {t : a ⟶ ⦋1⦌}
    (ht : stdSimplex.objEquiv.symm t ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op a)) :
    ∃ j, ∀ l, t.toOrderHom l = j := by
  obtain ⟨j, hj⟩ := exists_eq_endSimplex_of_mem_boundary ht
  have e : t = SimplexCategory.const a ⦋1⦌ j :=
    ((stdSimplex.objEquiv.{u} (m := op a)).apply_symm_apply t).symm.trans
      ((congrArg stdSimplex.objEquiv hj).trans (Canon.RelativeJoin.hom_ext fun _ ↦ rfl))
  exact ⟨j, fun l ↦ by rw [e]; rfl⟩

include hs in
/-- A simplex of the alternative slice over a collapsed boundary of the slim slice lifts to the
slim slice up to a homotopy that keeps the ends and the boundary. -/
theorem exists_lift [Quasicategory Y] : ∃ x : (slimSlice p) _⦋n⦌,
    ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm x = s ∧ SSet.yonedaEquiv.symm (apex x) = v ∧
      ∃ M, RelStep ∂Δ[n] G M ∧ RelStep ∂Δ[n] (cylinderMap x) M := by
  let d := datum s G v h₀ h₁ hs
  obtain ⟨g₁, hg₁⟩ := d.exists_isFirstStage
  obtain ⟨g₂, htop, hlow, hmissLow⟩ := exists_secondStage d hg₁
  let h : K ⟶ joinShift n Y := joinsOf g₂
  have hbd : ∀ {a b : SimplexCategory} (κ : K.obj (op a)) (y : b ⟶ joinObj n a)
      (hy : MissesRight y), Y.map y.op (h.app (op a) κ) = (boundaryData s).val κ y hy :=
    map_joinsOf d hmissLow
  have hright : ∀ {a : SimplexCategory} (κ : K.obj (op a)),
      Y.map (rightIncl n a).op (h.app (op a) κ) = d.point (𝟙 ⦋n⦌) :=
    map_rightIncl_joinsOf d hg₁ hlow
  have hleft : ∀ (a : SimplexCategoryᵒᵖ) (κ : K.obj a),
      Y.map (leftIncl n a.unop).op (h.app a κ) = p.app a κ := fun a κ ↦ by
    have e : 𝟙 a.unop ≫ leftIncl n a.unop = leftIncl n a.unop := Category.id_comp _
    refine (hbd (a := a.unop) κ _ (missesRight_leftIncl _)).trans ?_
    have he : MissesRight (𝟙 a.unop ≫ leftIncl n a.unop) := ⟨0, fun l ↦ left_ne_right _ _⟩
    exact ((boundaryData s).val_congr _ e.symm _ he).trans
      ((boundaryValue_left s (a := a.unop) κ (𝟙 _) he).trans (Y.map_id_apply _ _))
  let x : (slimSlice p) _⦋n⦌ := ⟨(h, d.point (𝟙 ⦋n⦌)), fun a κ ↦ ⟨hleft a κ, hright κ⟩⟩
  have hx : ∀ {a : SimplexCategory} (σ : a ⟶ ⦋n⦌),
      (SSet.yonedaEquiv.symm (apex x)).app (op a) (stdSimplex.objEquiv.symm σ) =
        v.app (op a) (stdSimplex.objEquiv.symm σ) := fun {a} σ ↦ by
    rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
    exact ((d.point_map σ (𝟙 ⦋n⦌)).symm.trans (congrArg d.point (Category.comp_id σ)))
  have hapex : SSet.yonedaEquiv.symm (apex x) = v := SSet.hom_ext fun a ↦
    ConcreteCategory.hom_ext _ _ fun z ↦ by
      obtain ⟨σ, rfl⟩ := stdSimplex.objEquiv.symm.surjective z
      exact hx (a := a.unop) σ
  refine ⟨x, ?_, hapex, HomInitial.endMap 1 _ ≫ prismHomotopy g₁ fromCylinder,
    ⟨prismHomotopy g₁ fromCylinder, ?_, rfl, ?_⟩, ⟨prismHomotopy g₂ fromCollapse, ?_, ?_, ?_⟩⟩
  · -- the boundary
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨z, hz⟩ ↦ ?_
    obtain ⟨σ, rfl⟩ := stdSimplex.objEquiv.symm.surjective z
    obtain ⟨i, hi⟩ := not_forall.1 hz
    have hσ : Misses (b := m.unop) σ := ⟨i, fun t e ↦ hi ⟨t, (congrArg (fun f ↦ f.toOrderHom t)
      (stdSimplex.objEquiv.{u}.apply_symm_apply σ)).trans e⟩⟩
    show (SSet.yonedaEquiv.symm x).app m (stdSimplex.objEquiv.symm σ) = s.app m hσ.simplex
    rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
    refine Subtype.ext (Prod.ext (SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun κ ↦ ?_) ?_)
    · show Y.map (joinMapRight a.unop σ).op (h.app a κ) = _
      have hy : MissesRight (joinMapRight (m := m.unop.len) a.unop σ) := hσ.imp fun i hi t e ↦
        ne_right_of_factor (𝟙 _) hi t (by rwa [Category.id_comp])
      refine (hbd (a := a.unop) κ _ hy).trans ?_
      refine (boundaryValue_eq s (a := a.unop) κ _ hy (l := m.unop.len) σ hσ (𝟙 _)
        (Category.id_comp _)).trans (Y.map_id_apply _ _)
    · show Y.map σ.op (apex x) = _
      have e := congrArg (fun f : (∂Δ[n] : SSet.{u}) ⟶ altSlice p ↦
        (f.app m hσ.simplex).1.2.app m (stdSimplex.objEquiv.symm (𝟙 m.unop))) hs
      refine Eq.trans ?_ (e.symm.trans ?_)
      · refine (SSet.yonedaEquiv_symm_app_objEquiv_symm (apex x) σ).symm.trans ?_
        refine (hx σ).trans ?_
        show v.app m _ = v.app m (((SSet.yonedaEquiv (n := m.unop)).symm _).app m _)
        rw [SSet.yonedaEquiv_symm_app_objEquiv_symm, op_id]
        exact congrArg (v.app m) ((Δ[n] : SSet.{u}).map_id_apply _ _).symm
      · exact (SSet.yonedaEquiv_symm_app_objEquiv_symm _ (𝟙 m.unop)).trans
          (Y.map_id_apply _ _)
  · -- the homotopy from the cylinder starts there
    refine SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨κ, σ⟩, t⟩ ↦ ?_
    obtain ⟨σ, rfl⟩ := stdSimplex.objEquiv.symm.surjective σ
    obtain ⟨t, rfl⟩ := stdSimplex.objEquiv.symm.surjective t
    let e₀ : a.unop ⟶ ⦋1⦌ := SimplexCategory.const a.unop ⦋1⦌ 0
    refine (prismHomotopy_app g₁ fromCylinder a κ σ t e₀).trans ?_
    have ht : kindChain fromCylinder σ t e₀ ∈ (topChains a.unop.len n).obj (op a.unop) := fun l ↦ by
      rw [vert_kindChain]
      obtain ⟨-, hk⟩ | ⟨-, -, hk⟩ | ⟨-, he, -⟩ := fromCylinder_cases (t.toOrderHom l) 0
      · erw [hk]; exact id
      · erw [hk]; exact id
      · exact absurd he (by decide)
    refine (hg₁.top (a := a.unop) κ _ ht).trans ?_
    have hc : coordHom (kindChain fromCylinder σ t e₀) = 𝟙 a.unop :=
      Canon.RelativeJoin.hom_ext fun l ↦ by
        show (vert (kindChain fromCylinder σ t e₀) l).coord = l
        rw [vert_kindChain]
        obtain ⟨-, hk⟩ | ⟨-, -, hk⟩ | ⟨-, he, -⟩ := fromCylinder_cases (t.toOrderHom l) 0
        · erw [hk]; rfl
        · erw [hk]; rfl
        · exact absurd he (by decide)
    have hv : valueHom (kindChain fromCylinder σ t e₀) = σ :=
      Canon.RelativeJoin.hom_ext fun l ↦ by
        show (vert (kindChain fromCylinder σ t e₀) l).value = σ.toOrderHom l
        rw [vert_kindChain]
        obtain ⟨-, hk⟩ | ⟨-, -, hk⟩ | ⟨-, he, -⟩ := fromCylinder_cases (t.toOrderHom l) 0
        · erw [hk]; rfl
        · erw [hk]; rfl
        · exact absurd he (by decide)
    have hl : levelHom (kindChain fromCylinder σ t e₀) = t :=
      Canon.RelativeJoin.hom_ext fun l ↦ by
        show (vert (kindChain fromCylinder σ t e₀) l).level = t.toOrderHom l
        rw [vert_kindChain]
        obtain ⟨ht', hk⟩ | ⟨ht', -, hk⟩ | ⟨-, he, -⟩ := fromCylinder_cases (t.toOrderHom l) 0
        · erw [hk]; exact ht'.symm
        · erw [hk]; exact ht'.symm
        · exact absurd he (by decide)
    rw [hc, hv, hl]
    show G.app a ((K.map (𝟙 _).op κ, _), _) = G.app a ((κ, _), _)
    rw [op_id, K.map_id_apply]
  · -- it is constant on the fixed part
    rintro a e ⟨⟨κ, σ⟩, t⟩ hq
    obtain ⟨e, rfl⟩ := stdSimplex.objEquiv.symm.surjective e
    obtain ⟨σ, rfl⟩ := stdSimplex.objEquiv.symm.surjective σ
    obtain ⟨t, rfl⟩ := stdSimplex.objEquiv.symm.surjective t
    refine (prismHomotopy_app g₁ fromCylinder a κ σ t e).trans ?_
    obtain hq | hq := (mem_fixedPart_iff _).1 hq
    · obtain ⟨j, hj⟩ := exists_const_of_mem_boundary (a := a.unop) hq
      obtain rfl | rfl := Fin.exists_fin_two.1 ⟨j, rfl⟩
      · have ht : kindChain fromCylinder σ t e ∈ (topChains a.unop.len n).obj (op a.unop) :=
          fun l ↦ by
            rw [vert_kindChain, hj l]
            exact id
        refine (hg₁.top (a := a.unop) κ _ ht).trans ?_
        have hl : levelHom (kindChain fromCylinder σ t e) = t :=
          Canon.RelativeJoin.hom_ext fun l ↦ by
            show (vert (kindChain fromCylinder σ t e) l).level = t.toOrderHom l
            rw [vert_kindChain, hj l]
            rfl
        have hc : coordHom (kindChain fromCylinder σ t e) = 𝟙 a.unop :=
          Canon.RelativeJoin.hom_ext fun l ↦ by
            show (vert (kindChain fromCylinder σ t e) l).coord = l
            rw [vert_kindChain, hj l]
            rfl
        have hv : valueHom (kindChain fromCylinder σ t e) = σ :=
          Canon.RelativeJoin.hom_ext fun l ↦ by
            show (vert (kindChain fromCylinder σ t e) l).value = σ.toOrderHom l
            rw [vert_kindChain, hj l]
            rfl
        rw [hc, hv, hl]
        show G.app a ((K.map (𝟙 _).op κ, _), _) = G.app a ((κ, _), _)
        rw [op_id, K.map_id_apply]
      · have hlow' : kindChain fromCylinder σ t e ∈ (lowChains a.unop.len n).obj (op a.unop) :=
          fun l ↦ by
            rw [vert_kindChain, hj l]
            obtain ⟨h, -⟩ | ⟨-, -, hk⟩ | ⟨-, -, hk⟩ := fromCylinder_cases 1 (e.toOrderHom l)
            · exact absurd h (by decide)
            · erw [hk]; exact show ¬ (1 : Fin 2) = 0 by decide
            · erw [hk]; exact id
        refine (hg₁.low (a := a.unop) κ _ hlow').trans ?_
        have hv : valueHom (kindChain fromCylinder σ t e) = σ :=
          Canon.RelativeJoin.hom_ext fun l ↦ by
            show (vert (kindChain fromCylinder σ t e) l).value = σ.toOrderHom l
            rw [vert_kindChain, hj l]
            obtain ⟨h, -⟩ | ⟨-, -, hk⟩ | ⟨-, -, hk⟩ := fromCylinder_cases 1 (e.toOrderHom l)
            · exact absurd h (by decide)
            · erw [hk]; rfl
            · erw [hk]; rfl
        rw [hv]
        have ht : t = SimplexCategory.const a.unop ⦋1⦌ 1 :=
          Canon.RelativeJoin.hom_ext fun l ↦ hj l
        rw [ht]
        exact (d.cyl_one (a := a.unop) κ σ).symm
    · obtain ⟨i, hi⟩ := not_forall.1 hq
      have hσ : Misses (b := a.unop) σ := ⟨i, fun l e' ↦ hi ⟨l, (congrArg (fun f ↦ f.toOrderHom l)
        (stdSimplex.objEquiv.{u}.apply_symm_apply σ)).trans e'⟩⟩
      obtain ⟨i, hi⟩ := hσ
      have hval : ∀ l, (vert (kindChain fromCylinder σ t e) l).value = σ.toOrderHom l := fun l ↦ by
        rw [vert_kindChain]
        obtain ⟨-, hk⟩ | ⟨-, -, hk⟩ | ⟨-, -, hk⟩ :=
          fromCylinder_cases (t.toOrderHom l) (e.toOrderHom l) <;> (erw [hk]; rfl)
      have hmiss : kindChain fromCylinder σ t e ∈ (missChains a.unop.len n).obj (op a.unop) :=
        ⟨i, fun l h ↦ hi l ((hval l).symm.trans h)⟩
      have hfold : foldFirstHom (kindChain fromCylinder σ t e) = collapse σ t :=
        Canon.RelativeJoin.hom_ext fun l ↦ by
          show Pos.foldFirst (vert (kindChain fromCylinder σ t e) l) =
            if t.toOrderHom l = 0 then left l else right (σ.toOrderHom l)
          rw [vert_kindChain]
          obtain ⟨ht, hk⟩ | ⟨ht, -, hk⟩ | ⟨ht, -, hk⟩ :=
            fromCylinder_cases (t.toOrderHom l) (e.toOrderHom l)
          · erw [hk, if_pos ht]; rfl
          · erw [hk, ht, if_neg (by decide : ¬ (1 : Fin 2) = 0)]
            rfl
          · erw [hk, ht, if_neg (by decide : ¬ (1 : Fin 2) = 0)]
            rfl
      have hm' : MissesRight (collapse σ t) := hfold ▸ missesRight_foldFirst hmiss
      refine (hg₁.miss (a := a.unop) κ _ hmiss).trans ?_
      refine ((boundaryData s).val_congr _ hfold _ hm').trans ?_
      exact (cylinder_eq_boundaryValue s G v h₀ h₁ hs (a := a.unop) κ σ t ⟨i, hi⟩ hm').symm
  · -- the homotopy from the collapse starts there
    refine SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨κ, σ⟩, t⟩ ↦ ?_
    obtain ⟨σ, rfl⟩ := stdSimplex.objEquiv.symm.surjective σ
    obtain ⟨t, rfl⟩ := stdSimplex.objEquiv.symm.surjective t
    let e₀ : a.unop ⟶ ⦋1⦌ := SimplexCategory.const a.unop ⦋1⦌ 0
    refine (prismHomotopy_app g₂ fromCollapse a κ σ t e₀).trans ?_
    refine Eq.trans ?_ (cylinderMap_app x (a := a.unop) κ σ t).symm
    show _ = Y.map (collapse σ t).op (h.app a κ)
    refine Eq.trans ?_ (NatTrans.naturality_apply (g₂.app a κ) _ _)
    refine congrArg (fun y ↦ (g₂.app a κ).app a ⟨y⟩) (chain_ext fun l ↦ ?_)
    show vert (kindChain fromCollapse σ t e₀) l =
      Pos.ofJoin (if t.toOrderHom l = 0 then left l else right (σ.toOrderHom l))
    rw [vert_kindChain]
    obtain ⟨ht, -, hk⟩ | ⟨-, he, -⟩ | ⟨ht, hk⟩ := fromCollapse_cases (t.toOrderHom l) 0
    · erw [hk, if_pos ht, Pos.ofJoin_left]; rfl
    · exact absurd he (by decide)
    · erw [hk, ht, if_neg (by decide : ¬ (1 : Fin 2) = 0), Pos.ofJoin_right]; rfl
  · -- both homotopies end at the middle
    refine SSet.hom_ext fun a ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨κ, σ⟩, t⟩ ↦ ?_
    obtain ⟨σ, rfl⟩ := stdSimplex.objEquiv.symm.surjective σ
    obtain ⟨t, rfl⟩ := stdSimplex.objEquiv.symm.surjective t
    let e₁ : a.unop ⟶ ⦋1⦌ := SimplexCategory.const a.unop ⦋1⦌ 1
    refine (prismHomotopy_app g₂ fromCollapse a κ σ t e₁).trans ?_
    refine Eq.trans ?_ (prismHomotopy_app g₁ fromCylinder a κ σ t e₁).symm
    refine (hlow (a := a.unop) κ _ fun l ↦ ?_).trans ?_
    · rw [vert_kindChain]
      obtain ⟨-, he, -⟩ | ⟨-, -, hk⟩ | ⟨-, hk⟩ := fromCollapse_cases (t.toOrderHom l) 1
      · exact absurd he (by decide)
      · erw [hk]; exact show ¬ (1 : Fin 2) = 0 by decide
      · erw [hk]; exact id
    refine congrArg (fun y ↦ (g₁.app a κ).app a ⟨y⟩) (chain_ext fun l ↦ ?_)
    show Pos.lowerLevel (vert (kindChain fromCollapse σ t e₁) l) =
      vert (kindChain fromCylinder σ t e₁) l
    rw [vert_kindChain, vert_kindChain]
    obtain ht | ht := Fin.exists_fin_two.1 ⟨t.toOrderHom l, rfl⟩ <;>
      (erw [ht]; rfl)
  · -- the second homotopy is constant on the fixed part
    rintro a e ⟨⟨κ, σ⟩, t⟩ hq
    obtain ⟨e, rfl⟩ := stdSimplex.objEquiv.symm.surjective e
    obtain ⟨σ, rfl⟩ := stdSimplex.objEquiv.symm.surjective σ
    obtain ⟨t, rfl⟩ := stdSimplex.objEquiv.symm.surjective t
    refine (prismHomotopy_app g₂ fromCollapse a κ σ t e).trans ?_
    refine Eq.trans ?_ (cylinderMap_app x (a := a.unop) κ σ t).symm
    show _ = Y.map (collapse σ t).op (h.app a κ)
    have hfold : foldBothHom (kindChain fromCollapse σ t e) = collapse σ t :=
      Canon.RelativeJoin.hom_ext fun l ↦ by
        show Pos.foldBoth (vert (kindChain fromCollapse σ t e) l) =
          if t.toOrderHom l = 0 then left l else right (σ.toOrderHom l)
        rw [vert_kindChain]
        obtain ⟨ht, -, hk⟩ | ⟨ht, -, hk⟩ | ⟨ht, hk⟩ :=
          fromCollapse_cases (t.toOrderHom l) (e.toOrderHom l)
        · erw [hk, if_pos ht]; rfl
        · erw [hk, if_pos ht]; rfl
        · erw [hk, ht, if_neg (by decide : ¬ (1 : Fin 2) = 0)]; rfl
    obtain hq | hq := (mem_fixedPart_iff _).1 hq
    · obtain ⟨j, hj⟩ := exists_const_of_mem_boundary (a := a.unop) hq
      obtain rfl | rfl := Fin.exists_fin_two.1 ⟨j, rfl⟩
      · have ht : kindChain fromCollapse σ t e ∈ (topChains a.unop.len n).obj (op a.unop) :=
          fun l ↦ by
            rw [vert_kindChain, hj l]
            obtain ⟨-, -, hk⟩ | ⟨-, -, hk⟩ | ⟨h, -⟩ := fromCollapse_cases 0 (e.toOrderHom l)
            · erw [hk]; exact id
            · erw [hk]; exact id
            · exact absurd h (by decide)
        refine (htop (a := a.unop) κ _ ht).trans ?_
        refine (hbd κ _ (missesRight_foldBoth_top ht)).symm.trans ?_
        rw [hfold]
      · have hlow' : kindChain fromCollapse σ t e ∈ (lowChains a.unop.len n).obj (op a.unop) :=
          fun l ↦ by
            rw [vert_kindChain, hj l]
            exact id
        refine (hlow (a := a.unop) κ _ hlow').trans ((hg₁.low (a := a.unop) κ _ fun l ↦ ?_).trans ?_)
        · show ¬ Pos.IsLevelZero (Pos.lowerLevel (vert (kindChain fromCollapse σ t e) l))
          rw [vert_kindChain, hj l]
          exact id
        have hv : valueHom (lowerChain (kindChain fromCollapse σ t e)) = σ :=
          Canon.RelativeJoin.hom_ext fun l ↦ by
            show (Pos.lowerLevel (vert (kindChain fromCollapse σ t e) l)).value = σ.toOrderHom l
            rw [vert_kindChain, hj l]
            rfl
        have ht : t = SimplexCategory.const a.unop ⦋1⦌ 1 :=
          Canon.RelativeJoin.hom_ext fun l ↦ hj l
        rw [hv, ht, collapse_one, op_comp]
        refine Eq.trans ?_ (Y.map_comp_apply _ _ _).symm
        refine Eq.trans ?_ (congrArg (Y.map σ.op) (hright (a := a.unop) κ)).symm
        exact (congrArg d.point (Category.comp_id σ)).symm.trans (d.point_map σ (𝟙 ⦋n⦌))
    · obtain ⟨i, hi⟩ := not_forall.1 hq
      have hmiss : kindChain fromCollapse σ t e ∈ (missLowChains a.unop.len n).obj (op a.unop) :=
        ⟨i, fun l hz h ↦ hi ⟨l, (congrArg (fun f ↦ f.toOrderHom l)
          (stdSimplex.objEquiv.{u}.apply_symm_apply σ)).trans (by
          rw [vert_kindChain] at h hz
          obtain ⟨-, -, hk⟩ | ⟨-, -, hk⟩ | ⟨-, hk⟩ :=
            fromCollapse_cases (t.toOrderHom l) (e.toOrderHom l) <;> erw [hk] at h hz
          · exact absurd rfl hz
          · exact h
          · exact h)⟩⟩
      refine (hmissLow (a := a.unop) κ _ hmiss).trans ?_
      refine Eq.trans ?_ (hbd (a := a.unop) κ _ (hfold ▸ missesRight_foldBoth hmiss)).symm
      exact (boundaryData s).val_congr _ hfold _ _

end InfinityCat.slimSlice
