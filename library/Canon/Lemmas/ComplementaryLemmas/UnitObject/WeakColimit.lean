import Canon.AlgebraicTopology.Quasicategory.Operad.OperadicColimit
import Canon.Lemmas.ComplementaryLemmas.UnitObject.PointJoin

/-!
# Weak operadic colimits of one object

An edge of the active subcategory is a map on the right cone of a point.  It is a weak operadic
colimit diagram when the restriction of active cocones along it is a trivial fibration.  The join of
a point with the boundary of a simplex is a horn, so this is a lifting condition on the horns that
start with the edge: a coCartesian edge satisfies it.

## Main results

* `ComplementaryLemmas.UnitObject.isWeakOperadicColimit_iff`: the condition on horns.
* `ComplementaryLemmas.UnitObject.isWeakOperadicColimit_of_isCocartesianEdge`: coCartesian edges.
-/

universe u

open CategoryTheory MonoidalCategory Limits Simplicial Opposite SSet
open FoundationalLemmas.CoCartesianSlice (extend₀ extend₀_succ extend₀_zero)
open ComplementaryLemmas.PointJoin

noncomputable section

namespace ComplementaryLemmas.UnitObject

variable {C O Z : SSet.{u}}

/-- The edges of the active subcategory are active. -/
theorem isActiveOver_of_activeSubcategory {r : C ⟶ finPointedNerve.{u}}
    (e : (activeSubcategory r : SSet.{u}) _⦋1⦌) :
    IsActiveOver r ((activeSubcategory r).ι.app _ e) := by
  obtain ⟨e, he⟩ := e
  simp only [activeSubcategory, Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion,
    Set.mem_sUnion] at he
  obtain ⟨_, ⟨A, hA, rfl⟩, hv⟩ := he
  exact hA _ hv

/-- A map that takes all edges to active ones factors through the active subcategory. -/
theorem exists_lift_activeSubcategory {r : C ⟶ finPointedNerve.{u}} (f : Z ⟶ C)
    (h : ∀ e : Z _⦋1⦌, IsActiveOver r (f.app _ e)) :
    ∃ f' : Z ⟶ (activeSubcategory r : SSet.{u}), f' ≫ (activeSubcategory r).ι = f :=
  ⟨Subcomplex.lift f (le_sSup (by rintro _ ⟨e, rfl⟩; exact h e)), Subcomplex.lift_ι _ _⟩

/-- The edge of the right cone of a point, from the base to the cone point. -/
def coneEdge : (rightCone (Δ[0] : SSet.{u})) _⦋1⦌ :=
  cone (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))

/-- The edge starts at the base. -/
theorem δ_one_coneEdge : (rightCone (Δ[0] : SSet.{u})).δ 1 coneEdge =
    SSet.yonedaEquiv (coneIncl Δ[0]) :=
  yonedaEquiv_rightConeIncl.symm

/-- The edge ends at the cone point. -/
theorem δ_zero_coneEdge : (rightCone (Δ[0] : SSet.{u})).δ 0 coneEdge =
    SSet.yonedaEquiv (conePt Δ[0]) :=
  yonedaEquiv_rightConePoint.symm

/-- The vertices of the second factor in the standard simplex. -/
theorem rightConePoint_joinRight_vertex {k : ℕ} (j : Fin (k + 1)) :
    rightConePoint.app Δ[0] ≫ joinRight Δ[0] (SSet.yonedaEquiv.symm
      (SSet.stdSimplex.obj₀Equiv.{u}.symm j)) =
        SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm j.succ) ≫ coneSimplex k := by
  apply SSet.yonedaEquiv.injective
  refine (yonedaEquiv_rightConePoint_joinRight _).trans ?_
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let θ : ⦋0⦌ ⟶ ⦋k⦌ := SSet.stdSimplex.objEquiv (SSet.stdSimplex.obj₀Equiv.{u}.symm j)
  refine (congrArg ((join.obj (Δ[0], Δ[k])).δ 0) (coneSimplex_extend₀ θ).symm).trans ?_
  refine (δ_naturality_apply (coneSimplex k) 0 _).symm.trans (congrArg _ ?_)
  refine SSet.stdSimplex.ext _ _ fun i ↦ ?_
  obtain rfl := Fin.fin_one_eq_zero i
  exact extend₀_succ θ 0

/-- The first edge of the horn is the cone on the first vertex of the boundary. -/
theorem coneHorn_edge (n : ℕ) (h) :
    (coneHorn n).app _ (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) h) =
      cone (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.{u}.symm 0) ≫
        boundary.ι (Fin.last (n + 1)))) := by
  have hm : Mono (joinRight Δ[0] (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι) := by
    rw [← IsIso.inv_hom_id_assoc (coneHorn n) (joinRight _ _), coneHorn_joinRight]
    infer_instance
  have hinj : Function.Injective ((joinRight Δ[0]
      (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι).app (op ⦋1⦌)) :=
    (mono_iff_injective _).1 inferInstance
  let θ : ⦋0⦌ ⟶ ⦋n + 1⦌ := SSet.stdSimplex.objEquiv (SSet.stdSimplex.obj₀Equiv.{u}.symm 0)
  have h₁ := congrArg (fun t ↦ t.app (op ⦋1⦌) (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) h))
    (coneHorn_joinRight n)
  refine hinj (h₁.trans (Eq.trans ?_ (joinMap_cone (n := ⦋0⦌) _ _).symm))
  refine Eq.trans (congrArg ((coneSimplex (n + 1)).app _) ?_) ((coneSimplex_extend₀ θ).trans
    (congrArg cone ?_))
  · refine SSet.stdSimplex.ext _ _ fun i ↦ ?_
    induction i using Fin.cases with
    | zero => exact (extend₀_zero θ).symm
    | succ i =>
      obtain rfl := Fin.fin_one_eq_zero i
      exact (extend₀_succ θ 0).symm
  · exact SSet.stdSimplex.ext _ _ fun i ↦
      (Fin.succAbove_last_apply (n := n + 1) (0 : Fin (n + 1))).symm

/-- The vertices of the second factor in the boundary. -/
theorem rightConePoint_joinRight_boundary {n : ℕ} (i : Fin (n + 1)) :
    SSet.stdSimplex.isTerminalObj₀.from Δ[0] ≫ rightConePoint.app Δ[0] ≫
      joinRight Δ[0] (SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.{u}.symm i) ≫
        boundary.ι 0) ≫ joinRight Δ[0] ∂Δ[n + 1].ι =
      SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm i.succ.succ) ≫
        coneSimplex (n + 1) := by
  have h₁ : joinRight Δ[0] (SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.{u}.symm i) ≫
      boundary.ι 0) ≫ joinRight Δ[0] ∂Δ[n + 1].ι =
        joinRight Δ[0] (SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm i.succ)) := by
    refine (join.map_comp (X := (Δ[0], Δ[0])) (Y := (Δ[0], _)) (Z := (Δ[0], _)) _ _).symm.trans
      (congrArg join.map (Prod.ext (Category.comp_id _) ?_))
    exact SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun j ↦ rfl)
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.isTerminalObj₀.from Δ[0]) (𝟙 _),
    Category.id_comp]
  exact (congrArg (rightConePoint.app Δ[0] ≫ ·) h₁).trans (rightConePoint_joinRight_vertex i.succ)

/-- A map out of the join of a point with a boundary that extends over the simplex, at the vertices
of the second factor. -/
theorem boundary_vertex_comp {n : ℕ} {a : join.obj (Δ[0], (∂Δ[n + 1] : SSet.{u})) ⟶ Z}
    {τ : Δ[n + 2] ⟶ Z} (h : coneHorn n ≫ a = Λ[n + 2, 0].ι ≫ τ) (i : Fin (n + 1)) :
    SSet.stdSimplex.isTerminalObj₀.from Δ[0] ≫ rightConePoint.app Δ[0] ≫
      joinRight Δ[0] (SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.{u}.symm i) ≫
        boundary.ι 0) ≫ a =
      SSet.yonedaEquiv.symm (τ.app _ (SSet.stdSimplex.obj₀Equiv.symm i.succ.succ)) := by
  have ha : a = joinRight Δ[0] ∂Δ[n + 1].ι ≫ inv (coneSimplex (n + 1)) ≫ τ := by
    rw [← cancel_epi (coneHorn n), h, ← Category.assoc, coneHorn_joinRight, Category.assoc,
      IsIso.hom_inv_id_assoc]
  have h₂ := congrArg (· ≫ inv (coneSimplex (n + 1)) ≫ τ) (rightConePoint_joinRight_boundary i)
  rw [ha]
  refine h₂.trans ?_
  rw [Category.assoc, IsIso.hom_inv_id_assoc]
  exact yonedaEquiv_symm_comp _ _

/-- The first edge of a map out of the join of a point with a boundary. -/
theorem joinRight_first_comp_eq_iff {n : ℕ} {a : join.obj (Δ[0], (∂Δ[n + 1] : SSet.{u})) ⟶ Z}
    {k : join.obj (Δ[0], Δ[0]) ⟶ Z} (h) :
    joinRight Δ[0] (SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.{u}.symm 0) ≫
      boundary.ι (Fin.last (n + 1))) ≫ a = k ↔
      (coneHorn n ≫ a).app _ (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) h) = k.app _ coneEdge := by
  have h₁ : (joinRight Δ[0] (SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.{u}.symm 0) ≫
      boundary.ι (Fin.last (n + 1))) ≫ a).app _ coneEdge =
        (coneHorn n ≫ a).app _ (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) h) :=
    congrArg (a.app _) ((joinMap_cone (n := ⦋0⦌) _ _).trans (coneHorn_edge n h).symm)
  rw [← h₁]
  exact ⟨fun e ↦ by rw [e], fun e ↦ simplex_hom_ext e⟩

/-- **A weak operadic colimit of one object is a condition on horns.** An edge is a weak operadic
colimit of its source when every horn that starts with it, with the other vertices over `⟨1⟩`,
extends over every given active simplex. -/
theorem isWeakOperadicColimit_iff (pO : O ⟶ finPointedNerve.{u}) (q : C ⟶ O)
    (k : rightCone (Δ[0] : SSet.{u}) ⟶ (activeSubcategory (q ≫ pO) : SSet.{u})) :
    IsWeakOperadicColimit pO q k ↔
      ∀ (n : ℕ) (σ : (Λ[n + 2, 0] : SSet.{u}) ⟶ C) (τ : Δ[n + 2] ⟶ O) (h),
        σ.app _ (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) h) =
          (activeSubcategory (q ≫ pO)).ι.app _ (k.app _ coneEdge) →
        (∀ t : Δ[n + 2] _⦋1⦌, IsActiveOver pO (τ.app _ t)) →
        (∀ i : Fin (n + 1), pO.app _ (τ.app _ (SSet.stdSimplex.obj₀Equiv.symm i.succ.succ)) =
          finStarVertex 1) →
        σ ≫ q = Λ[n + 2, 0].ι ≫ τ → ∃ l : Δ[n + 2] ⟶ C, Λ[n + 2, 0].ι ≫ l = σ ∧ l ≫ q = τ := by
  constructor
  · intro hk n σ τ h hσ hτ hv w
    obtain ⟨σ', hσ'⟩ := exists_lift_activeSubcategory (r := q ≫ pO) σ fun e ↦ by
      have h₁ := hτ (Λ[n + 2, 0].ι.app _ e)
      have h₂ := congrArg (fun t ↦ t.app _ e) w
      change IsActiveOver pO (q.app _ (σ.app _ e))
      exact h₂ ▸ h₁
    obtain ⟨τ', hτ'⟩ := exists_lift_activeSubcategory (r := pO) τ hτ
    have hfac : joinRight Δ[0] ∂Δ[n + 1].ι ≫ (inv (coneSimplex (n + 1)) ≫ τ') ≫
        (activeSubcategory pO).ι =
          (inv (coneHorn n) ≫ σ') ≫ (activeSubcategory (q ≫ pO)).ι ≫ q := by
      rw [← cancel_epi (coneHorn n), Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc, hτ',
        ← Category.assoc, coneHorn_joinRight, Category.assoc, IsIso.hom_inv_id_assoc,
        ← Category.assoc, hσ', w]
    obtain ⟨F, hF₁, hF₂⟩ := hk n (inv (coneHorn n) ≫ σ') (inv (coneSimplex (n + 1)) ≫ τ')
      (fun i ↦ by
        refine (boundary_vertex_comp (τ := τ ≫ pO) ?_ i).trans (congrArg _ (hv i))
        rw [Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc, ← Category.assoc, hσ', w,
          Category.assoc])
      ((joinRight_first_comp_eq_iff h).2 (by
        rw [IsIso.hom_inv_id_assoc]
        have h₁ := congrArg (fun t ↦ t.app _ (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) h)) hσ'
        exact Subtype.ext (h₁.trans hσ))) hfac
    refine ⟨coneSimplex (n + 1) ≫ F ≫ (activeSubcategory (q ≫ pO)).ι, ?_, ?_⟩
    · rw [← Category.assoc, ← coneHorn_joinRight, Category.assoc, ← Category.assoc _ F, hF₁,
        Category.assoc, IsIso.hom_inv_id_assoc, hσ']
    · rw [Category.assoc, Category.assoc, hF₂, Category.assoc, IsIso.hom_inv_id_assoc, hτ']
  · intro hk n a g hv hk' w
    have w' : (coneHorn n ≫ a ≫ (activeSubcategory (q ≫ pO)).ι) ≫ q =
        Λ[n + 2, 0].ι ≫ coneSimplex (n + 1) ≫ g ≫ (activeSubcategory pO).ι := by
      rw [Category.assoc, Category.assoc, ← w, ← Category.assoc, coneHorn_joinRight, Category.assoc]
    have h : ({0, 0, 1} : Finset (Fin (n + 2 + 1))).card ≤ n + 2 := by
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
      exact Finset.card_le_two.trans (by omega)
    obtain ⟨l, hl₁, hl₂⟩ := hk n (coneHorn n ≫ a ≫ (activeSubcategory (q ≫ pO)).ι)
      (coneSimplex (n + 1) ≫ g ≫ (activeSubcategory pO).ι) h
      (congrArg ((activeSubcategory (q ≫ pO)).ι.app _) ((joinRight_first_comp_eq_iff h).1 hk'))
      (fun t ↦ isActiveOver_of_activeSubcategory _) (fun i ↦ SSet.yonedaEquiv.symm.injective
        ((boundary_vertex_comp (a := a ≫ (activeSubcategory (q ≫ pO)).ι ≫ q ≫ pO)
          (τ := (coneSimplex (n + 1) ≫ g ≫ (activeSubcategory pO).ι) ≫ pO)
          ((congrArg (· ≫ pO) w').trans (Category.assoc _ _ _)) i).symm.trans (hv i))) w'
    obtain ⟨F, hF⟩ := exists_lift_activeSubcategory (r := q ≫ pO) (inv (coneSimplex (n + 1)) ≫ l)
      fun e ↦ by
        have h₁ : (inv (coneSimplex (n + 1)) ≫ l) ≫ q = g ≫ (activeSubcategory pO).ι := by
          rw [Category.assoc, hl₂, IsIso.inv_hom_id_assoc]
        have h₂ := congrArg (fun t ↦ t.app _ e) h₁
        change IsActiveOver pO (((inv (coneSimplex (n + 1)) ≫ l) ≫ q).app _ e)
        exact h₂ ▸ isActiveOver_of_activeSubcategory (g.app _ e)
    refine ⟨F, ?_, ?_⟩
    · rw [← cancel_mono (activeSubcategory (q ≫ pO)).ι, Category.assoc, hF,
        ← cancel_epi (coneHorn n), ← Category.assoc, coneHorn_joinRight, Category.assoc,
        IsIso.hom_inv_id_assoc, hl₁]
    · rw [← Category.assoc, hF, Category.assoc, hl₂, IsIso.inv_hom_id_assoc]

/-- A coCartesian edge is a weak operadic colimit of its source. -/
theorem isWeakOperadicColimit_of_isCocartesianEdge (pO : O ⟶ finPointedNerve.{u}) (q : C ⟶ O)
    (k : rightCone (Δ[0] : SSet.{u}) ⟶ (activeSubcategory (q ≫ pO) : SSet.{u}))
    (h : IsCocartesianEdge q ((activeSubcategory (q ≫ pO)).ι.app _ (k.app _ coneEdge))) :
    IsWeakOperadicColimit pO q k :=
  (isWeakOperadicColimit_iff pO q k).2 fun n σ τ _ hσ _ _ w ↦ by
    obtain ⟨⟨l⟩⟩ := h n σ τ hσ ⟨w⟩
    exact ⟨l.l, l.fac_left, l.fac_right⟩

end ComplementaryLemmas.UnitObject
