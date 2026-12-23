import Canon.Bridge.Proofs.HigherCat.Morita.DiagramBase
import Canon.Bridge.Proofs.HigherCat.Morita.PredicateSpace
import Canon.Bridge.Proofs.InfinityCat.Rectification.CoCartesianEdges
import Canon.InfinityCat.DeltaAlgebra
import Canon.Other.Proofs.HigherCategory.EnAlgebra.EnMonoidal
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.RelativeNerveLifting
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeExtension.RelativeNerve
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeNerve.CocartesianEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeNerve.Fibre
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeNerve.Quasicategory

/-!
# Relative nerves over the nerve of the opposite of `Δⁿ`

A diagram of quasicategories on the opposite of the `n`-fold product of the simplex category has a
relative nerve over `N((Δⁿ)ᵒᵖ)`: an inner fibration whose coCartesian edges are the edges with an
equivalence as component in the last value, so a coCartesian fibration.

## Main results

* `InfinityCat.isCoCartesianEdge_diagramBase_iff`: its coCartesian edges.
* `InfinityCat.isCoCartesianFibration_diagramBase`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open HigherCat.Bridge (diagramBase downFunctor innerFibration_diagramBase)

namespace InfinityCat

variable {n : ℕ} {F : (Canon.MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}

/-- Two simplices have one image exactly when they have one chain. -/
theorem diagramBase_app_eq_iff {G : (Canon.MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}
    {m : SimplexCategoryᵒᵖ} (s : (Canon.relativeNerve F).obj m)
    (t : (Canon.relativeNerve G).obj m) :
    (diagramBase F).app m s = (diagramBase G).app m t ↔ s.base = t.base :=
  ⟨fun h => congrArg (fun c => c ⋙ (downFunctor.{u} n).op) h,
    fun h => congrArg (fun c : ComposableArrows _ _ => c ⋙ (DeltaN.lift.{u} n).op) h⟩

/-- The relative nerve of the diagram of points is the base. -/
def pointsIso (n : ℕ) :
    Canon.relativeNerve (Canon.RelativeNerve.points.{u} (Canon.MultiSimplex n)ᵒᵖ) ≅
      NDelta.{u} n where
  hom := diagramBase _
  inv :=
    { app := fun _ => ↾fun c =>
        { base := c ⋙ (downFunctor.{u} n).op
          fibre := fun _ => PUnit.unit
          compat := fun _ _ _ => rfl }
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

variable [hF : ∀ c, Quasicategory (F.obj c)]

/-- An edge with an equivalence as component in the last value is coCartesian. -/
theorem isCoCartesianEdge_of_isCocartesianEdge {e : (Canon.relativeNerve F) _⦋1⦌}
    (he : Canon.RelativeNerve.IsCocartesianEdge e) :
    IsCoCartesianEdge (diagramBase F) e := by
  intro k σ₀ τ w hd
  let α : F ⟶ Canon.RelativeNerve.points.{u} (Canon.MultiSimplex n)ᵒᵖ :=
    { app := fun _ => { app := fun _ => ↾fun _ => PUnit.unit } }
  let t : Δ[k + 2] ⟶ Canon.relativeNerve (Canon.RelativeNerve.points.{u} _) :=
    τ ≫ (pointsIso n).inv
  let v : Canon.RelativeNerve.Simplex (Canon.RelativeNerve.points.{u} _) (k + 2) :=
    SSet.yonedaEquiv t
  have hf : ∀ {m} (x : (Λ[k + 2, 0] : SSet.{u}).obj m),
      (Canon.RelativeNerve.mapNat α).app m (σ₀.app m x) =
        v.pull (Canon.RelativeNerve.vertexMap x) := fun {m} x => by
    have h : (Canon.RelativeNerve.mapNat α).app m (σ₀.app m x) = t.app m x.1 := by
      refine Canon.RelativeNerve.Simplex.ext ?_ (Function.hfunext rfl fun j j' hj => by
        cases eq_of_heq hj
        exact Subsingleton.helim (α := PUnit) (β := PUnit) rfl _ _)
      exact congrArg (fun c => c ⋙ (downFunctor.{u} n).op)
        (ConcreteCategory.congr_hom (NatTrans.congr_app w m) x)
    refine h.trans ?_
    change t.app m x.1 = (Canon.relativeNerve _).map (Canon.RelativeNerve.vertexMap x).op
      (SSet.yonedaEquiv t)
    rw [← SSet.yonedaEquiv_symm_app_objEquiv_symm]
    simp
  have hA : ∀ j : Fin (k + 2),
      stdSimplex.objEquiv.symm (Canon.RelativeNerve.initialSegment j.castSucc) ∈
        (Λ[k + 2, 0] : (Δ[k + 2] : SSet.{u}).Subcomplex).obj (op ⦋(j : ℕ)⦌) := fun j h => by
    rcases (h.symm ▸ Set.mem_univ (Fin.last (k + 2)) :
      Fin.last (k + 2) ∈ Set.range
        (Canon.RelativeNerve.initialSegment j.castSucc).toOrderHom ∪ {0}) with ⟨a, ha⟩ | ha
    · have := congrArg Fin.val ha
      have h' : (a : ℕ) < (j : ℕ) + 1 := a.2
      change (a : ℕ) = k + 2 at this
      omega
    · exact absurd (congrArg Fin.val ha) (by simp)
  let pm := Canon.RelativeNerve.partialMap α v σ₀ hf
  have hpm : IsEquivalenceEdge_o (Edge.mk' (pm.app _ (hornInitialEdge k))) := by
    have key : ∀ (s : (Canon.relativeNerve F) _⦋1⦌), Canon.RelativeNerve.IsCocartesianEdge s →
        ∀ {c c' : (Canon.MultiSimplex n)ᵒᵖ} (h : s.base.obj (Fin.last 1) = c) (φ : c ⟶ c'),
        IsEquivalenceEdge_o (Edge.mk' ((F.map φ).app (op ⦋1⦌)
          (Canon.RelativeNerve.lastValue s h))) := by
      rintro s hs _ c' rfl φ
      refine isEquivalenceEdge_mk'_app ?_ (F.map φ)
      exact isEquivalenceEdge_mk'_app hs (F.map (eqToHom rfl))
    exact key _ (hd ▸ he) _ _
  have hT : Limits.IsTerminal (Canon.RelativeNerve.point.{u}) :=
    Canon.RelativeNerve.isTerminalPoint
  have hX := hF (v.base.obj (Fin.last (k + 2)))
  let π : F.obj (v.base.obj (Fin.last (k + 2))) ⟶ Canon.RelativeNerve.point.{u} := α.app _
  have : InnerFibration π := (quasicategory_iff_of_isTerminal π hT).1 hX
  have : Quasicategory Canon.RelativeNerve.point.{u} :=
    ⟨fun _ _ _ _ _ => ⟨hT.from _, hT.hom_ext _ _⟩⟩
  obtain ⟨l, hl₀, hl₁⟩ := exists_lift_horn_zero_of_isEquivalenceEdge (F := π) pm
    (SSet.yonedaEquiv.symm (v.fibre (Fin.last (k + 2))))
    (hT.hom_ext _ _) (hornInitialEdge k) rfl rfl hpm
  obtain ⟨z, hz₀, hz₁⟩ := Canon.RelativeNerve.exists_lift_mapNat α v σ₀ hA hf hl₀ hl₁
  refine ⟨z, hz₀, ?_⟩
  have hz : z ≫ Canon.RelativeNerve.mapNat α ≫ (pointsIso n).hom = t ≫ (pointsIso n).hom := by
    rw [← Category.assoc, hz₁, Equiv.symm_apply_apply]
  refine Eq.trans ?_ (hz.trans ((Category.assoc _ _ _).trans ?_))
  · exact congrArg (z ≫ ·) rfl
  · rw [(pointsIso n).inv_hom_id, Category.comp_id]

/-- A coCartesian edge of an inner fibration over the nerve of a category which lies over an
identity is an equivalence. -/
theorem IsCoCartesianEdge.isEquivalenceEdge {D : Type u} [Category.{0} D] {X : SSet.{u}}
    {q : X ⟶ nerve D} (hq : InnerFibration q) [Quasicategory X] {e : X _⦋1⦌}
    (he : IsCoCartesianEdge q e) {v : (nerve D) _⦋0⦌} (hv : q.app _ e = (nerve D).σ 0 v) :
    IsEquivalenceEdge_o (Edge.mk' e) := by
  have step : ∀ (f : X _⦋1⦌), IsCoCartesianEdge q f → q.app _ f = (nerve D).σ 0 v →
      ∃ t : X _⦋2⦌, X.δ 2 t = f ∧ X.δ 1 t = X.σ 0 (X.δ 1 f) ∧
        q.app _ (X.δ 0 t) = (nerve D).σ 0 v ∧ IsCoCartesianEdge q (X.δ 0 t) := by
    intro f hf hfv
    have hs : q.app _ (X.σ 0 (X.δ 1 f)) = (nerve D).σ 0 v := by
      rw [σ_naturality_apply, δ_naturality_apply, hfv]
      exact congrArg ((nerve D).σ 0) (δ_comp_σ_succ_apply (i := 0) v)
    obtain ⟨t, h₂, h₁, hτ⟩ := hf.exists_two_simplex (X.σ 0 (X.δ 1 f))
      (δ_comp_σ_succ_apply (i := 0) _) ((nerve D).σ 0 ((nerve D).σ 0 v))
      ((δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _).trans
        ((congrArg ((nerve D).σ 0) (δ_comp_σ_succ_apply (i := 0) v)).trans hfv.symm))
      ((δ_comp_σ_succ_apply (i := 0) _).trans hs.symm)
    refine ⟨t, h₂, h₁, ?_, IsCoCartesianEdge.of_triangle hq t (h₂ ▸ hf)
      (h₁ ▸ isCoCartesianEdge_σ_zero hq _)⟩
    rw [δ_naturality_apply, hτ]
    exact δ_comp_σ_self_apply (i := 0) _
  obtain ⟨t, ht₂, ht₁, hgv, hg⟩ := step e he hv
  obtain ⟨t', ht'₂, ht'₁, -, -⟩ := step _ hg hgv
  have hsrc : X.δ 1 (X.δ 0 t) = X.δ 0 e := by
    rw [← ht₂]
    exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) t).symm
  have htgt : X.δ 0 (X.δ 0 t) = X.δ 1 e := by
    refine Eq.trans ?_ (δ_comp_σ_self_apply (i := 0) (X.δ 1 e))
    rw [← ht₁]
    exact (δ_comp_δ_self_apply (i := (0 : Fin 2)) t)
  have htgt' : X.δ 0 (X.δ 0 t') = X.δ 1 (X.δ 0 t) := by
    refine Eq.trans ?_ (δ_comp_σ_self_apply (i := 0) (X.δ 1 (X.δ 0 t)))
    rw [← ht'₁]
    exact (δ_comp_δ_self_apply (i := (0 : Fin 2)) t')
  have hsrc' : X.δ 1 (X.δ 0 t') = X.δ 0 (X.δ 0 t) := by
    rw [← ht'₂]
    exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) t').symm
  let g : Edge (X.δ 0 e) (X.δ 1 e) := Edge.mk (X.δ 0 t) hsrc htgt
  have hinv : IsInvertibleEdge g :=
    ⟨Edge.mk (X.δ 0 t') (hsrc'.trans htgt) (htgt'.trans hsrc), Edge.mk' e,
      ⟨Edge.CompStruct.mk t' ht'₂ rfl (ht'₁.trans ((congrArg (X.σ 0) hsrc).trans
        (Edge.id_edge _).symm))⟩,
      ⟨Edge.CompStruct.mk t ht₂ rfl (ht₁.trans (Edge.id_edge _).symm)⟩⟩
  have hg' : IsEquivalenceEdge_o (Edge.mk' (X.δ 0 t)) :=
    isEquivalenceEdge_of_edge_eq (e := g) rfl
      ((isInvertibleEdge_iff_isEquivalenceEdge g).1 hinv)
  refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' (X.δ 2 t)) ht₂
    ((Canon.isEquivalenceEdge_triangle t hg').2 ?_)
  exact isEquivalenceEdge_of_edge_eq (e := Edge.id (X.δ 1 e))
    ((Edge.id_edge _).trans ht₁.symm) ⟨Edge.InvStruct.invStructId _⟩

/-- A coCartesian edge has an equivalence as component in the last value. -/
theorem isCocartesianEdge_of_isCoCartesianEdge {e : (Canon.relativeNerve F) _⦋1⦌}
    (he : IsCoCartesianEdge (diagramBase F) e) :
    Canon.RelativeNerve.IsCocartesianEdge e := by
  have := Canon.RelativeNerve.quasicategory_relativeNerve F hF
  obtain ⟨c, c', f, hb⟩ := ComposableArrows.mk₁_surjective e.base
  let p : (Canon.relativeNerve F) _⦋0⦌ := (Canon.relativeNerve F).δ 1 e
  have hp : p.base.obj 0 = c := Functor.congr_obj hb.symm 0 |>.symm ▸ rfl
  let v : (F.obj c) _⦋0⦌ := Canon.RelativeNerve.lastValue p hp
  let h := Canon.RelativeNerve.pushEdge f v
  have hh : (Canon.relativeNerve F).δ 1 h = p :=
    (Canon.RelativeNerve.pull_pushEdge_source f v).trans
      (Canon.RelativeNerve.fibreIncl_toFibre c p (ComposableArrows.ext₀ hp))
  let y : (NDelta.{u} n) _⦋2⦌ := (NDelta.{u} n).σ 1 ((diagramBase F).app _ e)
  have hph : (diagramBase F).app _ h = (diagramBase F).app _ e :=
    (diagramBase_app_eq_iff h e).2 hb.symm
  obtain ⟨t, h₂, h₁, hty⟩ := he.exists_two_simplex h hh y
    (δ_comp_σ_succ_apply (i := 1) _) ((δ_comp_σ_self_apply (i := 1) _).trans hph.symm)
  have hhc : IsCoCartesianEdge (diagramBase F) h :=
    isCoCartesianEdge_of_isCocartesianEdge (Canon.RelativeNerve.isCocartesianEdge_pushEdge f v)
  let w : (NDelta.{u} n) _⦋0⦌ := (NDelta.{u} n).δ 0 ((diagramBase F).app _ e)
  have h₀ : (diagramBase F).app _ ((Canon.relativeNerve F).δ 0 t) =
      (NDelta.{u} n).σ 0 w := by
    rw [δ_naturality_apply, hty]
    exact δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _
  have hd : IsCoCartesianEdge (diagramBase F) ((Canon.relativeNerve F).δ 0 t) :=
    IsCoCartesianEdge.of_triangle (innerFibration_diagramBase hF) t (h₂ ▸ he) (h₁ ▸ hhc)
  have hd' := hd.isEquivalenceEdge (innerFibration_diagramBase hF) h₀
  have hbase : ((Canon.relativeNerve F).δ 0 t).base =
      (Functor.const _).obj (unop (op c')) := by
    refine (congrArg (fun c => c ⋙ (downFunctor.{u} n).op) h₀).trans ?_
    refine (congrArg (fun c : ComposableArrows _ 1 =>
      (c.whiskerLeft (SimplexCategory.δ (0 : Fin 2)).toOrderHom.monotone.functor).whiskerLeft
        (SimplexCategory.σ (0 : Fin 1)).toOrderHom.monotone.functor) hb).trans ?_
    exact ComposableArrows.ext₁ rfl rfl
      (((ComposableArrows.mk₁ f).map_id 1).trans ((Category.id_comp _).symm))
  have hiso : IsIso (t.base.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide))) := by
    have : IsIso (((Canon.relativeNerve F).δ 0 t).base.map
        (homOfLE (Fin.zero_le (1 : Fin 2)))) := by
      rw [hbase]
      exact inferInstanceAs (IsIso (𝟙 c'))
    exact this
  rw [← h₂]
  exact (Canon.RelativeNerve.isCocartesianEdge_triangle_right t
    ((Canon.RelativeNerve.isEquivalenceEdge_iff_isCocartesianEdge _ hbase).1 hd')).2
    (h₁ ▸ Canon.RelativeNerve.isCocartesianEdge_pushEdge f v)

/-- The coCartesian edges of a relative nerve. -/
theorem isCoCartesianEdge_diagramBase_iff (e : (Canon.relativeNerve F) _⦋1⦌) :
    IsCoCartesianEdge (diagramBase F) e ↔ Canon.RelativeNerve.IsCocartesianEdge e :=
  ⟨isCocartesianEdge_of_isCoCartesianEdge, isCoCartesianEdge_of_isCocartesianEdge⟩

/-- The relative nerve of a diagram of quasicategories is a coCartesian fibration over the
base. -/
theorem isCoCartesianFibration_diagramBase :
    IsCoCartesianFibration (diagramBase F) := by
  refine ⟨(innerFibration_diagramBase hF), fun x f hf => ?_⟩
  let f' : ComposableArrows (Canon.MultiSimplex n)ᵒᵖ 1 := f ⋙ (downFunctor.{u} n).op
  obtain ⟨c, c', g, hg⟩ := ComposableArrows.mk₁_surjective f'
  have hx : x.base.obj 0 = c := by
    have h := congrArg (fun a : (NDelta.{u} n) _⦋0⦌ =>
      (show ComposableArrows (Canon.MultiSimplex n)ᵒᵖ 0 from
        a ⋙ (downFunctor.{u} n).op).obj 0) hf
    exact h.symm.trans (Functor.congr_obj hg 0)
  let v : (F.obj c) _⦋0⦌ := Canon.RelativeNerve.lastValue x hx
  refine ⟨Canon.RelativeNerve.pushEdge g v, ?_, ?_,
    isCoCartesianEdge_of_isCocartesianEdge (Canon.RelativeNerve.isCocartesianEdge_pushEdge g v)⟩
  · exact (Canon.RelativeNerve.pull_pushEdge_source g v).trans
      (Canon.RelativeNerve.fibreIncl_toFibre c x (ComposableArrows.ext₀ hx))
  · exact (congrArg (fun a : ComposableArrows _ 1 => a ⋙ (DeltaN.lift.{u} n).op) hg).symm.trans rfl

end InfinityCat
