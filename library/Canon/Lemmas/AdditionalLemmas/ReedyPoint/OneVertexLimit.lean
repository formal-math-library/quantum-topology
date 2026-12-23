import Canon.Lemmas.InfinityCat.Descent.RightLimit
import Canon.Lemmas.InfinityCat.EdgeColimit
import Canon.Lemmas.InfinityCat.Limits.DiscreteLimit
import Canon.Lemmas.InfinityCat.Monadicity.OppositeCones

/-!
# Limits of diagrams with one vertex

A diagram with one vertex in a quasi-category has a limit, and the leg of its limit cone is
invertible.

## Main results

* `AdditionalLemmas.ReedyPoint.exists_isLimitCone_of_isTerminal`
* `AdditionalLemmas.ReedyPoint.isIso_homMk_of_isLimitCone`
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed
open SSet.Truncated.HomotopyCategory (homMk homMk_id homMk_comp_homMk)

namespace AdditionalLemmas.ReedyPoint

open SSet InfinityCat
open InfinityCat.DiscreteDiagram (sset)

variable {C : SSet.{u}} {K : SSet.{u}}

/-- A map out of a one-point simplicial set is constant. -/
theorem exists_eq_const (hK : IsTerminal K) (p : K ⟶ C) : ∃ y : C _⦋0⦌, p = SSet.const y := by
  let i : K ≅ Δ[0] := hK.uniqueUpToIso stdSimplex.isTerminalObj₀
  refine ⟨SSet.yonedaEquiv (i.inv ≫ p), ?_⟩
  rw [← cancel_epi i.inv, comp_const, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

variable [C.Quasicategory] {p : K ⟶ C}

/-- A diagram with one vertex has a limit. -/
theorem exists_isLimitCone_of_isTerminal (hK : IsTerminal K) (p : K ⟶ C) :
    ∃ c : (coneSpace p) _⦋0⦌, IsLimitCone c := by
  have : Quasicategory C.op := SSet.JoyalHorn.quasicategory_op
  have hK' : IsTerminal K.op := IsTerminal.isTerminalObj opFunctor K hK
  let e : K.op ≅ Δ[0] := hK'.uniqueUpToIso stdSimplex.isTerminalObj₀
  obtain ⟨y, hy⟩ := exists_eq_const hK' (opFunctor.map p)
  obtain ⟨c', hl, ha⟩ := exists_coconeCylinder_eq (p := opFunctor.map p) (SSet.const y) y
    ((comp_const _ _).trans hy.symm) (comp_const _ _)
  obtain ⟨c, hc⟩ := exists_cone_coneOpIso p c'
  refine ⟨c, (isLimitCone_iff_isColimitCocone_coneOpIso K p c).2 ?_⟩
  rw [hc]
  refine IsColimitCocone.sset ?_
  rw [hl, ha]
  have h := (isColimitCocone_const_stdSimplex_zero (X := C.op) y).iso_comp e
  rwa [comp_const] at h

/-- The edge from the apex of a cone to the value of its diagram at a vertex. -/
noncomputable def leg (c : (coneSpace p) _⦋0⦌) (k : K _⦋0⦌) : C _⦋1⦌ :=
  SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ coneCylinder c)

/-- An edge of the cone space carries the legs of its target to those of its source. -/
theorem homMk_comp_homMk_of_edge {c c' : (coneSpace p) _⦋0⦌} (ε : Edge c c') (k : K _⦋0⦌)
    {x x' y : C _⦋0⦌} (t : Edge x x')
    (ht : t.edge = (pullback.snd _ _ : coneSpace p ⟶ C).app _ ε.edge) (f : Edge x y)
    (hf : f.edge = leg c k) (f' : Edge x' y) (hf' : f'.edge = leg c' k) :
    homMk t.toTruncated ≫ homMk f'.toTruncated = homMk f.toTruncated := by
  have hx : coneApex c = x := by
    rw [← t.src_eq, ht, ← δ_naturality_apply, ε.src_eq]
    rfl
  have hx' : coneApex c' = x' := by
    rw [← t.tgt_eq, ht, ← δ_naturality_apply, ε.tgt_eq]
    rfl
  obtain ⟨u, hu, h⟩ := constCls_comp_cls_eq_of_edge hx hx' ε
  obtain ⟨σ, s₂, s₀, s₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 h
  obtain ⟨τ⟩ := MapEdge.nonempty_compStruct_component (a₀ := ι₀_constEdge u)
    (a₁ := ι₁_constEdge u) (b₀ := (ι₀_coneCylinder c').trans (congrArg SSet.const hx'))
    (b₁ := ι₁_coneCylinder c') (c₀ := (ι₀_coneCylinder c).trans (congrArg SSet.const hx))
    (c₁ := ι₁_coneCylinder c) s₂ s₀ s₁ k
  refine homMk_comp_homMk (Edge.CompStruct.mk (e₀₁ := t) (e₁₂ := f') (e₀₂ := f) τ.simplex
    (τ.d₂.trans ?_) (τ.d₀.trans hf'.symm) (τ.d₁.trans hf.symm)).toTruncated
  refine Eq.trans ?_ (hu.symm.trans ht.symm)
  refine (congrArg SSet.yonedaEquiv ?_).trans (Equiv.apply_symm_apply SSet.yonedaEquiv u.edge)
  rw [constEdge, ← Category.assoc, lift_snd, Category.id_comp]

/-- A one-point discrete simplicial set is terminal. -/
noncomputable def isTerminalSset : IsTerminal (sset PUnit.{u + 1}) :=
  IsTerminal.ofUniqueHom (fun _ => { app _ := ↾fun _ => PUnit.unit, naturality _ _ _ := rfl })
    fun _ _ => rfl

/-- The leg of a limit cone over a diagram with one vertex is invertible. -/
theorem isIso_homMk_of_isLimitCone (hK : IsTerminal K) {c : (coneSpace p) _⦋0⦌} (hc : IsLimitCone c)
    (k : K _⦋0⦌) {x y : C _⦋0⦌} (f : Edge x y) (hf : f.edge = leg c k) :
    IsIso (homMk f.toTruncated) := by
  have hx : coneApex c = x := by
    rw [← f.src_eq, hf]
    exact ((MapEdge.component (coneCylinder c) (ι₀_coneCylinder c) (ι₁_coneCylinder c)
      k).src_eq.trans (SSet.const_app_vertex _ _)).symm
  have hy : p.app _ k = y := by
    rw [← f.tgt_eq, hf]
    exact (MapEdge.component (coneCylinder c) (ι₀_coneCylinder c) (ι₁_coneCylinder c) k).tgt_eq.symm
  let i : sset PUnit.{u + 1} ≅ K := isTerminalSset.uniqueUpToIso hK
  have hi : ∀ s, i.hom.app (op ⦋0⦌) s = k := fun s => by
    have := congrArg (fun φ : Δ[0] ⟶ K => SSet.yonedaEquiv φ) (hK.hom_ext
      (SSet.const (i.hom.app (op ⦋0⦌) s)) (SSet.const k))
    simpa only [yonedaEquiv_const] using this
  have h₀ : ι₀ ≫ i.hom ▷ Δ[1] ≫ coneCylinder c = SSet.const x := by
    rw [ι₀_comp_assoc, ι₀_coneCylinder, comp_const, hx]
  have h₁ : ι₁ ≫ i.hom ▷ Δ[1] ≫ coneCylinder c = DiscreteDiagram.hom fun _ => y := by
    rw [ι₁_comp_assoc, ι₁_coneCylinder]
    refine DiscreteDiagram.hom_ext fun s => ?_
    rw [DiscreteDiagram.hom_app_zero, ← hy, ← hi s]
    rfl
  have hh : IsFinalCone (i.hom ▷ Δ[1] ≫ coneCylinder c) x :=
    hx ▸ ((isLimitCone_iff_isFinalCone c).1 hc).precomp_iso i
  have hp := DiscreteDiagram.isHomotopyProduct_of_isFinalCone (h₀ := h₀) (h₁ := h₁)
    (e := fun _ => f) (fun s => by
      refine Eq.trans ?_ hf.symm
      refine congrArg SSet.yonedaEquiv ?_
      rw [lift_whiskerRight_assoc, const_comp, hi s]) hh
  obtain ⟨v, hv⟩ := (hp y).2 fun _ => 𝟙 _
  refine ⟨v, (hp x).1 (funext fun s => ?_), congrFun hv PUnit.unit⟩
  change (_ ≫ v) ≫ _ = 𝟙 _ ≫ _
  rw [Category.assoc, show v ≫ _ = _ from congrFun hv PUnit.unit, Category.comp_id,
    Category.id_comp]

end AdditionalLemmas.ReedyPoint
