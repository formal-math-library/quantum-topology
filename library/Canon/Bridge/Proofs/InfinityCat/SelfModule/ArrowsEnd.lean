import Canon.Bridge.Proofs.InfinityCat.LocalizationOverNerve
import Canon.InfinityCat.OperadFibration
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.ModuleUnit.ArrowsEndInner

/-!
# The ends of coCartesian edges over a natural transformation

For a coCartesian fibration `p : X ⟶ N(D)` and a natural transformation `α : F ⟶ G` of functors
`C ⥤ D`, the coCartesian edges of `X` over the components of `α` map to the base change of `p`
along `G` by their ends.  This map is an isofibration: an invertible edge at the end of an
arrow is the end of a square whose edge at the start is invertible too.

## Main results

* `InfinityCat.TransformationArrows.isIsofibration_finish`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed

namespace InfinityCat

namespace TransformationArrows

variable {C D : Type u} [Category.{0} C] [Category.{0} D] {F G : C ⥤ D}
  {X : SSet.{u}} {p : X ⟶ nerve D} {α : F ⟶ G}

/-- **The end is an isofibration.** -/
theorem isIsofibration_finish (hp : IsCoCartesianFibration p) :
    IsIsofibration (finish p α) := by
  have := hp.1
  have hT := isCoCartesianFibration_toBase (α := α) hp
  have hQT := quasicategory (α := α) hp
  have hb := IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback p (nerveMap G)) hp
  have := hb.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  refine ⟨hQT, quasicategory_of_innerFibration (pullback.snd p (nerveMap G)),
    innerFibration_finish hp, fun x y f ⟨I⟩ => ?_⟩
  let v : Fin 2 → (Δ[1] : SSet.{u}) _⦋0⦌ := fun i => stdSimplex.obj₀Equiv.symm i
  -- the arrow, the invertible edge of `C` and the edge at its end
  let a : (Δ[1] : SSet.{u}) ⟶ X := lift (SSet.const x) (𝟙 _) ≫ homotopy p α
  let fC := f.map (pullback.snd p (nerveMap G))
  let fX := f.map (pullback.fst p (nerveMap G))
  have hf : IsInvertibleEdge f := ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  have hfC : IsInvertibleEdge fC := hf.map _
  let γ : (Δ[1] : SSet.{u}) ⟶ nerve C := SSet.yonedaEquiv.symm fC.edge
  let ε : (Δ[1] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm fX.edge
  have hγ₀ : γ.app _ (v 0) = (toBase p α).app _ x := by
    rw [yonedaEquiv_symm_app_zero, fC.src_eq, ← NatTrans.comp_app_apply, finish_snd]
  have ha : a ≫ p = lift (SSet.const (v 0)) (𝟙 Δ[1]) ≫ γ ▷ Δ[1] ≫ nerveHomotopy α := by
    rw [Category.assoc, homotopy_comp, lift_whiskerRight_assoc, lift_whiskerRight_assoc,
      SSet.const_comp, SSet.const_comp, hγ₀]
  have ha₀ : p.app _ (a.app _ (v 0)) = (nerveMap F).app _ ((toBase p α).app _ x) := by
    rw [← hγ₀, ← NatTrans.comp_app_apply, ha, ← ι₀_nerveHomotopy α]
    rfl
  -- an invertible edge at the start
  obtain ⟨e₀, he₀, he₀p, he₀c⟩ := hp.2 (a.app _ (v 0)) ((nerveMap F).app _ fC.edge)
    (by rw [← δ_naturality_apply, fC.src_eq, ← NatTrans.comp_app_apply (finish p α), finish_snd,
      ha₀])
  let ε' : (Δ[1] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm e₀
  have he₀i : X.IsInvertibleEdge e₀ := by
    have h := IsCoCartesianEdge.isInvertibleEdge_of_isInvertibleEdge (p := p)
      (e := Edge.mk' e₀) he₀c (isInvertibleEdge_of_edge_eq (f := fC.map (nerveMap F)) he₀p.symm
        (hfC.map (nerveMap F)))
    exact h.nonempty_invStruct
  have hend : ∀ i : Fin 2, γ ≫ ![ι₀, ι₁] i = lift γ (SSet.const (v i)) := fun i =>
    CartesianMonoidalCategory.hom_ext _ _ (by fin_cases i <;> simp)
      (by fin_cases i <;> simp [v])
  have hε' : ε' ≫ p = lift (𝟙 Δ[1]) (SSet.const (v 0)) ≫ γ ▷ Δ[1] ≫ nerveHomotopy α := by
    rw [SSet.yonedaEquiv_symm_comp, he₀p, ← SSet.yonedaEquiv_symm_comp,
      lift_whiskerRight_assoc, Category.id_comp]
    exact (congrArg (γ ≫ ·) (ι₀_nerveHomotopy α).symm).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ nerveHomotopy α) (hend 0)))
  have hε : ε ≫ p = lift (𝟙 Δ[1]) (SSet.const (v 1)) ≫ γ ▷ Δ[1] ≫ nerveHomotopy α := by
    rw [SSet.yonedaEquiv_symm_comp, show p.app _ fX.edge = (nerveMap G).app _ fC.edge from
        congrArg (fun ψ : pullback p (nerveMap G) ⟶ nerve D => ψ.app _ f.edge) pullback.condition,
      ← SSet.yonedaEquiv_symm_comp, lift_whiskerRight_assoc, Category.id_comp]
    exact (congrArg (γ ≫ ·) (ι₁_nerveHomotopy α).symm).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ nerveHomotopy α) (hend 1)))
  obtain ⟨l, hlp, hla, hlε', hlε⟩ := exists_lift_arrow_square (q := p) a
    (γ ▷ Δ[1] ≫ nerveHomotopy α) ε' ε ha
    (by rw [yonedaEquiv_symm_app_zero]; exact he₀)
    (by
      rw [yonedaEquiv_symm_app_zero, fX.src_eq, ← NatTrans.comp_app_apply, finish_fst,
        ← ι₁_homotopy]
      simp only [a, NatTrans.comp_app_apply]
      exact congrArg (fun z => ((homotopy p α).app _) z) (Prod.ext
        (by change x = (SSet.const x : (Δ[1] : SSet.{u}) ⟶ _).app _ _; simp)
        (by
          change (ι₁ ≫ snd (TransformationArrows p α) Δ[1]).app _ x =
            (𝟙 (Δ[1] : SSet.{u}) : _ ⟶ _).app _ _
          rw [ι₁_snd]; simp; rfl)))
    hε' hε (by rw [Equiv.apply_symm_apply]; exact he₀i)
  -- its edge at the second vertex is coCartesian
  have hfX : X.IsInvertibleEdge fX.edge :=
    ⟨(I.map (pullback.fst p (nerveMap G))).ofEq rfl⟩
  have hc : ∀ k : (Δ[1] : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ l)) := by
    intro k
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
    fin_cases i
    · exact hla.symm ▸ isCoCartesianEdge_homotopy p α x
    · let l' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X := lift (snd _ _) (fst _ _) ≫ l
      have key := isCoCartesianEdge_app_end hp.1 l' (SSet.yonedaEquiv (𝟙 _)) ?_ ?_
      · rw [← SSet.yonedaEquiv_comp, Category.id_comp] at key
        refine cast (congrArg (fun z => IsCoCartesianEdge p (SSet.yonedaEquiv z)) ?_) key
        rw [← Category.assoc, comp_lift, ι₁_snd, ι₁_fst]
        rfl
      · rw [← SSet.yonedaEquiv_comp, Category.id_comp, ← Category.assoc, comp_lift, ι₀_snd,
          ι₀_fst]
        exact hla.symm ▸ isCoCartesianEdge_homotopy p α x
      · intro k
        obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
        rw [show lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 Δ[1]) ≫ l' =
            lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ l by
          rw [← Category.assoc, comp_lift, lift_snd, lift_fst]]
        fin_cases j
        · refine hlε'.symm ▸ ?_
          rw [Equiv.apply_symm_apply]
          exact he₀c
        · refine hlε.symm ▸ ?_
          rw [Equiv.apply_symm_apply]
          exact isCoCartesianEdge_of_isInvertibleEdge hp.1 fX hfX
  -- the edge of arrows
  let k := mk l γ hlp hc
  have hk₀ : SSet.const (v 0) ≫ k = (SSet.const x : (Δ[1] : SSet.{u}) ⟶ _) := by
    refine hom_ext ?_ ?_
    · have e : ∀ {Y : SSet.{u}} (y : Y _⦋0⦌), (SSet.const y : (Δ[1] : SSet.{u}) ⟶ Y) ▷ Δ[1] =
          snd _ _ ≫ lift (SSet.const y) (𝟙 Δ[1]) := fun y =>
        CartesianMonoidalCategory.hom_ext _ _ (by simp [SSet.comp_const])
          (by simp)
      rw [comp_whiskerRight_assoc, mk_homotopy, e, Category.assoc, hla, e, Category.assoc]
    · rw [Category.assoc, mk_toBase, SSet.const_comp, SSet.const_comp, hγ₀]
  have hsrc : (TransformationArrows p α).δ 1 (SSet.yonedaEquiv k) = x := by
    refine (yonedaEquiv_symm_app_zero (SSet.yonedaEquiv k)).symm.trans ?_
    rw [Equiv.symm_apply_apply]
    have := congrArg (fun ψ => ψ.app _ (v 0)) hk₀
    simp only [NatTrans.comp_app_apply] at this
    refine Eq.trans ?_ (this.trans (by simp))
    exact congrArg (k.app _) (by simp [v])
  let e : Edge x ((TransformationArrows p α).δ 0 (SSet.yonedaEquiv k)) :=
    Edge.mk (SSet.yonedaEquiv k) hsrc rfl
  have heB : (toBase p α).app _ (SSet.yonedaEquiv k) = fC.edge := by
    rw [← SSet.yonedaEquiv_comp, mk_toBase, Equiv.apply_symm_apply]
  have hec : IsCoCartesianEdge (toBase p α) e.edge := by
    rw [isCoCartesianEdge_toBase_iff hp]
    show IsCoCartesianEdge p ((arrow p α ≫ arrowEnd X 0).app _ (SSet.yonedaEquiv k))
    rw [← SSet.yonedaEquiv_comp, ← ι₀_homotopy,
      ← ι₀_comp_assoc, mk_homotopy, show ι₀ ≫ l = ε' from hlε', Equiv.apply_symm_apply]
    exact he₀c
  have hei : IsInvertibleEdge e :=
    IsCoCartesianEdge.isInvertibleEdge_of_isInvertibleEdge hec
      (isInvertibleEdge_of_edge_eq heB.symm hfC)
  refine ⟨_, e, hei.nonempty_invStruct, ?_⟩
  rw [show e.edge = SSet.yonedaEquiv k from rfl, ← SSet.yonedaEquiv_comp]
  refine (Equiv.eq_symm_apply _).1 (pullback.hom_ext ?_ ?_)
  · rw [Category.assoc, finish_fst, ← ι₁_homotopy, ← ι₁_comp_assoc, mk_homotopy,
      SSet.yonedaEquiv_symm_comp]
    exact hlε
  · rw [Category.assoc, finish_snd, mk_toBase, SSet.yonedaEquiv_symm_comp]
    rfl

end TransformationArrows

end InfinityCat
