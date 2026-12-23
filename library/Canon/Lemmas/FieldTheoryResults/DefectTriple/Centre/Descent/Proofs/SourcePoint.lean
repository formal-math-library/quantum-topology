/-
Arrows out of a point of a contractible part of a fibre.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Finality.Fibrewise
import Canon.Bridge.Proofs.InfinityCat.CatLimits.RightFibrationKan
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Descent.Proofs.ArrowsColimit
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.Descent.Proofs.PointParts

/-!
# Arrows out of a point of a contractible part of a fibre

Over each arrow of the base, the arrows of a slice with source in a Kan part of a fibre map to
that part by a fibration.  So for a contractible part those with source at one of its points are
cofinal among them.

## Main results

* `SSet.coneSlice.isCofinal_arrowsTarget_ofSimplex`
* `SSet.coneSlice.exists_ofSimplex_le_pointPart`
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite CoherentNerve
open HomotopicalAlgebra SSet.modelCategoryQuillen
open Canon.coherentNerve (cubeSpace cubePart Chain)

universe w v u

noncomputable section

namespace SSet

/-- A point is a Kan complex, contractible. -/
theorem kanComplex_ofSimplex {M : SSet.{u}} (p : M _⦋0⦌) :
    KanComplex (Subcomplex.ofSimplex p : SSet.{u}) ∧
      IsIso (toPt_o (Subcomplex.ofSimplex p : SSet.{u})) := by
  let c : (Δ[0] : SSet.{u}) ⟶ (Subcomplex.ofSimplex p : SSet.{u}) :=
    Subcomplex.lift (SSet.const p) (by
      rintro m - ⟨x, rfl⟩
      exact (Subcomplex.ofSimplex p).map _ (Subcomplex.mem_ofSimplex_obj p))
  have h : IsIso (toPt_o (Subcomplex.ofSimplex p : SSet.{u})) := by
    refine ⟨c, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    obtain ⟨g, hg⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 x.2
    refine Eq.trans ?_ hg
    show M.map (SimplexCategory.const m.unop ⦋0⦌ 0).op p = _
    rw [Subsingleton.elim (α := m.unop ⟶ ⦋0⦌) g (SimplexCategory.const _ _ 0)]
  have := Canon.kanComplex_point.{u}
  exact ⟨Canon.kanComplex_of_iso (asIso (toPt_o (Subcomplex.ofSimplex p : SSet.{u}))).symm, h⟩

/-- The values on the chains of a point are those at one of them. -/
theorem app_mem_ofSimplex_point {F : SSet.{u}}
    (f : Canon.coherentNerve.cube.{u}.obj ⦋0⦌ ⟶ F) (T₀ : Chain.{u} ⦋0⦌ (op ⦋0⦌))
    {l : SimplexCategoryᵒᵖ} (T : Chain.{u} ⦋0⦌ l) :
    f.app l T ∈ (Subcomplex.ofSimplex (f.app _ T₀)).obj l := by
  have hT : T = (Canon.coherentNerve.cube.obj ⦋0⦌).map
      (SimplexCategory.const l.unop ⦋0⦌ 0).op T₀ := Chain.ext (funext fun k ↦
    Finset.ext fun i ↦ by
      have h : ∀ (s : Finset (Fin 1)), s.Nonempty → i ∈ s := fun s ⟨j, hj⟩ ↦
        Subsingleton.elim (α := Fin 1) j i ▸ hj
      exact ⟨fun _ ↦ h _ (Chain.nonempty _ k), fun _ ↦ h _ (T.nonempty k)⟩)
  subst hT
  exact Set.mem_of_eq_of_mem (NatTrans.naturality_apply f _ T₀)
    ((Subcomplex.ofSimplex _).map _ (Subcomplex.mem_ofSimplex_obj _))

namespace coneSlice

open overVertex (fullSlice)

variable {C : Type w} [Category.{v} C] [SimplicialCategory C]
  {y : (SimplicialNerve C) _⦋0⦌} {Q : (SimplicialNerve C) _⦋0⦌ → Prop}

/-- A vertex of the fibre is in the part over the value of its map. -/
theorem exists_ofSimplex_le_pointPart
    {a : (Δ[0] : SSet.{max w v}) ⟶ ((SimplicialNerve C).fullSubcomplex_o Q : SSet.{max w v})}
    {F : SSet.{max w v}} (η : homSpace (underVertex a) y ⟶ F)
    (s : (fullSlice y Q : SSet.{max w v}) _⦋0⦌)
    (hs : (toPart (fullSlice y Q) le_rfl).app _ s = yonedaEquiv a) :
    ∃ p, Subcomplex.ofSimplex s ≤ pointPart (Q := Q) η p := by
  let π := toPart (fullSlice y Q) le_rfl
  let w₀ : (vertexFibre π a : SSet.{max w v}) _⦋0⦌ := ⟨s, (mem_vertexFibre_iff_app_eq π a s).2 (by
    rw [SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]
    exact hs)⟩
  let c : Canon.coherentNerve.cube.obj ⦋0⦌ ⟶ homSpace (underVertex a) y :=
    (fullFibreCubeIso a).hom.app _ w₀
  let T₀ : Chain.{max w v} ⦋0⦌ (op ⦋0⦌) :=
    { set := fun _ ↦ Finset.univ
      monotone := fun _ _ _ ↦ le_rfl
      card_zero := rfl
      le_of_mem := fun _ a _ b _ ↦ (Subsingleton.elim (α := Fin 1) a b).le }
  refine ⟨(c ≫ η).app _ T₀, (Subcomplex.ofSimplex_le_iff _ _).2
    ⟨⟨c, fun l T ↦ app_mem_ofSimplex_point (c ≫ η) T₀ T⟩, ?_⟩⟩
  · show ((fullFibreCubeIso a).inv.app _ ((fullFibreCubeIso a).hom.app _ w₀)).1 = s
    rw [← NatTrans.comp_app_apply, Iso.hom_inv_id]
    rfl

variable (B : ((ihom (Δ[1] : SSet.{max w v})).obj
    ((SimplicialNerve C).fullSubcomplex_o Q : SSet.{max w v})).Subcomplex)

/-- The targets of the arrows with source at a point of a contractible part are cofinal when those
of the arrows with source in the part are. -/
theorem isCofinal_arrowsTarget_ofSimplex
    {H : (fullSlice y Q : SSet.{max w v}).Subcomplex}
    [Quasicategory (SimplicialNerve C)] [KanComplex (H : SSet.{max w v})]
    [Quasicategory (B : SSet.{max w v})]
    (hHc : Canon.IsWeakEquivalence (toPt_o (H : SSet.{max w v})))
    {W : ((SimplicialNerve C).fullSubcomplex_o Q : SSet.{max w v}) _⦋0⦌}
    (hH : H.ι ≫ toPart (fullSlice y Q) le_rfl = SSet.const W)
    (hB₀ : B.ι ≫ Canon.evalVertex (intervalVertex 0) _ = SSet.const W)
    {s : (fullSlice y Q : SSet.{max w v}) _⦋0⦌} (hs : Subcomplex.ofSimplex s ≤ H)
    (hT : IsCofinal (arrowsTarget H B)) :
    IsCofinal (arrowsTarget (Subcomplex.ofSimplex s) B) := by
  let π := toPart (fullSlice y Q) le_rfl
  let i₀ := intervalVertex.{max w v} 0
  have hπ : IsRightFibration_o π := isRightFibration_toPart_fullSlice
  let p := arrowsPartToBase π i₀ H B
  let v : (sourceArrows (Subcomplex.ofSimplex s) B : SSet.{max w v}) ⟶
      (sourceArrows H B : SSet.{max w v}) :=
    Subcomplex.homOfLE fun m x hx ↦ ⟨hs m hx.1, hx.2⟩
  have hp : IsRightFibration_o p := isRightFibration_arrowsPartToBase hπ hH hB₀
  have hvp : IsRightFibration_o (v ≫ p) := by
    have := (kanComplex_ofSimplex s).1
    have e : v ≫ p = arrowsPartToBase π i₀ (Subcomplex.ofSimplex s) B :=
      (cancel_mono B.ι).1 rfl
    rw [e]
    refine isRightFibration_arrowsPartToBase hπ ?_ hB₀
    rw [← Subcomplex.homOfLE_ι hs, Category.assoc, hH, comp_const]
  have hfib : ∀ bb : (Δ[0] : SSet.{max w v}) ⟶ (B : SSet.{max w v}),
      Canon.IsWeakEquivalence ((vertexFibre p bb).fromPreimage v) := fun bb ↦ by
    let b := yonedaEquiv (bb ≫ B.ι)
    let B₁ : ((ihom (Δ[1] : SSet.{max w v})).obj
        ((SimplicialNerve C).fullSubcomplex_o Q : SSet.{max w v})).Subcomplex :=
      Subcomplex.ofSimplex b
    have hB₁ : B₁.ι = SSet.const b := SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
      obtain ⟨g, hg⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 x.2
      refine hg.symm.trans ?_
      rw [Subsingleton.elim (α := m.unop ⟶ ⦋0⦌) g (SimplexCategory.const _ _ 0)]
      rfl
    have hb0 : (Canon.evalVertex i₀ _).app _ b = W :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hB₀ (op ⦋0⦌)) (yonedaEquiv bb)).trans (by
        show (((SimplicialNerve C).fullSubcomplex_o Q : SSet.{max w v})).map _ W = W
        rw [Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) (SimplexCategory.const _ _ 0) (𝟙 _), op_id,
          Functor.map_id_apply])
    have hev : IsRightFibration_o (arrowsPartEval π i₀ H B₁) :=
      isRightFibration_arrowsPartEval hπ (b := b) (hH.trans (congrArg _ hb0.symm)) hB₁
        (Subcomplex.mem_ofSimplex_obj b)
    have := hev.fibration_of_kanComplex
    have hB₁le : B₁ ≤ B := (Subcomplex.ofSimplex_le_iff _ _).2 (yonedaEquiv bb).2
    let F := vertexFibre p bb
    have hmem : ∀ {m : SimplexCategoryᵒᵖ} (x : (sourceArrows H B : SSet.{max w v}).obj m),
        x ∈ F.obj m ↔ ((ihom _).map π).app m x.1 ∈ B₁.obj m := fun {m} x ↦ by
      refine (mem_vertexFibre_iff_app_eq p bb x).trans ?_
      rw [Subcomplex.mem_ofSimplex_obj_iff]
      refine ⟨fun h ↦ ⟨_, (congrArg Subtype.val h).symm⟩, fun ⟨g, hg⟩ ↦ Subtype.ext ?_⟩
      refine hg.symm.trans ?_
      rw [Subsingleton.elim (α := m.unop ⟶ ⦋0⦌) g (SimplexCategory.const _ _ 0)]
      rfl
    let e : (F : SSet.{max w v}) ≅ (arrowsPart π i₀ H B₁ : SSet.{max w v}) :=
      NatIso.ofComponents (fun m ↦ Equiv.toIso
        { toFun := fun x ↦ ⟨x.1.1, x.1.2.1, (hmem x.1).1 x.2⟩
          invFun := fun x ↦ ⟨⟨x.1, x.2.1, hB₁le m x.2.2⟩, (hmem _).2 x.2.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }) fun _ ↦ rfl
    let q := e.hom ≫ arrowsPartEval π i₀ H B₁
    have : Fibration q := inferInstanceAs (Fibration (_ ≫ _))
    let s' : (H : SSet.{max w v}) _⦋0⦌ := ⟨s, hs _ (Subcomplex.mem_ofSimplex_obj s)⟩
    have hc : Canon.IsWeakEquivalence (SSet.const s' : (Δ[0] : SSet.{max w v}) ⟶ _) := by
      refine (Canon.IsWeakEquivalence.comp_iff_left hHc).1 ?_
      rw [stdSimplex.isTerminalObj₀.hom_ext (SSet.const s' ≫ toPt_o _) (𝟙 _)]
      exact Canon.IsWeakEquivalence.of_isIso _
    have := Canon.kanComplex_point.{max w v}
    have hι : Canon.IsWeakEquivalence ((Subcomplex.ofSimplex s').preimage q).ι :=
      Canon.IsWeakEquivalence.of_isPullback hc (Canon.isPullback_preimage_ofSimplex q s')
    have hiff : ∀ {m : SimplexCategoryᵒᵖ} (x : (F : SSet.{max w v}).obj m),
        x ∈ ((Subcomplex.ofSimplex s').preimage q).obj m ↔
          (Canon.evalVertex i₀ _).app m x.1.1 ∈ (Subcomplex.ofSimplex s).obj m := fun {m} x ↦ by
      show q.app m x ∈ (Subcomplex.ofSimplex s').obj m ↔ _
      rw [Subcomplex.mem_ofSimplex_obj_iff, Subcomplex.mem_ofSimplex_obj_iff]
      exact ⟨fun ⟨g, hg⟩ ↦ ⟨g, congrArg Subtype.val hg⟩, fun ⟨g, hg⟩ ↦ ⟨g, Subtype.ext hg⟩⟩
    let j : (F.preimage v : SSet.{max w v}) ≅
        ((Subcomplex.ofSimplex s').preimage q : SSet.{max w v}) :=
      NatIso.ofComponents (fun m ↦ Equiv.toIso
        { toFun := fun x ↦ ⟨⟨v.app m x.1, x.2⟩, (hiff _).2 x.1.2.1⟩
          invFun := fun x ↦ ⟨⟨x.1.1.1, (hiff x.1).1 x.2, x.1.1.2.2⟩, x.1.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }) fun _ ↦ rfl
    rw [show F.fromPreimage v = j.hom ≫ ((Subcomplex.ofSimplex s').preimage q).ι from rfl]
    exact (Canon.IsWeakEquivalence.of_isIso _).comp hι
  have e : arrowsTarget (Subcomplex.ofSimplex s) B = v ≫ arrowsTarget H B := rfl
  have hv : IsCofinal v :=
    isCofinal_of_baseChange hp v (isWeakEquivalence_baseChange_fibrewise hp v hvp hfib)
  exact e ▸ hv.comp hT

end coneSlice

end SSet
