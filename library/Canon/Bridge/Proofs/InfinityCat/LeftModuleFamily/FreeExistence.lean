import Canon.Bridge.Proofs.InfinityCat.LeftModuleFamily.FreeUniversal
import Canon.Lemmas.InfinityCat.LinearAdjoint.ActionSpan
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.HoEquivalence

/-!
# Free left modules over every set

If every object over the set without points has a free arrow to the underlying object of a left
module, so has every object over `{1, …, n}`, over a degenerate edge of the fibre product of the
bases: Segal's condition for left modules gives a module with the objects of `q` of the object and
with the free module as transport to the set without points, and that of the module gives the
arrow, whose freeness is detected there (Lurie, *Higher algebra*, Definition 4.5.1.3 and
Corollary 4.2.4.8).

## Main results

* `InfinityCat.leftModuleFamily.exists_free`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)
open InfinityCat.LocalizationExistence (pairEdge)

namespace InfinityCat

/-- Isomorphisms send no point to the marked one. -/
theorem MarkedFin.avoidsMarked.of_isIso {x y : MarkedFin.{u} Unit} (f : x ⟶ y) [IsIso f] :
    MarkedFin.avoidsMarked f := by
  have h : MarkedFin.avoidsMarked (𝟙 x) := fun i => by
    change MarkedPos.elem i ≠ _
    exact nofun
  simpa using MorphismProperty.RespectsIso.postcomp MarkedFin.avoidsMarked f _ h

/-- Adding steps to a map that sends no point to the marked one gives such a map. -/
theorem MarkedFin.avoidsMarked.addSteps {x y : MarkedFin.{u} Unit} {f : x ⟶ y}
    (hf : MarkedFin.avoidsMarked f) (X : (DeltaN.{u} 1)ᵒᵖ) :
    MarkedFin.avoidsMarked
      ((MarkedFin.addSteps.{u} ()).map ((f, 𝟙 X) : (x, X) ⟶ (y, X))) := by
  intro i
  induction i using Fin.addCases with
  | left j =>
    change MarkedPos.sumMap () f (MarkedFin.cut.{u}.map (𝟙 X)) (Fin.castAdd _ j) ≠ _
    rw [MarkedPos.sumMap, Fin.addCases_left]
    rcases hj : f j with _ | ⟨⟩ | k
    · exact nofun
    · exact absurd hj (hf j)
    · exact nofun
  | right j =>
    change MarkedPos.sumMap () f (MarkedFin.cut.{u}.map (𝟙 X)) (Fin.natAdd _ j) ≠ _
    rw [MarkedPos.sumMap, Fin.addCases_right, MarkedFin.cut.map_id]
    change ((MarkedPos.elem j).relabel fun _ => some ()).mapElem _ ≠ _
    exact nofun

/-- On the fibres of the two maps to finite sets with a marked point, a pair of maps to the bases
is the map to the fibre product of the bases. -/
theorem fibreMapOver_fibreIso_inv {V T : SSet.{u}} {q : V ⟶ NFin.{u}}
    {t : T ⟶ NMarked.{u} Unit} {v : T ⟶ V} (hv : v ≫ q = t ≫ NMarked.collapse)
    (p : (NMarked.{u} Unit) _⦋0⦌) :
    fibreMapOver NMarked.collapse v hv p ≫
        (fibreIsoOfIsPullback (IsPullback.of_hasPullback q NMarked.collapse.{u}) p).inv ≫
          (fibre (pullback.snd q NMarked.collapse) p).ι =
      (fibre t p).ι ≫ pullback.lift v t hv := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, fibreIsoOfIsPullback_inv_ι, fibreMapOver,
      Subcomplex.lift_ι, Category.assoc, pullback.lift_fst]
  · rw [Category.assoc, Category.assoc, fibre_ι_comp, comp_const, comp_const, Category.assoc,
      pullback.lift_snd, fibre_ι_comp]

namespace leftModuleFamily

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {A : (algebraObjects (associativeMonoidal q)) _⦋0⦌} {U : leftModuleFamily q s r A ⟶ M}

/-- The value at `[1]` of a morphism that forgets all points sends none to the marked one. -/
theorem avoidsMarked_value (h : IsCommutativeModule q s r)
    {x y : (leftModuleFamily q s r A : SSet.{u}) _⦋0⦌} (f : Edge x y) {n : ℕ}
    (hf : (toBase q s r A).app _ f.edge = (NMarked.forgetEdge Unit n).edge) :
    MarkedFin.avoidsMarked ((h.toPairsHo ⋙ pairsIndex q).map (HomotopyCategory.homMk
      ((pairEdge (Edge.id (NDelta.pt fun _ => ⦋1⦌)) f).map (value q s r A)).toTruncated)) := by
  let X : (DeltaN.{u} 1)ᵒᵖ := op (DeltaN.of fun _ : Fin 1 => ⦋1⦌)
  let g : MarkedFin.of.{u} (ι := Unit) n ⟶ MarkedFin.of 0 := fun _ => MarkedPos.base
  refine h.map_homMk_mem MarkedFin.avoidsMarked _
    (MarkedFin.avoidsMarked.addSteps (f := g) (fun _ => nofun) X) ?_
  change ((value q s r A) ≫ s).app (op ⦋1⦌)
    ((NDelta.{u} 1).σ 0 (NDelta.pt fun _ => ⦋1⦌), f.edge) = _
  refine (congrArg (fun φ : NDelta.{u} 1 ⊗ leftModuleFamily q s r A ⟶ NMarked.{u} Unit =>
    φ.app (op ⦋1⦌) ((NDelta.{u} 1).σ 0 (NDelta.pt fun _ => ⦋1⦌), f.edge)) (value_comp A)).trans ?_
  change (MonoidalClosed.uncurry (NMarked.addSteps.{u} ())).app (op ⦋1⦌)
    ((NDelta.{u} 1).σ 0 (NDelta.pt fun _ => ⦋1⦌), (toBase q s r A).app _ f.edge) = _
  rw [hf, uncurry_addSteps]
  refine ComposableArrows.ext₁ rfl rfl ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- A left module over `{1, …, n}` with given objects of `q` and given transport to the set
without points. -/
theorem exists_module_of_forget (h : IsCommutativeModule q s r) {n : ℕ}
    (y : (fibre s (NMarked.pt n) : SSet.{u}) _⦋0⦌)
    (x₁ : (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) _⦋0⦌) :
    ∃ (x : (fibre (toBase q s r A) (NMarked.pt n) : SSet.{u}) _⦋0⦌)
      (x₀ : (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) _⦋0⦌) (f : Edge x.1 x₀.1)
      (u : Edge x₁ x₀),
      IsCoCartesianEdge (toBase q s r A) f.edge ∧
        (toBase q s r A).app _ f.edge = (NMarked.forgetEdge Unit n).edge ∧ IsInvertibleEdge u ∧
          (toAlgebra q s r A).app _ x.1 = r.app _ y.1 := by
  have h' := isCommutativeModule A h
  have hs' := h'.isCoCartesianFibration
  have := hs'.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory A h
  have := h.isIsofibration.2.1
  have := quasicategory_fibre (toBase q s r A) (NMarked.pt n)
  have := quasicategory_fibre (toBase q s r A) (NMarked.pt 0)
  have := h.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := quasicategory_fibre q (NMarked.collapse.app _ (NMarked.pt.{u} (ι := Unit) n))
  have := quasicategory_tensorObj
    (fibre q (NMarked.collapse.app _ (NMarked.pt.{u} (ι := Unit) n)) : SSet.{u})
    (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u})
  obtain ⟨F, ⟨η, ⟨hη, hηc⟩, η₀, η₁⟩, hE⟩ := h'.segal n
  let R := fibreMapOver NMarked.collapse (toAlgebra q s r A) h'.comp_eq (NMarked.pt n)
  let c := (fibreMapOver NMarked.collapse r h.comp_eq (NMarked.pt n)).app _ y
  let E := lift R F
  let o : ((fibre q (NMarked.collapse.app _ (NMarked.pt.{u} (ι := Unit) n)) : SSet.{u}) ⊗
      (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u})) _⦋0⦌ := (c, x₁)
  obtain ⟨k, ⟨i⟩⟩ := (isEquivalence_hoFunctor_map hE).essSurj.mem_essImage
    (HomotopyCategory.mk o)
  obtain ⟨x', rfl⟩ := k.mk_surjective
  obtain ⟨g, hg⟩ := exists_isInvertibleEdge_of_iso (a := E.app _ x') (b := o) i
  let β : Edge (R.app _ x') c := g.map (fst _ _)
  let γ : Edge (F.app _ x') x₁ := g.map (snd _ _)
  let I := fibreIsoOfIsPullback (IsPullback.of_hasPullback q NMarked.collapse.{u})
    (NMarked.pt.{u} (ι := Unit) n)
  let π := pullback.snd q (NMarked.collapse.{u} (ι := Unit))
  let L := pullback.lift (toAlgebra q s r A) (toBase q s r A) h'.comp_eq
  let fB : Edge (L.app _ x'.1) ((pullback.lift r s h.comp_eq).app _ y.1) :=
    ((β.map I.inv).map (fibre π (NMarked.pt n)).ι).ofEq
      (congrArg (fun φ => φ.app _ x') (fibreMapOver_fibreIso_inv h'.comp_eq (NMarked.pt n)))
      (congrArg (fun φ => φ.app _ y) (fibreMapOver_fibreIso_inv h.comp_eq (NMarked.pt n)))
  have hfB : IsInvertibleEdge fB :=
    isInvertibleEdge_of_edge_eq (f := (β.map I.inv).map (fibre π (NMarked.pt n)).ι) rfl
      (((hg.map (fst _ _)).map I.inv).map _)
  obtain ⟨z, e, he, heL⟩ :=
    (isIsofibration_toProduct A h).2.2.2 _ _ fB hfB.nonempty_invStruct
  have hed : (toBase q s r A).app _ e.edge = (NMarked.{u} Unit).σ 0 (NMarked.pt n) :=
    ((congrArg (fun φ => φ.app _ e.edge) (pullback.lift_snd _ _ h'.comp_eq)).symm.trans
      (congrArg (π.app _) heL)).trans
        (app_fibre_edge (D := MarkedFin.{u} Unit) π (NMarked.pt n) (β.map I.inv).edge)
  have hz : (toBase q s r A).app _ z = NMarked.pt n := by
    rw [← e.tgt_eq]
    refine (δ_naturality_apply (toBase q s r A) 0 e.edge).trans ?_
    rw [hed]
    exact δ_comp_σ_self'_apply (i := (0 : Fin 1)) rfl _
  let x : (fibre (toBase q s r A) (NMarked.pt n) : SSet.{u}) _⦋0⦌ :=
    ⟨z, (vertex_mem_fibre_iff _ _ _).2 hz⟩
  let e' : Edge x' x := Edge.mk ⟨e.edge, mem_fibre_of_app_eq (SimplexCategory.σ 0) hed⟩
    (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
  have he' : IsInvertibleEdge e' := by
    obtain ⟨J⟩ := he
    exact isInvertibleEdge_fibre_of_map hs' e' ((isInvertibleEdge_iff_edge _).1
      (⟨J.inv, J.inv, ⟨J.homInvId⟩, ⟨J.invHomId⟩⟩ : IsInvertibleEdge e))
  have := (isInvertibleEdge_iff_isIso_class γ).1 (hg.map _)
  have := (isInvertibleEdge_iff_isIso_class (e'.map F)).1 (he'.map _)
  obtain ⟨u, hu⟩ := TwoCells.exists_homMk_eq
    (inv (HomotopyCategory.homMk (V := (truncation 2).obj
        (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u})) γ.toTruncated) ≫
      HomotopyCategory.homMk (V := (truncation 2).obj
        (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u})) (e'.map F).toTruncated)
  refine ⟨x, F.app _ x, MapEdge.component η η₀ η₁ x, u, hηc x, app_component_forgetEdge hη x,
    (isInvertibleEdge_iff_isIso_class u).2 (by rw [hu]; infer_instance), ?_⟩
  have hL : L.app _ z = (pullback.lift r s h.comp_eq).app _ y.1 := by
    rw [← e.tgt_eq]
    refine (δ_naturality_apply L 0 e.edge).trans ?_
    rw [heL]
    exact fB.tgt_eq
  exact (congrArg (fun φ => φ.app _ z) (pullback.lift_fst _ _ h'.comp_eq)).symm.trans
    ((congrArg ((pullback.fst q NMarked.collapse).app _) hL).trans
      (congrArg (fun φ => φ.app _ y.1) (pullback.lift_fst _ _ h.comp_eq)))

variable (h : IsCommutativeModule q s r) (hU : IsUnderlyingFunctor q s r A U)
  {H : leftModuleFamily q s r A ⊗ Δ[1] ⟶ M} (hs : H ≫ s = fst _ _ ≫ toBase q s r A)
  (h₀ : ι₀ ≫ H = valueAtZero q s r A)
  (hc : ∀ x : (leftModuleFamily q s r A : SSet.{u}) _⦋0⦌,
    IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)))
  (h₁ : ι₁ ≫ H = U)
  (hz : ∀ y : (fibre s (NMarked.pt 0) : SSet.{u}) _⦋0⦌,
    ∃ (x : (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) _⦋0⦌)
      (a : Edge y ((fibreMap U hU.comp_base (NMarked.pt 0)).app _ x)),
      IsUniversalArrow (fibreMap U hU.comp_base (NMarked.pt 0)) a ∧
        IsFreeSpan (pairsIndex q) h.toPairsHo (spanLast H h₀ h₁ x.1) (spanFirst H h₀ h₁ x.1)
          (HomotopyCategory.homMk (a.map (fibre s (NMarked.pt 0)).ι).toTruncated))

include hs hc hz in
/-- **Free left modules exist over every set**, by an arrow over a degenerate edge of the fibre
product of the bases. -/
theorem exists_free {n : ℕ} (y : (fibre s (NMarked.pt n) : SSet.{u}) _⦋0⦌) :
    ∃ (x : (fibre (toBase q s r A) (NMarked.pt n) : SSet.{u}) _⦋0⦌)
      (a : Edge y ((fibreMap U hU.comp_base (NMarked.pt n)).app _ x)),
      (pullback.lift r s h.comp_eq).app _ a.edge.1 =
          (pullback q (NMarked.collapse.{u} (ι := Unit))).σ 0
            ((pullback.lift r s h.comp_eq).app _ y.1) ∧
        IsIso (h.toPairsHo.map
          (HomotopyCategory.homMk (a.map (fibre s (NMarked.pt n)).ι).toTruncated)) ∧
        IsFreeSpan (pairsIndex q) h.toPairsHo (spanLast H h₀ h₁ x.1) (spanFirst H h₀ h₁ x.1)
          (HomotopyCategory.homMk (a.map (fibre s (NMarked.pt n)).ι).toTruncated) := by
  have := h.quasicategory
  have hsc := h.isCoCartesianFibration
  have h' := isCommutativeModule A h
  have := h'.isCoCartesianFibration.1
  have := quasicategory A h
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  let P := h.toPairsHo ⋙ pairsIndex q
  let L := pullback.lift r s h.comp_eq
  let ι₀' := (fibre s (NMarked.pt.{u} (ι := Unit) 0)).ι
  obtain ⟨y₀, e, he, hes⟩ := h.exists_forgetEdge y
  obtain ⟨x₁, a₁, -, hf₁⟩ := hz y₀
  obtain ⟨x, x₀, f, u, hf, hfs, hu, hxy⟩ := exists_module_of_forget h y x₁
  -- the free arrow at the transport
  let uT : Edge x₁.1 x₀.1 := u.map (fibre (toBase q s r A) (NMarked.pt 0)).ι
  have huT : IsCoCartesianEdge (toBase q s r A) uT.edge :=
    isCoCartesianEdge_of_isInvertibleEdge h'.isCoCartesianFibration.1 uT
      ((isInvertibleEdge_iff_edge _).1 (hu.map _))
  let φ₁ : HomotopyCategory.mk (V := (truncation 2).obj M) y₀.1 ⟶
      HomotopyCategory.mk (U.app _ x₁.1) := HomotopyCategory.homMk (a₁.map ι₀').toTruncated
  replace hf₁ : IsFreeSpan (pairsIndex q) h.toPairsHo (spanLast H h₀ h₁ x₁.1)
    (spanFirst H h₀ h₁ x₁.1) φ₁ := hf₁
  let φ₀ : HomotopyCategory.mk (V := (truncation 2).obj M) y₀.1 ⟶
      HomotopyCategory.mk (U.app _ x₀.1) := φ₁ ≫ HomotopyCategory.homMk (uT.map U).toTruncated
  have hy₀ := h.pairsIndex_obj_fibre y₀
  have hx₀ := h.pairsIndex_obj_fibre ((fibreMap U hU.comp_base (NMarked.pt 0)).app _ x₀)
  obtain ⟨a₀, ha₀⟩ := h.exists_fibre_edge_zero
    (b := (fibreMap U hU.comp_base (NMarked.pt 0)).app _ x₀) φ₀
  have : IsIso (h.toPairsHo.map φ₀) := ha₀ ▸ h.isIso_toPairsHo_fibre_zero a₀
  have : IsIso (P.map φ₀) := Functor.map_isIso (pairsIndex q) (h.toPairsHo.map φ₀)
  have hfree₀ : IsFreeSpan (pairsIndex q) h.toPairsHo (spanLast H h₀ h₁ x₀.1)
      (spanFirst H h₀ h₁ x₀.1) φ₀ :=
    hf₁.transport (fun x _ f => h.exists_cocartesian_homotopy x f)
      (fun φ' hφ' => h.map_cocartesian_homotopy _ φ' hφ')
      (isStronglyCocartesian_map_of_isIso P (𝟙 _))
      (isStronglyCocartesian_value h uT huT)
      (h.isStronglyCocartesian_homMk (uT.map U) (hU.isCoCartesianEdge_map h _ huT))
      (spanLast_square h h₀ h₁ uT) (spanFirst_square h h₀ h₁ uT) (Category.id_comp _)
  -- the arrow over the set
  let ψ : HomotopyCategory.mk (V := (truncation 2).obj M) (U.app _ x.1) ⟶
      HomotopyCategory.mk (U.app _ x₀.1) := HomotopyCategory.homMk (f.map U).toTruncated
  have hψ := h.isStronglyCocartesian_homMk (f.map U) (hU.isCoCartesianEdge_map h _ hf)
  have hψm := h.avoidsMarked_forgetEdge (f.map U)
    ((congrArg (fun φ => φ.app (op ⦋1⦌) f.edge) hU.comp_base).trans hfs)
  have hobj : L.app _ (U.app _ x.1) = L.app _ y.1 := by
    have l₁ : ∀ z, (pullback.fst q NMarked.collapse).app _ (L.app (op ⦋0⦌) z) = r.app _ z :=
      fun z => congrArg (fun φ => φ.app (op ⦋0⦌) z) (pullback.lift_fst r s h.comp_eq)
    have l₂ : ∀ z, (pullback.snd q NMarked.collapse).app _ (L.app (op ⦋0⦌) z) = s.app _ z :=
      fun z => congrArg (fun φ => φ.app (op ⦋0⦌) z) (pullback.lift_snd r s h.comp_eq)
    refine app_ext_of_isPullback (IsPullback.of_hasPullback q NMarked.collapse) ?_ ?_
    · rw [l₁, l₁]
      exact (congrArg (fun φ => φ.app (op ⦋0⦌) x.1) hU.comp_algebra).trans hxy
    · rw [l₂, l₂]
      exact ((congrArg (fun φ => φ.app (op ⦋0⦌) x.1) hU.comp_base).trans
        ((vertex_mem_fibre_iff _ _ x.1).1 x.2)).trans ((vertex_mem_fibre_iff _ _ y.1).1 y.2).symm
  let b : h.toPairsHo.obj (HomotopyCategory.mk y.1) ⟶
      h.toPairsHo.obj (HomotopyCategory.mk (U.app _ x.1)) :=
    eqToHom (congrArg HomotopyCategory.mk hobj.symm)
  have hb : ∀ {o o' : ((truncation 2).obj
      (pullback q (NMarked.collapse.{u} (ι := Unit)))).HomotopyCategory} (e : o = o'),
      IsIso (eqToHom e) := fun {_ _} _ => inferInstance
  have : IsIso b := hb _
  let ε₀ : HomotopyCategory.mk (V := (truncation 2).obj M) y.1 ⟶ HomotopyCategory.mk y₀.1 :=
    HomotopyCategory.homMk e.toTruncated
  have hεφ : MarkedFin.avoidsMarked (P.map (ε₀ ≫ φ₀)) := by
    refine (P.map_comp ε₀ φ₀).symm ▸ ?_
    exact MorphismProperty.RespectsIso.postcomp MarkedFin.avoidsMarked (P.map φ₀) _
      (h.avoidsMarked_forgetEdge e hes)
  obtain ⟨χ, hχ, hχc⟩ := h.exists_lift_of_avoidsMarked hx₀ hψ hψm b
    (MarkedFin.avoidsMarked.of_isIso ((pairsIndex q).map b))
    (ε₀ ≫ φ₀) hεφ
  obtain ⟨ε, hε⟩ := TwoCells.exists_homMk_eq χ
  have := h.isIsofibration.2.1
  have := h.isIsofibration.2.2.1
  obtain ⟨ε', hε'L, hε'⟩ := exists_edge_over_id (q := L) ε (a := L.app _ y.1) rfl hobj
    ((congrArg h.toPairsHo.map hε).trans hχ)
  have hdeg : s.app _ ε'.edge = (NMarked.{u} Unit).σ 0 (NMarked.pt n) := by
    refine ((congrArg (fun φ => φ.app (op ⦋1⦌) ε'.edge)
        (pullback.lift_snd r s h.comp_eq)).symm.trans
      (congrArg ((pullback.snd q NMarked.collapse).app _) hε'L)).trans ?_
    rw [Edge.id_edge, σ_naturality_apply]
    refine congrArg ((NMarked.{u} Unit).σ 0) ?_
    exact (congrArg (fun φ => φ.app _ y.1) (pullback.lift_snd r s h.comp_eq)).trans
      ((vertex_mem_fibre_iff _ _ y.1).1 y.2)
  let a : Edge y ((fibreMap U hU.comp_base (NMarked.pt n)).app _ x) :=
    Edge.mk ⟨ε'.edge, mem_fibre_of_app_eq (SimplexCategory.σ 0) hdeg⟩
      (Subtype.ext ε'.src_eq) (Subtype.ext ε'.tgt_eq)
  let φ : HomotopyCategory.mk (V := (truncation 2).obj M) y.1 ⟶
      HomotopyCategory.mk (U.app _ x.1) :=
    HomotopyCategory.homMk (a.map (fibre s (NMarked.pt n)).ι).toTruncated
  have hφ : φ = χ := hε'.trans hε
  have hQ : IsIso (h.toPairsHo.map φ) := by
    rw [hφ, hχ]
    infer_instance
  obtain ⟨hl₀, hl₀m⟩ := spanLast_spec h hs h₀ hc h₁ x₀.1
  obtain ⟨hl, hlm⟩ := spanLast_spec h hs h₀ hc h₁ x.1
  refine ⟨x, a, hε'L.trans (Edge.id_edge _), hQ,
    h.isFreeSpan_of_forget (φ := φ) hfree₀ hy₀ hx₀ hl hlm hl₀ hl₀m (spanFirst_map h h₀ hc h₁ x.1)
      (h.isStronglyCocartesian_homMk e he) (h.avoidsMarked_forgetEdge e hes)
      (isStronglyCocartesian_value h f hf) (avoidsMarked_value h f hfs) hψ hψm hψ hψm
      (spanLast_square h h₀ h₁ f) (spanFirst_square h h₀ h₁ f) ?_⟩
  exact hχc.symm.trans (congrArg (· ≫ ψ) hφ.symm)

end leftModuleFamily

end InfinityCat
