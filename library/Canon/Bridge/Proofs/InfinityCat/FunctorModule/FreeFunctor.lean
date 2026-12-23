import Canon.Bridge.Proofs.InfinityCat.FunctorModule.Map
import Canon.Lemmas.InfinityCat.FoldTransport
import Canon.Lemmas.InfinityCat.FunctorModuleEdges
import Canon.Lemmas.InfinityCat.ModuleUnit.FreeLinearFunctor
import Canon.Lemmas.InfinityCat.SectionsEquivalence

/-!
# Tensoring with an object as a linear functor

For a symmetric monoidal functor `f : V ⟶ B` and an object `x` of `B` there is a linear functor
from `V`, as a module over itself, to `B`, as a module over `V` through `f`, that on underlying
infinity-categories is `v ↦ f v ⊗ x`.

See more: Lurie, *Higher algebra*, Corollary 4.2.4.8.

## Main results

* `InfinityCat.functorModule.exists_freeFunctor`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace functorModule

variable {V B : SSet.{u}} {qV : V ⟶ NFin.{u}} {qB : B ⟶ NFin.{u}} {f : V ⟶ B}

/-- **Tensoring the images with an object is a linear functor.**  If `W` gives the pairs of
`f v` and `x`, the functor sends `v` to the product of the pair. -/
theorem exists_freeFunctor (hV : IsSymmetricMonoidal qV) (hB : IsSymmetricMonoidal qB)
    (hf : IsSymMonFunctor qV qB f) (x : (underlying qB : SSet.{u}) _⦋0⦌)
    {W : (underlying qV : SSet.{u}) ⟶ fibre qB (NFin.pt 2)}
    {F G₀ G₁ : (fibre qB (NFin.pt 2) : SSet.{u}) ⟶ underlying qB}
    (hF : IsAssociatedFunctor qB (NFin.fold 2) F)
    (hG₀ : IsAssociatedFunctor qB (NFin.rho 2 0) G₀)
    (hG₁ : IsAssociatedFunctor qB (NFin.rho 2 1) G₁)
    {Q : (underlying qV : SSet.{u}) ⟶ underlying qB}
    (hQ : Q ≫ (underlying qB).ι = (underlying qV).ι ≫ f)
    (h₀ : AreNaturallyEquivalent (W ≫ G₀) Q)
    (h₁ : AreNaturallyEquivalent (W ≫ G₁) (SSet.const x))
    {S : (fibre (selfModule.toBase qV) (NMarked.pt 0) : SSet.{u}) ⟶ underlying qV}
    (hS : S ≫ (underlying qV).ι =
      (fibre (selfModule.toBase qV) (NMarked.pt 0)).ι ≫ selfModule.arrow qV ≫ arrowEnd V 0)
    {S' : (fibre (toBase qB f) (NMarked.pt 0) : SSet.{u}) ⟶ underlying qB}
    (hS' : S' ≫ (underlying qB).ι = (fibre (toBase qB f) (NMarked.pt 0)).ι ≫ marked qB f) :
    ∃ (Φ : selfModule qV ⟶ functorModule qB f) (hΦ : Φ ≫ toBase qB f = selfModule.toBase qV),
      Φ ≫ toAlgebra qB f = selfModule.toAlgebra qV ∧
        (∀ e, IsCoCartesianEdge (selfModule.toBase qV) e →
          IsCoCartesianEdge (toBase qB f) (Φ.app _ e)) ∧
        AreNaturallyEquivalent (fibreMap Φ hΦ (NMarked.pt 0) ≫ S') (S ≫ W ≫ F) := by
  have hM : IsCommutativeModule qV (toBase qB f) (toAlgebra qB f) :=
    (selfModule.isCommutativeModule hB).restrictAlong hV hf
  have hs := hM.isCoCartesianFibration
  have hc := hB.isCoCartesianFibration
  have := hc.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (underlying qB : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨Z, -⟩ := hV.isEquivalence_fibre_zero.2.2
  let v : (fibre qV (NFin.pt 0) : SSet.{u}) _⦋0⦌ :=
    (toUnit (Δ[0] : SSet.{u}) ≫ Z).app _ (stdSimplex.obj₀Equiv.symm 0)
  obtain ⟨w, hw, hwx⟩ := exists_vertex hB hf.1 ((vertex_mem_fibre_iff qV (NFin.pt.{u} 0) _).1 v.2)
    ((vertex_mem_fibre_iff qB (NFin.pt.{u} 1) _).1 x.2)
  let x₀ : (fibre (toBase qB f) (NMarked.pt 0) : SSet.{u}) _⦋0⦌ :=
    ⟨w, (vertex_mem_fibre_iff _ _ _).2 hw⟩
  obtain ⟨Φ, hΦ, hΦr, hΦc, L, hLr, hLG, hLD⟩ := hM.exists_freeLinearFunctor x₀
  let ι₁' := (fibre (toBase qB f) (NMarked.pt.{u} (ι := Unit) 1)).ι
  have hw₂ : (nerveMap MarkedFin.withMarked.{u}).app (op ⦋0⦌) (NMarked.pt.{u} (ι := Unit) 1) =
      NFin.pt 2 := ComposableArrows.ext₀ rfl
  let U : (fibre (toBase qB f) (NMarked.pt 1) : SSet.{u}) ⟶ fibre qB (NFin.pt 2) :=
    Subcomplex.lift (ι₁' ≫ marked qB f) (range_le_fibre _ _ _ (by
      exact (Category.assoc _ _ _).trans ((congrArg (ι₁' ≫ ·) (marked_comp qB f)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (fibre_ι_comp _ _)).trans
          ((const_comp _ _).trans (congrArg SSet.const hw₂)))))))
  have hU : U ≫ (fibre qB (NFin.pt 2)).ι = ι₁' ≫ marked qB f := Subcomplex.lift_ι _ _
  have key : ∀ (φ : MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0)
      (ψ : FinPtd.of.{u} 2 ⟶ FinPtd.of 1), MarkedFin.withMarked.map φ = ψ →
      ∀ {A : (fibre qB (NFin.pt 2) : SSet.{u}) ⟶ underlying qB},
      IsAssociatedFunctor qB (nerve.edgeMk ψ : Edge (NFin.pt 2) (NFin.pt 1)) A →
      ∀ {G : (fibre (toBase qB f) (NMarked.pt 1) : SSet.{u}) ⟶
        fibre (toBase qB f) (NMarked.pt 0)},
      IsAssociatedFunctor (toBase qB f)
        (nerve.edgeMk φ : Edge (NMarked.pt 1) (NMarked.pt 0)) G →
      AreNaturallyEquivalent (U ≫ A) (G ≫ S') := by
    intro φ ψ e A hA G hG
    obtain ⟨a, ⟨ha, hac⟩, ha₀, ha₁⟩ := hA
    obtain ⟨g, ⟨hg, hgc⟩, hg₀, hg₁⟩ := hG
    have e' : (nerveMap MarkedFin.withMarked.{u}).app _
        (nerve.edgeMk φ : Edge (NMarked.pt 1) (NMarked.pt 0)).edge =
        (nerve.edgeMk ψ : Edge (NFin.pt 2) (NFin.pt 1)).edge :=
      (nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ e)
    refine hc.areNaturallyEquivalent_transport (nerve.edgeMk ψ)
      (h := U ▷ Δ[1] ≫ a) (h' := g ≫ marked qB f) ⟨?_, fun z => ?_⟩ ⟨?_, fun z => ?_⟩ ?_ ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (U ▷ Δ[1] ≫ ·) ha).trans
        (whiskerRight_snd_assoc _ _ _))
    · exact isCoCartesianEdge_component_whiskerRight U hac z
    · exact (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (marked_comp qB f)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hg).trans
          ((Category.assoc _ _ _).trans (congrArg (snd _ _ ≫ ·)
            ((SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm e')))))))
    · refine Set.mem_of_eq_of_mem (s := {e | IsCoCartesianEdge qB e}) ?_
        (isCoCartesianEdge_marked hV hB hf (hgc z))
      exact (congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm).trans
        (SSet.yonedaEquiv_comp _ _)
    · exact (ι₀_comp_assoc _ _).trans ((congrArg (U ≫ ·) ha₀).trans (hU.trans
        ((congrArg (· ≫ marked qB f) hg₀).symm.trans (Category.assoc _ _ _))))
    · exact (ι₁_comp_assoc _ _).trans ((congrArg (U ≫ ·) ha₁).trans (Category.assoc _ _ _).symm)
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ marked qB f) hg₁).trans
        ((Category.assoc _ _ _).trans ((congrArg (G ≫ ·) hS'.symm).trans
          (Category.assoc _ _ _).symm)))
  let P : (fibre (toBase qB f) (NMarked.pt 1) : SSet.{u}) ⟶ underlying qB :=
    Subcomplex.lift (ι₁' ≫ toAlgebra qB f ≫ f) (range_le_fibre _ _ _ (by
      rw [Category.assoc, Category.assoc, hf.1, hM.comp_eq, ← Category.assoc, fibre_ι_comp,
        const_comp]
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl)))
  have hP : P ≫ (underlying qB).ι = ι₁' ≫ toAlgebra qB f ≫ f := Subcomplex.lift_ι _ _
  have hUP : AreNaturallyEquivalent (U ≫ G₀) P := by
    obtain ⟨a, ⟨ha, hac⟩, ha₀, ha₁⟩ := id hG₀
    let h' := (ι₁' ≫ pullback.fst _ _) ▷ Δ[1] ≫ selfModule.homotopy qB
    refine hc.areNaturallyEquivalent_transport (NFin.rho 2 0)
      (h := U ▷ Δ[1] ≫ a) (h' := h') ⟨?_, fun z => ?_⟩ ⟨?_, fun z => ?_⟩ ?_ ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (U ▷ Δ[1] ≫ ·) ha).trans
        (whiskerRight_snd_assoc _ _ _))
    · exact isCoCartesianEdge_component_whiskerRight U hac z
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (TransformationArrows.homotopy_comp qB MarkedFin.forgetMarked)).trans ?_)
      refine (comp_whiskerRight_assoc _ _ _ _).symm.trans ?_
      refine (congrArg (fun φ => φ ▷ Δ[1] ≫ nerveHomotopy MarkedFin.forgetMarked)
        ((Category.assoc _ _ _).trans (fibre_ι_comp (toBase qB f) _))).trans ?_
      refine (const_whiskerRight_nerveHomotopy _ _ _).trans ?_
      refine congrArg (fun e => snd _ _ ≫ SSet.yonedaEquiv.symm e) ?_
      refine congrArg ComposableArrows.mk₁ (funext fun (i : Fin 2) => ?_)
      induction i using Fin.lastCases with
      | last =>
        simp [MarkedFin.forgetMarked, MarkedPos.forgetKept, FinPtd.rho]
        rfl
      | cast j =>
        obtain rfl : j = 0 := Subsingleton.elim _ _
        simp [MarkedFin.forgetMarked, MarkedPos.forgetKept, FinPtd.rho]
        rfl
    · exact isCoCartesianEdge_component_whiskerRight (ι₁' ≫ pullback.fst _ _)
        (fun w => TransformationArrows.isCoCartesianEdge_homotopy qB _ w) z
    · exact (ι₀_comp_assoc _ _).trans ((congrArg (U ≫ ·) ha₀).trans (hU.trans
        (((ι₀_comp_assoc _ _).trans ((Category.assoc _ _ _).trans
          (congrArg (fun φ => ι₁' ≫ pullback.fst _ _ ≫ φ)
            (TransformationArrows.ι₀_homotopy qB MarkedFin.forgetMarked)))).symm)))
    · exact (ι₁_comp_assoc _ _).trans ((congrArg (U ≫ ·) ha₁).trans (Category.assoc _ _ _).symm)
    · exact (ι₁_comp_assoc _ _).trans ((congrArg (_ ≫ ·) (selfModule.ι₁_homotopy qB)).trans
        ((Category.assoc _ _ _).trans ((congrArg (ι₁' ≫ ·) pullback.condition).trans hP.symm)))
  obtain ⟨G, hG⟩ := hs.exists_isAssociatedFunctor (NMarked.forgetEdge.{u} Unit 1)
  obtain ⟨D, hD⟩ := hs.exists_isAssociatedFunctor (nerve.edgeMk
    (fun _ => MarkedPos.marked () : MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0))
  have e₀ : AreNaturallyEquivalent ((L ≫ U) ≫ G₀) ((S ≫ W) ≫ G₀) := by
    have hLP : L ≫ P = S ≫ Q := by
      refine (cancel_mono (underlying qB).ι).1 ((Category.assoc _ _ _).trans
        ((congrArg (L ≫ ·) hP).trans ?_))
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (S ≫ ·) hQ)).symm
      have h := (congrArg (· ≫ f) hLr).trans (congrArg (· ≫ f) hS).symm
      simpa only [Category.assoc] using h
    rw [Category.assoc, Category.assoc]
    exact ((hUP.comp_left L).trans (hLP ▸ (h₀.comp_left S).symm))
  have e₁ : AreNaturallyEquivalent ((L ≫ U) ≫ G₁) ((S ≫ W) ≫ G₁) := by
    have h := (key _ (FinPtd.rho 2 1) (funext fun (i : Fin 2) => by
      induction i using Fin.lastCases with
      | last => rfl
      | cast j =>
        obtain rfl : j = 0 := Subsingleton.elim _ _
        rfl) hG₁ hG).comp_left L
    have h' := (hLG hG).comp_right S'
    rw [const_comp, show S'.app _ x₀ = x from Subtype.ext
      ((congrArg (fun φ => φ.app (op ⦋0⦌) x₀) hS').trans hwx), Category.assoc] at h'
    rw [Category.assoc, Category.assoc]
    refine (h.trans h').trans ?_
    have := (h₁.comp_left S).symm
    rwa [comp_const] at this
  refine ⟨Φ, hΦ, hΦr, hΦc, ?_⟩
  have h := (key _ (FinPtd.fold 2) (funext fun (i : Fin 2) => by
    induction i using Fin.lastCases with
    | last => rfl
    | cast j =>
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl) hF hD).comp_left L
  have h' := (Category.assoc L D S') ▸ (hLD hD).comp_right S'
  refine ((h.trans h').symm).trans ?_
  rw [← Category.assoc L, ← Category.assoc S]
  exact hB.areNaturallyEquivalent_fold_congr hF hF hG₀ hG₁ hG₀ hG₁ e₀ e₁

end functorModule

end InfinityCat
