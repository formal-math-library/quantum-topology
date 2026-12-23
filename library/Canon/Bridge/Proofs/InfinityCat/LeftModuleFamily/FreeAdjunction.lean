import Canon.Bridge.Proofs.InfinityCat.LeftModuleFamily.FreeExistence
import Canon.Lemmas.InfinityCat.RelativeAdjoint.LeftAdjunctionOver

/-!
# The free left modules are left adjoint to the underlying functor over both bases

Once every object over the set without points has a universal arrow to the underlying object of
left modules that is free, an underlying functor of left modules has a left adjoint relative to
the fibre product of `q` and the sets with a marked point; it preserves coCartesian edges, and
its units are universal in the fibres over the sets (Lurie, *Higher algebra*, Proposition 7.3.2.6
and Corollary 4.2.4.8).

## Main results

* `InfinityCat.leftModuleFamily.exists_adjunction_isOver_of_free`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

namespace leftModuleFamily

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {A : (algebraObjects (associativeMonoidal q)) _⦋0⦌} {U : leftModuleFamily q s r A ⟶ M}

/-- A vertex of the sets with a marked point is one of the standard ones. -/
theorem exists_eq_pt (p : (NMarked.{u} Unit) _⦋0⦌) : ∃ n : ℕ, p = NMarked.pt n :=
  ⟨(p.obj 0).card, ComposableArrows.ext₀ rfl⟩

/-- **Free left modules are left adjoint to the underlying functor, over both bases**, given the
free ones over the set without points. -/
theorem exists_adjunction_isOver_of_free (h : IsCommutativeModule q s r)
    (hU : IsUnderlyingFunctor q s r A U) {H : leftModuleFamily q s r A ⊗ Δ[1] ⟶ M}
    (hs : H ≫ s = fst _ _ ≫ toBase q s r A) (h₀ : ι₀ ≫ H = valueAtZero q s r A)
    (hc : ∀ x : (leftModuleFamily q s r A : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ H)))
    (h₁ : ι₁ ≫ H = U)
    (hz : ∀ y : (fibre s (NMarked.pt 0) : SSet.{u}) _⦋0⦌,
      ∃ (x : (fibre (toBase q s r A) (NMarked.pt 0) : SSet.{u}) _⦋0⦌)
        (a : Edge y ((fibreMap U hU.comp_base (NMarked.pt 0)).app _ x)),
        IsUniversalArrow (fibreMap U hU.comp_base (NMarked.pt 0)) a ∧
          IsFreeSpan (pairsIndex q) h.toPairsHo (spanLast H h₀ h₁ x.1) (spanFirst H h₀ h₁ x.1)
            (HomotopyCategory.homMk (a.map (fibre s (NMarked.pt 0)).ι).toTruncated)) :
    ∃ (F : (⟨M, h.quasicategory⟩ : SSet.QCat.{u}) ⟶
          ⟨leftModuleFamily q s r A, quasicategory A h⟩)
      (adj : InfinityCat.Adjunction F (ObjectProperty.homMk U)),
      adj.IsOver (pullback.lift r s h.comp_eq)
          (pullback.lift (toAlgebra q s r A) (toBase q s r A) (toAlgebra_comp q s r A)) ∧
        (∀ e, IsCoCartesianEdge s e → IsCoCartesianEdge (toBase q s r A) (F.hom.app _ e)) ∧
          ∀ (p : (NMarked.{u} Unit) _⦋0⦌) (y : (fibre s p : SSet.{u}) _⦋0⦌),
            ∃ (x : (fibre (toBase q s r A) p : SSet.{u}) _⦋0⦌)
              (a : Edge y ((fibreMap U hU.comp_base p).app _ x)),
              F.hom.app _ y.1 = x.1 ∧
                SSet.yonedaEquiv (lift (SSet.const y.1) (𝟙 Δ[1]) ≫ adj.unit) = a.edge.1 ∧
                  IsUniversalArrow (fibreMap U hU.comp_base p) a := by
  have := h.quasicategory
  have := quasicategory A h
  have := h.isIsofibration.2.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  let M₀ : SSet.QCat.{u} := ⟨M, h.quasicategory⟩
  let T₀ : SSet.QCat.{u} := ⟨leftModuleFamily q s r A, quasicategory A h⟩
  let L := pullback.lift r s h.comp_eq
  let π := pullback.snd q (NMarked.collapse.{u} (ι := Unit))
  have hL : L ≫ π = s := pullback.lift_snd _ _ _
  have hUL : U ≫ L =
      pullback.lift (toAlgebra q s r A) (toBase q s r A) (toAlgebra_comp q s r A) :=
    pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, pullback.lift_fst,
        hU.comp_algebra])
      (by rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hU.comp_base])
  -- the free arrows and their stability
  have main : ∀ (p : (NMarked.{u} Unit) _⦋0⦌) (y : (fibre s p : SSet.{u}) _⦋0⦌),
      ∃ (x : (fibre (toBase q s r A) p : SSet.{u}) _⦋0⦌)
        (a : Edge y ((fibreMap U hU.comp_base p).app _ x)),
        L.app _ a.edge.1 = (pullback q NMarked.collapse).σ 0 (L.app _ y.1) ∧
          IsUniversalArrow (fibreMap U hU.comp_base p) a ∧
          ∀ (p' : (NMarked.{u} Unit) _⦋0⦌) (y' : (fibre s p' : SSet.{u}) _⦋0⦌)
            (x' : (fibre (toBase q s r A) p' : SSet.{u}) _⦋0⦌)
            (a' : Edge y' ((fibreMap U hU.comp_base p').app _ x'))
            (e : Edge y.1 y'.1) (f : Edge x.1 x'.1),
            IsCoCartesianEdge s e.edge → IsCoCartesianEdge (toBase q s r A) f.edge →
            HomotopyCategory.homMk e.toTruncated ≫
                HomotopyCategory.homMk (a'.map (fibre s p').ι).toTruncated =
              HomotopyCategory.homMk (a.map (fibre s p).ι).toTruncated ≫
                HomotopyCategory.homMk (f.map U).toTruncated →
            IsUniversalArrow (fibreMap U hU.comp_base p') a' := by
    intro p y
    obtain ⟨n, rfl⟩ := exists_eq_pt p
    obtain ⟨x, a, hd, hi, hf⟩ := exists_free h hU hs h₀ hc h₁ hz y
    refine ⟨x, a, hd, isUniversalArrow_of_free h hU hs h₀ hc h₁ hz a hf, ?_⟩
    intro p' y' x' a' e f he hfc sq
    obtain ⟨n', rfl⟩ := exists_eq_pt p'
    let φ : HomotopyCategory.mk (V := (truncation 2).obj M) y.1 ⟶
        HomotopyCategory.mk (U.app _ x.1) :=
      HomotopyCategory.homMk (a.map (fibre s (NMarked.pt n)).ι).toTruncated
    let φ' : HomotopyCategory.mk (V := (truncation 2).obj M) y'.1 ⟶
        HomotopyCategory.mk (U.app _ x'.1) :=
      HomotopyCategory.homMk (a'.map (fibre s (NMarked.pt n')).ι).toTruncated
    replace hf : IsFreeSpan (pairsIndex q) h.toPairsHo (spanLast H h₀ h₁ x.1)
      (spanFirst H h₀ h₁ x.1) φ := hf
    have : IsIso (h.toPairsHo.map φ) := hi
    have hd' : s.app _ (a'.map (fibre s (NMarked.pt n')).ι).edge =
        (NMarked.{u} Unit).σ 0 (NMarked.pt n') :=
      app_fibre_edge (D := MarkedFin.{u} Unit) s (NMarked.pt n') a'.edge
    have : IsIso ((h.toPairsHo ⋙ pairsIndex q).map φ') :=
      h.isIso_index_homMk (a'.map (fibre s (NMarked.pt n')).ι) hd'
    have : IsIso ((pairsIndex q).map (h.toPairsHo.map φ')) := this
    have hgy := h.isStronglyCocartesian_homMk e he
    have hgu := h.isStronglyCocartesian_homMk (f.map U) (hU.isCoCartesianEdge_map h _ hfc)
    have : IsIso (h.toPairsHo.map φ') :=
      isIso_map_of_cocartesian_square (φ := φ) (φ' := φ')
        (fun ψ hψ => h.map_cocartesian_homotopy _ ψ hψ) hgy hgu sq
    have : IsIso (h.toPairsHo.map
        (HomotopyCategory.homMk (a'.map (fibre s (NMarked.pt n')).ι).toTruncated)) := this
    exact isUniversalArrow_of_free h hU hs h₀ hc h₁ hz a'
      (hf.transport (φ' := φ') (fun x _ f => h.exists_cocartesian_homotopy x f)
        (fun ψ hψ => h.map_cocartesian_homotopy _ ψ hψ) hgy (isStronglyCocartesian_value h f hfc)
        hgu (spanLast_square h h₀ h₁ f) (spanFirst_square h h₀ h₁ f) sq)
  have : InnerFibration L := h.isIsofibration.2.2.1
  have : InnerFibration ((ObjectProperty.homMk U : T₀ ⟶ M₀).hom ≫ L) := by
    change InnerFibration (U ≫ L)
    rw [hUL]
    exact (isIsofibration_toProduct A h).2.2.1
  -- the base of the adjunction
  have hLdef : L = pullback.lift r s h.comp_eq := rfl
  clear_value L
  subst hL
  obtain ⟨F, adj, hadj, hF, hunit⟩ :=
    exists_adjunction_isOver_of_universalArrows (M := T₀) (N := M₀) (r := L) (ρ := π)
      (ObjectProperty.homMk U) hU.comp_base h.isCoCartesianFibration
      (isCoCartesianFibration_toBase A h) (hU.isCoCartesianEdge_map h) main
  refine ⟨F, adj, ?_, hF, hunit⟩
  rw [← hLdef, ← hUL]
  exact hadj

end leftModuleFamily

end InfinityCat
