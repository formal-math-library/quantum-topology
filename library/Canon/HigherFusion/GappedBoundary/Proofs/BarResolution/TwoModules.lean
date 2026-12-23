import Canon.HigherFusion.Condensation.Proofs.Existence.Models
import Canon.HigherFusion.GappedBoundary.FusionTensorCocomplete
import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.Gluing
import Canon.Lemmas.HigherCat.SegalSpaceInvariance

/-!
# A left and a right module over one monad

A left and a right module whose monads are equal up to homotopy are the restrictions, up to
homotopy, of one coherent map out of the monad with two modules: move the right module along the
homotopy of monads, as restriction to the monad is a fibration, and glue.

## Main results

* `HigherFusion.BarResolution.exists_coherent_modules`
-/

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen
open HigherFusion.Condensation HigherCat

noncomputable section

namespace HigherFusion

namespace BarResolution

/-- An inclusion of shapes of modules is a monomorphism. -/
theorem mono_moduleSubShapeIncl {S T : Set (Fin 3)} (h : S ⊆ T) :
    Mono (moduleSubShapeIncl h) := by
  have : ∀ K, Mono ((moduleSubShapeIncl h).app K) := fun K => by
    have : ∀ m, Mono (((moduleSubShapeIncl h).app K).app m) := fun m =>
      (mono_iff_injective _).2 fun a b e => Subtype.ext (congrArg Subtype.val e :)
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

/-- Maps out of a shape with discrete levels are determined by their values at the cells. -/
theorem discreteShape_hom_ext {C : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Type}
    {X : NUpleSimplicialSpace.{0} 3}
    {α β : C ⋙ discrete ⟶ X}
    (h : ∀ K (w : C.obj K),
      (α.app K).app (op ⦋0⦌) w = (β.app K).app (op ⦋0⦌) w) : α = β :=
  NatTrans.ext (funext fun K => SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _
    fun (w : C.obj K) =>
      (NatTrans.naturality_apply (α.app K) (SimplexCategory.const m.unop ⦋0⦌ 0).op w).trans
        ((congrArg ((X.obj K).map _) (h K w)).trans
          (NatTrans.naturality_apply (β.app K) (SimplexCategory.const m.unop ⦋0⦌ 0).op w).symm))

/-- A map out of a monomorphism's source which is homotopic to a restriction is a restriction. -/
theorem exists_extension_of_homotopic {F F' B : NUpleSimplicialSpace.{0} 3} (i : F ⟶ F') [Mono i]
    (hB : Canon.IsInjectivelyFibrant B) (u : F' ⟶ B) (v : F ⟶ B)
    (h : SSet.π₀.mk (coherentNat.ofNatTrans (i ≫ u)) = SSet.π₀.mk (coherentNat.ofNatTrans v)) :
    ∃ u' : F' ⟶ B, i ≫ u' = v ∧
      SSet.π₀.mk (coherentNat.ofNatTrans u') = SSet.π₀.mk (coherentNat.ofNatTrans u) := by
  have h' : SSet.π₀.mk (Canon.mapSpace.ofHom (i ≫ u)) = SSet.π₀.mk (Canon.mapSpace.ofHom v) := by
    refine (isWeakEquivalence_ofMapSpace F hB).bijective_mapπ₀.1 ?_
    rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ofMapSpace_ofHom, ofMapSpace_ofHom]
  have := Canon.mapSpace.fibration_precomp i hB
  have := Canon.mapSpace.kanComplex (X := F) hB
  obtain ⟨e⟩ := Canon.nonempty_edge_of_π₀_mk_eq h'
  obtain ⟨y, hy, hy'⟩ := Canon.exists_lift_edgeHom (Canon.mapSpace.precomp i B)
    (SSet.yonedaEquiv.symm (Canon.mapSpace.ofHom u)) 1 (SSet.yonedaEquiv.symm e.edge) (by
      rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp,
        Canon.mapSpace.precomp_ofHom]
      exact congrArg SSet.yonedaEquiv.symm e.src_eq)
  obtain ⟨u', hu'⟩ := Canon.mapSpace.ofHom_surjective
    (SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 2) ≫ y))
  refine ⟨u', Canon.mapSpace.ofHom_injective ?_, ?_⟩
  · rw [← Canon.mapSpace.precomp_ofHom, hu', ← SSet.yonedaEquiv_comp, Category.assoc, hy',
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
    exact e.tgt_eq
  · have he : SSet.π₀.mk (Canon.mapSpace.ofHom u) = SSet.π₀.mk (Canon.mapSpace.ofHom u') := by
      refine SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv y) ?_ ?_)
      · rw [← SSet.yonedaEquiv.apply_symm_apply (Canon.mapSpace.ofHom u), ← hy,
          ← SSet.stdSimplex.yonedaEquiv_δ_comp]
      · rw [hu', ← SSet.stdSimplex.yonedaEquiv_δ_comp]
    have := congrArg (SSet.mapπ₀ (ofMapSpace F' B)) he
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ofMapSpace_ofHom, ofMapSpace_ofHom] at this
    exact this.symm

/-- Strict modules that agree on the monad glue. -/
theorem exists_glue_modules {B : NUpleSimplicialSpace.{0} 3} (hB : Canon.IsInjectivelyFibrant B)
    (hS : IsNUpleSegal B) (l : moduleSubShape {2}ᶜ ⟶ B) (r : rightModuleShape ⟶ B)
    (h : monadToLeftModule ≫ l = monadToRightModule ≫ r) :
    ∃ G : moduleShape ⟶ B, leftModuleIncl ≫ G = l ∧ rightModuleIncl ≫ G = r := by
  classical
  let g₀ : ∀ ⦃K : Fin 3 → SimplexCategory⦄ (w : (moduleCells Set.univ).obj (op K)),
      InEnds w → (B.obj (op K)) _⦋0⦌ := fun K w hw =>
    if h₂ : ∀ i, w.1.obj i ≠ 2 then (l.app (op K)).app (op ⦋0⦌) ⟨w.1, h₂⟩
    else (r.app (op K)).app (op ⦋0⦌) ⟨w.1, hw.resolve_right h₂⟩
  have hr : ∀ ⦃K⦄ (w : (moduleCells Set.univ).obj (op K)) (hw : InEnds w)
      (h₀ : ∀ i, w.1.obj i ≠ 0), g₀ w hw = (r.app (op K)).app (op ⦋0⦌) ⟨w.1, h₀⟩ := by
    intro K w hw h₀
    by_cases h₂ : ∀ i, w.1.obj i ≠ 2
    · refine (dif_pos h₂).trans ?_
      have h₁ : ∀ i, w.1.obj i ∈ ({1} : Set (Fin 3)) := fun i => by
        have := h₀ i
        have := h₂ i
        revert this
        revert this
        generalize w.1.obj i = o
        fin_cases o <;> simp
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app h (op K)) (op ⦋0⦌))
        (⟨w.1, h₁⟩ : (moduleCells {1}).obj (op K))
    · exact dif_neg h₂
  obtain ⟨G, hG⟩ := exists_glue (g₀ := g₀) hB hS fun K K' w hw f => by
    by_cases h₂ : ∀ i, w.1.obj i ≠ 2
    · have h₂' : ∀ i, ((moduleCells Set.univ).map f.op w).1.obj i ≠ 2 := fun i =>
        h₂ ((f 0).toOrderHom i)
      refine (congrArg (act B f) (dif_pos h₂)).trans (Eq.trans ?_ (dif_pos h₂').symm)
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (l.naturality f.op) (op ⦋0⦌))
        (⟨w.1, h₂⟩ : (moduleCells {2}ᶜ).obj (op K))).symm
    · rw [hr w hw (hw.resolve_right h₂),
        hr _ (hw.map f) fun i => hw.resolve_right h₂ ((f 0).toOrderHom i)]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (r.naturality f.op) (op ⦋0⦌))
        (⟨w.1, hw.resolve_right h₂⟩ : (moduleCells {0}ᶜ).obj (op K))).symm
  refine ⟨G, discreteShape_hom_ext fun K w => ?_, discreteShape_hom_ext fun K w => ?_⟩
  · exact (hG (K := K.unop) ⟨w.1, fun _ => trivial⟩ (.inr w.2)).trans (dif_pos w.2)
  · exact (hG (K := K.unop) ⟨w.1, fun _ => trivial⟩ (.inl w.2)).trans
      (hr ⟨w.1, fun _ => trivial⟩ (.inl w.2) w.2)

/-- **Two modules over one monad.** A left and a right module with monads equal up to homotopy
are those of one coherent map out of the monad with two modules. -/
theorem exists_coherent_modules {X : NUpleSimplicialSpace.{0} 3} (hX : IsNUpleSegal X)
    (kX : ∀ K, SSet.KanComplex (X.obj K))
    (L : CoherentMap (moduleSubShape {2}ᶜ) X) (R : CoherentMap rightModuleShape X)
    (h : SSet.π₀.mk ((coherentNat.precomp monadToLeftModule X).app (op ⦋0⦌) L) =
      SSet.π₀.mk ((coherentNat.precomp monadToRightModule X).app (op ⦋0⦌) R)) :
    ∃ G : CoherentMap moduleShape X,
      SSet.π₀.mk ((coherentNat.precomp leftModuleIncl X).app (op ⦋0⦌) G) = SSet.π₀.mk L ∧
      SSet.π₀.mk ((coherentNat.precomp rightModuleIncl X).app (op ⦋0⦌) G) = SSet.π₀.mk R := by
  let B : NUpleSimplicialSpace.{0} 3 := Canon.InjectiveReplacement.obj X
  let q : X ⟶ B := Canon.InjectiveReplacement.unit X
  have hB : Canon.IsInjectivelyFibrant B := Canon.InjectiveReplacement.isInjectivelyFibrant kX
  have hq : ∀ K, IsWeakEquivalence (q.app K) := fun K => (Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit X K)
  have hS : IsNUpleSegal B := fun i k =>
    (isSegalSpace_iff_of_isWeakEquivalence (Functor.whiskerLeft (sliceFunctor i k).op q)
      (fun m => hq _) (fun m => kX _) (fun m => hB.kanComplex_obj _)).1 (hX i k)
  have hp : ∀ S : NUpleSimplicialSpace.{0} 3,
      Function.Bijective (SSet.mapπ₀ (coherentNat.postcomp S q)) := fun S =>
    (Bridge.isWeakEquivalence_postcomp S hq kX hB.kanComplex_obj).bijective_mapπ₀
  obtain ⟨l, hl⟩ := exists_ofNatTrans_eq hB (SSet.mapπ₀ (coherentNat.postcomp _ q) (SSet.π₀.mk L))
  obtain ⟨r, hr⟩ := exists_ofNatTrans_eq hB (SSet.mapπ₀ (coherentNat.postcomp _ q) (SSet.π₀.mk R))
  have hm : SSet.π₀.mk (coherentNat.ofNatTrans (monadToRightModule ≫ r)) =
      SSet.π₀.mk (coherentNat.ofNatTrans (monadToLeftModule ≫ l)) := by
    rw [← coherentNat.precomp_ofNatTrans, ← coherentNat.precomp_ofNatTrans, ← SSet.mapπ₀_mk,
      ← SSet.mapπ₀_mk, hr, hl, ← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply,
      coherentNat.precomp_postcomp, coherentNat.precomp_postcomp, SSet.mapπ₀_comp_apply,
      SSet.mapπ₀_comp_apply]
    exact congrArg _ ((SSet.mapπ₀_mk _ _).trans (h.symm.trans (SSet.mapπ₀_mk _ _).symm))
  have : Mono monadToRightModule := mono_moduleSubShapeIncl _
  obtain ⟨r', hr', hr''⟩ := exists_extension_of_homotopic monadToRightModule hB r _ hm
  obtain ⟨G₀, hGl, hGr⟩ := exists_glue_modules hB hS l r' hr'.symm
  obtain ⟨c, hc⟩ := (hp moduleShape).2 (SSet.π₀.mk (coherentNat.ofNatTrans G₀))
  obtain ⟨G, rfl⟩ := c.mk_surjective
  refine ⟨G, ?_, ?_⟩
  · refine (hp _).1 (Eq.trans ?_ hl)
    rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_comp_apply, ← coherentNat.precomp_postcomp,
      SSet.mapπ₀_comp_apply, hc, SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans, hGl]
  · refine (hp _).1 (Eq.trans ?_ (hr''.trans hr))
    rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_comp_apply, ← coherentNat.precomp_postcomp,
      SSet.mapπ₀_comp_apply, hc, SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans, hGr]

end BarResolution

end HigherFusion
