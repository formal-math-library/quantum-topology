import Canon.CobordismProgram.Excision.Proofs.Comparison
import Canon.CobordismProgram.Excision.Proofs.ConstantTarget
import Canon.CobordismProgram.Excision.Proofs.RealisedSub
import Canon.CobordismProgram.Excision.Proofs.Reindex
import Canon.CobordismProgram.Realisation.Proofs.Gamma
import Canon.Lemmas.HigherCat.CoherentNat

/-!
# Locality survives realisation

The realisation, levelwise in `⟨m⟩`, of a local map of diagrams on `Γ × (Δᵒᵖ)ⁿ` is local, as the
constant diagrams on a special `Γ`-space are targets. So the realisations of an excisive family
of subdiagrams form an excisive family.

## Main results

* `CobordismProgram.Excision.isWeakEquivalence_precomp_realise`, `isLocal_realise_map`
* `CobordismProgram.Excision.isExcisive_realisedSub`
-/

open CategoryTheory Simplicial Opposite Set Topology HigherCat CobordismLow
open Topology.RelCWComplex (cell)

namespace CobordismProgram.Excision

variable {n : ℕ}

/-- With no direction, an index is an object of `Γ`. -/
theorem isEquivalence_fst :
    (CategoryTheory.Prod.fst SegalGamma (Fin 0 → SimplexCategory)ᵒᵖ).IsEquivalence where
  faithful := ⟨fun {_ _ _ _} e => Prod.ext e (Quiver.Hom.unop_inj (funext fun i => i.elim0))⟩
  full := ⟨fun {d d'} f => ⟨(f, Quiver.Hom.op
    (show d'.2.unop ⟶ d.2.unop from fun i => i.elim0)), rfl⟩⟩
  essSurj := ⟨fun m => ⟨(m, op fun i => i.elim0), ⟨Iso.refl _⟩⟩⟩

/-- Precomposition with an isomorphism is a weak equivalence. -/
theorem isWeakEquivalence_precomp_of_isIso {F F' : Local.Diagram n} (e : F' ⟶ F) [IsIso e]
    {D : SegalGamma ⥤ SSet.{0}} (hD : ∀ m, SSet.KanComplex (D.obj m)) :
    HigherCat.IsWeakEquivalence
      (coherentNat.precomp e (Functor.uncurry.obj (constantTarget n D))) :=
  HigherCat.Bridge.isWeakEquivalence_precomp (fun d => isWeakEquivalence_of_isIso (e.app d))
    fun d => hD d.1

/-- A map that coherent transformations into the constant diagrams on the level of a target in
dimension zero see as an equivalence has a realisation that the target sees as one. -/
theorem isWeakEquivalence_precomp_realise {F F' : Local.Diagram n} {α : F ⟶ F'}
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 0} (hC : Local.IsTarget C)
    (h : HigherCat.IsWeakEquivalence (coherentNat.precomp α (Functor.uncurry.obj
      (constantTarget n (C ⋙ (evaluation _ _).obj (op (zeroIndex 0))))))) :
    HigherCat.IsWeakEquivalence
      (coherentNat.precomp ((realise n).map α) (Functor.uncurry.obj C)) := by
  let k₀ : (Fin 0 → SimplexCategory)ᵒᵖ := op (zeroIndex 0)
  let D : SegalGamma ⥤ SSet.{0} := C ⋙ (evaluation _ _).obj k₀
  have hD : IsSegalSpecial D := ⟨fun m => hC.kan (m, k₀), fun m => hC.special m k₀⟩
  let u : CategoryTheory.Prod.fst _ _ ⋙ D ≅ Functor.uncurry.obj C :=
    NatIso.ofComponents (fun d => (C.obj d.1).mapIso
      (eqToIso (Opposite.unop_injective (funext fun i => i.elim0)))) fun {d d'} f => by
        show (C.map f.1).app k₀ ≫ (C.obj d'.1).map _ =
          (C.obj d.1).map _ ≫ (C.map f.1).app d.2 ≫ (C.obj d'.1).map f.2
        rw [NatTrans.naturality_assoc, ← Functor.map_comp]
        exact congrArg (_ ≫ (C.obj d'.1).map ·)
          (Quiver.Hom.unop_inj (funext fun i => i.elim0))
  let c : ∀ G : Local.Diagram n, Functor.uncurry.obj (Functor.curry.obj G) ≅ G := fun G =>
    NatIso.ofComponents (fun _ => Iso.refl _) fun {d d'} f => by
      show (G.map ((f.1, 𝟙 d.2) : (d.1, d.2) ⟶ (d'.1, d.2)) ≫
        G.map ((𝟙 d'.1, f.2) : (d'.1, d.2) ⟶ (d'.1, d'.2))) ≫ 𝟙 _ = 𝟙 _ ≫ G.map f
      rw [← G.map_comp, Category.comp_id, Category.id_comp, prod_comp, Category.comp_id,
        Category.id_comp]
      rfl
  have hα : HigherCat.IsWeakEquivalence (coherentNat.precomp
      (Functor.uncurry.map (Functor.curry.map α)) (Functor.uncurry.obj (constantTarget n D))) := by
    have e : Functor.uncurry.map (Functor.curry.map α) = (c F).hom ≫ α ≫ (c F').inv :=
      NatTrans.ext (funext fun d => ((Category.id_comp _).trans (Category.comp_id _)).symm)
    rw [e, coherentNat.precomp_comp, coherentNat.precomp_comp]
    exact (((isWeakEquivalence_precomp_of_isIso (c F').inv hD.kan).comp h).comp
      (isWeakEquivalence_precomp_of_isIso (c F).hom hD.kan))
  have h₁ : HigherCat.IsWeakEquivalence
      (coherentNat.precomp (Functor.whiskerRight (Functor.curry.map α) (realisation n)) D) := by
    refine IsWeakEquivalence.of_comp_right
      (isWeakEquivalence_constantComparison (Functor.curry.obj F) D hD.kan) ?_
    rw [constantComparison_precomp]
    exact (isWeakEquivalence_constantComparison (Functor.curry.obj F') D hD.kan).comp
      hα
  have := isEquivalence_fst
  have h₂ := isWeakEquivalence_precomp_whiskerLeft
    (CategoryTheory.Prod.fst SegalGamma (Fin 0 → SimplexCategory)ᵒᵖ).asEquivalence hD.kan h₁
  have := Powers.isIso_coherentNat_postcomp ((realise n).obj F) u
  have := Powers.isIso_coherentNat_postcomp ((realise n).obj F') u
  refine IsWeakEquivalence.of_comp_left
    (isWeakEquivalence_of_isIso (coherentNat.postcomp ((realise n).obj F') u.hom)) ?_
  rw [coherentNat.precomp_postcomp]
  exact HigherCat.IsWeakEquivalence.comp h₂ (isWeakEquivalence_of_isIso _)

/-- The realisation of a local map is local. -/
theorem isLocal_realise_map {F F' : Local.Diagram n} {α : F ⟶ F'} (h : Local.IsLocal α) :
    Local.IsLocal ((realise n).map α) := fun _ hC =>
  isWeakEquivalence_precomp_realise hC (h _ (isTarget_constantTarget
    (D := _ ⋙ (evaluation _ _).obj (op (zeroIndex 0)))
    ⟨fun m => hC.kan (m, op (zeroIndex 0)), fun m => hC.special m (op (zeroIndex 0))⟩ n))

variable {F : Local.Diagram n}

/-- The realisation of a local inclusion of subdiagrams is local. -/
theorem isLocal_homOfLE_realisedSub {s t : Local.Sub F} (h : s ≤ t)
    (hl : Local.IsLocal (Local.Sub.homOfLE h)) :
    Local.IsLocal (Local.Sub.homOfLE (realisedSub_mono h)) :=
  Local.IsLocal.of_square (realise_map_homOfLE h)
    (Local.isLocal_of_isIso (realisedSubIso s).hom) (Local.isLocal_of_isIso (realisedSubIso t).hom)
    (isLocal_realise_map hl)

variable {G P X : Type} [Group G] [TopologicalSpace P] [TopologicalSpace X] [MulAction G P]
  [CWComplex (univ : Set X)] {π : P → X} {s : Set X → Local.Sub F}

/-- The realisations of an excisive family form an excisive family. -/
theorem isExcisive_realisedSub (hs : IsExcisive G π s) :
    IsExcisive G π fun T => realisedSub (s T) where
  mono _ _ h := realisedSub_mono (hs.mono h)
  inter S T := (congrArg realisedSub (hs.inter S T)).trans (realisedSub_inter _ _)
  deform A V hd _ := isLocal_homOfLE_realisedSub (hs.mono hd.1) (hs.deform A V hd _)
  exhaust := by
    let W := Local.Sub.iUnion fun S : {S : Finset (Σ m, cell (univ : Set X) m) //
      IsClosedCells S} => s (cellUnion S.1)
    rw [← realisedSub_iUnion]
    refine Local.IsLocal.of_comp_left (Local.isLocal_of_isIso (realisedSubIso W).hom) ?_
    rw [realisedSubIso_hom_ι]
    exact isLocal_realise_map hs.exhaust
  cover T U V hU hV hT _ := isLocal_homOfLE_realisedSub
    (s := Local.Sub.union (s (U ∩ T)) (s (V ∩ T))) (fun _ _ z h =>
      h.elim (hs.mono inter_subset_right z) (hs.mono inter_subset_right z))
    (hs.cover T U V hU hV hT _)

end CobordismProgram.Excision
