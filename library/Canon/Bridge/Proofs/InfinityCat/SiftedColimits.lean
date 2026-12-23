/-
Colimits over sifted shapes in symmetric monoidal quasicategories.
-/
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.InfinityCat.TensorColimits
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ContractibleIndex
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.GoodColimits
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SiftedContractible

/-!
# Colimits over sifted shapes of any size

A sifted simplicial set is weakly contractible, so constant cylinders over it are colimits.  In a
symmetric monoidal quasicategory every map of the diagram then preserves colimits of a sifted
shape once the tensor product does.  Compatibility with colimits of a shape passes along a right
anodyne map out of it, so it holds for a large shape with a small final part.

See more: Lurie, *Higher topos theory*, Propositions 4.1.1.8 and 5.5.8.7.

## Main results

* `SSet.IsSifted_o.isWeakEquivalence_toPt`
* `SSet.IsSifted_o.isColimitCylinder_const`
* `Canon.SymmetricMonoidalQuasicategory.preservesColimitOf_map_of_tensor`
* `InfinityCat.IsCompatibleWithColimitsOfShape.of_rightAnodyne`
-/

universe u

open CategoryTheory MonoidalCategory Limits Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

namespace SSet

variable {K : SSet.{u}}

/-- A sifted simplicial set is weakly contractible: by its diagonal the two projections of its
square agree up to homotopy after any map into a Kan complex. -/
theorem IsSifted_o.isWeakEquivalence_toPt (hK : IsSifted_o K) :
    Canon.IsWeakEquivalence (toPt_o K) := by
  intro Z hZ
  have := hZ
  obtain ⟨⟨v⟩, hd⟩ := hK
  have hv : const v ≫ toPt_o K = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hdiag := hd.isWeakEquivalence Z inferInstance
  refine ⟨?_, ?_⟩
  · refine Canon.π₀_ihom_induction fun x => ?_
    refine Canon.π₀_ihom_induction fun y => ?_
    intro e
    have := congrArg (mapπ₀ ((MonoidalClosed.pre (const v : (Δ[0] : SSet.{u}) ⟶ K)).app Z)) e
    simpa only [Canon.mapπ₀_pre_ihomVertex, reassoc_of% hv] using this
  · refine Canon.π₀_ihom_induction fun f => ?_
    refine ⟨π₀.mk (Canon.ihomVertex (const (f.app _ v))), ?_⟩
    rw [Canon.mapπ₀_pre_ihomVertex, comp_const]
    have key : π₀.mk (Canon.ihomVertex (fst K K ≫ f)) =
        π₀.mk (Canon.ihomVertex (snd K K ≫ f)) := hdiag.1 (by
      simp only [Canon.mapπ₀_pre_ihomVertex, CartesianMonoidalCategory.lift_fst_assoc,
        CartesianMonoidalCategory.lift_snd_assoc])
    have := congrArg (mapπ₀ ((MonoidalClosed.pre (lift (const v) (𝟙 K))).app Z)) key
    simpa only [Canon.mapπ₀_pre_ihomVertex, CartesianMonoidalCategory.lift_fst_assoc,
      CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp, const_comp] using this

/-- A constant cylinder over a sifted simplicial set is a colimit cylinder. -/
theorem IsSifted_o.isColimitCylinder_const (hK : IsSifted_o K) {X : SSet.{u}} [Quasicategory X]
    (x : X _⦋0⦌) : IsColimitCylinder (const x : K ⊗ Δ[1] ⟶ X) x := by
  obtain ⟨Z, i, p, -, hi, hp, hip⟩ := exists_rightAnodyne_comp_isRightFibration (toPt_o K)
  have hpw : Canon.IsWeakEquivalence p := (Canon.IsWeakEquivalence.comp_iff_right
    (Canon.IsWeakEquivalence.of_anodyne (anodyneExtensions_of_rightAnodyne hi))).1
      (hip ▸ hK.isWeakEquivalence_toPt)
  obtain ⟨s, -, hs, -⟩ := exists_rightAnodyne_section
    (hp.rlp_of_isWeakEquivalence_vertexFibre fun σ => by
      have : IsIso (vertexFibre p σ).ι := by
        have : ∀ m, IsIso ((vertexFibre p σ).ι.app m) := fun m => (isIso_iff_bijective _).2
          ⟨fun a b h => Subtype.ext h, fun z =>
            ⟨⟨z, ⟨stdSimplex.objEquiv.symm (SimplexCategory.isTerminalZero.from _),
              eq_of_stdSimplex_zero _ _⟩⟩, rfl⟩⟩
        exact NatIso.isIso_of_isIso_app _
      have : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
        isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
      rw [← terminal.comp_from ((vertexFibre p σ).ι ≫ p)]
      exact ((Canon.IsWeakEquivalence.of_isIso _).comp hpw).comp
        (Canon.IsWeakEquivalence.of_isIso _))
  have : Mono i := rightAnodyne_le_monomorphisms _ hi
  have : Mono s := rightAnodyne_le_monomorphisms _ hs
  have hk : ι₁ ≫ (const x : Z ⊗ Δ[1] ⟶ X) = const x := comp_const _ _
  have hpt : IsColimitCylinder (const x : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X) x := by
    let H : Homotopy (const x : (Δ[0] : SSet.{u}) ⟶ X) (const x) :=
      Homotopy.ofCylinder (const x) (comp_const _ _) (comp_const _ _)
    exact ⟨const x, H, rfl, isColimitCocone_ofHomotopy_of_isTerminal stdSimplex.isTerminalObj₀ H
      (stdSimplex.objEquiv.symm (𝟙 _)) (isEquivalenceEdge_of_edge_eq (e := Edge.id x)
        (congrArg (fun a => X.map (Quiver.Hom.op a) x) (Subsingleton.elim _ _))
        ⟨{ inv := Edge.id x, homInvId := Edge.CompStruct.idComp _,
           invHomId := Edge.CompStruct.idComp _ }⟩)⟩
  have h := (IsColimitCylinder.precomp_iff_rightAnodyne hk s hs).1
    (by rw [comp_const]; exact hpt)
  have h' := (IsColimitCylinder.precomp_iff_rightAnodyne hk i hi).2 h
  rwa [comp_const] at h'

end SSet

namespace Canon.SymmetricMonoidalQuasicategory

open SSet

section

variable {C : SymmetricMonoidalQuasicategory.{u}} {K : SSet.{u}} (hne : Nonempty (K _⦋0⦌))
  (hconst : ∀ (m : ℕ) (x : (C.diagram.obj (SegalGamma.mk m)) _⦋0⦌),
    IsColimitCylinder (const x : K ⊗ Δ[1] ⟶ _) x)
  (hT : ∀ d : K ⟶ C.diagram.obj (SegalGamma.mk 2), PreservesColimitOf C.tensor d)

include hne hconst hT

/-- The maps to `⟨1⟩` preserve colimits of a shape which the tensor product preserves and over
which constant cylinders are colimits. -/
theorem preservesColimitOf_map_one_of_tensor : ∀ {m : ℕ}
    (f : SegalGamma.mk m ⟶ SegalGamma.mk 1) (d : K ⟶ C.diagram.obj (SegalGamma.mk m)),
    PreservesColimitOf (C.diagram.map f) d := by
  have := C.isQuasicategory
  intro m
  induction m with
  | zero =>
    intro f d
    obtain ⟨v⟩ := hne
    let x := d.app (op ⦋0⦌) v
    have hd : AreEquivalentMaps (const x) d := C.areEquivalentMaps_of_proj fun i ↦ i.elim0
    refine PreservesColimitOf.congr_diagram ?_ hd
    exact PreservesColimitOf.of_isColimitCylinder (k := const x) (comp_const _ _)
      (hconst _ x) (by rw [const_comp]; exact hconst _ _)
  | succ m ih =>
    intro g d
    let fL : SegalGamma.mk (m + 1) ⟶ SegalGamma.mk m := ⟨Fin.lastCases none some⟩
    let g' : SegalGamma.mk m ⟶ SegalGamma.mk 1 := ⟨fun i ↦ g.toFun i.castSucc⟩
    have hfL : ∀ i, C.diagram.map fL ≫ C.projMap i = C.projMap i.castSucc := fun i ↦ by
      rw [projMap, ← Functor.map_comp]
      congr 1
      refine SegalGamma.Hom.ext (funext fun j ↦ ?_)
      induction j using Fin.lastCases with
      | last => simp [CategoryStruct.comp, SegalGamma.proj, fL, (Fin.castSucc_lt_last i).ne']
      | cast j => simp [CategoryStruct.comp, SegalGamma.proj, fL]
    have hforget : PreservesColimitOf (C.diagram.map fL ≫ C.diagram.map g') d :=
      (C.preservesColimitOf_of_proj fun i ↦ hfL i ▸ C.preservesColimitOf_proj d _).comp
        (ih g' (d ≫ C.diagram.map fL))
    rcases hg : g.toFun (Fin.last m) with _ | v
    · rw [show g = fL ≫ g' by
        refine SegalGamma.Hom.ext (funext fun j ↦ ?_)
        induction j using Fin.lastCases with
        | last => simp [CategoryStruct.comp, fL, hg]
        | cast j => simp [CategoryStruct.comp, fL, g'], Functor.map_comp]
      exact hforget
    let h : SegalGamma.mk (m + 1) ⟶ SegalGamma.mk 2 :=
      ⟨Fin.lastCases (some 1) fun i ↦ (g.toFun i.castSucc).map fun _ ↦ 0⟩
    have h₀ : C.diagram.map h ≫ C.projMap 0 = C.diagram.map fL ≫ C.diagram.map g' := by
      rw [projMap, ← Functor.map_comp, ← Functor.map_comp]
      congr 1
      refine SegalGamma.Hom.ext (funext fun j ↦ ?_)
      induction j using Fin.lastCases with
      | last => simp [CategoryStruct.comp, SegalGamma.proj, h, fL]
      | cast j =>
        cases hj : g.toFun j.castSucc <;>
          simp [CategoryStruct.comp, SegalGamma.proj, h, fL, g', hj, Fin.fin_one_eq_zero]
    have h₁ : C.diagram.map h ≫ C.projMap 1 = C.projMap (Fin.last m) := by
      rw [projMap, ← Functor.map_comp]
      congr 1
      refine SegalGamma.Hom.ext (funext fun j ↦ ?_)
      induction j using Fin.lastCases with
      | last => simp [CategoryStruct.comp, SegalGamma.proj, h]
      | cast j =>
        cases hj : g.toFun j.castSucc <;>
          simp [CategoryStruct.comp, SegalGamma.proj, h, hj, (Fin.castSucc_lt_last j).ne]
    rw [show g = h ≫ (⟨fun _ ↦ some 0⟩ : SegalGamma.mk 2 ⟶ SegalGamma.mk 1) by
      refine SegalGamma.Hom.ext (funext fun j ↦ ?_)
      induction j using Fin.lastCases with
      | last => simp [CategoryStruct.comp, h, hg, Fin.fin_one_eq_zero v]
      | cast j =>
        cases hj : g.toFun j.castSucc <;>
          simp [CategoryStruct.comp, h, hj, Fin.fin_one_eq_zero], Functor.map_comp]
    refine PreservesColimitOf.comp (C.preservesColimitOf_of_proj fun i ↦ ?_) (hT _)
    fin_cases i
    · exact h₀ ▸ hforget
    · exact h₁ ▸ C.preservesColimitOf_proj d _

/-- Every map of finite pointed sets preserves colimits of a shape which the tensor product
preserves and over which constant cylinders are colimits. -/
theorem preservesColimitOf_map_of_tensor {X Y : SegalGamma} (f : X ⟶ Y)
    (d : K ⟶ C.diagram.obj X) : PreservesColimitOf (C.diagram.map f) d := by
  have := C.isQuasicategory
  obtain ⟨m, rfl⟩ : ∃ m, X = SegalGamma.mk m := ⟨X.card, rfl⟩
  obtain ⟨k, rfl⟩ : ∃ k, Y = SegalGamma.mk k := ⟨Y.card, rfl⟩
  refine C.preservesColimitOf_of_proj fun i ↦ ?_
  rw [projMap, ← Functor.map_comp]
  exact preservesColimitOf_map_one_of_tensor hne hconst hT _ _

end

end Canon.SymmetricMonoidalQuasicategory

namespace InfinityCat

open SSet

variable {C O K K' : SSet.{u}} {r : O ⟶ NFin.{u}} {q : C ⟶ O}

/-- Compatibility with colimits of a shape passes along a right anodyne map out of it. -/
theorem IsCompatibleWithColimitsOfShape.of_rightAnodyne [InnerFibration q] {i : K' ⟶ K}
    (hi : rightAnodyne i) (h : IsCompatibleWithColimitsOfShape K' r q) :
    IsCompatibleWithColimitsOfShape K r q := by
  have : Mono i := rightAnodyne_le_monomorphisms _ hi
  have : ∀ Y, Quasicategory (fibre q Y : SSet.{u}) := fun _ => quasicategory_fibre q _
  refine ⟨fun Y hY d => ?_, fun n Xs Y X e f he hf j V G hG k z hk => ?_⟩
  · obtain ⟨k', z, h₀, hk'⟩ := h.1 Y hY (i ≫ d)
    obtain ⟨k, hk₀, hk₁, hk⟩ := exists_cylinder_extension_rightAnodyne i hi d h₀ hk'.1
    exact ⟨k, z, hk₀, isColimitCocone_iff_isColimitCylinder.2
      ((IsColimitCylinder.precomp_iff_rightAnodyne hk₁ i hi).1
        (hk ▸ isColimitCocone_iff_isColimitCylinder.1 hk'))⟩
  · have h₁ := hk.1
    refine isColimitCocone_iff_isColimitCylinder.2
      ((IsColimitCylinder.precomp_iff_rightAnodyne ?_ i hi).1 ?_)
    · rw [← Category.assoc, h₁, const_comp]
    · rw [← Category.assoc]
      exact isColimitCocone_iff_isColimitCylinder.1 (h.2 n Xs Y X e f he hf j V G hG _ z
        (isColimitCocone_iff_isColimitCylinder.2 ((IsColimitCylinder.precomp_iff_rightAnodyne
          h₁ i hi).2 (isColimitCocone_iff_isColimitCylinder.1 hk))))

end InfinityCat
