/-
Lifting maps of diagrams along a weak equivalence with a given restriction.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.CutLines
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ResolvedCells

/-!
# Relative lifts of maps of diagrams

Let a levelwise weak equivalence of fibrant diagrams carry a given map on a part to one through a
contractible diagram. A map of the whole to the second diagram whose restriction goes through the
contractible one lifts to a map to the first with exactly the given restriction. Its image is
homotopic to the given map by a homotopy which on the part goes through the contractible diagram.

## Main results

* `FusionFieldTheory.exists_homotopy_of_edge`: edges of mapping spaces as homotopies.
* `FusionFieldTheory.exists_relative_lift`: **the lift.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift toUnit)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory

variable {J : Type} [SmallCategory J] {B U R S V : J ⥤ SSet.{0}}

/-- A homotopy natural in the index as an edge of the mapping space. -/
abbrev toEdge (e : B ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ R) : Δ[1] ⟶ Canon.mapSpace B R :=
  SSet.yonedaEquiv.symm (show (Canon.mapSpace B R) _⦋1⦌ from e)

/-- The ends of an edge of a mapping space, as those of the homotopy which it is. -/
theorem homotopy_end_of_edge (e : B ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ R) (f : B ⟶ R) (i : Fin 2)
    (h : SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) ≫
        toEdge e =
      SSet.yonedaEquiv.symm (Canon.mapSpace.ofHom f)) (j : J) :
    lift (𝟙 (B.obj j)) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ e.app j = f.app j := by
  let θ : (Δ[0] : SSet.{0}) ⟶ Δ[1] :=
    SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
  have h' : (Canon.mapSpace B R).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op e =
      Canon.mapSpace.ofHom f := by
    have h₁ := congrArg SSet.yonedaEquiv h
    rw [SSet.const_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h₁
    exact h₁
  have hj := congrArg (fun t : (Canon.mapSpace B R) _⦋0⦌ ↦
    lift (𝟙 (B.obj j)) (SSet.stdSimplex.isTerminalObj₀.from (B.obj j)) ≫ t.app j) h'
  have hv : SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) =
      SSet.stdSimplex.isTerminalObj₀.from (B.obj j) ≫ θ := by
    refine SSet.hom_ext fun l ↦ ?_
    ext x
    rfl
  have hl : lift (𝟙 (B.obj j)) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) =
      lift (𝟙 (B.obj j)) (SSet.stdSimplex.isTerminalObj₀.from (B.obj j)) ≫ (B.obj j ◁ θ) :=
    (congrArg (lift (𝟙 (B.obj j))) hv).trans
      (CartesianMonoidalCategory.lift_whiskerLeft _ _ _).symm
  exact (congrArg (· ≫ e.app j) hl).trans ((Category.assoc _ _ _).trans (hj.trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (CartesianMonoidalCategory.lift_fst _ _)).trans (Category.id_comp _)))))

/-- **An edge between two maps as a homotopy natural in the index.** -/
theorem exists_homotopy_of_edge {f g : B ⟶ R} (γ : Δ[1] ⟶ Canon.mapSpace B R)
    (h₀ : SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ γ =
      SSet.yonedaEquiv.symm (Canon.mapSpace.ofHom f))
    (h₁ : SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) ≫ γ =
      SSet.yonedaEquiv.symm (Canon.mapSpace.ofHom g)) :
    ∃ e : B ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ R,
      toEdge e = γ ∧
      (∀ j, SSet.ι₀ ≫ e.app j = f.app j) ∧ ∀ j, SSet.ι₁ ≫ e.app j = g.app j :=
  ⟨SSet.yonedaEquiv γ, Equiv.symm_apply_apply _ _,
    homotopy_end_of_edge _ f 0 ((congrArg (_ ≫ ·) (Equiv.symm_apply_apply _ γ)).trans h₀),
    homotopy_end_of_edge _ g 1 ((congrArg (_ ≫ ·) (Equiv.symm_apply_apply _ γ)).trans h₁)⟩

/-- Paths of points are determined by their edges. -/
theorem ofHom_injective {X : SSet.{0}} {γ γ' : Δ[1] ⟶ X}
    (h : pathSpace.ofHom γ = pathSpace.ofHom γ') : γ = γ' := by
  have h' := congrArg (lift (𝟙 Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) ≫ ·)
    (MonoidalClosed.curry_injective h)
  simpa [CartesianMonoidalCategory.lift_fst_assoc] using h'

/-- **The relative lift.** See the module's doc. -/
theorem exists_relative_lift (hS : Canon.IsInjectivelyFibrant S)
    (hR : Canon.IsInjectivelyFibrant R) (hV : Canon.IsInjectivelyFibrant V)
    (hc : Canon.IsLevelwiseWeakEquivalence (toUnit V)) (j : U ⟶ B) [Mono j] (η : S ⟶ R)
    (hη : Canon.IsLevelwiseWeakEquivalence η) (v : V ⟶ R) (s : U ⟶ S) (σ a : U ⟶ V)
    (hs : s ≫ η = σ ≫ v) (x : B ⟶ R) (hx : j ≫ x = a ≫ v) :
    ∃ g : B ⟶ S, j ≫ g = s ∧
      ∃ (H : B ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ R)
        (K : U ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ V),
        Functor.whiskerRight j _ ≫ H = K ≫ v ∧
          (∀ d, SSet.ι₀ ≫ H.app d = g.app d ≫ η.app d) ∧
          (∀ d, SSet.ι₁ ≫ H.app d = x.app d) ∧
          (∀ d, SSet.ι₀ ≫ K.app d = σ.app d) ∧ ∀ d, SSet.ι₁ ≫ K.app d = a.app d := by
  have := Canon.mapSpace.kanComplex (X := B) hS
  have := Canon.mapSpace.kanComplex (X := B) hR
  have := Canon.mapSpace.kanComplex (X := U) hS
  have := Canon.mapSpace.kanComplex (X := U) hR
  have := Canon.mapSpace.kanComplex (X := U) hV
  have := Canon.mapSpace.fibration_precomp j hS
  have := Canon.mapSpace.fibration_precomp j hR
  have hU : Canon.IsInjectivelyFibrant (𝟙_ (J ⥤ SSet.{0})) := fun _ A _ _ _ _ ↦
    ⟨toUnit A, CartesianMonoidalCategory.toUnit_unique _ _⟩
  have hσ : SameClass σ a := sameClass_of_postcomp hV hU hc
    (congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t))
      (CartesianMonoidalCategory.toUnit_unique _ _))
  obtain ⟨E⟩ := Canon.nonempty_edge_of_π₀_mk_eq hσ
  let κ : Δ[1] ⟶ Canon.mapSpace U V := SSet.yonedaEquiv.symm E.edge
  have hend : ∀ (i : Fin 2) (f : U ⟶ V),
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) ≫ κ =
        SSet.yonedaEquiv.symm (Canon.mapSpace.ofHom f) ↔
      κ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i) = Canon.mapSpace.ofHom f := fun i f ↦ by
    rw [SSet.const_comp]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := congrArg SSet.yonedaEquiv h
      rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at this
    · apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply, h]
  have hκ₀ : SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ κ =
      SSet.yonedaEquiv.symm (Canon.mapSpace.ofHom σ) := by
    refine (hend 0 σ).2 (Eq.trans ?_ E.src_eq)
    exact congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ ↦ (Canon.mapSpace U V).map θ.op E.edge)
      (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1)
  have hκ₁ : SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) ≫ κ =
      SSet.yonedaEquiv.symm (Canon.mapSpace.ofHom a) := by
    refine (hend 1 a).2 (Eq.trans ?_ E.tgt_eq)
    exact congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ ↦ (Canon.mapSpace U V).map θ.op E.edge)
      (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0)
  have hpt : ∀ {X Y : J ⥤ SSet.{0}} (f : X ⟶ Y) {W : J ⥤ SSet.{0}} (t : W ⟶ X),
      SSet.yonedaEquiv.symm (Canon.mapSpace.ofHom t) ≫ Canon.mapSpace.postcomp W f =
        SSet.yonedaEquiv.symm (Canon.mapSpace.ofHom (t ≫ f)) := by
    intro X Y f W t
    rw [SSet.yonedaEquiv_symm_comp, Canon.mapSpace.postcomp_ofHom]
  have hw : ∀ W : J ⥤ SSet.{0}, HigherCat.IsWeakEquivalence (Canon.mapSpace.postcomp W η) :=
    fun W ↦ (Bridge.isWeakEquivalence_iff _).1
      (Canon.mapSpace.isWeakEquivalence_postcomp_of_levelwise hη hS hR W)
  obtain ⟨D, δ, hD, hδ₀, hδ₁, hδ⟩ := exists_lift_of_square
    (p := Canon.mapSpace.precomp j S) (q := Canon.mapSpace.precomp j R)
    (a := Canon.mapSpace.postcomp B η) (a₁ := Canon.mapSpace.postcomp U η) rfl (hw B) (hw U)
    (SSet.yonedaEquiv.symm (Canon.mapSpace.ofHom s))
    (SSet.yonedaEquiv.symm (Canon.mapSpace.ofHom x))
    (pathSpace.ofHom (κ ≫ Canon.mapSpace.postcomp U v))
    (by rw [pathSpace.ofHom_ev, ← Category.assoc, hκ₀, hpt, hpt, hs])
    (by
      rw [pathSpace.ofHom_ev, ← Category.assoc, hκ₁, hpt, SSet.yonedaEquiv_symm_comp,
        Canon.mapSpace.precomp_ofHom, hx])
  obtain ⟨g, hg⟩ := Canon.mapSpace.ofHom_surjective (SSet.yonedaEquiv D)
  obtain rfl : D = SSet.yonedaEquiv.symm (Canon.mapSpace.ofHom g) :=
    (SSet.yonedaEquiv.symm_apply_apply D).symm.trans (congrArg _ hg.symm)
  rw [SSet.yonedaEquiv_symm_comp, Canon.mapSpace.precomp_ofHom] at hD
  obtain ⟨γ, rfl⟩ := pathSpace.exists_ofHom_eq δ
  rw [pathSpace.ofHom_ev] at hδ₀ hδ₁
  obtain ⟨H, rfl, hH₀, hH₁⟩ := exists_homotopy_of_edge γ (hδ₀.trans (hpt η g)) hδ₁
  obtain ⟨K, hK, hK₀, hK₁⟩ := exists_homotopy_of_edge κ hκ₀ hκ₁
  refine ⟨g, Canon.mapSpace.ofHom_injective (SSet.yonedaEquiv.symm.injective hD), H, K, ?_,
    fun d ↦ (hH₀ d).trans (NatTrans.comp_app g η d), hH₁, hK₀, hK₁⟩
  have hq : toEdge H ≫ Canon.mapSpace.precomp j R =
      κ ≫ Canon.mapSpace.postcomp U v :=
    ofHom_injective (Eq.trans (by
      rw [pathSpace.ofHom, pathSpace.ofHom, ← Category.assoc,
        MonoidalClosed.curry_natural_right]) hδ)
  rw [← hK, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp] at hq
  exact SSet.yonedaEquiv.symm.injective hq

end FusionFieldTheory
