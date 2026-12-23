/-
Complete Segal spaces from homotopy monomorphisms.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.DegeneracyLevels
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.SquareFibres
import Canon.Lemmas.HigherCat.TwoFold.Lines

/-!
# Complete Segal spaces from homotopy monomorphisms

## Main results

* `HigherCat.Bridge.isHomotopyPullback_diag_of_square`: homotopy monomorphisms are stable under
  homotopy base change.
* `HigherCat.Bridge.isCompleteSegalSpace_of_diag`: a Segal space is complete if its degenerate
  arrows form a homotopy monomorphism and are, up to paths, all invertible arrows.
* `HigherCat.Bridge.isCompleteSegalSpace_of_square`: completeness passes to a Segal space with
  homotopy monomorphisms to a base change of a complete one.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

section Square

variable {W X Y Z : SSet.{u}} [SSet.KanComplex Y] {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- Homotopy monomorphisms are stable under homotopy base change. -/
theorem isHomotopyPullback_diag_of_square [SSet.KanComplex W] (h : IsHomotopyPullback a b f g)
    (hg : IsHomotopyPullback (𝟙 Y) (𝟙 Y) g g) : IsHomotopyPullback (𝟙 W) (𝟙 W) a a := by
  refine (isHomotopyPullback_paste_iff ((isHomotopyPullback_flip_iff _ _ _ _).1 h) (c := 𝟙 W)
    (d := 𝟙 W) rfl).2 ?_
  have := (isHomotopyPullback_paste_iff hg (c := b) (d := 𝟙 W) (h := b) (by simp)).1
    ((isHomotopyPullback_flip_iff _ _ _ _).1 (isHomotopyPullback_id_left b))
  rwa [h.w, Category.id_comp, ← Category.comp_id b]

/-- A homotopy pullback square has, up to paths, a point over two points with images in one
component. -/
theorem exists_π₀_of_isHomotopyPullback [SSet.KanComplex X] [SSet.KanComplex Z]
    (h : IsHomotopyPullback a b f g) {x : X _⦋0⦌} {y : Y _⦋0⦌}
    (e : SSet.π₀.mk (f.app _ x) = SSet.π₀.mk (g.app _ y)) : ∃ w : W _⦋0⦌,
      SSet.π₀.mk (a.app _ w) = SSet.π₀.mk x ∧ SSet.π₀.mk (b.app _ w) = SSet.π₀.mk y := by
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ e
  obtain ⟨q, h₀, h₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).2 ⟨e⟩
  let p : Δ[0] ⟶ hoPullback f g := hoPullback.mk (SSet.const x) (SSet.const y) q
    (by rw [h₀, SSet.const_comp]) (by rw [h₁, SSet.const_comp])
  obtain ⟨w, hw⟩ := h.isWeakEquivalence_lift.bijective_mapπ₀.2 (SSet.π₀.mk (SSet.yonedaEquiv p))
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective w
  have h₁ := congrArg (SSet.mapπ₀ (hoPullback.fst f g)) hw
  have h₂ := congrArg (SSet.mapπ₀ (hoPullback.snd f g)) hw
  rw [← SSet.mapπ₀_comp_apply, hoPullback.lift_fst, SSet.mapπ₀_mk, SSet.mapπ₀_mk,
    ← SSet.yonedaEquiv_comp, hoPullback.mk_fst, SSet.yonedaEquiv_const] at h₁
  rw [← SSet.mapπ₀_comp_apply, hoPullback.lift_snd, SSet.mapπ₀_mk, SSet.mapπ₀_mk,
    ← SSet.yonedaEquiv_comp, hoPullback.mk_snd, SSet.yonedaEquiv_const] at h₂
  exact ⟨w, h₁, h₂⟩

end Square

/-- A Segal space is complete if its degenerate arrows form a homotopy monomorphism and, up to paths
of arrows, the invertible arrows are degenerate. -/
theorem isCompleteSegalSpace_of_diag {X : SimplicialObject SSet.{u}} (hX : IsSegalSpace X)
    (hd : IsHomotopyPullback (𝟙 _) (𝟙 _) (X.σ (0 : Fin 1)) (X.σ (0 : Fin 1)))
    (hs : ∀ e : (X _⦋1⦌) _⦋0⦌, IsInvertible X e →
      ∃ x : (X _⦋0⦌) _⦋0⦌, SSet.π₀.mk ((X.σ 0).app (op ⦋0⦌) x) = SSet.π₀.mk e) :
    IsCompleteSegalSpace X := by
  have := hX.1 0
  have := hX.1 1
  have := kanComplex_invSpace hX.1
  have := fibration_invSpace_ι hX.1
  have hι : IsHomotopyPullback (𝟙 _) (𝟙 _) (invSpace X).ι (invSpace X).ι :=
    isHomotopyPullback_diag_of_mono _
  refine ⟨hX, isWeakEquivalence_of_diag
    (isHomotopyPullback_diag_of_comp hι (by rwa [toInvSpace_ι])) fun c => ?_⟩
  obtain ⟨e, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨x, hx⟩ := hs _ (isInvertible_of_mem_invSpace e.2)
  refine ⟨SSet.π₀.mk x, mapπ₀_injective_of_diag hι ?_⟩
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  exact hx

/-- A Segal space `T` with homotopy monomorphisms to a simplicial space `F` over a complete Segal
space is complete, if the degeneracy of `F` is a base change up to homotopy. -/
theorem isCompleteSegalSpace_of_square {T F E : SimplicialObject SSet.{u}} (hT : IsSegalSpace T)
    (hE : IsCompleteSegalSpace E) (ψ : T ⟶ F) (ι : F ⟶ E) [SSet.KanComplex (F _⦋0⦌)]
    [SSet.KanComplex (F _⦋1⦌)]
    (h₀ : IsHomotopyPullback (𝟙 _) (𝟙 _) (ψ.app (op ⦋0⦌)) (ψ.app (op ⦋0⦌)))
    (h₁ : IsHomotopyPullback (𝟙 _) (𝟙 _) (ψ.app (op ⦋1⦌)) (ψ.app (op ⦋1⦌)))
    (sq : IsHomotopyPullback (F.σ (0 : Fin 1)) (ι.app (op ⦋0⦌)) (ι.app (op ⦋1⦌))
      (E.σ (0 : Fin 1))) : IsCompleteSegalSpace T := by
  have := hT.1 0
  have := hT.1 1
  have := hE.1.1 0
  have := hE.1.1 1
  have hσ : T.σ (0 : Fin 1) ≫ ψ.app (op ⦋1⦌) = ψ.app (op ⦋0⦌) ≫ F.σ 0 := ψ.naturality _
  have hδ : T.δ (1 : Fin 2) ≫ ψ.app (op ⦋0⦌) = ψ.app (op ⦋1⦌) ≫ F.δ 1 := ψ.naturality _
  refine isCompleteSegalSpace_of_diag hT (isHomotopyPullback_diag_of_comp h₁ (hσ ▸
    isHomotopyPullback_diag_comp h₀ (isHomotopyPullback_diag_of_square sq
      (isHomotopyPullback_diag_σ_zero hE)))) fun α hα => ?_
  obtain ⟨x, hx⟩ := exists_π₀_mk_σ_eq hE (hα.map (ψ ≫ ι))
  obtain ⟨w, hw, -⟩ := exists_π₀_of_isHomotopyPullback sq (x := (ψ.app (op ⦋1⦌)).app _ α) hx.symm
  refine ⟨(T.δ 1).app _ α, mapπ₀_injective_of_diag h₁ ?_⟩
  have hF : F.σ (0 : Fin 1) ≫ F.δ 1 ≫ F.σ 0 = F.σ 0 := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (F.δ_comp_σ_succ (i := 0))).trans (Category.id_comp _))
  have hψ : T.δ (1 : Fin 2) ≫ T.σ 0 ≫ ψ.app (op ⦋1⦌) = ψ.app (op ⦋1⦌) ≫ F.δ 1 ≫ F.σ 0 := by
    rw [hσ, ← Category.assoc, hδ, Category.assoc]
  have h := congrArg (SSet.mapπ₀ (F.δ 1 ≫ F.σ 0)) hw
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← NatTrans.comp_app_apply, hF, hw, ← NatTrans.comp_app_apply,
    ← hψ] at h
  exact h.symm

end HigherCat.Bridge
