/-
Loops in the source of a component equivalence onto edges, from actions by invertible cells.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.LiftCells
import Canon.FusionFieldTheory.Proofs.Boundary.PinnedFamilies
import Canon.FusionFieldTheory.Proofs.Boundary.RepinnedLoops
import Canon.FusionFieldTheory.Proofs.LaxCoslice.ComponentEquivalence

/-!
# Loops from actions through component equivalences

A family of edges over an object which is a weak homotopy equivalence onto a union of components
has, for every action by invertible cells on one of its edges, loops of parameters whose cells are
the action and which multiply alike. Two pinned edges whose underlying edges are in one component
differ by invertible 1-morphisms at the ends.

## Main results

* `FusionFieldTheory.Codiagonal.exists_loops_of_componentEquivalence`: **the loops.**
* `FusionFieldTheory.Boundary.exists_ends_of_π₀_underlying`: **other pins, other marks.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge CobordismLow.DualLink CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Boundary (IsPathCell)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

namespace Codiagonal

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}
  {a b : LabelBicat hC ((1 : ℕ) : SegalGamma)} {z : ((cellsAt C rowLevels).obj pointLevel) _⦋0⦌}
  {e : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} {f g : a ⟶ b}

/-- **Loops from an action.** An action by invertible cells on an edge of a family which is a
weak homotopy equivalence onto a union of components gives loops of parameters with these cells,
multiplying alike. -/
theorem exists_loops_of_componentEquivalence {S : SSet.{0}} [SSet.KanComplex S]
    {τ : S ⟶ edgesOver C z e} (hτ : IsComponentEquivalence τ) {s : S _⦋0⦌}
    (hs : (edgePins C z e).app (op ⦋0⦌) (τ.app (op ⦋0⦌) s) = f.edge)
    {G : Type*} [Mul G] (ρ : G → (f ⟶ f)) [∀ γ, IsIso (ρ γ)]
    (hρ : ∀ γ δ, ρ γ ≫ ρ δ = ρ (γ * δ)) :
    ∃ l : G → (Δ[1] ⟶ S), (∀ γ i, intervalVertex i ≫ l γ = SSet.const s) ∧
      (∀ γ, IsPathCell (ρ γ) (l γ ≫ τ ≫ edgePins C z e)) ∧
      ∀ γ δ, HoArrow.IsComposite (pathArrow (l γ)) (pathArrow (l δ))
        (pathArrow (l (γ * δ))) := by
  obtain ⟨A, φ, i, hφ, hi, rfl⟩ := hτ
  have : SSet.KanComplex (((pinned ((C.obj (1 : ℕ)).cells 1)) _⦋1⦌) _⦋0⦌) :=
    (isMarked_label hC _).isPinned.segal 1 |>.1 0
  have := (isComponentInclusion_edgePins C z e).kanComplex
  choose P hP₀ hP₁ hP using fun γ ↦ exists_edgesOver_path hs hs (ρ γ)
  choose l hl₀ hl₁ hl using fun γ ↦
    exists_path_map_eq hφ hi (x := s) (y := s) (P γ) (hP₀ γ) (hP₁ γ)
  refine ⟨l, fun γ ↦ Fin.forall_fin_two.2 ⟨hl₀ γ, hl₁ γ⟩, fun γ ↦ ?_, fun γ δ ↦ ?_⟩
  · refine (hP γ).trans (congrArg (HoArrow.map _) ?_)
    rw [← pathArrow_map, ← hl, pathArrow_map]
    simp only [Category.assoc]
  · obtain ⟨R, hR₀, hR₁, hR⟩ :=
      exists_isComposite_pathArrow (l γ) (l δ) (hl₀ γ) (hl₁ γ) (hl₀ δ) (hl₁ δ)
    have h := hR.map (constSpaceMap (φ ≫ i))
    rw [pathArrow_map, pathArrow_map, pathArrow_map, hl, hl] at h
    have h' := h.unique (isSegalSpace_const _) (isComposite_pathArrow_edgesOver hs hs (hP₀ γ)
      (hP₁ γ) (hP₀ δ) (hP₁ δ) (hP₀ _) (hP₁ _) (hP γ) (hP δ) (hP _) (hρ γ δ))
    rwa [pathArrow_eq_of_map_eq hφ hi (hR₀.trans (hl₀ _).symm) (hR₁.trans (hl₁ _).symm)
      (h'.trans (hl _).symm)] at hR

end Codiagonal

namespace Boundary

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} {hrows : ∀ a, IsSegalSpace (Y.obj a)}
  {hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}
  {a a' b b' : MarkedBicat (isMarked_pinned hrows hcols)}

/-- **Other pins, other marks.** Two pinned edges with underlying edges in one component differ
by invertible 1-morphisms at their ends. -/
theorem exists_ends_of_π₀_underlying (f : a ⟶ b) (f' : a' ⟶ b')
    (h : SSet.π₀.mk (mapPoint (pinnedι Y) f.edge) =
      SSet.π₀.mk (mapPoint (pinnedι Y) f'.edge)) :
    ∃ (D₀ : a ⟶ a') (D₁ : b ⟶ b'), IsInvertible D₀ ∧ IsInvertible D₁ ∧
      Nonempty (f ≫ D₁ ≅ D₀ ≫ f') := by
  have : SSet.KanComplex ((Y _⦋1⦌) _⦋0⦌) := (hrows (op ⦋1⦌)).1 0
  have : SSet.KanComplex ((Y _⦋0⦌) _⦋0⦌) := (hrows (op ⦋0⦌)).1 0
  obtain ⟨E⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ h
  let P : Δ[1] ⟶ (Y _⦋1⦌) _⦋0⦌ := SSet.yonedaEquiv.symm E.edge
  have hP₀ := intervalVertex_zero_comp_edge E
  have hP₁ := intervalVertex_one_comp_edge E
  let pins : ∀ (c : levelPoint (pinned Y) 1) (v : Fin 2), levelPoint (pinned Y) 0 := fun c v ↦
    (vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) v).app (op ⦋0⦌) c
  have hpins : ∀ (c : levelPoint (pinned Y) 1) (v : Fin 2),
      (SSet.const c : Δ[0] ⟶ _) ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) v =
        SSet.const (pins c v) := fun c v ↦ SSet.const_comp _ _
  have hι : ∀ c : levelPoint (pinned Y) 1,
      (SSet.const c : Δ[0] ⟶ _) ≫ ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌) =
        SSet.const (mapPoint (pinnedι Y) c) := fun c ↦ SSet.const_comp _ _
  have hat : ∀ i : Fin 2, lift (𝟙 (Δ[0] : SSet.{0}))
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ snd _ _ ≫ P = intervalVertex i ≫ P :=
    fun i ↦ lift_snd_assoc _ _ _
  obtain ⟨ψ, y', hψ, -, -, hhom⟩ := exists_isHomotopic_pinned_family 0 1
    (snd (Δ[0] : SSet.{0}) Δ[1] ≫ P) (fun v ↦ P ≫ vertexApp Y (op ⦋1⦌) (op ⦋0⦌) v)
    (fun v ↦ Category.assoc _ _ _) ((hι f.edge).trans ((hat 0).trans hP₀).symm) (hpins f.edge)
    fun v ↦ by
      rw [← Category.assoc, hP₀, SSet.const_comp]
      exact congrArg SSet.const (congrArg (fun t ↦ t.app (op ⦋0⦌) f.edge)
        (congrArg (fun t ↦ t.app (op ⦋0⦌)) ((pinnedι Y).naturality
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op)).symm)
  let c : levelPoint (pinned Y) 1 := SSet.yonedaEquiv ψ
  have hc : SSet.const c = ψ :=
    (SSet.yonedaEquiv_symm_zero c).symm.trans (SSet.yonedaEquiv.symm_apply_apply ψ)
  have hπ : SSet.π₀.mk f.edge = SSet.π₀.mk c := by
    have h' := hhom.π₀_mk_eq (SSet.stdSimplex.obj₀Equiv.symm 0)
    rw [← hc, HigherCat.const_app_vertex, HigherCat.const_app_vertex] at h'
    exact h'
  let f'' : a ⟶ b := ⟨c,
    (IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ hπ)).symm.trans f.start_eq,
    (IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ hπ)).symm.trans f.end_eq⟩
  obtain ⟨i⟩ := HoPoint.nonempty_iso_of_π₀_eq (p := MarkedArr.point f) (q := MarkedArr.point f'') hπ
  obtain ⟨D₀, D₁, κ, hD₀, hD₁, -⟩ := exists_conj_of_repinned (Y := Y) (hrows := hrows)
    (hcols := hcols)
    (Φ := SSet.const c) (Ψ := SSet.const f'.edge)
    ((congrArg (· ≫ _) hc).trans hψ)
    ((hι f'.edge).trans ((hat 1).trans hP₁).symm) (hpins c) (hpins f'.edge)
    (SSet.stdSimplex.obj₀Equiv.symm 0) (f := f'') (f' := f')
    (HigherCat.const_app_vertex _ _).symm (HigherCat.const_app_vertex _ _).symm
  exact ⟨D₀, D₁, hD₀, hD₁, ⟨Bicategory.whiskerRightIso (isoOfCell i) D₁ ≪≫ κ⟩⟩

end Boundary

end FusionFieldTheory
