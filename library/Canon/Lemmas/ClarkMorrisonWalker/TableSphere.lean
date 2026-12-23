/-
Spheres in surfaces given by tables.
-/
import Canon.Lemmas.ClarkMorrisonWalker.FreeSphere
import Canon.Lemmas.ClarkMorrisonWalker.TableLabels

/-!
# Spheres in surfaces given by tables

If two surfaces between states given by tables glue to a surface with a closed region of Euler
characteristic two that no seam borders, their composite is zero.

## Main results

* `ClarkMorrisonWalker.TableLabels.ofSurface_comp_eq_zero`: such a composite is zero.
-/

noncomputable section

namespace ClarkMorrisonWalker.TableLabels

open CategoryTheory Sum Function Diagram Diagram.PD

variable {D D' D'' : PD} {o : D.Orientation} {o' : D'.Orientation} {o'' : D''.Orientation}
  {s : D.State} {s' : D'.State} {s'' : D''.State}
  {mate : D.StateMark o s ⊕ D'.StateMark o' s' → D.StateMark o s ⊕ D'.StateMark o' s'}
  {mate' : D'.StateMark o' s' ⊕ D''.StateMark o'' s'' →
    D'.StateMark o' s' ⊕ D''.StateMark o'' s''}
  {join : TwoPoint D D' → TwoPoint D D' → Prop}
  {join' : TwoPoint D' D'' → TwoPoint D' D'' → Prop}
  {h : IsSeamPairing (stateMate mate)} {h' : IsSeamPairing (stateMate mate')}
  {n n' k k' G z : ℕ}
  {L : PointLabelling mate join (Fin n)} {L' : PointLabelling mate' join' (Fin n')}

/-- **A composite with a free sphere is zero.** -/
theorem ofSurface_comp_eq_zero {R : Type} [CommRing R] {ω : Rˣ}
    (Γ : GlueLabelling L L' (Fin G)) (Λ : SeamLabelling mate mate' (Fin z))
    (M : PointLabelling mate (fun _ _ => False) (Fin k))
    (M' : PointLabelling mate' (fun _ _ => False) (Fin k'))
    (ρ : Fin k → Fin n) (ρ' : Fin k' → Fin n')
    (hρ : ∀ p, ρ (M.label p) = L.label p) (hρ' : ∀ p, ρ' (M'.label p) = L'.label p)
    (r : Fin G) (hbot : ∀ p, Γ.glue (inl (L.label (inl p))) ≠ r)
    (htop : ∀ p, Γ.glue (inr (L'.label (inr p))) ≠ r) (hside : ∀ y i, Γ.side (Λ.rep y) i ≠ r)
    (heuler : Γ.eulerValue ρ ρ' r = 2) :
    (DisCob.ofSurface (stateSurface h join) : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) ≫
      DisCob.ofSurface (stateSurface h' join') = 0 := by
  refine (DisCob.ofCobordism_comp _ _).trans
    (ofSurface_eq_zero_of_sphere ((stateSurface h join).comp (stateSurface h' join'))
      (Γ.equiv.symm r) (fun p e => ?_) ?_ ?_)
  · have e' := (congrArg Γ.equiv e).trans (Γ.equiv.apply_symm_apply r)
    rcases p with c | c | ⟨y, i⟩
    · exact hbot _ e'
    · exact htop _ e'
    · obtain ⟨y, rfl⟩ := (Λ.equiv (h := h) (h' := h') (join := join)
        (join' := join')).symm.surjective y
      exact hside y i ((Γ.toLabel_sideRegion (Λ.rep y) i).symm.trans e')
  · rw [Γ.euler_comp M M' hρ hρ', Equiv.apply_symm_apply]
    exact heuler
  · show fiberSum (Sum.elim (fun _ => 0) fun _ => 0) _ _ = 0
    simp [fiberSum]

end ClarkMorrisonWalker.TableLabels

end
