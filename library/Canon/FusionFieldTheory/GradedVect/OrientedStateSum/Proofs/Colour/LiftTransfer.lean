/-
A component of the source of a component equivalence moved to that of another one.
-/
import Canon.FusionFieldTheory.Proofs.LaxCoslice.ComponentEquivalence
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Full
import Canon.FusionFieldTheory.Proofs.Boundary.LiftLoops

/-!
# Components compared through component equivalences

When two component equivalences into one Kan complex send two points into one component, the
component of the first point maps to the source of the second equivalence, over their common
target up to homotopy, by a component equivalence. In particular it has the same loops and the
same higher homotopy as the component of the second point.

## Main results

* `FusionFieldTheory.IsComponentEquivalence.exists_over`: **the map of the component.**
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismLow.DualLink

noncomputable section

namespace FusionFieldTheory

variable {S K E : SSet.{0}} [SSet.KanComplex S] [SSet.KanComplex K] [SSet.KanComplex E]
  {a : S ⟶ E} {b : K ⟶ E}

/-- **The map of a component.** The component of `s` maps to `K` over `E` up to homotopy by a
component equivalence, taking `s` into the component of `t`. -/
theorem IsComponentEquivalence.exists_over (ha : IsComponentEquivalence a)
    (hb : IsComponentEquivalence b) {s : S _⦋0⦌} {t : K _⦋0⦌}
    (h : SSet.π₀.mk (a.app (op ⦋0⦌) s) = SSet.π₀.mk (b.app (op ⦋0⦌) t)) :
    ∃ (S₀ : SSet.{0}) (i : S₀ ⟶ S) (θ : S₀ ⟶ K) (s₀ : S₀ _⦋0⦌),
      IsComponentInclusion i ∧ i.app (op ⦋0⦌) s₀ = s ∧
        (∀ x : S₀ _⦋0⦌, SSet.π₀.mk (i.app (op ⦋0⦌) x) = SSet.π₀.mk s) ∧
        IsComponentEquivalence θ ∧
        SSet.π₀.mk (θ.app (op ⦋0⦌) s₀) = SSet.π₀.mk t ∧
        Canon.IsHomotopic (θ ≫ b) (i ≫ a) := by
  obtain ⟨A, φ, iA, hφ, hA, rfl⟩ := ha
  obtain ⟨B, ψ, j, hψ, hB, rfl⟩ := hb
  have := hA.kanComplex
  have := hB.kanComplex
  obtain ⟨ψ', h₁, h₂⟩ := hψ.exists_homotopyInverse
  let P : Set (S _⦋0⦌) := {x | SSet.π₀.mk x = SSet.π₀.mk s}
  let Q : Set (A _⦋0⦌) := {y | SSet.π₀.mk y = SSet.π₀.mk (φ.app (op ⦋0⦌) s)}
  have hP := isComponentInclusion_fullSubcomplex P fun _ _ e hx => e.symm.trans hx
  have hQ := isComponentInclusion_fullSubcomplex Q fun _ _ e hy => e.symm.trans hy
  obtain ⟨φ₀, hφ₀⟩ := hQ.exists_lift ((InfinityCat.fullSubcomplex S P).ι ≫ φ) fun x =>
    ⟨⟨_, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2
      (HigherCat.Bridge.π₀_mk_app_eq φ ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 x.2))⟩, rfl⟩
  obtain ⟨g, hg⟩ := hB.exists_lift ((InfinityCat.fullSubcomplex A Q).ι ≫ iA) fun y =>
    (hB.mem_range_of_π₀_eq (((HigherCat.Bridge.π₀_mk_app_eq iA
      ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 y.2)).trans h).symm)).1
      ⟨ψ.app (op ⦋0⦌) t, rfl⟩
  have hw : IsWeakEquivalence φ₀ := hP.isWeakEquivalence hQ hφ₀ (by
    rintro x ⟨⟨z, hz⟩, rfl : z = _⟩
    refine ⟨⟨x, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 (hφ.bijective_mapπ₀.1 ?_)⟩, rfl⟩
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 hz) hφ
  have hgj : ∀ l x, j.app l (g.app l x) =
      ((InfinityCat.fullSubcomplex A Q).ι ≫ iA).app l x :=
    fun l x => congrArg (fun k => k.app l x) hg
  have hgi : IsComponentInclusion g :=
    { injective := fun l x y e => (hQ.comp hA).injective l
        ((hgj l x).symm.trans ((congrArg (j.app l) e).trans (hgj l y)))
      mem_range := by
        rintro m z v ⟨r, hr⟩
        obtain ⟨w, hw'⟩ := (hQ.comp hA).mem_range (j.app _ z) v
          ⟨r, (hgj _ r).symm.trans ((congrArg (j.app _) hr).trans
            (NatTrans.naturality_apply j _ z))⟩
        exact ⟨w, hB.injective _ ((hgj _ w).trans hw')⟩ }
  have hθ : IsComponentEquivalence (φ₀ ≫ g ≫ ψ') := by
    have : IsWeakEquivalence ψ' := isWeakEquivalence_of_homotopyInverse ψ' ψ h₂ h₁
    rw [← Category.assoc]
    exact IsComponentEquivalence.comp_isWeakEquivalence ⟨_, φ₀, g, hw, hgi, rfl⟩ this
  obtain ⟨H⟩ := nonempty_homotopy_of_mk_eq h₂
  have hover : Canon.IsHomotopic ((φ₀ ≫ g ≫ ψ') ≫ ψ ≫ j)
      ((InfinityCat.fullSubcomplex S P).ι ≫ φ ≫ iA) := by
    refine (Canon.IsHomotopic.of_eq (by simp only [Category.assoc])).trans
      (((((Canon.IsHomotopic.of_homotopy H.h H.h₀ H.h₁).postcomp j).precomp g).precomp φ₀).trans
        (Canon.IsHomotopic.of_eq ?_))
    rw [Category.id_comp, hg, ← Category.assoc, hφ₀, Category.assoc]
  refine ⟨_, (InfinityCat.fullSubcomplex S P).ι, φ₀ ≫ g ≫ ψ',
    ⟨s, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 rfl⟩, hP, rfl,
    fun x => (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 x.2, hθ, ?_, hover⟩
  refine hψ.bijective_mapπ₀.1
    (CobordismLow.DimensionTwo.DualPart.injective_mapπ₀_of_componentInclusion hB ?_)
  simp only [SSet.mapπ₀_mk]
  exact (hover.π₀_mk_eq _).trans h

end FusionFieldTheory
