/-
The skein algebra of a free group of finite rank is reduced.
-/
import Canon.Lemmas.CharacterVariety.SurfaceGroup.SkeinReduced

/-!
# The skein algebra of a free group of finite rank is reduced

The free group on `x₁, …, xₙ` is a retract of the surface group
`⟨a₁, b₁, …, aₙ, bₙ | [a₁, b₁] ⋯ [aₙ, bₙ]⟩`: send `xᵢ` to `aᵢ`, and back `aᵢ` to `xᵢ` and `bᵢ` to
`1`, which kills every commutator of the relator.  The skein algebra over `ℂ` of the surface
group is reduced (`CharacterVariety.isReduced_groupSkeinAlgebra_surfaceRelator`) and reducedness
passes to retracts (`CharacterVariety.GroupSkeinAlgebra.isReduced_of_retract`).

## Main results

* `CharacterVariety.isReduced_groupSkeinAlgebra_freeGroup`: the skein algebra over `ℂ` of a free
  group on a finite type has no nilpotent elements.
-/

namespace CharacterVariety

open Surface (surfaceRelator)

/-- The homomorphism from the free group of rank `n` to the surface group of genus `n` that
sends the `i`-th generator to `aᵢ`. -/
noncomputable def freeGroupToSurfaceGroup (n : ℕ) :
    FreeGroup (Fin n) →* PresentedGroup {surfaceRelator n} :=
  FreeGroup.lift fun i => PresentedGroup.of (Sum.inl i)

/-- The assignment `aᵢ ↦ xᵢ`, `bᵢ ↦ 1` kills the relator of the surface group of genus `n`. -/
theorem lift_elim_surfaceRelator (n : ℕ) :
    FreeGroup.lift
        (fun x : Fin n ⊕ Fin n => Sum.elim (fun i => FreeGroup.of i) (fun _ => 1) x)
        (surfaceRelator n) = (1 : FreeGroup (Fin n)) := by
  rw [surfaceRelator, map_list_prod, List.map_ofFn]
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
  simp

/-- The homomorphism from the surface group of genus `n` to the free group of rank `n` that
sends `aᵢ` to the `i`-th generator and `bᵢ` to `1`. -/
noncomputable def surfaceGroupToFreeGroup (n : ℕ) :
    PresentedGroup {surfaceRelator n} →* FreeGroup (Fin n) :=
  PresentedGroup.toGroup
    (f := fun x : Fin n ⊕ Fin n => Sum.elim (fun i => FreeGroup.of i) (fun _ => 1) x)
    (by
      intro r hr
      rw [Set.mem_singleton_iff.1 hr]
      exact lift_elim_surfaceRelator n)

/-- The free group of rank `n` is a retract of the surface group of genus `n`. -/
theorem surfaceGroupToFreeGroup_freeGroupToSurfaceGroup (n : ℕ) (x : FreeGroup (Fin n)) :
    surfaceGroupToFreeGroup n (freeGroupToSurfaceGroup n x) = x := by
  have h : (surfaceGroupToFreeGroup n).comp (freeGroupToSurfaceGroup n) = MonoidHom.id _ := by
    ext i
    simp [surfaceGroupToFreeGroup, freeGroupToSurfaceGroup]
  exact DFunLike.congr_fun h x

/-- **The skein algebra over `ℂ` of a free group on a finite type is reduced**: the free group
is a retract of a surface group, whose skein algebra is reduced. -/
theorem isReduced_groupSkeinAlgebra_freeGroup (β : Type*) [Finite β] :
    IsReduced (GroupSkeinAlgebra ℂ (FreeGroup β)) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin β
  have hn : IsReduced (GroupSkeinAlgebra ℂ (FreeGroup (Fin n))) :=
    GroupSkeinAlgebra.isReduced_of_retract (freeGroupToSurfaceGroup n)
      (surfaceGroupToFreeGroup n) (surfaceGroupToFreeGroup_freeGroupToSurfaceGroup n)
      (isReduced_groupSkeinAlgebra_surfaceRelator n)
  exact GroupSkeinAlgebra.isReduced_of_retract (FreeGroup.freeGroupCongr e).toMonoidHom
    (FreeGroup.freeGroupCongr e).symm.toMonoidHom
    (fun a => (FreeGroup.freeGroupCongr e).symm_apply_apply a) hn

end CharacterVariety
