import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Defs
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Planar

noncomputable section
open Set Topology Complex ComplexConjugate ExtendedSurface ModularFunctor
open ModularFunctor.LabelSet
open scoped Real unitInterval Classical

namespace StandardSurfaceConstruction

namespace Disjoint

/-- the map induced on `H₁` by a homeomorphism is surjective -/
theorem h1_surj {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    Function.Surjective (realH1MapHomeomorph e) := by
  intro y
  refine ⟨realH1MapHomeomorph e.symm y, ?_⟩
  have h := realH1MapHomeomorph_trans e.symm e
  rw [Homeomorph.symm_trans_self, realH1MapHomeomorph_refl] at h
  exact (LinearMap.congr_fun h y).symm

end Disjoint

theorem disjEx : RealEx → RealFacts → SumGood → SumEx → KnGood → H1Sum → DisjEx := by
  intro hRE _ hSG hSE hKG hH1 n n' S S' hn hn'
  have hK := (hKG n hn).1
  have hK' := (hKG n' hn').1
  obtain ⟨W, ⟨RW⟩, hWf, hWl⟩ := hRE _ _ _ (hSG _ _ _ _ _ _ hK hK') ((crossFree_Kn n).sum (crossFree_Kn n'))
  obtain ⟨e, -, -, hl, hr, hsub, hoi, hor⟩ :=
    hSE _ _ _ _ (Kn n) (Kn n') _ _ W S.real S'.real RW hK hK'
  have hl' : ∀ i t, e (W.param (RW.idx (Sum.inl i)) t) =
      Sum.inl (S.Q.param (S.Q.numbering i) t) := fun i t => by rw [S.numbering_eq]; exact hl i t
  have hr' : ∀ i t, e (W.param (RW.idx (Sum.inr i)) t) =
      Sum.inr (S'.Q.param (S'.Q.numbering i) t) := fun i t => by
    rw [S'.numbering_eq]; exact hr i t
  refine ⟨W, RW, e, hWf, hWl, hl', hr', hsub, fun L _ a => ?_⟩
  dsimp only [LabeledExtendedSurface.IsDisjointUnionVia, StandardSurface.labeled]
  refine ⟨⟨?_, ?_, ?_, ?_, hoi, hor, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hWl, Submodule.map_top, LinearMap.range_eq_top.mpr (Disjoint.h1_surj e),
      disjointUnionLagrangian, S.lag, S'.lag, Submodule.map_top, Submodule.map_top]
    exact (hH1 _ _).symm
  · intro x y; simp [hWf, S.Q.form_eq_zero]
  · intro x y; simp [hWf, S'.Q.form_eq_zero]
  · intro x y; simp [hWf]
  · intro j
    obtain ⟨k, rfl⟩ := RW.idx.surjective j
    rcases k with i | i
    · exact Or.inl ⟨_, hl' i⟩
    · exact Or.inr ⟨_, hr' i⟩
  · intro i
    obtain ⟨k, rfl⟩ := S.Q.numbering.surjective i
    exact ⟨_, hl' k⟩
  · intro i
    obtain ⟨k, rfl⟩ := S'.Q.numbering.surjective i
    exact ⟨_, hr' k⟩
  · intro _ _ _; rfl
  · intro _ _ _; rfl

end StandardSurfaceConstruction

end
