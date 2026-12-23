/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Statements
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Assembly.CollarLaws
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Assembly.Kernel
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Assembly.Laws
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Closed.Invariant
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Relative.Main
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.TuraevViro.Theory

/-!
# The state sum HQFT

Representatives of the simple objects give every mark of an X-surface its colourings and every
filling of an X-cobordism its value.  The matrices of fillings between the projections of the
marks form a matrix kernel, whose theory takes on a closed X-manifold the value of a filling: the
state sum invariant.  Over a trivial group the theory is that of Turaev and Viro.

## Main results

* `HQFT.sum_sphericalTrace_sq_eq`: the sum of squared dimensions of one degree does not depend on
  the representatives.
* `HQFT.transportLaws_ofFamily`: the values of fillings between the projections of marks are
  transported as a kernel.
* `HQFT.exists_stateSumHQFT_proved`: the theory exists.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped Manifold

universe u w w' v₁ u₁ v'

namespace HQFT

open HQFT.StateSum

/-- The sum of the squared dimensions of representatives of a degree does not depend on them. -/
theorem sum_sphericalTrace_sq_eq {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁}
    [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
    {γ : Grading G C} {g : G} {m m' : ℕ} {I : Fin m → C} {I' : Fin m' → C}
    (h : γ.IsRepresentativeSimples k g I) (h' : γ.IsRepresentativeSimples k g I') :
    ∑ i, _root_.StateSum.sphericalTrace k (I i) (𝟙 _) ^ 2 =
      ∑ i, _root_.StateSum.sphericalTrace k (I' i) (𝟙 _) ^ 2 := by
  have hcov : ∀ {m : ℕ} {I : Fin m → C}, γ.IsRepresentativeSimples k g I →
      _root_.StateSum.Graded.Covers γ (fun _ : Fin m => g) I g := fun hI X hX => by
    obtain ⟨l, s, b, ⟨hb⟩, ⟨e⟩⟩ := hI.exists_decomposition X hX
    refine ⟨l, fun a => ⟨⟨s a, rfl⟩, e.hom ≫ b.π a, b.ι a ≫ e.inv⟩, ?_⟩
    calc ∑ a, (e.hom ≫ b.π a) ≫ b.ι a ≫ e.inv = e.hom ≫ (∑ a, b.π a ≫ b.ι a) ≫ e.inv := by
          simp [Preadditive.sum_comp, Preadditive.comp_sum]
      _ = 𝟙 X := by rw [Limits.IsBilimit.total hb]; simp
  have hl : _root_.StateSum.Graded.IsLabelFamily k γ (fun _ : Fin m => g) I :=
    ⟨h.mem, h.end_scalar, h.eq_zero⟩
  obtain ⟨e, he⟩ := hl.exists_equiv (S' := I') (deg' := fun _ => g)
    ⟨h'.mem, h'.end_scalar, h'.eq_zero⟩ (fun _ => hcov h') fun _ => hcov h
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [_root_.StateSum.sphericalTrace_id, _root_.StateSum.sphericalTrace_id,
    PivotalCategoryB.scalarDim_eq_of_iso k (he i).2.some]

/-- The representatives of a graded category give transport laws: the values of collars relative
to the boundary do not depend on the filling. -/
theorem transportLaws_ofFamily {k : Type w} [Field k] {G : Type w'} [Group G] {X : Type v'}
    [TopologicalSpace X] {x : X} (φ : FundamentalGroup.Concat X x ≃* G)
    [PathConnectedSpace X] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
    [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C} (hγ : γ.IsGFusion k)
    (n : G → ℕ) (S : ∀ a, Fin (n a) → C) (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))
    (hdim : ∀ (m : ℕ) (I : Fin m → C), γ.IsRepresentativeSimples k 1 I →
      ∑ i, _root_.StateSum.sphericalTrace k (I i) (𝟙 _) ^ 2 ≠ 0) :
    TransportLaws.{u} φ (Reps.ofFamily hγ n S hS) :=
  (collarLaws φ _ fun F F' h c hc hH => F.collar_mul_value_eq hγ hdim F' h c hc hH).transportLaws
    (fun {_ _ _} F => (F.exists_addCollar₀ φ _).imp fun _ h => ⟨h.1, h.2.1⟩)
    (fun {_ _ _} F => F.exists_addCollar₁ φ _)

/-- **The state sum HQFT exists.**

Route: the construction of Turaev and Virelizier by state sums, with these lemmas (names in
`HQFT.StateSum`).  Dual bases for the given representatives of the simple objects:
`Reps.ofFamily`; the symmetries of a coloured tetrahedron, which the source has from invariants of
graphs on the sphere: `Reps.exists_swapData`; the 2-3 and 1-4 moves: `Reps.hasMoveIdentities`;
existence of triangulations: `nonempty_mark`, `nonempty_filling`; moves between any two of them:
`Filling.exists_plHomeomorph_rel` with `Canon.Stellar.exists_common_subdivision`; invariance of the
values relative to the boundary: `Filling.collar_mul_value_eq`; gauge changes at interior vertices:
`Filling.degSum_gaugeDeg_update`;
homotopy of the map: `exists_value_eq_of_homotopicRel`; gluing: `exists_filling_gluing`; disjoint
unions: `unionLaws`; the HQFT of the resulting matrices: `MatrixKernel.theory`; its value on a
closed manifold: `Filling.isGradedStateSum_value`; for
trivial `G` the Turaev–Viro theory: `Filling.stateSum_eq_value`, which moves the weights of the
boundary to the other end, `Supplements.filling_value_eq`, by which the state sum does not depend
on the triangulation, and `TransportLaws.isTuraevViroTheory_kernel`.
Departures: triangulations of class C¹ with paths to the base point at the vertices stand for
skeletons, so the moves are stellar subdivisions and changes relative to the boundary; the space
of a surface is the range of the idempotent `Mark.idem`, a power of the value of the collar of a
mark, in the space of colourings of the mark, and collars are absorbed only between those
idempotents. -/
theorem exists_stateSumHQFT_proved {k : Type w} [Field k] [IsAlgClosed k] {G : Type w'} [Group G]
    {X : Type v'} [TopologicalSpace X] (x : X) (T : PointedEilenbergMacLaneOne G X x)
    {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] (γ : Grading G C)
    (hγ : γ.IsGFusion k)
    (n : G → ℕ) (S : ∀ a, Fin (n a) → C) (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))
    (hdim : ∑ i, _root_.StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2 ≠ 0) :
    ∃ H : HQFT.{u} X x 2 k, (∀ (W : XCobordism.{u} X x 2) (h₀ : IsEmpty W.xBase₀.M)
      (h₁ : IsEmpty W.xBase₁.M),
      IsGradedStateSum k γ T.fundamentalGroupEquiv W.orientation.toOrientation W.charMap
        (H.unitIso _ h₁ (H.τ W ((H.unitIso _ h₀).symm 1)))) ∧
      (Subsingleton G →
        DefectTQFT.IsTuraevViroTheory (fun i => ⟨S 1 i, (hS 1).end_scalar i⟩) H) := by
  let φ := T.fundamentalGroupEquiv
  have := T.isEilenbergMacLaneOne.1
  replace hdim : ∀ (m : ℕ) (I : Fin m → C), γ.IsRepresentativeSimples k 1 I →
      ∑ i, _root_.StateSum.sphericalTrace k (I i) (𝟙 _) ^ 2 ≠ 0 := fun m I hI =>
    sum_sphericalTrace_sq_eq (hS 1) hI ▸ hdim
  let R := Reps.ofFamily hγ n S hS
  have L : TransportLaws.{u} φ R := transportLaws_ofFamily φ hγ n S hS hdim
  refine ⟨(L.kernel (unionLaws φ R)).theory, fun W h₀ h₁ => ?_,
    fun _ => L.isTuraevViroTheory_kernel (unionLaws φ R) hdim⟩
  obtain ⟨a⟩ := nonempty_mark W.xBase₀
  obtain ⟨b⟩ := nonempty_mark W.xBase₁
  obtain ⟨F⟩ := L.nonempty W a b
  let i : a.Col φ R := (a.nonempty_unique_col φ R h₀).some.default
  let j : b.Col φ R := (b.nonempty_unique_col φ R h₁).some.default
  rw [MatrixKernel.theory_closed_value _ W h₀ h₁ a b i j,
    show (L.kernel (unionLaws φ R)).mat W a b j i = F.value φ R j i from
      L.cobMatrix_apply_of_isEmpty h₀ h₁ F j i]
  exact F.isGradedStateSum_value φ R hγ hdim j i

end HQFT
