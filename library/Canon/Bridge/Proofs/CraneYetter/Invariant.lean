import Canon.Bridge.Proofs.CraneYetter.StateSum
import Canon.Other.Proofs.Lemmas.Category.Split.FamilyTransport

/-!
# The state sums of a triangulation and the Crane–Yetter invariant of its combinatorial manifold

The simple objects of `CraneYetter.IsStateSum` form a complete family, and the state sum of a
triangulated combinatorial 4-manifold depends neither on them nor on the bases. So its values
are the invariants `Canon.craneYetterInvariant` of the combinatorial manifold, for the signs
that give fundamental cycles.

## Main results

* `CraneYetter.Bridge.isStateSum_craneYetterInvariant`: the invariant is a state sum.
* `CraneYetter.Bridge.exists_eq_craneYetterInvariant`: every state sum is such an invariant.
-/

universe w v u w'

namespace CraneYetter.Bridge

open CategoryTheory MonoidalCategory Limits TensorCat
open scoped Manifold

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.IsFusionCategory k C] [Finite (Canon.SimpleClass C)]
  [∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep] {θ : 𝟭 C ≅ 𝟭 C}

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [BraidedCategory C]
  [Canon.IsFusionCategory k C] [Finite (Canon.SimpleClass C)]
  [∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep] [Linear k C] [Field k]
  [MonoidalCategory C] in
/-- The chosen representative of a class is isomorphic to every member of the class. -/
theorem nonempty_rep_iso {S : TensorCat.SimpleClass C → C}
    (hS : ∀ a, ∃ _ : Simple (S a), TensorCat.SimpleClass.mk (S a) = a) (a : Canon.SimpleClass C) :
    Nonempty (a.rep ≅ S a) := by
  obtain ⟨h, ha⟩ := hS a
  obtain ⟨e⟩ := Canon.SimpleClass.rep_mk (S a)
  exact ⟨eqToIso (congrArg Canon.SimpleClass.rep (show a = Canon.SimpleClass.mk (S a) from ha.symm))
    ≪≫ e⟩

omit [BraidedCategory C] in
open Classical in
/-- The members of a family of simple objects, one from each class, form a complete family. -/
theorem isCompleteSimpleFamily_of_mk_eq {S : TensorCat.SimpleClass C → C}
    (hS : ∀ a, ∃ _ : Simple (S a), TensorCat.SimpleClass.mk (S a) = a) :
    Canon.IsCompleteSimpleFamily k (fun a : Canon.SimpleClass C => S a) := by
  let _ := Fintype.ofFinite (Canon.SimpleClass C)
  convert (Canon.isSplittingFamily_of_iso (Canon.isSplittingFamily_simpleRep k (C := C))
    fun a => (nonempty_rep_iso hS a).some).isCompleteSimpleFamily k

variable (hr : IsRibbon θ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type w'} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M} {T : TriangulationB M}
  (hT : Canon.SimplicialComplex.IsCombinatorialFourManifold T.complex)

open Classical in
/-- The state sum for any simple objects, one from each class, and any bases is the invariant of
the combinatorial manifold. -/
theorem stateSum_eq_craneYetterInvariant [IsSemisimple C]
    (oT : T.Orientation 4) {S : TensorCat.SimpleClass C → C}
    (hS : ∀ a, ∃ _ : Simple (S a), TensorCat.SimpleClass.mk (S a) = a)
    (B : ∀ a b c : TensorCat.SimpleClass C,
      Module.Basis (Fin (Module.finrank k (S a ⊗ S b ⟶ S c))) k (S a ⊗ S b ⟶ S c)) :
    letI := toOtherRibbonCategory θ hr
    ∀ [NeZero (Canon.sphericalDim k C)], IsStateSum.stateSum k θ S B oT =
      Canon.craneYetterInvariant k C (combinatorialFourManifold T hT oT) := by
  let _ := toOtherRibbonCategory θ hr
  intro _
  have := Canon.isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  let _ := Fintype.ofFinite (Canon.SimpleClass C)
  refine (stateSum_eq_craneYetterSum (J := fun a : Canon.SimpleClass C => S a) (fun _ => rfl) hT oT
    B (isCompleteSimpleFamily_of_mk_eq hS) hr).trans ?_
  unfold Canon.craneYetterInvariant
  convert! Canon.StateSum.craneYetterSum_eq_of_isCompleteSimpleFamily
    (isCompleteSimpleFamily_of_mk_eq hS) (Canon.isCompleteSimpleFamily_rep k) _ _

variable (hP : IsPremodular k θ)

include hP in
open Classical in
/-- The invariant of the combinatorial manifold of a triangulation, for signs that give a
fundamental cycle, is a state sum of the triangulation. -/
theorem isStateSum_craneYetterInvariant (oT : T.Orientation 4)
    (hoT : Manifold.IsFundamentalCycle o oT.singularChain) :
    letI := toOtherRibbonCategory θ hP.2
    ∀ [NeZero (Canon.sphericalDim k C)],
      IsStateSum k θ M o T
        (Canon.craneYetterInvariant k C (combinatorialFourManifold T hT oT)) := by
  let _ := toOtherRibbonCategory θ hP.2
  intro _
  have := Canon.isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  have : IsFusion k C := hP.1
  let _ := Fintype.ofFinite (Canon.SimpleClass C)
  let S : TensorCat.SimpleClass C → C := fun a =>
    if a = TensorCat.SimpleClass.unit k C then 𝟙_ C else a.out
  have hS : ∀ a, ∃ _ : Simple (S a), TensorCat.SimpleClass.mk (S a) = a := by
    intro a
    have key : ∀ (X : C) (_ : Simple X), X = S a → TensorCat.SimpleClass.mk X = a →
        ∃ _ : Simple (S a), TensorCat.SimpleClass.mk (S a) = a := by
      rintro X hX rfl h'
      exact ⟨hX, h'⟩
    by_cases h : a = TensorCat.SimpleClass.unit k C
    · exact key (𝟙_ C) (IsFusion.simple_unit k C) (if_pos h).symm h.symm
    · exact key a.out inferInstance (if_neg h).symm (Quotient.out_eq a)
  have hJ := isCompleteSimpleFamily_of_mk_eq (k := k) hS
  refine ⟨S, fun _ _ _ => Module.finBasis k _, oT, hP, hS, ⟨_, if_pos rfl⟩, fun a => ?_,
    fun a => ?_, ?_, hoT,
    (stateSum_eq_craneYetterInvariant hP.2 hT oT hS _).symm⟩
  · have := hJ.hasScalarEnd a
    exact ((LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (𝟙 (S a)))
      (Canon.HasScalarEnd_o.bijective_smul_id (k := k) (X := S a))).finrank_eq).symm.trans
        (Module.finrank_self k)
  · rw [← qdim_eq_ribbonScalarDim (fun _ => rfl)]
    exact Canon.StateSum.qdim_family_ne_zero hJ a
  · have h : ∀ a : Canon.SimpleClass C, ribbonScalarDim k θ (S a) = Canon.qdim k a.rep := by
      intro a
      rw [← qdim_eq_ribbonScalarDim (fun _ => rfl), Canon.qdim, Canon.qdim,
        Canon.catDim_congr (nonempty_rep_iso hS a).some.symm]
    refine ne_of_eq_of_ne ?_ (NeZero.ne (Canon.sphericalDim k C))
    rw [← finsum_comp_equiv otherSimpleClassEquiv, finsum_eq_sum_of_fintype, Canon.sphericalDim]
    exact Finset.sum_congr (Finset.ext fun _ => by simp) fun a _ =>
      congrArg (· ^ 2) (h a)

open Classical in
/-- Every state sum of the triangulation is the invariant of its combinatorial manifold, for
signs that give a fundamental cycle. -/
theorem exists_eq_craneYetterInvariant {z : k}
    (h : IsStateSum k θ M o T z) :
    letI := toOtherRibbonCategory θ hr
    ∀ [NeZero (Canon.sphericalDim k C)],
      ∃ oT : T.Orientation 4, Manifold.IsFundamentalCycle o oT.singularChain ∧
        z = Canon.craneYetterInvariant k C (combinatorialFourManifold T hT oT) := by
  let _ := toOtherRibbonCategory θ hr
  intro _
  obtain ⟨S, B, oT, hP, hS, -, -, -, -, hoT, rfl⟩ := h
  have : IsFusion k C := hP.1
  exact ⟨oT, hoT, stateSum_eq_craneYetterInvariant hr hT oT hS B⟩

end CraneYetter.Bridge
