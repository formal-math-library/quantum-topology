/-
Representations of a group with a triangular frame as weighted representations.
-/
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.TorusAction
import Canon.Lemmas.RootDatum.HighestWeight.Restriction

/-!
# Triangular frames

A triangular frame of `G = Spec H` for a torus `φ : H → k[X]` and a based root datum `(P, b)`
consists of root vectors for the simple roots and their negatives that generate the Lie algebra
together with the torus and have the brackets of `sl₂`. It makes a finite-dimensional
representation of `G` a weighted representation of `(P, b)`, with the same subobjects and maps.

## Main results

* `HopfAlgebra.TriangularFrame`: the data.
* `HopfAlgebra.TriangularFrame.weightRep`: the weighted representation of a representation.
* `HopfAlgebra.TriangularFrame.isStable_iff`: the subobjects.
* `HopfAlgebra.TriangularFrame.mem_homSubmodule_iff`: the maps.
-/

noncomputable section

open scoped TensorProduct

open RootPairing Set

universe u v w

namespace HopfAlgebra

variable {k : Type u} [Field k] {H : Type v} [CommRing H] [HopfAlgebra k H] {X : Type w}
  [AddCommGroup X] {ι Y : Type*} [AddCommGroup Y] {P : RootDatum ι X Y}

variable (k P) in
/-- The coroot of `αᵢ` as an additive map to the field. -/
def corootMap (i : ι) : X →+ k :=
  (Int.castAddHom k).comp (P.coroot' i).toAddMonoidHom

/-- The value of `corootMap`. -/
theorem corootMap_apply (i : ι) (x : X) : corootMap k P i x = ((P.coroot' i x : ℤ) : k) :=
  rfl

open Classical in
/-- Root vectors of the simple roots and their negatives for the torus `φ`, with the brackets of
`sl₂`, generating the Lie algebra of `Spec H` together with that of the torus. -/
structure TriangularFrame (φ : H →ₐc[k] AddMonoidAlgebra k X) (b : P.Base) where
  /-- The vectors of the simple roots. -/
  e : b.support → PointDerivation k H
  /-- The vectors of their negatives. -/
  f : b.support → PointDerivation k H
  surjective : Function.Surjective φ
  lie_torus_e : ∀ l i, ⁅torusLie φ l, e i⁆ = l (P.root i) • e i
  lie_torus_f : ∀ l i, ⁅torusLie φ l, f i⁆ = -(l (P.root i)) • f i
  lie_e_f : ∀ i j, ⁅e i, f j⁆ = if i = j then torusLie φ (corootMap k P i) else 0
  lieSpan_eq_top : LieSubalgebra.lieSpan k (PointDerivation k H)
    (range (torusLie φ) ∪ range e ∪ range f) = ⊤

namespace TriangularFrame

attribute [local instance 100] LieRing.ofAssociativeRing

variable {φ : H →ₐc[k] AddMonoidAlgebra k X} {b : P.Base} (F : TriangularFrame φ b)

/-- The action of a bracket on a vector. -/
theorem lieAction_lie_apply (M : FDComod k H) (ξ η : PointDerivation k H) (x : M) :
    M.lieAction ⁅ξ, η⁆ x = M.lieAction ξ (M.lieAction η x) - M.lieAction η (M.lieAction ξ x) := by
  rw [LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply,
    Module.End.mul_apply]

variable [CharZero k] [Module.Free ℤ X]

omit [Module.Free ℤ X] [CharZero k] in
/-- A vector of root `α` shifts the eigenvalues by `α`. -/
theorem lieAction_torusLie_apply (M : FDComod k H) {ξ : PointDerivation k H} {c : k}
    (l : X →+ k) (hξ : ⁅torusLie φ l, ξ⁆ = c • ξ) {μ : X} {x : M}
    (hx : x ∈ FDComod.weightSpace φ M μ) :
    M.lieAction (torusLie φ l) (M.lieAction ξ x) = (l μ + c) • M.lieAction ξ x := by
  have h := lieAction_lie_apply M (torusLie φ l) ξ x
  rw [hξ, map_smul, LinearMap.smul_apply, M.lieAction_torusLie_of_mem hx, map_smul] at h
  rw [add_smul, h]
  abel

/-- The representation of the based root datum on a representation of `G`. -/
def weightRep (M : FDComod k H) : Base.WeightRep k b M where
  wt := FDComod.weightSpace φ M
  e i := M.lieAction (F.e i)
  f i := M.lieAction (F.f i)
  iSupIndep_wt := FDComod.iSupIndep_weightSpace φ M
  iSup_wt := FDComod.iSup_weightSpace φ M
  e_mem i μ x hx := M.mem_weightSpace_of_forall_torusLie fun l => by
    rw [lieAction_torusLie_apply M l (F.lie_torus_e l i) hx, map_add]
  f_mem i μ x hx := M.mem_weightSpace_of_forall_torusLie fun l => by
    rw [lieAction_torusLie_apply M l (F.lie_torus_f l i) hx, map_sub, sub_eq_add_neg]
  comm i j μ x hx := by
    rw [← lieAction_lie_apply, F.lie_e_f]
    by_cases h : i = j
    · subst h
      rw [if_pos rfl, if_pos rfl, M.lieAction_torusLie_of_mem hx, corootMap_apply]
    · rw [if_neg h, if_neg h, map_zero, LinearMap.zero_apply]

/-- The weight spaces of `weightRep`. -/
theorem weightRep_wt (M : FDComod k H) (μ : X) :
    (F.weightRep M).wt μ = FDComod.weightSpace φ M μ :=
  rfl

omit [CharZero k] [Module.Free ℤ X] in
include F in
/-- A property closed under the Lie operations holds on the Lie algebra if it holds on the
generators. -/
theorem induction {p : PointDerivation k H → Prop} (ht : ∀ l, p (torusLie φ l))
    (he : ∀ i, p (F.e i)) (hf : ∀ i, p (F.f i)) (h0 : p 0)
    (hadd : ∀ x y, p x → p y → p (x + y)) (hsmul : ∀ (c : k) x, p x → p (c • x))
    (hlie : ∀ x y, p x → p y → p ⁅x, y⁆) (ξ : PointDerivation k H) : p ξ := by
  have hξ : ξ ∈ LieSubalgebra.lieSpan k (PointDerivation k H)
      (range (torusLie φ) ∪ range F.e ∪ range F.f) := F.lieSpan_eq_top ▸ LieSubalgebra.mem_top _
  induction hξ using LieSubalgebra.lieSpan_induction with
  | mem y hy =>
    rcases hy with (⟨l, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    exacts [ht l, he i, hf i]
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul c x _ hx => exact hsmul c x hx
  | lie x y _ _ hx hy => exact hlie x y hx hy

variable {F}

/-- A stable subspace of the weighted representation is stable under the Lie algebra. -/
theorem lieAction_mem {M : FDComod k H} {W : Submodule k M} (hW : (F.weightRep M).IsStable W)
    (ξ : PointDerivation k H) : ∀ v ∈ W, M.lieAction ξ v ∈ W := by
  induction ξ using F.induction with
  | ht l =>
    intro v hv
    have hle : (⨆ μ, W ⊓ FDComod.weightSpace φ M μ) ≤ W.comap (M.lieAction (torusLie φ l)) :=
      iSup_le fun μ x hx => by
        rw [Submodule.mem_comap, M.lieAction_torusLie_of_mem hx.2]
        exact W.smul_mem _ hx.1
    exact hle (hW.le_iSup hv)
  | he i => exact hW.e_mem i
  | hf i => exact hW.f_mem i
  | h0 => simp
  | hadd x y hx hy =>
    intro v hv
    rw [map_add]
    exact W.add_mem (hx v hv) (hy v hv)
  | hsmul c x hx =>
    intro v hv
    rw [map_smul]
    exact W.smul_mem c (hx v hv)
  | hlie x y hx hy =>
    intro v hv
    rw [lieAction_lie_apply]
    exact W.sub_mem (hx _ (hy v hv)) (hy _ (hx v hv))

variable [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- The stable subspaces are the subrepresentations. -/
theorem isStable_iff {M : FDComod k H} {W : Submodule k M} :
    (F.weightRep M).IsStable W ↔ ∀ ψ : H →ₗ[k] k, ∀ v ∈ W, FDComod.act ψ M v ∈ W := by
  refine ⟨fun hW ψ v hv => FDComod.act_mem_of_forall_lieAction (lieAction_mem hW) ψ hv,
    fun hW => ⟨fun v hv => ?_, fun i => hW _, fun i => hW _⟩⟩
  obtain ⟨g, hg, hsum⟩ := FDComod.exists_finsupp_weight φ M v
  classical
  have hgW : ∀ χ, g χ ∈ W := fun χ => by
    have h := hW (FDComod.weightFunctional φ χ) v hv
    rw [← hsum, Finsupp.sum, map_sum] at h
    simp only [FDComod.act_weightFunctional_eq φ M (hg _), Finset.sum_ite_eq'] at h
    split_ifs at h with hs
    · exact h
    · rw [Finsupp.notMem_support_iff.1 hs]
      exact W.zero_mem
  rw [← hsum]
  exact Submodule.sum_mem _ fun χ _ => Submodule.mem_iSup_of_mem χ ⟨hgW χ, hg χ⟩

/-- The maps of representations are the maps of weighted representations. -/
theorem mem_homSubmodule_iff {M N : FDComod k H} {g : M →ₗ[k] N} :
    g ∈ FDComod.homSubmodule M N ↔
      (∀ μ, ∀ x ∈ (F.weightRep M).wt μ, g x ∈ (F.weightRep N).wt μ) ∧
      (∀ i x, g ((F.weightRep M).e i x) = (F.weightRep N).e i (g x)) ∧
        ∀ i x, g ((F.weightRep M).f i x) = (F.weightRep N).f i (g x) := by
  constructor
  · intro hg
    have h := FDComod.lieAction_comm_of_mem_homSubmodule M N hg
    refine ⟨fun μ x hx => N.mem_weightSpace_of_forall_torusLie fun l => ?_,
      fun i => h (F.e i), fun i => h (F.f i)⟩
    rw [← h, M.lieAction_torusLie_of_mem hx, map_smul]
  rintro ⟨hw, he, hf⟩
  refine FDComod.mem_homSubmodule_of_forall_lieAction fun ξ => ?_
  induction ξ using F.induction with
  | ht l =>
    refine LinearMap.congr_fun (f := g ∘ₗ M.lieAction (torusLie φ l))
      (g := N.lieAction (torusLie φ l) ∘ₗ g) ?_
    refine (F.weightRep M).hom_ext fun μ x hx => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, M.lieAction_torusLie_of_mem hx,
      N.lieAction_torusLie_of_mem (hw μ x hx), map_smul]
  | he i => exact he i
  | hf i => exact hf i
  | h0 => simp
  | hadd x y hx hy =>
    intro v
    simp only [map_add, LinearMap.add_apply, hx, hy]
  | hsmul c x hx =>
    intro v
    simp only [map_smul, LinearMap.smul_apply, hx]
  | hlie x y hx hy =>
    intro v
    simp only [lieAction_lie_apply, map_sub, hx, hy]

end TriangularFrame

end HopfAlgebra
