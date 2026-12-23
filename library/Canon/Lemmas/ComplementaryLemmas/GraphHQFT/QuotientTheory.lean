/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.FillingVector

/-!
# The surgery HQFT as a quotient of spaces of coloured graphs

The surgery formula and disjoint unions give a number for every coloured graph in a closed manifold.
The combinations of the coloured graphs that fill a surface are divided by those which every graph
on the other side of the surface closes to the number zero.  The HQFTs with these quotients as
spaces, on which cobordisms act by gluing, are the surgery HQFTs.

## Main definitions

* `ComplementaryLemmas.SurgeryQuotient.IsGraphInvariant`: the numbers of the coloured graphs in closed
  manifolds.
* `ComplementaryLemmas.SurgeryQuotient.relations`: the combinations of graphs that become zero.
* `ComplementaryLemmas.SurgeryQuotient.IsQuotientTheory`: the spaces of a theory are the quotients.
* `ComplementaryLemmas.SurgeryQuotient.IsSurgeryQuotient`: the quotient theory of an anomaly free category.

## Main results

* `ComplementaryLemmas.SurgeryQuotient.isSurgeryHQFT_iff`: the surgery HQFTs are the quotient theories.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT FieldTheoryResults.HQFTUnique
open FurtherTheory FurtherTheory.GraphHQFT
open FurtherTheory.GraphHQFT.ColouredFilling (Glued Joined)
open scoped TensorProduct

universe w w' v' v u

noncomputable section

namespace ComplementaryLemmas.SurgeryQuotient

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The numbers `t` of coloured graphs in closed manifolds are those of an anomaly free category:
the surgery formula gives them for graphs in connected manifolds, they are multiplied by disjoint
unions, and that of the empty manifold is `1`. -/
structure IsGraphInvariant [PivotalCategoryB C] (hS : IsAnomalyFree S)
    (t : ColouredXGraph S φ → k) : Prop where
  eq_value (P : ColouredFilling S φ (Model.emptyX X x 2)) (Q : SurgeryPresentation P.toXGraph)
    (T : Q.Drawing φ) {N : G → ℕ} {J : ∀ a, Fin (N a) → C}
    (hJ : S.grading.IsRepresentativeSet k N J) : t P.toColouredXGraph = Q.value T hS hJ
  eq_mul {U : (Model.emptyX X x 2).DisjointUnion (Model.emptyX X x 2) (Model.emptyX X x 2)}
    {P P' Q : ColouredFilling S φ (Model.emptyX X x 2)} :
    Joined U P P' Q → t Q.toColouredXGraph = t P.toColouredXGraph * t P'.toColouredXGraph
  eq_one (P : ColouredFilling S φ (Model.emptyX X x 2)) :
    IsEmpty P.space.W → t P.toColouredXGraph = 1

/-- The closed graph `Q` consists of the graphs `P` and `P'`, which fill the surface `M` and the
surface with the opposite orientation, glued along `M`. -/
def IsClosure {M : XManifold.{0} X x 2} (P : ColouredFilling S φ M)
    (P' : ColouredFilling S φ (reverseManifold M))
    (Q : ColouredFilling S φ (cap M.cylinderCobordism).xBase₁) : Prop :=
  ∃ R, Nonempty (Joined (capUnion M) P P' R) ∧ Nonempty (Glued (cap M.cylinderCobordism) R Q)

/-- The combinations `∑ c_P P` of the coloured graphs that fill the surface `M` for which
`∑ c_P t(P ∪ P') = 0` for every graph `P'` on the other side of `M`. -/
def relations (t : ColouredXGraph S φ → k) (M : XManifold.{0} X x 2) :
    Submodule k (ColouredFilling S φ M →₀ k) :=
  ⨅ (P' : ColouredFilling S φ (reverseManifold M))
    (Q : ColouredFilling S φ M → ColouredFilling S φ (cap M.cylinderCobordism).xBase₁)
    (_ : ∀ P, IsClosure P P' (Q P)),
    LinearMap.ker (Finsupp.linearCombination k fun P => t (Q P).toColouredXGraph)

/-- The class of a coloured graph that fills the surface `M`. -/
def graphClass (t : ColouredXGraph S φ → k) {M : XManifold.{0} X x 2} (P : ColouredFilling S φ M) :
    (ColouredFilling S φ M →₀ k) ⧸ relations t M :=
  Submodule.Quotient.mk (Finsupp.single P 1)

/-- The spaces of the theory `H` are the quotients of the spaces of coloured graphs that the numbers
`t` define: cobordisms act on the classes of graphs by gluing, the class of a disjoint union is the
tensor product, and that of a closed graph is its number. -/
def IsQuotientTheory (t : ColouredXGraph S φ → k) (H : HQFT.{0} X x 2 k) : Prop :=
  ∃ q : ∀ M : XManifold.{0} X x 2, ((ColouredFilling S φ M →₀ k) ⧸ relations t M) ≃ₗ[k] H.space M,
    (∀ (W : XCobordism.{0} X x 2) (P : ColouredFilling S φ W.xBase₀)
      (Q : ColouredFilling S φ W.xBase₁), Glued W P Q →
        H.τ W (q _ (graphClass t P)) = q _ (graphClass t Q)) ∧
    (∀ {M N L : XManifold.{0} X x 2} (U : M.DisjointUnion N L) (P : ColouredFilling S φ M)
      (P' : ColouredFilling S φ N) (Q : ColouredFilling S φ L), Joined U P P' Q →
        H.tensorIso U (q _ (graphClass t Q)) = q _ (graphClass t P) ⊗ₜ q _ (graphClass t P')) ∧
    ∀ P : ColouredFilling S φ (Model.emptyX X x 2),
      H.unitIso (Model.emptyX X x 2) inferInstance (q _ (graphClass t P)) = t P.toColouredXGraph

/-- The theory `H` is the HQFT that an anomaly free category gives by surgery, built as a quotient:
its spaces are spanned by the coloured graphs that fill a surface, and the relations come from the
numbers that the surgery formula gives for closed graphs. -/
def IsSurgeryQuotient [PivotalCategoryB C] (hS : IsAnomalyFree S)
    (φ : FundamentalGroup.Concat X x ≃* G) (H : HQFT.{0} X x 2 k) : Prop :=
  ∃ t : ColouredXGraph S φ → k, IsGraphInvariant hS t ∧ IsQuotientTheory t H

/-- A graph fills an empty surface in one way only. -/
theorem injective_toColouredXGraph {N : XManifold.{0} X x 2} (hN : IsEmpty N.M) :
    Function.Injective fun P : ColouredFilling S φ N => P.toColouredXGraph := by
  rintro ⟨P, hP, f, _, _, _⟩ ⟨P', hP', f', _, _, _⟩ h
  obtain rfl : P = P' := h
  obtain rfl : f = f' := Diffeomorph.ext fun m => hN.elim m
  rfl

/-- The outgoing end of an elbow is the empty X-surface. -/
theorem xBase₁_cap (W : XCobordism.{0} X x 2) : (cap W).xBase₁ = Model.emptyX X x 2 := by
  have key : ∀ (c c' : C((Model.emptyX X x 2).M, X)) (h h'),
      XManifold.mk (x := x) (Model.emptyX X x 2).toPointedClosedManifold c h =
        ⟨(Model.emptyX X x 2).toPointedClosedManifold, c', h'⟩ := by
    intro c c' h h'
    obtain rfl : c = c' := ContinuousMap.ext fun m => isEmptyElim (α := (Model.emptyX X x 2).M) m
    rfl
  exact key _ _ _ _

section Spanning

variable {H : HQFT.{0} X x 2 k} {v : ∀ {N : XManifold.{0} X x 2}, ColouredFilling S φ N → H.space N}

variable (H v) in
/-- The numbers of the graphs in closed manifolds, from the vectors of a theory. -/
def closedValue : ColouredXGraph S φ → k :=
  Function.extend (fun P : ColouredFilling S φ (Model.emptyX X x 2) => P.toColouredXGraph)
    (fun P => H.unitIso (Model.emptyX X x 2) inferInstance (v P)) 0

theorem closedValue_eq {N : XManifold.{0} X x 2} (h : N = Model.emptyX X x 2) (hN : IsEmpty N.M)
    (P : ColouredFilling S φ N) :
    closedValue H v P.toColouredXGraph = H.unitIso N hN (v P) := by
  subst h
  exact (injective_toColouredXGraph hN).extend_apply _ _ P

variable (hv : IsSpanning H v)
  (hglue : ∀ (W : XCobordism.{0} X x 2) (P : ColouredFilling S φ W.xBase₀)
    (Q : ColouredFilling S φ W.xBase₁), Glued W P Q → v Q = H.τ W (v P))
include hv hglue

/-- The number of two graphs that are glued is a pairing of their vectors. -/
theorem closedValue_of_isClosure {M : XManifold.{0} X x 2} (hE) {P : ColouredFilling S φ M}
    {P' : ColouredFilling S φ (reverseManifold M)}
    {Q : ColouredFilling S φ (cap M.cylinderCobordism).xBase₁} (h : IsClosure P P' Q) :
    closedValue H v Q.toColouredXGraph = H.unitIso _ hE
      (H.τ (cap M.cylinderCobordism) ((H.tensorIso (capUnion M)).symm (v P ⊗ₜ v P'))) := by
  obtain ⟨R, ⟨J⟩, ⟨D⟩⟩ := h
  rw [closedValue_eq (xBase₁_cap _) hE, hglue _ R Q D, ← hv.union _ P P' R J,
    LinearEquiv.symm_apply_apply]

/-- The relations are those of the vectors. -/
theorem relations_closedValue (M : XManifold.{0} X x 2) : relations (closedValue H v) M =
    LinearMap.ker (Finsupp.linearCombination k fun P : ColouredFilling S φ M => v P) := by
  have hE : IsEmpty (cap M.cylinderCobordism).xBase₁.M :=
    inferInstanceAs (IsEmpty (Model.emptyX X x 2).M)
  let L (P' : ColouredFilling S φ (reverseManifold M)) : H.space M →ₗ[k] k :=
    (H.unitIso _ hE).toLinearMap ∘ₗ H.τ (cap M.cylinderCobordism) ∘ₗ
      (H.tensorIso (capUnion M)).symm.toLinearMap ∘ₗ (TensorProduct.mk k _ _).flip (v P')
  have key (c : ColouredFilling S φ M →₀ k) (P' : ColouredFilling S φ (reverseManifold M))
      (Q : ColouredFilling S φ M → ColouredFilling S φ (cap M.cylinderCobordism).xBase₁)
      (hQ : ∀ P, IsClosure P P' (Q P)) :
      Finsupp.linearCombination k (fun P => closedValue H v (Q P).toColouredXGraph) c =
        L P' (Finsupp.linearCombination k (fun P => v P) c) := by
    rw [LinearMap.map_finsupp_linearCombination]
    exact congrArg (fun f => Finsupp.linearCombination k f c)
      (funext fun P => closedValue_of_isClosure hv hglue hE (hQ P))
  ext c
  simp only [relations, Submodule.mem_iInf, LinearMap.mem_ker]
  refine ⟨fun h => eq_zero_of_capPairing H M _ ?_,
    fun h P' Q hQ => by rw [key c P' Q hQ, h, map_zero]⟩
  refine LinearMap.congr_fun (f := H.τ (cap M.cylinderCobordism) ∘ₗ
    (H.tensorIso (capUnion M)).symm.toLinearMap ∘ₗ TensorProduct.mk k _ _ _) (g := 0)
    (LinearMap.ext_on_range (hv.span _) fun P' => ?_)
  have hQ (P : ColouredFilling S φ M) : ∃ Q, IsClosure P P' Q :=
    let ⟨R, J⟩ := ColouredFilling.exists_joined (capUnion M) P P'
    let ⟨Q, D⟩ := R.exists_glued (cap M.cylinderCobordism)
    ⟨Q, R, J, D⟩
  choose Q hQ using hQ
  exact (H.unitIso _ hE).map_eq_zero_iff.1 ((key c P' Q hQ).symm.trans (h P' Q hQ))

/-- **A theory whose spaces are spanned by the vectors of coloured graphs is a quotient theory.** -/
theorem isQuotientTheory_closedValue : IsQuotientTheory (closedValue H v) H := by
  let q (M : XManifold.{0} X x 2) :
      ((ColouredFilling S φ M →₀ k) ⧸ relations (closedValue H v) M) ≃ₗ[k] H.space M :=
    Submodule.quotEquivOfEq _ _ (relations_closedValue hv hglue M) ≪≫ₗ
      LinearMap.quotKerEquivOfSurjective _ (LinearMap.range_eq_top.1
        ((Finsupp.range_linearCombination k).trans (hv.span M)))
  have hq {M : XManifold.{0} X x 2} (P : ColouredFilling S φ M) : q M (graphClass _ P) = v P :=
    (Finsupp.linearCombination_single k 1 P).trans (one_smul k _)
  refine ⟨q, fun W P Q D => ?_, fun U P P' Q J => ?_, fun P => ?_⟩
  · rw [hq, hq, hglue W P Q D]
  · rw [hq, hq, hq, hv.union U P P' Q J]
  · rw [hq, closedValue_eq rfl]

end Spanning

/-- **The surgery HQFT is the quotient of the spaces of coloured graphs** by the combinations that
every graph on the other side of the surface closes to zero. -/
theorem isSurgeryHQFT_iff [PivotalCategoryB C] {D : k} {H : HQFT.{0} X x 2 k} :
    DefectTQFT.IsSurgeryHQFT S D φ H ↔ IsEilenbergMacLaneOneB G X ∧
      ∃ hS : IsAnomalyFree S, hS.canonicalRank = D ∧ IsSurgeryQuotient hS φ H := by
  constructor
  · rintro ⟨hX, hS, hD, v, hspan, hpush, hunion, hclosed⟩
    have hv := isSpanning_fillingVector hspan hunion
    refine ⟨hX, hS, hD, closedValue H (fillingVector v), ⟨fun P Q T N J hJ => ?_,
      fun {U P P' Q} J => ?_, fun P hP => ?_⟩,
      isQuotientTheory_closedValue hv fun W P Q D => hpush W _ _ _ _ ⟨D.composite _⟩⟩
    · exact (closedValue_eq rfl inferInstance P).trans
        (hclosed (P.cobordism inferInstance) P.isFilling.2 Q T N J hJ)
    · have h : IsEmpty (Model.emptyX X x 2).M := inferInstance
      rw [closedValue_eq rfl h, closedValue_eq rfl h, closedValue_eq rfl h,
        ← unitIso_tensorIso_symm H U h h h, ← hv.union U P P' Q J, LinearEquiv.symm_apply_apply]
    · exact (closedValue_eq rfl inferInstance P).trans (hv.unitIso_of_isEmpty P _ hP)
  · rintro ⟨hX, hS, hD, t, ht, q, hglue, hunion, hclosed⟩
    refine ⟨hX, hS, hD, fun P hP => q _ (graphClass t (P.filling inferInstance hP)), fun M => ?_,
      fun W P hP Q hQ ⟨D⟩ => ?_, fun U P hP P' hP' Q hQ ⟨U₀, ⟨D⟩⟩ => ?_,
      fun P hP Q T N J hJ => (hclosed _).trans (ht.eq_value (P.filling _ hP) Q T hJ)⟩
    · refine Submodule.eq_top_iff'.2 fun y => ?_
      obtain ⟨c, rfl⟩ := (q M).surjective y
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      induction c using Finsupp.induction_linear with
      | zero => exact (map_zero (q M)).symm ▸ Submodule.zero_mem _
      | add c d hc hd =>
        rw [Submodule.Quotient.mk_add, map_add]
        exact Submodule.add_mem _ hc hd
      | single P r =>
        have h : (Submodule.Quotient.mk (Finsupp.single P r) :
            (ColouredFilling S φ M →₀ k) ⧸ relations t M) = r • graphClass t P := by
          rw [graphClass, ← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [h, map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨P.cobordism inferInstance, P.isFilling.2, rfl⟩)
    · obtain ⟨D⟩ := D.nonempty_glued inferInstance hP hQ
      exact (hglue W _ _ D).symm
    · obtain ⟨D⟩ := D.nonempty_joined (fun _ => rfl) (fun _ => rfl) inferInstance inferInstance
        inferInstance hP hP' hQ
      exact hunion U _ _ _ D

end ComplementaryLemmas.SurgeryQuotient

end
