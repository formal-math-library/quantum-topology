/-
Tests of the connected elements of the spaces of Jacobi diagrams.
-/
import Canon.FurtherTheory.ConnectedPart
import Canon.Jacobi.EdgeAction
import Canon.Jacobi.LegFiltration
import Canon.Jacobi.TangleSpace.Sanity
import Canon.Lemmas.FurtherTheory.StringLinkIntegral.ConnectedGenerate
import Canon.Lemmas.FurtherTheory.StringLinkIntegral.GroupLikeLog
import Canon.Lemmas.Jacobi.VertexFree
import Canon.Lemmas.Jacobi.WheelGraph

/-!
# Tests of the connected elements

The edge between two legs, the tripod and the wheels are connected; the empty diagram and the
diagrams of two or more chords are not combinations of connected diagrams.  The symmetrization
map carries the connected elements onto the connected elements.  For diagrams on strands they are
the primitive elements, and they generate the algebra.  On one circle they are the primitive
space of closed diagrams.
-/

noncomputable section

namespace FurtherTheory.ConnectedPartTest

open scoped TensorProduct
open Jacobi TangleDiagram TangleSpace SmallDiagram Strands

section general

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)

/-- On one circle the connected elements are the primitive space of closed diagrams. -/
theorem connectedPart_circle :
    connectedPart k (fun _ : Unit => SiteKind.circle) = primitiveSpace k :=
  rfl

/-- On one circle the connected elements of degree `n` are the primitive space of that degree. -/
theorem connectedPart_inf_degreePart (n : ℕ) :
    connectedPart k (fun _ : Unit => SiteKind.circle) ⊓ degreePart k _ n = primitivePart k n := by
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.mpr ?_)
  · have h : ∀ y ∈ connectedPart k (fun _ : Unit => SiteKind.circle),
        TangleSpaceTest.degreeProj k _ n y ∈ primitivePart k n := fun y hy => by
      refine Submodule.span_induction ?_ ?_ (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) hy
      · rintro _ ⟨D, hD, rfl⟩
        rw [TangleSpaceTest.degreeProj_of]
        split_ifs with hn
        · exact Submodule.subset_span ⟨D, hD, hn, rfl⟩
        · exact Submodule.zero_mem _
      · rw [map_zero]
        exact Submodule.zero_mem _
      · rw [map_add]
        exact Submodule.add_mem _ ha hb
      · rw [map_smul]
        exact Submodule.smul_mem _ c ha
    have h1 : TangleSpaceTest.degreeProj k (fun _ : Unit => SiteKind.circle) n x = x := by
      refine LinearMap.eqOn_span (g := LinearMap.id) ?_ hx.2
      rintro _ ⟨D, hD, rfl⟩
      rw [TangleSpaceTest.degreeProj_of, if_pos hD, LinearMap.id_apply]
    exact h1 ▸ h x hx.1
  · rintro _ ⟨D, hD, hn, rfl⟩
    exact ⟨Submodule.subset_span ⟨D, hD, rfl⟩, Submodule.subset_span ⟨D, hn, rfl⟩⟩

/-- The edge between two legs is connected. -/
theorem of_strandChord_mem [DecidableEq S] (a b : S) :
    of k κ (strandChord a b) ∈ connectedPart k κ :=
  Submodule.subset_span ⟨_, connected_strandChord a b, rfl⟩

/-- The tripod is connected. -/
theorem of_strandTripod_mem [DecidableEq S] (a b c : S) :
    of k κ (strandTripod a b c) ∈ connectedPart k κ := by
  have h : ∀ x : Unit ⊕ Fin 3, (strandTripod a b c).graph.Linked (Sum.inl ()) x := by
    rintro (⟨⟩ | l)
    · exact Diagram.Linked.refl _ _
    · exact Diagram.linked_pair (strandTripod a b c).graph (Sum.inl ((), l))
  exact Submodule.subset_span ⟨_, ⟨⟨Sum.inl ()⟩, fun x y => (h x).symm.trans (h y)⟩, rfl⟩

/-- The wheels are connected, although they are no trees. -/
theorem wheel_mem (n : ℕ) :
    wheel k (n + 1) ∈ connectedPart k (fun _ : Unit => SiteKind.asterisk) :=
  Submodule.subset_span ⟨_, wheelGraph_connected n, rfl⟩

/-- A connected diagram without trivalent vertices is one edge between two legs: the functional
that counts the diagrams with `n` legs and no trivalent vertex vanishes on the connected elements
unless `n = 2`. -/
theorem connectedPart_le_ker_vertexFree {n : ℕ} (hn : n ≠ 2) :
    connectedPart k κ ≤ LinearMap.ker (vertexFree k κ n) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨D, hD, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, vertexFree_of, if_neg]
  rintro ⟨hV, hL⟩
  have : IsEmpty D.V := Fintype.card_eq_zero_iff.mp hV
  obtain ⟨v | l⟩ := hD.1
  · exact isEmptyElim v
  rcases hp : D.graph.pair (Sum.inr l) with ⟨v, i⟩ | l'
  · exact isEmptyElim v
  have hne : l ≠ l' := fun e => D.graph.pair_ne (Sum.inr l) (by rw [hp, ← e])
  have h2 : (Finset.univ : Finset D.L) = {l, l'} := by
    ext x
    simpa using StringLinkIntegral.eq_or_eq_of_connected hD hp x
  rw [← Finset.card_univ, h2, Finset.card_pair hne] at hL
  exact hn hL.symm

/-- The class of a diagram of chords is connected only for one chord: neither the empty diagram
nor a diagram of two or more chords is a combination of connected diagrams. -/
theorem of_notMem [Nontrivial k] (D : TangleDiagram S) (hV : Fintype.card D.V = 0)
    (hL : Fintype.card D.L ≠ 2) : of k κ D ∉ connectedPart k κ := fun h => by
  have h1 := connectedPart_le_ker_vertexFree k κ hL h
  rw [LinearMap.mem_ker, vertexFree_of, if_pos ⟨hV, rfl⟩] at h1
  exact one_ne_zero h1

/-- On strands the connected elements generate the algebra of diagrams. -/
theorem adjoin_connectedPart [Fintype S] [DecidableEq S] :
    Algebra.adjoin k (connectedPart k (fun _ : S => SiteKind.interval) : Set (StrandSpace k S)) =
      ⊤ :=
  (Algebra.adjoin_span k).trans (StringLinkIntegral.adjoin_connected k S)

end general

section field

/-- Merging two legs keeps a diagram connected. -/
theorem connected_fuse {S : Type} {D : TangleDiagram S} (hD : D.graph.Connected) {p q : D.L}
    (hpq : p ≠ q) : (D.fuse p q hpq).graph.Connected := by
  have h : ∀ a, ∃ b, D.fuseVertex q b = a := by
    rintro ((_ | v) | ⟨l, hl⟩)
    · exact ⟨Sum.inr q, fuseVertex_inr_self D⟩
    · exact ⟨Sum.inl v, rfl⟩
    · exact ⟨Sum.inr l, fuseVertex_inr_of_ne D hl⟩
  refine ⟨⟨D.fuseVertex q (Sum.inr q)⟩, fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := h a
  obtain ⟨b, rfl⟩ := h b
  exact linked_fuse D hpq (hD.2 a b)

/-- The symmetrization map carries the connected elements onto the connected elements. -/
theorem map_symmetrization {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S]
    {κ κ' : S → SiteKind} (l : List S) (hl : l.Nodup)
    (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
    (hκ : ∀ t, t ∉ l → κ' t = κ t) (hno : ∀ t, κ t ≠ SiteKind.circledAsterisk) :
    (connectedPart k κ).map (symmetrization k l κ κ' hl h hκ) = connectedPart k κ' := by
  refine le_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact symmetrization_mem_span hl h hκ (P := fun D => D.graph.Connected)
      (fun _ _ _ hD _ => hD) hx
  · exact ⟨(symmetrizationEquiv k l κ κ' hl h hκ hno).symm y,
      symmetrizationEquiv_symm_mem_span hl h hκ hno (P := fun D => D.graph.Connected)
        (fun _ _ _ _ hpq hD _ _ _ => connected_fuse hD hpq) hy,
      (symmetrizationEquiv k l κ κ' hl h hκ hno).apply_symm_apply y⟩

/-- The part of degree `n` of an element has degree `n`. -/
theorem degreeProj_mem (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind) (n : ℕ)
    (x : TangleSpace k κ) : TangleSpaceTest.degreeProj k κ n x ∈ degreePart k κ n := by
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hof D =>
    rw [TangleSpaceTest.degreeProj_of]
    split_ifs with h
    · exact Submodule.subset_span ⟨D, h, rfl⟩
    · exact Submodule.zero_mem _
  | hadd x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | hsmul c x hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- An element is the sum of its parts of the degrees below some bound. -/
theorem exists_sum_degreeProj (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)
    (x : TangleSpace k κ) :
    ∃ N, ∀ M ≥ N, ∑ n ∈ Finset.range M, TangleSpaceTest.degreeProj k κ n x = x := by
  induction x using TangleSpace.induction_on with
  | h0 => exact ⟨0, fun M _ => by simp⟩
  | hof D =>
    refine ⟨D.degree + 1, fun M hM => ?_⟩
    simp only [TangleSpaceTest.degreeProj_of]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hM)]
  | hadd x y hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨N', hN'⟩ := hy
    refine ⟨max N N', fun M hM => ?_⟩
    simp only [map_add, Finset.sum_add_distrib]
    rw [hN M (le_of_max_le_left hM), hN' M (le_of_max_le_right hM)]
  | hsmul c x hx =>
    obtain ⟨N, hN⟩ := hx
    exact ⟨N, fun M hM => by simp only [map_smul, ← Finset.smul_sum, hN M hM]⟩

open SkeinStructure.LoopExpansion LogTree in
/-- For diagrams on strands the connected elements are the primitive ones: the splitting of the
components of the diagrams into two parts gives the sum of the two copies. -/
theorem mem_connectedPart_iff_splitTensor {m : ℕ} (y : StrandSpace ℂ (Fin m)) :
    y ∈ connectedPart ℂ (fun _ : Fin m => SiteKind.interval) ↔
      splitTensor ℂ (Fin m) y = y ⊗ₜ 1 + 1 ⊗ₜ y := by
  let κ : Fin m → SiteKind := fun _ => SiteKind.asterisk
  have : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk) := ⟨fun _ => Or.inr rfl⟩
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · refine LinearMap.eqOn_span (f := splitTensor ℂ (Fin m))
      (g := (TensorProduct.mk ℂ _ _).flip 1 + TensorProduct.mk ℂ _ _ 1) ?_ hy
    rintro _ ⟨D, hD, rfl⟩
    exact splitHom_of_connected D hD
  · let x : TangleSpace ℂ κ := (symmEquiv m).symm y
    let P := TangleSpaceTest.degreeProj ℂ κ
    have hcomm (n : ℕ) : ColouredPrimitive.splitDouble ℂ κ (P n x) = (2 : ℂ) • P n x := by
      have hx : ColouredPrimitive.splitDouble ℂ κ x = (2 : ℂ) • x :=
        StringLinkIntegral.splitDouble_symmEquiv_symm hy
      rw [← map_smul, ← hx]
      refine LinearMap.congr_fun (f := (ColouredPrimitive.splitDouble ℂ κ).comp (P n))
        (g := (P n).comp (ColouredPrimitive.splitDouble ℂ κ)) (TangleSpace.hom_ext fun D => ?_) x
      rw [LinearMap.comp_apply, LinearMap.comp_apply, TangleSpaceTest.degreeProj_of,
        ColouredPrimitive.splitDouble_of fun _ => rfl, map_smul, TangleSpaceTest.degreeProj_of]
      split_ifs
      · exact ColouredPrimitive.splitDouble_of (fun _ => rfl) D
      · rw [map_zero, smul_zero]
    have hmem : x ∈ connectedPart ℂ κ := by
      obtain ⟨N, hN⟩ := exists_sum_degreeProj ℂ κ x
      rw [← hN N le_rfl]
      refine Submodule.sum_mem _ fun n _ => ?_
      refine Submodule.span_mono ?_ (ColouredPrimitive.mem_connectedSpan_of_splitDouble
        (fun _ => rfl) (degreeProj_mem ℂ κ n x) (hcomm n))
      rintro _ ⟨D, hD, -, rfl⟩
      exact ⟨D, hD, rfl⟩
    have h := map_symmetrization (k := ℂ) (κ := κ) (κ' := fun _ => SiteKind.interval)
      (List.finRange m) (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
      (fun t ht => absurd (List.mem_finRange t) ht) fun _ e => by cases e
    exact h ▸ ⟨x, hmem, (symmEquiv m).apply_symm_apply y⟩

end field

end FurtherTheory.ConnectedPartTest

end
