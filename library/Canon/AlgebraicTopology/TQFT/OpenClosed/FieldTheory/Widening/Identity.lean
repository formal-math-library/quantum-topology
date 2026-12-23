import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory
import Canon.Lemmas.OpenClosedTFT.DisjointCylinders

/-!
Enumerations of the empty surface and of two disjoint cylinders, for the tests of the
identities of the sewing category of open-closed topological field theories.

* `OpenClosedAnnulus.isEnumeration_emptySurface`: the empty surface has no string boundaries.
* `OpenClosedAnnulus.isEnumeration_twoCylinders`: the two cylinders, each from its lower circle
  to its upper circle, with the outgoing circles listed in either order.
* `OpenClosedAnnulus.isIdentity_twoCylinders`: listed in the order of the cylinders, this is an
  identity; `OpenClosedAnnulus.not_isIdentity_twoCylinders_exchange`: listed in the other order,
  it is not.
-/

open Set Surface.CutExamples
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedAnnulus

open OpenClosedBorderedSurface OpenClosedTopologicalFieldTheory

universe u w

/-- The empty surface has no string boundaries: the empty lists enumerate them. -/
theorem isEnumeration_emptySurface (L : Type w) (a b : Fin 0 → Option (L × L))
    (inc out : Fin 0 → Fin (emptySurface.{u} L).n) :
    IsEnumeration (emptySurface.{u} L) a b inc out :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun j => j.elim0,
    fun k => Fin.elim0 k, fun k => Fin.elim0 k⟩

variable {L : Type}

/-- A circle of `twoCylinders` is a closed string, incoming when its mark is `true` and outgoing
when its mark is `false`. -/
theorem isString_twoCylinders_iff (e : Bool) (s : Option (L × L)) (k : Fin 4) :
    IsString (twoCylinders L) e s k ↔ (cylinderPiece k).2 = Sum.inl e ∧ s = none := by
  constructor
  · rintro ⟨-, hd, hs⟩
    refine ⟨?_, ?_⟩
    · fin_cases k <;> exact congrArg Sum.inl hd
    · cases s with
      | none => rfl
      | some ab =>
        obtain ⟨a, b⟩ := ab
        obtain ⟨-, I, x, y, hp, -⟩ := hs
        have h2 : (cylinderPiece k).2 = Sum.inr (x, y) := congrArg Prod.snd hp
        fin_cases k <;> exact absurd h2 (by simp [cylinderPiece])
  · rintro ⟨hd, rfl⟩
    refine ⟨rfl, ?_, ?_⟩
    · fin_cases k <;> exact Sum.inl_injective hd
    · fin_cases k <;> rfl

/-- The two cylinders, each from its lower circle to its upper circle; the outgoing circles are
listed in the order of the cylinders or in the other order. -/
theorem isEnumeration_twoCylinders (out : Fin 2 → Fin 4) (hout : out = ![1, 3] ∨ out = ![3, 1]) :
    IsEnumeration (twoCylinders L) (fun _ : Fin 2 => none) (fun _ : Fin 2 => none)
      (![0, 2] : Fin 2 → Fin 4) out := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : Function.Injective (![0, 2] : Fin 2 → Fin 4) := by decide
    exact h
  · have h : Function.Injective (![1, 3] : Fin 2 → Fin 4) ∧
        Function.Injective (![3, 1] : Fin 2 → Fin 4) := by decide
    rcases hout with rfl | rfl
    · exact h.1
    · exact h.2
  · intro i
    fin_cases i <;> exact (isString_twoCylinders_iff true none _).2 ⟨rfl, rfl⟩
  · intro j
    rcases hout with rfl | rfl <;> fin_cases j <;>
      exact (isString_twoCylinders_iff false none _).2 ⟨rfl, rfl⟩
  · intro k s hk
    obtain ⟨h1, -⟩ := (isString_twoCylinders_iff true s k).1 hk
    fin_cases k
    · exact ⟨0, rfl⟩
    · exact absurd h1 (by simp [cylinderPiece])
    · exact ⟨1, rfl⟩
    · exact absurd h1 (by simp [cylinderPiece])
  · intro k s hk
    obtain ⟨h1, -⟩ := (isString_twoCylinders_iff false s k).1 hk
    rcases hout with rfl | rfl <;> fin_cases k
    · exact absurd h1 (by simp [cylinderPiece])
    · exact ⟨0, rfl⟩
    · exact absurd h1 (by simp [cylinderPiece])
    · exact ⟨1, rfl⟩
    · exact absurd h1 (by simp [cylinderPiece])
    · exact ⟨1, rfl⟩
    · exact absurd h1 (by simp [cylinderPiece])
    · exact ⟨0, rfl⟩

/-- The two cylinders, with the outgoing circles listed in the order of the cylinders, are an
identity: the two parts are the two annuli. -/
theorem isIdentity_twoCylinders :
    IsIdentity (twoCylinders L) (fun _ : Fin 2 => none) (![0, 2] : Fin 2 → Fin 4)
      (![1, 3] : Fin 2 → Fin 4) := by
  refine ⟨(![range (Sum.inl : Annulus → Annulus ⊕ Annulus), range Sum.inr] :
    Fin 2 → Set (Annulus ⊕ Annulus)), ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact isClopen_range_inl
    · exact isClopen_range_inr
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Set.isCompl_range_inl_range_inr.disjoint
    · exact Set.isCompl_range_inl_range_inr.disjoint.symm
    · exact absurd rfl hij
  · refine eq_univ_of_forall fun z => mem_iUnion.2 ?_
    rcases z with x | x
    · exact ⟨0, mem_range_self x⟩
    · exact ⟨1, mem_range_self x⟩
  · intro i
    fin_cases i
    · exact ⟨image_subset_range _ _, image_subset_range _ _,
        ⟨(Topology.IsEmbedding.inl.toHomeomorph.symm).trans annulusHomeomorph⟩⟩
    · exact ⟨image_subset_range _ _, image_subset_range _ _,
        ⟨(Topology.IsEmbedding.inr.toHomeomorph.symm).trans annulusHomeomorph⟩⟩

/-- The two cylinders with the outgoing circles listed in the other order are no identity: a
part which holds the lower circle of the first annulus and the upper circle of the second one
is not connected. -/
theorem not_isIdentity_twoCylinders_exchange :
    ¬ IsIdentity (twoCylinders L) (fun _ : Fin 2 => none) (![0, 2] : Fin 2 → Fin 4)
      (![3, 1] : Fin 2 → Fin 4) := by
  rintro ⟨U, -, -, -, hU⟩
  have h1 : Sum.inl '' range annulusPt ⊆ U 0 := (hU 0).1
  have h2 : Sum.inr '' range annulusTopPt ⊆ U 0 := (hU 0).2.1
  have h3 : Nonempty (U 0 ≃ₜ Circle × unitInterval) := (hU 0).2.2
  obtain ⟨e⟩ := h3
  have hconn : IsConnected (U 0) := by
    have : ConnectedSpace (U 0) := e.symm.surjective.connectedSpace e.symm.continuous
    exact isConnected_iff_connectedSpace.2 this
  have hsub : U 0 ⊆ range Sum.inl :=
    hconn.isPreconnected.subset_isClopen isClopen_range_inl
      ⟨Sum.inl (annulusPt 0), h1 ⟨annulusPt 0, mem_range_self 0, rfl⟩, mem_range_self _⟩
  obtain ⟨w, hw⟩ := hsub (h2 ⟨annulusTopPt 0, mem_range_self 0, rfl⟩)
  exact Sum.inl_ne_inr hw

end OpenClosedAnnulus

end
