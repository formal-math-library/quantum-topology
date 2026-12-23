/-
The differential of the integrand of a graph with its signs.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FactorOrder
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.DataSign

/-!
# The differential of the integrand with signs

The integrand of a graph is a sign times the product of the factors at its slots.  Its
differential, with the sign that the derivative gets on passing the parameters and the integral,
is the form whose integral the residual Laplacian and the de Rham operator of the boundary fields
give.

## Main definitions

* `BVBFV.graphSign`: the sign in the integrand of a graph.
* `BVBFV.differentialTerm`: one factor differentiated.
* `BVBFV.differentialIntegrand`: the sum of these over the slots.

## Main results

* `BVBFV.graphIntegrand_eq_graphSign`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {k : ℕ} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}

/-- The form degree and the parameter at a slot. -/
def slotData (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) (s : GraphSlot V G τ l) :
    ℤ × Option (ℤ × ℕ) :=
  ((slotDegree P s : ℤ), (slotPosition P s).map fun a => (parameterDegree l (some a), a.1))

/-- The form at a slot as a homogeneous form. -/
def slotHom (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) (x : Fin k → M)
    (y : Fin (boundaryCount G l) → N) (s : GraphSlot V G τ l) :
    HomForm (ConfigurationVector n k (boundaryCount G l)) :=
  ⟨slotDegree P s, slotFormAt P x y s⟩

/-- The differential at a slot as a homogeneous form. -/
def slotDifferentialHom (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) (x : Fin k → M)
    (y : Fin (boundaryCount G l) → N) (s : GraphSlot V G τ l) :
    HomForm (ConfigurationVector n k (boundaryCount G l)) :=
  ⟨slotDegree P s + 1, slotDifferentialAt P x y s⟩

/-- The dimension of the configurations of `k` bulk and `m` boundary points. -/
abbrev configurationDimension (n k m : ℕ) : ℕ :=
  k * (n + 1) + m * n

/-- The sign in the integrand of a graph: that of the order of the action and that of the
parameters. -/
def graphSign (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) : ℤˣ :=
  sortingSign (actionOrder V G τ l (HalfEdge.rank P)) *
    dataSign (configurationDimension n k (boundaryCount G l) : ℤ) ((graphSlots V G τ l P).map (slotData P))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The integrand of a graph** as a sign times the product of the factors at its slots. -/
theorem graphIntegrand_eq_graphSign (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (hP : IsGraph V G τ l P) (x : Fin k → M) (y : Fin (boundaryCount G l) → N)
    (w : Fin (k * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n k (boundaryCount G l)) :
    graphIntegrand V G τ l P x y w = ((graphSign P : ℤ) : ℂ) *
      (wedgeValue ((graphSlots V G τ l P).map (slotHom P x y)) w : ℂ) := by
  rw [graphIntegrand, parameterSign_eq_dataSign,
    graphFactors_eq_map_slots P (block_eq_none_of_isGraph hP) x y, List.map_map, List.map_map]
  rfl

/-- The product with the factor at the slot in the place `i` differentiated, with the signs of the
degrees before it, of the parameters and of the integral. -/
def differentialTerm (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (i : Fin (graphSlots V G τ l P).length) (x : Fin k → M) (y : Fin (boundaryCount G l) → N)
    (w : Fin (k * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n k (boundaryCount G l)) : ℂ :=
  (((graphSign P * ((configurationDimension n k (boundaryCount G l) : ℤ) + (G.variables ι).listDegree l +
      (((graphSlots V G τ l P).take i).map fun s => (slotDegree P s : ℤ)).sum).negOnePow : ℤˣ) :
        ℤ) : ℂ) *
    (wedgeValue (((graphSlots V G τ l P).map (slotHom P x y)).set i
      (slotDifferentialHom P x y ((graphSlots V G τ l P).get i))) w : ℂ)

/-- **The differential of the integrand of a graph**, with its signs. -/
def differentialIntegrand (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length)
    (x : Fin k → M) (y : Fin (boundaryCount G l) → N)
    (w : Fin (k * (n + 1) + boundaryCount G l * n) →
      ConfigurationVector n k (boundaryCount G l)) : ℂ :=
  ∑ i, differentialTerm P i x y w

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The slots are listed once each. -/
theorem nodup_graphSlots (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) :
    (graphSlots V G τ l P).Nodup := by
  refine List.Nodup.append (List.Nodup.append ((List.nodup_finRange _).map ?_)
    ((List.nodup_finRange _).map ?_) ?_) ((nodup_insertionList.filter _).map Sum.inr_injective) ?_
  · intro a b e; simpa using e
  · intro a b e; simpa using e
  · intro s hs hs'
    simp only [List.mem_map] at hs hs'
    obtain ⟨v, -, rfl⟩ := hs
    obtain ⟨b, -, e⟩ := hs'
    cases e
  · intro s hs hs'
    simp only [List.mem_append, List.mem_map] at hs hs'
    obtain ⟨g, -, rfl⟩ := hs'
    rcases hs with ⟨v, -, e⟩ | ⟨b, -, e⟩ <;> cases e

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The parameters of a graph are those of all the variables, once each. -/
theorem perm_dataItems_graphSlots {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
    (hP : IsGraph V G τ l P) :
    (dataItems ((graphSlots V G τ l P).map (slotData P))).Perm
      ((List.finRange l.length).map fun a => (parameterDegree l (some a), a.1)) := by
  have hitems : dataItems ((graphSlots V G τ l P).map (slotData P)) =
      ((graphSlots V G τ l P).filterMap (slotPosition P)).map
        fun a => (parameterDegree l (some a), a.1) := by
    simp only [dataItems, List.filterMap_map, List.map_filterMap]
    rfl
  rw [hitems]
  refine List.Perm.map _ ((List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange _)).mpr fun a =>
    ⟨fun _ => List.mem_finRange a, fun _ => ?_⟩)
  · exact nodup_slotPositions hP
  · rw [List.mem_filterMap]
    cases hb : CompositeIndex.block? (l.get a).1 with
    | none =>
      obtain ⟨g, hg, -⟩ := hP.2.2 a hb
      refine ⟨Sum.inr g, ?_, by simp [slotPosition, hg]⟩
      refine List.mem_append_right _ (List.mem_map.mpr ⟨g, List.mem_filter.mpr
        ⟨mem_insertionList g, by simp [HalfEdge.hasFactor, hg]⟩, rfl⟩)
    | some z =>
      have hmem : a ∈ boundaryPositions G l :=
        List.mem_filter.mpr ⟨List.mem_finRange a, by rw [hb]; rfl⟩
      obtain ⟨b, hb'⟩ := List.get_of_mem hmem
      exact ⟨Sum.inl (Sum.inr b), List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨b, List.mem_finRange _, rfl⟩)), congrArg some hb'⟩

end BVBFV
