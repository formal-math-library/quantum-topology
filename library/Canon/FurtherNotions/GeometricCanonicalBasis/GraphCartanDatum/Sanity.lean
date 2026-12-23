/-
Tests for the Cartan datum of a finite graph without loops.
-/
import Canon.FurtherNotions.GeometricCanonicalBasis.GraphCartanDatum
import Canon.Combinatorics.SourceTargetQuiver
import Canon.KLR.GraphCartanDatum
import Canon.Lemmas.QuantumGroup.CartanExamples

/-!
# Tests for the Cartan datum of a graph

The pairing of two distinct vertices is minus the number of edges between them, which is the number
of arrows in both directions of the quiver that the orientation makes of the graph; isomorphic
graphs have the same pairings, whatever their orientations are; the data that come from finite
graphs are exactly the symmetric ones; a path gives type `A`, two vertices with a double edge give
the affine datum `A₁⁽¹⁾`; and for a simple graph the datum is `KLRAlgebra.graphCartanDatum`.
-/

namespace ComparisonTheorems.GeometricCanonicalBasis

universe u v

open QuantumGroup

section

variable {I : Type u} {Ω : Type v} {out inn : Ω → I} {hloop : ∀ h, out h ≠ inn h}

/-- `i · i = 2` for each vertex `i`. -/
theorem graphCartanDatum_pairing_self (i : I) :
    (graphCartanDatum out inn hloop).pairing i i = 2 := by
  rw [CartanDatum.pairing, CartanDatum.cartan_diag]
  rfl

/-- For two distinct vertices, `i · j` is minus the number of edges that join them. -/
theorem graphCartanDatum_pairing_of_ne {i j : I} (h : i ≠ j) :
    (graphCartanDatum out inn hloop).pairing i j =
      -(Nat.card {h // s(out h, inn h) = s(i, j)} : ℤ) := by
  simp [CartanDatum.pairing, graphCartanDatum, h]

/-- The Cartan datum of a graph is symmetric. -/
theorem graphCartanDatum_isSymmetric : (graphCartanDatum out inn hloop).IsSymmetric := fun _ => rfl

/-- The Cartan datum of a graph is the only symmetric datum with these pairings of distinct
vertices. -/
theorem eq_graphCartanDatum (C : CartanDatum I) (hC : C.IsSymmetric)
    (h : ∀ i j, i ≠ j → C.pairing i j = -(Nat.card {h // s(out h, inn h) = s(i, j)} : ℤ)) :
    C = graphCartanDatum out inn hloop := by
  have hc : C.cartan = (graphCartanDatum out inn hloop).cartan := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · rw [C.cartan_diag, CartanDatum.cartan_diag]
    · have h' := h i j hij
      rw [CartanDatum.pairing, hC, Nat.cast_one, one_mul] at h'
      simp [h', graphCartanDatum, hij]
  obtain ⟨c, d, h1, h2, h3, h4⟩ := C
  obtain rfl : d = fun _ => 1 := funext hC
  subst hc
  rfl

/-- An orientation makes the graph into a quiver, and `i · j` is minus the number of arrows of this
quiver from `i` to `j` and from `j` to `i`. -/
theorem graphCartanDatum_pairing_eq_card_arrows [Finite Ω] {i j : I} (h : i ≠ j) :
    (graphCartanDatum out inn hloop).pairing i j =
      -(Nat.card ((⟨I, Ω, out, inn⟩ : SourceTargetQuiver).toQuiver.Hom i j) +
        Nat.card ((⟨I, Ω, out, inn⟩ : SourceTargetQuiver).toQuiver.Hom j i) : ℤ) := by
  classical
  have := Fintype.ofFinite Ω
  have hcard : Nat.card {h // s(out h, inn h) = s(i, j)} =
      Nat.card {h // out h = i ∧ inn h = j} + Nat.card {h // out h = j ∧ inn h = i} := by
    simp only [Sym2.eq_iff, Nat.card_eq_fintype_card]
    refine Fintype.card_subtype_or_disjoint _ _ (Pi.disjoint_iff.2 fun e => ?_)
    exact Prop.disjoint_iff.2 fun h' => h (h'.1.1.symm.trans h'.2.1)
  rw [graphCartanDatum_pairing_of_ne h, hcard, Nat.cast_add]
  rfl

end

/-- The datum does not depend on the orientation, and isomorphic graphs have isomorphic data: let
`f` match the vertices and `e` the edges of two graphs, in such a way that the ends of the edges are
respected but not necessarily their directions. -/
theorem graphCartanDatum_pairing_congr {I J : Type*} {Ω Ω' : Type*} {out inn : Ω → I}
    {out' inn' : Ω' → J} {hloop : ∀ h, out h ≠ inn h} {hloop' : ∀ h, out' h ≠ inn' h}
    (f : I ≃ J) (e : Ω ≃ Ω') (he : ∀ h, s(out' (e h), inn' (e h)) = s(f (out h), f (inn h)))
    (i j : I) : (graphCartanDatum out' inn' hloop').pairing (f i) (f j) =
      (graphCartanDatum out inn hloop).pairing i j := by
  rcases eq_or_ne i j with rfl | hij
  · rw [graphCartanDatum_pairing_self, graphCartanDatum_pairing_self]
  · rw [graphCartanDatum_pairing_of_ne hij, graphCartanDatum_pairing_of_ne (f.injective.ne hij),
      Nat.card_congr (e.subtypeEquiv fun h => ?_)]
    rw [he, ← Sym2.map_mk, ← Sym2.map_mk, (Sym2.map.injective f.injective).eq_iff]

/-- The Cartan data of finite graphs without loops are exactly the symmetric ones. -/
theorem exists_graphCartanDatum_eq_iff {I : Type u} [Finite I] (C : CartanDatum I) :
    (∃ (Ω : Type u) (_ : Finite Ω) (out inn : Ω → I) (hloop : ∀ h, out h ≠ inn h),
      graphCartanDatum out inn hloop = C) ↔ C.IsSymmetric := by
  classical
  refine ⟨?_, fun hC => ?_⟩
  · rintro ⟨Ω, -, out, inn, hloop, rfl⟩
    exact fun _ => rfl
  · let _ : LinearOrder I := linearOrderOfSTO WellOrderingRel
    have hsymm : ∀ i j, C.pairing i j = C.pairing j i := C.symm
    let Ω : Type u := Σ p : {p : I × I // p.1 < p.2}, Fin (-C.pairing p.1.1 p.1.2).toNat
    refine ⟨Ω, inferInstance, fun h => h.1.1.1, fun h => h.1.1.2, fun h => h.1.2.ne,
      (eq_graphCartanDatum C hC ?_).symm⟩
    have key : ∀ i j, i < j →
        C.pairing i j = -(Nat.card {h : Ω // s(h.1.1.1, h.1.1.2) = s(i, j)} : ℤ) := fun i j h => by
      have hneg : C.pairing i j ≤ 0 := by
        rw [CartanDatum.pairing, hC, Nat.cast_one, one_mul]
        exact C.cartan_nonpos i j h.ne
      let g : Fin (-C.pairing i j).toNat → {h : Ω // s(h.1.1.1, h.1.1.2) = s(i, j)} :=
        fun n => ⟨⟨⟨(i, j), h⟩, n⟩, rfl⟩
      have hg : g.Bijective := by
        refine ⟨fun a b hab => eq_of_heq (Sigma.mk.inj (congrArg Subtype.val hab)).2, ?_⟩
        rintro ⟨⟨⟨⟨a, b⟩, hab⟩, n⟩, h'⟩
        rcases Sym2.eq_iff.1 h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · change a = i at h1
          change b = j at h2
          subst h1 h2
          exact ⟨n, rfl⟩
        · change a = j at h1
          change b = i at h2
          subst h1 h2
          exact absurd h hab.not_gt
      rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_fin]
      omega
    intro i j hij
    rcases hij.lt_or_gt with h | h
    · exact key i j h
    · rw [hsymm, Sym2.eq_swap]
      exact key j i h

/-- Two vertices that are joined by one edge give the datum of type `A₂`. -/
theorem graphCartanDatum_singleEdge :
    graphCartanDatum (fun _ : Unit => (0 : Fin 2)) (fun _ => 1) (fun _ => zero_ne_one) =
      CartanDatum.typeA 2 := by
  refine (eq_graphCartanDatum _ (fun _ => rfl) fun i j hij => ?_).symm
  fin_cases i <;> fin_cases j <;>
    simp_all [CartanDatum.pairing, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A]

/-- Two vertices that are joined by two edges give the affine datum `A₁⁽¹⁾`. -/
theorem graphCartanDatum_doubleEdge :
    graphCartanDatum (fun _ : Fin 2 => (0 : Fin 2)) (fun _ => 1) (fun _ => zero_ne_one) =
      CartanDatum.affineA1 := by
  refine (eq_graphCartanDatum _ (fun _ => rfl) fun i j hij => ?_).symm
  fin_cases i <;> fin_cases j <;>
    simp_all [CartanDatum.pairing, CartanDatum.affineA1, CartanDatum.ofSymm]

/-- The Cartan datum of a simple graph `G`, with its edges directed in any way, is
`KLRAlgebra.graphCartanDatum G`. -/
theorem graphCartanDatum_simpleGraph {I : Type u} {Ω : Type v} (G : SimpleGraph I)
    {out inn : Ω → I} (hloop : ∀ h, out h ≠ inn h) (e : Ω ≃ G.edgeSet)
    (he : ∀ h, (e h : Sym2 I) = s(out h, inn h)) :
    graphCartanDatum out inn hloop = KLRAlgebra.graphCartanDatum G := by
  refine (eq_graphCartanDatum _ (fun _ => rfl) fun i j hij => ?_).symm
  by_cases hG : G.Adj i j
  · have : Unique {h // s(out h, inn h) = s(i, j)} :=
      { default := ⟨e.symm ⟨s(i, j), hG⟩, by rw [← he, e.apply_symm_apply]⟩
        uniq := fun h => Subtype.ext (by
          rw [Equiv.eq_symm_apply]
          exact Subtype.ext ((he _).trans h.2)) }
    rw [Nat.card_unique]
    simp [CartanDatum.pairing, KLRAlgebra.graphCartanDatum, KLRAlgebra.graphForm, hij, hG]
  · have : IsEmpty {h // s(out h, inn h) = s(i, j)} :=
      ⟨fun h => hG (by
        have h' := (e h.1).2
        rwa [he, h.2] at h')⟩
    rw [Nat.card_of_isEmpty]
    simp [CartanDatum.pairing, KLRAlgebra.graphCartanDatum, KLRAlgebra.graphForm, hij, hG]

end ComparisonTheorems.GeometricCanonicalBasis
