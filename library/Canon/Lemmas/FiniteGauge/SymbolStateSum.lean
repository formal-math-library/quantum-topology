/-
The state sum of Dijkgraaf–Witten 6j-symbols and the sum over flat colourings.
-/
import Canon.FiniteGauge.DijkgraafWittenInvariant
import Canon.FiniteGauge.StateSum
import Canon.Lemmas.Triangulation.FundamentalClassMap
import Canon.Triangulation.FundamentalClass

/-!
# The state sum of 6j-symbols is the sum over the flat colourings

The state sum `TriangulationB.dijkgraafWittenInvariant` runs over all the colourings of the edges
of a triangulation by elements of a finite group, and the symbol of a tetrahedron vanishes unless
its colours multiply along its triangles.  When every triangle of the triangulation lies on a
tetrahedron the colourings with a non-zero weight are the flat colourings, and the state sum is
the state sum `TriangulationB.dijkgraafWitten` over the flat colourings.

* `TriangulationB.dijkgraafWittenInvariant.forall_symbol_cond_iff`: all tetrahedra have flat
  colours exactly when all triangles have.
* `TriangulationB.dijkgraafWittenInvariant.eq_dijkgraafWitten`: the comparison of the state sums.
* `TriangulationB.dijkgraafWittenInvariant.neg`: the opposite orientation gives the complex
  conjugate.
* `TriangulationB.dijkgraafWittenInvariant.eq_of_isEmpty`: the value on a triangulation with no
  tetrahedron.

No declaration of this file is a notion of a source.
-/

namespace TriangulationB

namespace dijkgraafWittenInvariant

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {G : Type*} [Group G]

/-- Two simplices have the same edge between vertices that agree. -/
theorem edge_eq_edge_of_vertex_eq {d d' : ℕ} (s : T.Simplex d) (t : T.Simplex d')
    {a b : Fin (d + 1)} {i j : Fin (d' + 1)} (hab : a < b) (hij : i < j)
    (ha : s.vertex a = t.vertex i) (hb : s.vertex b = t.vertex j) :
    s.edge a b hab = t.edge i j hij := by
  apply Subtype.ext
  change ({s.vertex a, s.vertex b} : Finset (Fin T.numVertices)) = {t.vertex i, t.vertex j}
  rw [ha, hb]

/-- On a tetrahedron whose colours satisfy the three relations of the symbol, the colours
multiply along every triple of vertices. -/
theorem edge_mul_edge_of_cond {s : T.Simplex 3} {φ : T.Simplex 1 → G}
    (h : φ (s.edge 0 2 (by decide)) = φ (s.edge 0 1 (by decide)) * φ (s.edge 1 2 (by decide)) ∧
      φ (s.edge 1 3 (by decide)) = φ (s.edge 1 2 (by decide)) * φ (s.edge 2 3 (by decide)) ∧
      φ (s.edge 0 3 (by decide)) =
        φ (s.edge 0 1 (by decide)) * φ (s.edge 1 2 (by decide)) * φ (s.edge 2 3 (by decide)))
    (i j k : Fin 4) (hij : i < j) (hjk : j < k) :
    φ (s.edge i j hij) * φ (s.edge j k hjk) = φ (s.edge i k (hij.trans hjk)) := by
  obtain ⟨h02, h13, h03⟩ := h
  have h013 : φ (s.edge 0 1 (by decide)) * φ (s.edge 1 3 (by decide)) =
      φ (s.edge 0 3 (by decide)) := by
    rw [h13, h03, mul_assoc]
  have h023 : φ (s.edge 0 2 (by decide)) * φ (s.edge 2 3 (by decide)) =
      φ (s.edge 0 3 (by decide)) := by
    rw [h02, h03]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first
    | exact h02.symm
    | exact h013
    | exact h023
    | exact h13.symm
    | exact absurd hij (by decide)
    | exact absurd hjk (by decide)

/-- On a triangulation in which every triangle lies on a tetrahedron, the colours of all the
tetrahedra satisfy the three relations of the symbol exactly when the colours multiply along all
the triangles. -/
theorem forall_symbol_cond_iff (hT : ∀ t : T.Simplex 2, ∃ s : T.Simplex 3, t.1 ⊆ s.1)
    (φ : T.Simplex 1 → G) :
    (∀ s : T.Simplex 3,
      φ (s.edge 0 2 (by decide)) = φ (s.edge 0 1 (by decide)) * φ (s.edge 1 2 (by decide)) ∧
      φ (s.edge 1 3 (by decide)) = φ (s.edge 1 2 (by decide)) * φ (s.edge 2 3 (by decide)) ∧
      φ (s.edge 0 3 (by decide)) =
        φ (s.edge 0 1 (by decide)) * φ (s.edge 1 2 (by decide)) * φ (s.edge 2 3 (by decide))) ↔
      ∀ t : T.Simplex 2,
        φ (t.edge 0 1 (by decide)) * φ (t.edge 1 2 (by decide)) = φ (t.edge 0 2 (by decide)) := by
  constructor
  · intro h t
    obtain ⟨s, hts⟩ := hT t
    have hex : ∀ m : Fin 3, ∃ i : Fin 4, s.vertex i = t.vertex m := by
      intro m
      have hm : t.vertex m ∈ s.1 := hts (Finset.orderEmbOfFin_mem t.1 t.2.2 m)
      have := (Finset.range_orderEmbOfFin s.1 s.2.2).symm ▸ (Finset.mem_coe.2 hm)
      exact this
    choose ι hι using hex
    have hmono : ∀ m m' : Fin 3, m < m' → ι m < ι m' := by
      intro m m' hmm
      have := t.vertex.strictMono hmm
      rw [← hι m, ← hι m'] at this
      exact s.vertex.lt_iff_lt.1 this
    have key := edge_mul_edge_of_cond (h s) (ι 0) (ι 1) (ι 2) (hmono 0 1 (by decide))
      (hmono 1 2 (by decide))
    rw [← edge_eq_edge_of_vertex_eq t s (by decide) (hmono 0 1 (by decide)) (hι 0).symm
        (hι 1).symm,
      ← edge_eq_edge_of_vertex_eq t s (by decide) (hmono 1 2 (by decide)) (hι 1).symm
        (hι 2).symm,
      ← edge_eq_edge_of_vertex_eq t s (by decide)
        ((hmono 0 1 (by decide)).trans (hmono 1 2 (by decide))) (hι 0).symm (hι 2).symm] at key
    exact key
  · intro h s
    have key : ∀ (m : Fin 4) (i j k : Fin 4) (hij : i < j) (hjk : j < k),
        m.succAbove 0 = i → m.succAbove 1 = j → m.succAbove 2 = k →
        φ (s.edge i j hij) * φ (s.edge j k hjk) = φ (s.edge i k (hij.trans hjk)) := by
      intro m i j k hij hjk h0 h1 h2
      have h' := h (s.face m)
      rw [edge_eq_edge_of_vertex_eq (s.face m) s (by decide) hij
          ((s.face_vertex m 0).trans (by rw [h0])) ((s.face_vertex m 1).trans (by rw [h1])),
        edge_eq_edge_of_vertex_eq (s.face m) s (by decide) hjk
          ((s.face_vertex m 1).trans (by rw [h1])) ((s.face_vertex m 2).trans (by rw [h2])),
        edge_eq_edge_of_vertex_eq (s.face m) s (by decide) (hij.trans hjk)
          ((s.face_vertex m 0).trans (by rw [h0])) ((s.face_vertex m 2).trans (by rw [h2]))] at h'
      exact h'
    have h012 := key 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h023 := key 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    have h123 := key 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    exact ⟨h012.symm, h123.symm, by rw [h012, h023]⟩

open Classical in
/-- The product of the symbols of the tetrahedra for a colouring of the edges, on a
triangulation in which every triangle lies on a tetrahedron: the product of the values
`α (g₀₁, g₁₂, g₂₃) ^ ε` when the colouring is flat, and zero otherwise. -/
theorem finprod_symbol (hT : ∀ t : T.Simplex 2, ∃ s : T.Simplex 3, t.1 ⊆ s.1)
    (o : T.Orientation 3) (α : G → G → G → Circle) (φ : T.Simplex 1 → G) :
    ∏ᶠ s : T.Simplex 3, symbol α (o.sign s)
        (φ (s.edge 0 1 (by decide))) (φ (s.edge 1 2 (by decide))) (φ (s.edge 2 3 (by decide)))
        (φ (s.edge 0 2 (by decide))) (φ (s.edge 1 3 (by decide))) (φ (s.edge 0 3 (by decide))) =
      if ∀ t : T.Simplex 2,
          φ (t.edge 0 1 (by decide)) * φ (t.edge 1 2 (by decide)) = φ (t.edge 0 2 (by decide)) then
        ((∏ᶠ s : T.Simplex 3,
          α (φ (s.edge 0 1 (by decide))) (φ (s.edge 1 2 (by decide)))
            (φ (s.edge 2 3 (by decide))) ^ ((o.sign s : ℤˣ) : ℤ) : Circle) : ℂ)
      else 0 := by
  have hflat : (∀ s ∈ (Finset.univ : Finset (T.Simplex 3)),
      φ (s.edge 0 2 (by decide)) = φ (s.edge 0 1 (by decide)) * φ (s.edge 1 2 (by decide)) ∧
      φ (s.edge 1 3 (by decide)) = φ (s.edge 1 2 (by decide)) * φ (s.edge 2 3 (by decide)) ∧
      φ (s.edge 0 3 (by decide)) =
        φ (s.edge 0 1 (by decide)) * φ (s.edge 1 2 (by decide)) * φ (s.edge 2 3 (by decide))) ↔
      ∀ t : T.Simplex 2,
        φ (t.edge 0 1 (by decide)) * φ (t.edge 1 2 (by decide)) = φ (t.edge 0 2 (by decide)) := by
    rw [← forall_symbol_cond_iff hT φ]
    exact ⟨fun h s => h s (Finset.mem_univ s), fun h s _ => h s⟩
  unfold symbol
  rw [finprod_eq_prod_of_fintype, Finset.prod_ite_zero]
  by_cases h : ∀ t : T.Simplex 2,
      φ (t.edge 0 1 (by decide)) * φ (t.edge 1 2 (by decide)) = φ (t.edge 0 2 (by decide))
  · rw [if_pos h, if_pos (hflat.2 h), finprod_eq_prod_of_fintype]
    exact (map_prod Circle.coeHom (fun s : T.Simplex 3 =>
      α (φ (s.edge 0 1 (by decide))) (φ (s.edge 1 2 (by decide)))
        (φ (s.edge 2 3 (by decide))) ^ ((o.sign s : ℤˣ) : ℤ)) Finset.univ).symm
  · rw [if_neg h, if_neg (mt hflat.1 h)]

/-- **The state sum of the symbols is the state sum over the flat colourings**, on a
triangulation in which every triangle lies on a tetrahedron. -/
theorem eq_dijkgraafWitten [Finite G] (hT : ∀ t : T.Simplex 2, ∃ s : T.Simplex 3, t.1 ⊆ s.1)
    (o : T.Orientation 3) (α : G → G → G → Circle) :
    T.dijkgraafWittenInvariant o α = T.dijkgraafWitten o α := by
  classical
  rw [dijkgraafWittenInvariant, dijkgraafWitten]
  congr 1
  refine (finsum_congr fun φ => finprod_symbol hT o α φ).trans ?_
  exact ((finsum_subtype_eq_finsum_cond (f := fun φ : T.Simplex 1 → G =>
    ((∏ᶠ s : T.Simplex 3,
          α (φ (s.edge 0 1 (by decide))) (φ (s.edge 1 2 (by decide)))
            (φ (s.edge 2 3 (by decide))) ^ ((o.sign s : ℤˣ) : ℤ) : Circle) : ℂ))
    (fun φ : T.Simplex 1 → G => ∀ t : T.Simplex 2,
      φ (t.edge 0 1 (by decide)) * φ (t.edge 1 2 (by decide)) =
        φ (t.edge 0 2 (by decide)))).trans (finsum_congr fun φ => finsum_eq_if)).symm

/-- The symbol of a tetrahedron with the opposite sign is the complex conjugate. -/
theorem symbol_neg (α : G → G → G → Circle) (ε : ℤˣ) (g₁ g₂ g₃ g₁₂ g₂₃ g₁₂₃ : G) :
    symbol α (-ε) g₁ g₂ g₃ g₁₂ g₂₃ g₁₂₃ = (starRingEnd ℂ) (symbol α ε g₁ g₂ g₃ g₁₂ g₂₃ g₁₂₃) := by
  unfold symbol
  split_ifs
  · rw [Units.val_neg, zpow_neg, Circle.coe_inv_eq_conj]
  · exact (map_zero _).symm

/-- Reversing the orientation replaces the state sum of the symbols by its complex conjugate. -/
theorem neg [Finite G] (T : TriangulationB X) (o : T.Orientation 3) (α : G → G → G → Circle) :
    T.dijkgraafWittenInvariant o.neg α = (starRingEnd ℂ) (T.dijkgraafWittenInvariant o α) := by
  rw [dijkgraafWittenInvariant, dijkgraafWittenInvariant, map_mul, map_pow, map_inv₀,
    Complex.conj_natCast]
  congr 1
  have hinj : Function.Injective ((starRingEnd ℂ : ℂ →+* ℂ) : ℂ →+ ℂ) :=
    (starRingEnd ℂ).injective
  refine Eq.trans ?_ (AddMonoidHom.map_finsum_of_injective _ hinj _).symm
  refine finsum_congr fun φ => ?_
  have hinj' : Function.Injective ((starRingEnd ℂ : ℂ →+* ℂ) : ℂ →* ℂ) :=
    (starRingEnd ℂ).injective
  refine Eq.trans ?_ (MonoidHom.map_finprod_of_injective _ hinj' _).symm
  refine finprod_congr fun s => ?_
  rw [Orientation.neg_sign]
  exact symbol_neg α _ _ _ _ _ _ _

/-- On a triangulation with no tetrahedron every colouring of the edges has the weight `1`: the
state sum of the symbols is `|G| ^ e / |G| ^ v` for `e` edges and `v` vertices. -/
theorem eq_of_isEmpty [Finite G] (T : TriangulationB X) (o : T.Orientation 3)
    [IsEmpty (T.Simplex 3)] (α : G → G → G → Circle) :
    T.dijkgraafWittenInvariant o α =
      ((Nat.card G : ℂ)⁻¹) ^ T.numVertices * (Nat.card G : ℂ) ^ Nat.card (T.Simplex 1) := by
  rw [dijkgraafWittenInvariant]
  simp only [finprod_of_isEmpty]
  have := Fintype.ofFinite G
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card, Nat.card_fun, Nat.cast_pow]

end dijkgraafWittenInvariant

end TriangulationB
