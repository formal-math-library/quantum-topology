/-
The semismall bound on the fibres of convolution, from the order of the orbits.
-/
import Canon.ClassicalLanglands.PointsDimension
import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Schubert

/-!
# The fibres of convolution are small

Let `h` be non-negative on the cone with `h (w n) = -h n`, and let the parts of an orbit in the
semi-infinite orbits `ν` with `h ν ≤ c` lie in a closed set of dimension at most half of
`c + h l`.  Then a non-empty fibre of convolution over the orbit of `n` on the part over the orbits
of `l` and `m` has dimension `d` with `2 d ≤ h (l + m - n)`.

## Main results

* `HopfAlgebra.BorelTorus.OrbitOrder.fibre_eq_empty_or_exists_dimension`: the bound.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace

/-- A space with a point has non-negative dimension. -/
theorem topologicalKrullDim_nonneg_of_nonempty {T : Type*} [TopologicalSpace T] [h : Nonempty T] :
    0 ≤ topologicalKrullDim T :=
  have : Nonempty (IrreducibleCloseds T) :=
    h.map fun x ↦ ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
  Order.krullDim_nonneg

namespace HopfAlgebra.BorelTorus.OrbitOrder

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {w : (X →+ ℤ) →+ (X →+ ℤ)} {C : AddSubmonoid (X →+ ℤ)} {D : Set (X →+ ℤ)}
  (O : OrbitOrder P w C D) {l m n : X →+ ℤ} (hm : m ∈ D) (hn : n ∈ D)

attribute [local instance] zariskiTopologyPoints

include O hm hn

/-- A fibre of convolution is empty or has dimension `d` with `2 d ≤ h (l + m - n)`. -/
theorem fibre_eq_empty_or_exists_dimension (h : (X →+ ℤ) →+ ℤ) (hC : ∀ c ∈ C, 0 ≤ h c)
    (hw : ∀ ν ∈ D, h (w ν) = -h ν)
    (hZ : ∀ c : ℤ, ∃ Z : Set ((loopQuotient k H).obj (CommAlgCat.of k k)),
      (∀ ν, h ν ≤ c → P.arcOrbit l ∩ P.semiInfiniteOrbit ν ⊆ Z) ∧
        (Z = ∅ ∨ ∃ d : ℕ, topologicalKrullDim Z ≤ (d : WithBot ℕ∞) ∧ 2 * (d : ℤ) ≤ c + h l))
    {y : (loopQuotient k H).obj (CommAlgCat.of k k)} (hy : y ∈ P.arcOrbit n) :
    let fibre := twistedLocus k H (P.arcOrbit l) (P.arcOrbit m) ∩
      (convolutionMul k H).app (CommAlgCat.of k k) ⁻¹' {y}
    fibre = ∅ ∨ ∃ d : ℕ, pointsDimension (twistedSquare k H) fibre = d ∧
      2 * (d : ℤ) ≤ h (l + m - n) := by
  intro fibre
  rcases fibre.eq_empty_or_nonempty with he | hne
  · exact Or.inl he
  obtain ⟨Z, hZ, hdim⟩ := hZ (h (w n) - h (w m))
  have hle : topologicalKrullDim fibre ≤ topologicalKrullDim Z :=
    O.topologicalKrullDim_fibre_le hm h hC hn hy hZ
  have h0 : 0 ≤ topologicalKrullDim fibre :=
    topologicalKrullDim_nonneg_of_nonempty (h := hne.to_subtype)
  rcases hdim with rfl | ⟨d, hd, hd'⟩
  · have : IsEmpty (IrreducibleCloseds (∅ : Set ((loopQuotient k H).obj (CommAlgCat.of k k)))) :=
      ⟨fun t ↦ by obtain ⟨⟨x, hx⟩, -⟩ := t.isIrreducible.nonempty; exact hx⟩
    exact absurd (h0.trans (hle.trans Order.krullDim_eq_bot.le)) (by simp)
  obtain ⟨e, he, hed⟩ : ∃ e : ℕ, topologicalKrullDim fibre = e ∧ e ≤ d := by
    obtain ⟨x, hx⟩ := WithBot.ne_bot_iff_exists.1
      (ne_bot_of_le_ne_bot WithBot.zero_ne_bot h0)
    have hxd : x ≤ (d : ℕ∞) := by
      rw [← WithBot.coe_le_coe, hx]
      exact hle.trans hd
    obtain ⟨e, rfl⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top d) hxd)
    exact ⟨e, hx.symm, Nat.cast_le.1 hxd⟩
  refine Or.inr ⟨e, he, ?_⟩
  rw [hw n hn, hw m hm] at hd'
  rw [map_sub, map_add]
  have : (e : ℤ) ≤ d := by exact_mod_cast hed
  linarith

end HopfAlgebra.BorelTorus.OrbitOrder
