import Canon.Bridge.Proofs.Manifold3.Ohtsuki.ForgetBrackets

/-!
# Families of pure braids with rings

An alternating sum with `K` factors is written on a pure base and `K` packets, one for each factor.
The difference of the two values of a packet is killed by forgetting a set of strands: the ring of
the factor, framed `0` and linking only its meridian, and circles framed `±1` that link nothing.
The linking numbers of the meridians in the sphere presented by the remaining strands form a
matrix, which circles change by one at a time.

## Main definitions

* `Canon.BraidGroup.RingState`: such a family.
* `Canon.BraidGroup.RingState.value`: its alternating sum.
* `Canon.BraidGroup.RingState.meridianLinking`: the linking numbers of the meridians.
-/

noncomputable section

namespace Canon.BraidGroup

open Matrix MonoidAlgebra

/-- A base and packets of pure braids, with a ring and a meridian for each packet. -/
structure RingState (K : ℕ) where
  /-- The number of strands. -/
  size : ℕ
  /-- The framing numbers. -/
  φ : Fin size → ℤ
  /-- The part without a ring. -/
  base : pureBraidGroup size
  /-- The two values of each packet. -/
  packet : Fin K → Bool → pureBraidGroup size
  /-- The ring of a packet. -/
  ring : Fin K ↪ Fin size
  /-- The meridian at a ring. -/
  meridian : Fin K ↪ Fin size
  /-- The split circles. -/
  circles : Finset (Fin size)
  /-- The strands whose forgetting kills a factor. -/
  kill : Fin K → Finset (Fin size)
  /-- The linking numbers and framings. -/
  lk : Matrix (Fin size) (Fin size) ℤ
  /-- For each meridian, the combination of the other strands it is homologous to. -/
  comb : Fin K → Fin size → ℤ
  meridian_ne_ring : ∀ k l, meridian k ≠ ring l
  ring_notMem : ∀ k, ring k ∉ circles
  meridian_notMem : ∀ k, meridian k ∉ circles
  forget_base : ∀ k, forgetStrand (ring k) base = base
  forget_packet : ∀ k l b, k ≠ l → forgetStrand (ring k) (packet l b) = packet l b
  ring_mem_kill : ∀ k, ring k ∈ kill k
  kill_subset : ∀ k, kill k ⊆ insert (ring k) circles
  card_kill_le : ∀ p, (Finset.univ.filter fun k => p ∈ kill k).card ≤ 2
  forget_kill : ∀ k,
    forgetStrands (kill k) (packet k true) = forgetStrands (kill k) (packet k false)
  crossingCount_eq : ∀ U : Fin K → Bool, ∀ p q, p ≠ q →
    crossingCount ((base * (List.ofFn fun k => packet k (U k)).prod : pureBraidGroup size) :
      BraidGroup size) id s(p, q) = 2 * lk p q
  lk_diag : ∀ p, lk p p = φ p
  lk_ring : ∀ k p, lk (ring k) p = if p = meridian k then -1 else 0
  lk_circle : ∀ e ∈ circles, ∀ p, p ≠ e → lk e p = 0
  φ_circle : ∀ e ∈ circles, φ e = 1 ∨ φ e = -1
  comb_eq_zero : ∀ k p, p ∈ circles ∨ p ∈ Set.range ring ∨ p ∈ Set.range meridian → comb k p = 0
  lk_comb : ∀ k p, p ∉ circles → p ∉ Set.range ring → p ∉ Set.range meridian →
    (lk *ᵥ (Pi.single (meridian k) 1 - comb k)) p = 0

namespace RingState

variable {K : ℕ} (s : RingState K)

/-- The alternating sum of the family. -/
def value : HomologySphereClass →₀ ℚ :=
  classMap s.size s.φ (of ℚ _ (s.base : BraidGroup s.size) *
    (List.ofFn fun k => of ℚ _ (s.packet k true : BraidGroup s.size) -
      of ℚ _ (s.packet k false : BraidGroup s.size)).prod)

/-- The linking numbers of the meridians in the sphere of the other strands. -/
def meridianLinking : Matrix (Fin K) (Fin K) ℤ :=
  Matrix.of fun k l => (s.lk *ᵥ (Pi.single (s.meridian l) 1 - s.comb l)) (s.meridian k)

end RingState

end Canon.BraidGroup

end
