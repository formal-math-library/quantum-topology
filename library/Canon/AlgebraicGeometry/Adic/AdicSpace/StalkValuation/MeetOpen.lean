import Canon.AlgebraicGeometry.Adic.AdicSpace.StalkValuation.Prelude

noncomputable section

open Topology

universe u

namespace StalkValuation

variable {A : Type u} [CommRing A] [TopologicalSpace A]

open Spa

/-- In a Huber ring every open ideal contains the image of some power of an ideal of
definition. -/
theorem exists_pow_le [IsTopologicalRing A] {A₀ : Subring A} {I : Ideal A₀} (hI : IsAdic I)
    {J : Ideal A} (hJ : IsOpen (J : Set A)) : ∃ n, I ^ n ≤ J.comap A₀.subtype := by
  have h1 : IsOpen ((J.comap A₀.subtype : Ideal A₀) : Set A₀) :=
    hJ.preimage continuous_subtype_val
  obtain ⟨n, hn⟩ := (isAdic_iff.1 hI).2 _ (h1.mem_nhds (J.comap A₀.subtype).zero_mem)
  exact ⟨n, fun y hy => hn hy⟩

/-- In a Huber ring the product of two open ideals is open. -/
theorem isOpen_mul_of_isOpen (P : HuberPair A) {J J' : Ideal A} (hJ : IsOpen (J : Set A))
    (hJ' : IsOpen (J' : Set A)) : IsOpen ((J * J' : Ideal A) : Set A) := by
  have := P.isHuberRing
  obtain ⟨A₀, hA₀, I, -, hI⟩ := P.isHuberRing.exists_isRingOfDefinition
  obtain ⟨n, hn⟩ := exists_pow_le hI hJ
  obtain ⟨m, hm⟩ := exists_pow_le hI hJ'
  refine isOpen_of_map_le hA₀ ((isAdic_iff.1 hI).1 (n + m)) ?_
  rw [pow_add, Ideal.map_mul]
  exact Ideal.mul_mono (Ideal.map_le_iff_le_comap.2 hn) (Ideal.map_le_iff_le_comap.2 hm)

/-- H3 holds: `(T ∧ T') A ⊇ (TA)(T'A)`, which is open. -/
theorem H_meet_isOpen_holds [DecidableEq A] (P : HuberPair A) (p q : RationalPresentation A) :
    H_meet_isOpen P p q := by
  have := P.isHuberRing
  have hle : Ideal.span (p.T : Set A) * Ideal.span (q.T : Set A) ≤
      Ideal.span (meetT p q : Set A) := by
    rw [Ideal.span_mul_span']
    refine Ideal.span_mono ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2
      ⟨Finset.mem_insert_of_mem ha, Finset.mem_insert_of_mem hb⟩, rfl⟩
  exact Submodule.isOpen_mono hle (isOpen_mul_of_isOpen P p.isOpen_span q.isOpen_span)

/-- H3 at the empty case `T = T' = ∅`: then `TA = ⊥` is open, and so is the meet ideal. -/
theorem H_meet_isOpen_of_T_empty [DecidableEq A] (P : HuberPair A)
    (p q : RationalPresentation A) (_hp : p.T = ∅) (_hq : q.T = ∅) : H_meet_isOpen P p q :=
  H_meet_isOpen_holds P p q

end StalkValuation
