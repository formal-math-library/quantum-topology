import Canon.AlgebraicGeometry.Adic.AdicSpace.StalkValuation.Prelude

noncomputable section

open Topology

universe u

namespace StalkValuation

variable {A : Type u} [CommRing A] [TopologicalSpace A]

open Spa

/-- The presentation `({1}, 1)` of `U = Spa(A, A⁺)`. -/
def topPresentation : RationalPresentation A :=
  ⟨{1}, 1, by
    rw [Finset.coe_singleton, Ideal.span_singleton_one, Submodule.top_coe]
    exact isOpen_univ⟩

/-- `U({1}/1) = Spa(A, A⁺)`. -/
theorem rationalOpen_one_one (P : HuberPair A) : rationalOpen P {1} 1 = Set.univ := by
  ext x
  refine ⟨fun _ => trivial, fun _ => ⟨fun t ht => ?_, x.1.not_vle_one_zero⟩⟩
  rw [Finset.mem_singleton.1 ht]
  exact (x.1.vle_total 1 1).elim id id

/-- The subbasic step: `x ∈ {|f| ≤ |g| ≠ 0}` lies in a rational `U ⊆ {|f| ≤ |g| ≠ 0}`. -/
theorem exists_rational_subbasic (P : HuberPair A) (f g : A) (x : Spa P)
    (hx : x.1.vle f g ∧ ¬ x.1.vle g 0) :
    ∃ p : RationalPresentation A, x ∈ rationalOpen P p.T p.s ∧
      rationalOpen P p.T p.s ⊆ {y : Spa P | y.1.vle f g ∧ ¬ y.1.vle g 0} := by
  classical
  have := P.isHuberRing
  obtain ⟨A₀, hA₀, I, hIfg, hI⟩ := P.isHuberRing.exists_isRingOfDefinition
  have hO : IsOpen {a : A | ¬ x.1.vle g a} := x.2.1 g
  have h1 : IsOpen (((↑) : A₀ → A) ⁻¹' {a : A | ¬ x.1.vle g a}) :=
    hO.preimage continuous_subtype_val
  obtain ⟨n, hn⟩ := (isAdic_iff.1 hI).2 _ (h1.mem_nhds (show ¬ x.1.vle g (0 : A₀) from hx.2))
  obtain ⟨S, hS⟩ := Ideal.FG.pow (n := n) hIfg
  let T : Finset A := insert f (S.map (Function.Embedding.subtype _))
  have hspan : (I ^ n).map A₀.subtype ≤ Ideal.span (T : Set A) := by
    rw [← hS, Ideal.map_span]
    refine Ideal.span_mono ?_
    rintro _ ⟨a, ha, rfl⟩
    exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ ha)
  let p : RationalPresentation A := ⟨T, g, isOpen_of_map_le hA₀ ((isAdic_iff.1 hI).1 n) hspan⟩
  refine ⟨p, ⟨fun t ht => ?_, hx.2⟩, fun y hy => ⟨hy.1 f (Finset.mem_insert_self _ _), hy.2⟩⟩
  rcases Finset.mem_insert.1 ht with rfl | ht
  · exact hx.1
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 ht
    have hlt : ¬ x.1.vle g a := hn (show a ∈ (I ^ n : Ideal A₀) from hS ▸ Ideal.subset_span ha)
    exact (x.1.vle_total a g).resolve_right hlt

/-- H6 holds, given H3 (the meet ideal is open) for every pair of presentations. -/
theorem H_basis_of_meet [DecidableEq A] (P : HuberPair A)
    (h3 : ∀ p q : RationalPresentation A, H_meet_isOpen P p q) : H_basis P := by
  intro W hW
  induction hW with
  | basic s hs =>
    obtain ⟨⟨f, g⟩, rfl⟩ := hs
    exact fun x hx => exists_rational_subbasic P f g x hx
  | univ =>
    intro x _
    exact ⟨topPresentation, (rationalOpen_one_one P).symm ▸ trivial, Set.subset_univ _⟩
  | inter s t _ _ ihs iht =>
    rintro x ⟨hxs, hxt⟩
    obtain ⟨p, hxp, hps⟩ := ihs x hxs
    obtain ⟨q, hxq, hqt⟩ := iht x hxt
    have h : IsOpen (Ideal.span (meetT p q : Set A) : Set A) := h3 p q
    refine ⟨meet p q h, ?_, ?_⟩ <;> rw [rationalOpen_meet P p q h]
    · exact ⟨hxp, hxq⟩
    · exact Set.inter_subset_inter hps hqt
  | sUnion S _ ih =>
    rintro x ⟨s, hs, hxs⟩
    obtain ⟨p, hxp, hp⟩ := ih s hs x hxs
    exact ⟨p, hxp, hp.trans (Set.subset_sUnion_of_mem hs)⟩

/-- H6 at the empty space. -/
theorem H_basis_of_isEmpty (P : HuberPair A) [IsEmpty (Spa P)] : H_basis P :=
  fun _ _ x => isEmptyElim x

end StalkValuation
