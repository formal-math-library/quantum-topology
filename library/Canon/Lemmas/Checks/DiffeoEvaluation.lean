/-
Diffeomorphism groups of surfaces with marked points as stabilisers of configurations.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Surface.MappingClassGroup

/-!
# The evaluation map of a diffeomorphism group

Birman and Brendle compare the diffeomorphism groups of the disc without and with `n` punctures
through the evaluation `h ↦ (h p₁, …, h pₙ)` at the punctures: the group of the disc acts
transitively on the tuples of distinct points, and two diffeomorphisms have the same value exactly
when they lie in the same left coset of the group of the punctured disc.  This is proved here for
`Surface.diffeoGroup`, for all manifolds of dimension at least two with connected interior:
punctures that may be permuted give sets of points, punctures fixed one by one give tuples.

## Main results

* `Checks.DiffeoEvaluation.exists_mem_diffeoGroup_forall_apply_eq`: the transitivity.
* `Checks.DiffeoEvaluation.exists_equiv_sets`: the cosets of `Surface.diffeoGroup o P` are the
  sets of as many interior points as `P` has.
* `Checks.DiffeoEvaluation.exists_equiv_tuples`: the cosets of the subgroup that fixes every
  puncture are the tuples of distinct interior points.
-/

open Function Set Surface
open scoped Manifold ContDiff

namespace Checks.DiffeoEvaluation

/-- A map from a group onto a set which takes the same value at `g` and `h` exactly when
`g⁻¹ * h` lies in the subgroup `K` identifies the left cosets of `K` with the set. -/
theorem exists_equiv_quotient {G T : Type*} [Group G] {K : Subgroup G} {f : G → T}
    (hf : Surjective f) (hK : ∀ g h, f g = f h ↔ g⁻¹ * h ∈ K) :
    ∃ e : G ⧸ K ≃ T, ∀ g : G, e g = f g := by
  refine ⟨Equiv.ofBijective (Quotient.lift f fun g h e =>
    (hK g h).2 (QuotientGroup.leftRel_apply.1 e)) ⟨?_, fun t => ?_⟩, fun g => rfl⟩
  · rintro ⟨g⟩ ⟨h⟩ e
    exact QuotientGroup.eq.2 ((hK g h).1 e)
  · obtain ⟨g, rfl⟩ := hf t
    exact ⟨QuotientGroup.mk g, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S)

/-- Members of the group take interior points to interior points, since they fix the boundary. -/
theorem apply_mem_interior {P : Set S} {h : S ≃ₜ S} (hh : h ∈ diffeoGroup o P) {x : S}
    (hx : x ∈ I.interior S) : h x ∈ I.interior S := by
  by_contra hb
  rw [← I.compl_boundary, mem_compl_iff, not_not] at hb
  have hfix : h (h x) = h x := hh.1.2 _ hb
  exact Set.disjoint_left.1 I.disjoint_interior_boundary hx (h.injective hfix ▸ hb)

variable [FiniteDimensional ℝ E] [T2Space S]

/-- The diffeomorphism group of a manifold of dimension at least two with connected interior
acts transitively on the tuples of distinct interior points. -/
theorem exists_mem_diffeoGroup_forall_apply_eq (hE : 1 < Module.finrank ℝ E)
    (hS : IsPreconnected (I.interior S)) {ι : Type*} [Finite ι] {p q : ι → S} (hp : Injective p)
    (hq : Injective q) (hpi : ∀ i, p i ∈ I.interior S) (hqi : ∀ i, q i ∈ I.interior S) :
    ∃ h ∈ diffeoGroup o ∅, ∀ i, h (p i) = q i := by
  obtain ⟨φ, hφ, hid, hor, -⟩ :=
    Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected hE
      (I.isOpen_interior (n := ∞) (by simp)) hS (fun x hx => hx) hp hq hpi hqi
  exact ⟨φ.toHomeomorph, ⟨⟨⟨φ.contMDiff, φ.symm.contMDiff, hor o⟩, fun x hx =>
    hid x fun h => Set.disjoint_left.1 I.disjoint_interior_boundary h hx⟩, image_empty _⟩, hφ⟩

/-- **Evaluation at punctures that may be permuted.**  The left cosets of `diffeoGroup o P` in the
group without punctures are the sets of as many interior points as `P` has, the coset of `h`
being the set `h '' P`. -/
theorem exists_equiv_sets (hE : 1 < Module.finrank ℝ E) (hS : IsPreconnected (I.interior S))
    {P : Set S} (hP : P.Finite) (hPi : P ⊆ I.interior S) :
    ∃ e : diffeoGroup o ∅ ⧸ (diffeoGroup o P).subgroupOf (diffeoGroup o ∅) ≃
        {Q : Set S // Q ⊆ I.interior S ∧ Q.encard = P.encard},
      ∀ h : diffeoGroup o ∅, (e h : Set S) = h.1 '' P := by
  obtain ⟨e, he⟩ := exists_equiv_quotient
    (K := (diffeoGroup o P).subgroupOf (diffeoGroup o ∅))
    (f := fun h : diffeoGroup o ∅ => (⟨h.1 '' P, image_subset_iff.2 fun x hx =>
      apply_mem_interior o h.2 (hPi hx), h.1.injective.encard_image P⟩ :
        {Q : Set S // Q ⊆ I.interior S ∧ Q.encard = P.encard}))
    (fun ⟨Q, hQi, hQ⟩ => by
      have hQf : Q.Finite := by rwa [← encard_ne_top_iff, hQ, encard_ne_top_iff]
      have := hP.to_subtype
      have := hQf.to_subtype
      obtain ⟨f⟩ : Nonempty (P ≃ Q) := Finite.card_eq.1 (by
        rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ncard, ncard, hQ])
      obtain ⟨h, hh, hpq⟩ := exists_mem_diffeoGroup_forall_apply_eq o hE hS
        (p := ((↑) : P → S)) (q := fun x => f x) Subtype.coe_injective
        (Subtype.coe_injective.comp f.injective) (fun x => hPi x.2) fun x => hQi (f x).2
      refine ⟨⟨h, hh⟩, Subtype.ext ?_⟩
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hpq ⟨x, hx⟩ ▸ (f ⟨x, hx⟩).2
      · exact fun hy => ⟨f.symm ⟨y, hy⟩, (f.symm ⟨y, hy⟩).2, by simp [hpq]⟩)
    (fun g h => by
      rw [Subtype.mk.injEq, Subgroup.mem_subgroupOf]
      refine Iff.trans ?_ (and_iff_right (g⁻¹ * h).2.1).symm
      change _ ↔ (g.1.symm ∘ h.1) '' P = P
      rw [image_comp, eq_comm]
      exact g.1.toEquiv.eq_image_iff_symm_image_eq _ _)
  exact ⟨e, fun h => congrArg Subtype.val (he h)⟩

/-- **Evaluation at punctures that are fixed one by one.**  The left cosets of the subgroup of the
members which fix every puncture `p i` are the tuples of distinct interior points, the coset of
`h` being the tuple of the points `h (p i)`. -/
theorem exists_equiv_tuples (hE : 1 < Module.finrank ℝ E) (hS : IsPreconnected (I.interior S))
    {ι : Type*} [Finite ι] {p : ι → S} (hp : Injective p) (hpi : ∀ i, p i ∈ I.interior S) :
    ∃ e : diffeoGroup o ∅ ⧸
          (diffeoGroup o (range p) ⊓ Homeomorph.fixing (range p)).subgroupOf (diffeoGroup o ∅) ≃
        {q : ι → S // Injective q ∧ ∀ i, q i ∈ I.interior S},
      ∀ (h : diffeoGroup o ∅) (i : ι), (e h : ι → S) i = h.1 (p i) := by
  obtain ⟨e, he⟩ := exists_equiv_quotient
    (K := (diffeoGroup o (range p) ⊓ Homeomorph.fixing (range p)).subgroupOf (diffeoGroup o ∅))
    (f := fun h : diffeoGroup o ∅ => (⟨fun i => h.1 (p i), h.1.injective.comp hp, fun i =>
      apply_mem_interior o h.2 (hpi i)⟩ : {q : ι → S // Injective q ∧ ∀ i, q i ∈ I.interior S}))
    (fun ⟨q, hq, hqi⟩ => by
      obtain ⟨h, hh, hpq⟩ := exists_mem_diffeoGroup_forall_apply_eq o hE hS hp hq hpi hqi
      exact ⟨⟨h, hh⟩, Subtype.ext (funext hpq)⟩)
    (fun g h => by
      rw [Subtype.mk.injEq, Subgroup.mem_subgroupOf, funext_iff]
      have key : (∀ i, g.1 (p i) = h.1 (p i)) ↔ ∀ x ∈ range p, g.1.symm (h.1 x) = x := by
        rw [forall_mem_range]
        exact forall_congr' fun i => eq_comm.trans g.1.toEquiv.symm_apply_eq.symm
      refine key.trans ⟨fun H => ⟨⟨(g⁻¹ * h).2.1, ?_⟩, H⟩, fun H => H.2⟩
      exact (image_congr H).trans (image_id _))
  exact ⟨e, fun h i => congrFun (congrArg Subtype.val (he h)) i⟩

end Checks.DiffeoEvaluation
