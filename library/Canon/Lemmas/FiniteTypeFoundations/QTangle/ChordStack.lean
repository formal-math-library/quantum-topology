import Canon.FiniteTypeFoundations.QTangleIntegral.ChordMap
import Canon.Jacobi.Stack
import Canon.Lemmas.Jacobi.StackLaws
import Canon.Lemmas.StrandChord.RationalPart

/-!
# Products of chord diagrams read as stacked Jacobi diagrams

Heights increase along a component, so the Jacobi diagram of a product of chord diagrams meets
the legs of the lower factor first.

## Main results

* `FiniteTypeFoundations.chordTangle_mul_iso`: the isomorphism of diagrams.
* `FiniteTypeFoundations.chordsToJacobi_mul`: products go to stacks.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Jacobi

variable {X : Type} [DecidableEq X]

/-- The Jacobi diagram of a product is that of the lower factor followed by that of the upper. -/
theorem chordTangle_mul_iso (D E : StrandChord.Diagram X) (κ : X → SiteKind) :
    TangleDiagram.Iso κ ((chordTangle E).stack (chordTangle D)) (chordTangle (D * E)) := by
  let key : {z // z ∈ Raw.points E.chords} ⊕ {z // z ∈ Raw.points D.chords} → X × ℕ :=
    Sum.elim Subtype.val fun z => (z.1.1, z.1.2 + E.count z.1.1)
  have hlow : ∀ a : {z // z ∈ Raw.points E.chords}, a.1.2 < E.count a.1.1 := fun a =>
    (E.mem_points_iff _ _).1 a.2
  have hinj : Function.Injective key := by
    rintro (a | a) (b | b) h <;> simp only [key, Sum.elim_inl, Sum.elim_inr, Prod.ext_iff] at h
    · exact congrArg Sum.inl (Subtype.ext (Prod.ext h.1 h.2))
    · have := hlow a
      rw [h.1] at this
      omega
    · have := hlow b
      rw [← h.1] at this
      omega
    · refine congrArg Sum.inr (Subtype.ext (Prod.ext h.1 ?_))
      rw [h.1] at h
      omega
  have hmem : ∀ a, key a ∈ Raw.points (D * E).chords := fun a => by
    rw [Diagram.chords_mul, Raw.points_union, Raw.points_image, Finset.mem_union]
    rcases a with a | a
    · exact Or.inl a.2
    · exact Or.inr (Finset.mem_image_of_mem _ a.2)
  let e : {z // z ∈ Raw.points E.chords} ⊕ {z // z ∈ Raw.points D.chords} →
      {z // z ∈ Raw.points (D * E).chords} := fun a => ⟨key a, hmem a⟩
  have he : Function.Bijective e := by
    refine ⟨fun a b h => hinj (congrArg Subtype.val h), ?_⟩
    rintro ⟨z, hz⟩
    rw [Diagram.chords_mul, Raw.points_union, Raw.points_image, Finset.mem_union] at hz
    rcases hz with hz | hz
    · exact ⟨Sum.inl ⟨z, hz⟩, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      exact ⟨Sum.inr ⟨y, hy⟩, rfl⟩
  refine TangleDiagram.Iso.of_pair (D := (chordTangle E).stack (chordTangle D))
    (E := chordTangle (D * E)) (Equiv.equivOfIsEmpty (Fin 0 ⊕ Fin 0) (Fin 0))
    (Equiv.ofBijective e he) ?_ ?_
  · rintro (⟨v | v, -⟩ | (a | a))
    · exact Fin.elim0 v
    · exact Fin.elim0 v
    · refine congrArg Sum.inr (partner_eq (D * E).isValid_chords ?_)
      change s(key (Sum.inl a), key (Sum.inl (partner a))) ∈ (D * E).chords
      rw [Diagram.chords_mul]
      exact Finset.mem_union_left _ (mk_partner_mem a)
    · refine congrArg Sum.inr (partner_eq (D * E).isValid_chords ?_)
      change s(key (Sum.inr a), key (Sum.inr (partner a))) ∈ (D * E).chords
      rw [Diagram.chords_mul]
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, mk_partner_mem a, rfl⟩)
  · intro x
    refine SiteKind.SameLegs.of_eq _ ?_
    refine eq_of_increasing (key := fun z : {z // z ∈ Raw.points (D * E).chords} => z.1)
      (pairwise_sortByHeight Subtype.val_injective x) ?_ ?_
    · refine List.pairwise_map.2 (List.pairwise_append.2 ⟨?_, ?_, ?_⟩)
      · exact List.pairwise_map.2 (pairwise_sortByHeight Subtype.val_injective x)
      · refine List.pairwise_map.2 ((pairwise_sortByHeight Subtype.val_injective x).imp_of_mem
          fun {a b} ha hb h => ?_)
        change a.1.2 + E.count a.1.1 < b.1.2 + E.count b.1.1
        rw [(mem_sortByHeight _).1 ha, (mem_sortByHeight _).1 hb]
        omega
      · intro a ha b hb
        obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha
        obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hb
        have := hlow a
        rw [(mem_sortByHeight _).1 ha'] at this
        change a.1.2 < b.1.2 + E.count b.1.1
        rw [(mem_sortByHeight _).1 hb']
        omega
    · intro z
      obtain ⟨a, rfl⟩ := he.2 z
      refine (mem_sortByHeight (fun z : {z // z ∈ Raw.points (D * E).chords} => z.1)).trans ?_
      constructor
      · intro ha
        refine List.mem_map.2 ⟨a, ?_, rfl⟩
        rcases a with a | a
        · exact List.mem_append_left _ (List.mem_map.2
            ⟨a, (mem_sortByHeight (Subtype.val : {z // z ∈ Raw.points E.chords} → _)).2 ha, rfl⟩)
        · exact List.mem_append_right _ (List.mem_map.2
            ⟨a, (mem_sortByHeight (Subtype.val : {z // z ∈ Raw.points D.chords} → _)).2 ha, rfl⟩)
      · intro h
        obtain ⟨b, hb, hab⟩ := List.mem_map.1 h
        obtain rfl : b = a := he.1 hab
        rcases List.mem_append.1 hb with hb | hb
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
          exact (mem_sortByHeight (Subtype.val : {z // z ∈ Raw.points E.chords} → _)).1 hc
        · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
          exact (mem_sortByHeight (Subtype.val : {z // z ∈ Raw.points D.chords} → _)).1 hc

/-- **Products of chord diagrams on intervals go to stacks**, the lower factor first along every
interval. -/
theorem chordsToJacobi_mul (R : Type*) [CommRing R] {closed : X → Bool}
    (h : ∀ x, skeletonKinds closed x = SiteKind.interval ∨
      skeletonKinds closed x = SiteKind.asterisk) (a b : ChordAlgebra R X) :
    chordsToJacobi R closed (a * b) =
      TangleSpace.stack R (skeletonKinds closed) h (chordsToJacobi R closed b)
        (chordsToJacobi R closed a) := by
  induction a using ChordAlgebra.induction_smul_of with
  | zero => simp only [zero_mul, map_zero]
  | add a a' ha ha' => simp only [add_mul, map_add, ha, ha']
  | smul_of c D =>
    simp only [smul_mul_assoc, map_smul]
    congr 1
    induction b using ChordAlgebra.induction_smul_of with
    | zero => simp only [mul_zero, map_zero, LinearMap.zero_apply]
    | add b b' hb hb' => simp only [mul_add, map_add, LinearMap.add_apply, hb, hb']
    | smul_of c E =>
      simp only [mul_smul_comm, map_smul, LinearMap.smul_apply]
      rw [← map_mul, chordsToJacobi_of, chordsToJacobi_of, chordsToJacobi_of,
        TangleSpace.stack_of_of]
      exact congrArg _ (TangleSpace.of_iso (chordTangle_mul_iso D E _))

end FiniteTypeFoundations

end
