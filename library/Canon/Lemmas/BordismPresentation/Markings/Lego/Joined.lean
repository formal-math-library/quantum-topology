/-
Standard markings joined by elementary moves, and the homeomorphisms which keep the component.
-/
import Canon.Surface.MarkingComplex
import Canon.Lemmas.BordismPresentation.Markings.Transport

/-!
# Being joined by elementary moves

Two markings are joined when they have standard classes in one component of the graph of the
elementary moves.  A homeomorphism fixing the boundary carries S-moves, like the other moves, to
moves of the same kind, so the homeomorphisms which carry a marking into its component form a
group, and it depends on their mapping classes only.

## Main definitions

* `BordismPresentation.Markings.IsJoined M N`: the relation.
* `BordismPresentation.Markings.IsLocallyJoined X p`: standard markings agreeing outside a piece
  with the property `p` are joined.
* `BordismPresentation.Markings.joinGroup hM`: the homeomorphisms keeping the component of `M`.

## Main results

* `BordismPresentation.Markings.IsJoined.of_move`, `IsJoined.imageMarking`.
* `BordismPresentation.Markings.mem_joinGroup_of_mk_eq`: invariance under isotopy.
-/

open scoped Manifold ContDiff
open Set Surface

noncomputable section

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {M N P : Marking X}

/-- Two markings are joined: their classes are standard and lie in one component of the graph of
the elementary moves. -/
def IsJoined (M N : Marking X) : Prop :=
  ∃ a b : StandardMarkingClass X, a.1 = M.toClass ∧ b.1 = N.toClass ∧ (legoGraph X).Reachable a b

/-- A standard marking is joined to every marking of its class. -/
theorem IsJoined.of_toClass_eq (hM : M.IsStandard) (h : M.toClass = N.toClass) : IsJoined M N :=
  ⟨⟨M.toClass, M, rfl, hM⟩, ⟨M.toClass, M, rfl, hM⟩, rfl, h, .rfl⟩

/-- A standard marking is joined to itself. -/
theorem IsJoined.refl (hM : M.IsStandard) : IsJoined M M :=
  .of_toClass_eq hM rfl

/-- Being joined is symmetric. -/
theorem IsJoined.symm (h : IsJoined M N) : IsJoined N M := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  exact ⟨b, a, hb, ha, hab.symm⟩

/-- Being joined is transitive. -/
theorem IsJoined.trans (h : IsJoined M N) (h' : IsJoined N P) : IsJoined M P := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  obtain ⟨b', c, hb', hc, hbc⟩ := h'
  obtain rfl : b = b' := Subtype.ext (hb.trans hb'.symm)
  exact ⟨a, c, ha, hc, hab.trans hbc⟩

/-- An elementary move between standard markings joins them. -/
theorem IsJoined.of_move (hM : M.IsStandard) (hN : N.IsStandard)
    (h : M.IsTwistMove N ∨ M.IsBraidingMove N ∨ M.IsFusionMove N ∨ M.IsSMove N) :
    IsJoined M N := by
  by_cases e : M.toClass = N.toClass
  · exact .of_toClass_eq hM e
  refine ⟨⟨M.toClass, M, rfl, hM⟩, ⟨N.toClass, N, rfl, hN⟩, rfl, rfl, SimpleGraph.Adj.reachable ?_⟩
  exact (SimpleGraph.fromRel_adj _ _ _).2
    ⟨fun h' => e (congrArg Subtype.val h'), .inl ⟨M, N, rfl, rfl, h⟩⟩

omit [T2Space S] in
/-- The left Dehn twist about an image curve is the conjugate twist. -/
theorem isLeftDehnTwist_conj [T2Space S] (h : homeoGroup X.orientation (∅ : Set S)) {c : Set S}
    {t : homeoGroup X.orientation (∅ : Set S)}
    (ht : IsLeftDehnTwist X.orientation c (HomeoMod.mk t)) :
    IsLeftDehnTwist X.orientation ((h : S ≃ₜ S) '' c) (HomeoMod.mk (h * t * h⁻¹)) := by
  obtain ⟨k, f, f', c₀, he, hf, hc₀, ht⟩ := ht
  refine ⟨h * k, f, f', c₀, he, hf, ?_, ?_⟩
  · rw [← hc₀, image_image]
    rfl
  · simp only [HomeoMod.mk, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_rev, mul_assoc]
    rw [show (QuotientGroup.mk t : HomeoMod X.orientation (∅ : Set S)) = HomeoMod.mk t from rfl,
      ← ht]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_assoc]

/-- An S-move goes to an S-move. -/
theorem isSMove_imageMarking (k : homeoGroup X.orientation (∅ : Set S)) (h : M.IsSMove N) :
    (imageMarking k M).IsSMove (imageMarking k N) := by
  obtain ⟨c, hc, φ, hφ, hhole, tc, tb, g, htc, htb, hg, hi⟩ := h
  refine ⟨(k : S ≃ₜ S) '' c, mem_image_of_mem _ hc, (k : S ≃ₜ S) ∘ φ, isStandardChart_comp k hφ,
    fun a ha => by rw [image_comp, hhole a ha], k * tc * k⁻¹, k * tb * k⁻¹, k * g * k⁻¹,
    isLeftDehnTwist_conj k htc, ?_, ?_, ?_⟩
  · rw [image_comp]
    exact isLeftDehnTwist_conj k htb
  · simp only [HomeoMod.mk, QuotientGroup.mk_mul, QuotientGroup.mk_inv] at hg ⊢
    rw [hg]
    group
  · have h2 := ((isImage_imageMarking k N).symm.trans hi).trans (isImage_imageMarking k M)
    simpa [mul_assoc] using h2

/-- A homeomorphism keeps being joined. -/
theorem IsJoined.imageMarking (k : homeoGroup X.orientation (∅ : Set S)) (h : IsJoined M N) :
    IsJoined (imageMarking k M) (imageMarking k N) := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  let f : legoGraph X →g legoGraph X := ⟨classImage k, fun {x y} hxy => by
    obtain ⟨hne, hxy⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hxy
    refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨(classImage_injective k).ne hne, ?_⟩
    refine Or.imp ?_ ?_ hxy <;>
    · rintro ⟨A, B, hA, hB, hm⟩
      refine ⟨BordismPresentation.imageMarking k A, BordismPresentation.imageMarking k B, ?_, ?_,
        ?_⟩
      · show _ = markingClassImage k _
        rw [← hA, markingClassImage_toClass]
      · show _ = markingClassImage k _
        rw [← hB, markingClassImage_toClass]
      · exact hm.imp (isTwistMove_imageMarking k) (Or.imp (isBraidingMove_imageMarking k)
          (Or.imp (isFusionMove_imageMarking k) (isSMove_imageMarking k)))⟩
  refine ⟨classImage k a, classImage k b, ?_, ?_, hab.map f⟩
  · show markingClassImage k a.1 = _
    rw [ha, markingClassImage_toClass]
  · show markingClassImage k b.1 = _
    rw [hb, markingClassImage_toClass]

/-- The homeomorphisms which carry a standard marking into its component: a subgroup. -/
def joinGroup (hM : M.IsStandard) : Subgroup (homeoGroup X.orientation (∅ : Set S)) where
  carrier := {k | IsJoined M (imageMarking k M)}
  one_mem' := by
    show IsJoined M (BordismPresentation.imageMarking 1 M)
    rw [imageMarking_one]
    exact .refl hM
  mul_mem' {h k} hh hk := by
    show IsJoined M (BordismPresentation.imageMarking (h * k) M)
    rw [imageMarking_mul]
    exact hh.trans (IsJoined.imageMarking h hk)
  inv_mem' {h} hh := by
    have := (IsJoined.imageMarking h⁻¹ hh).symm
    rwa [← imageMarking_mul, inv_mul_cancel, imageMarking_one] at this

/-- Membership in the group. -/
theorem mem_joinGroup {hM : M.IsStandard} {k : homeoGroup X.orientation (∅ : Set S)} :
    k ∈ joinGroup hM ↔ IsJoined M (imageMarking k M) :=
  Iff.rfl

/-- The group depends on the mapping classes only. -/
theorem mem_joinGroup_of_mk_eq {hM : M.IsStandard}
    {h k : homeoGroup X.orientation (∅ : Set S)} (hh : h ∈ joinGroup hM)
    (e : HomeoMod.mk h = HomeoMod.mk k) : k ∈ joinGroup hM := by
  have hi : IsIsotopy (k * h⁻¹) := by
    have h1 : k * h⁻¹ ∈ Homeomorph.isotopicToOne (homeoGroup X.orientation (∅ : Set S)) := by
      have : (QuotientGroup.mk (k * h⁻¹) : HomeoMod X.orientation (∅ : Set S)) = 1 := by
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
        exact mul_inv_eq_one.2 e.symm
      exact (QuotientGroup.eq_one_iff _).1 this
    obtain ⟨F, h0, h1', hF⟩ := Homeomorph.isotopicThrough_iff.1 (Homeomorph.mem_isotopicToOne.1 h1)
    exact Homeomorph.isotopicThrough_iff.2 ⟨F, h0, h1', fun t => (hF t).elim
      fun g hg => ⟨g, homeoGroup_le_fixing hg.1, hg.2⟩⟩
  refine IsJoined.trans hh (.of_toClass_eq (isStandard_imageMarking h hM) ?_)
  rw [show k = k * h⁻¹ * h by group, imageMarking_mul]
  exact (toClass_imageMarking hi _).symm

variable (X) in
/-- Standard markings which agree outside a piece with the property `p` are joined. -/
def IsLocallyJoined (p : Set S → Prop) : Prop :=
  ∀ (U : Set S) (M N : Marking X), p U → M.IsStandard → N.IsStandard →
    Marking.AgreeOutside U M N → IsJoined M N

end BordismPresentation.Markings
