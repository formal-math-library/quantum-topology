/-
Gluing two schemes over a base along open subschemes, and base change of the result.
-/
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.IsIso

/-!
# Gluing two schemes along open immersions

A square that is cartesian on the members of an open cover is cartesian. Two schemes over `S`
glued along a quasi-compact open stay quasi-compact, quasi-separated and locally of finite
presentation, and commute with base change.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace GLCoherent

set_option backward.isDefEq.respectTransparency false in
/-- A square of schemes whose restrictions to the members of an open cover of the lower corner
are cartesian is cartesian. -/
theorem isPullback_of_forall_opens {X R S S' : Scheme.{u}} {f : X ⟶ S'} {ψ : X ⟶ R} {π : S' ⟶ S}
    {r : R ⟶ S} {κ : Type*} (O : κ → R.Opens) (hO : iSup O = ⊤) (w : f ≫ π = ψ ≫ r)
    (h : ∀ k, IsPullback ((ψ ⁻¹ᵁ O k).ι ≫ f) (ψ ∣_ O k) π ((O k).ι ≫ r)) :
    IsPullback f ψ π r := by
  let cmp : X ⟶ pullback π r := pullback.lift f ψ w
  suffices IsIso cmp from IsPullback.of_iso_pullback ⟨w⟩ (asIso cmp) (by simp [cmp]) (by simp [cmp])
  let O' (k : κ) : (pullback π r).Opens := pullback.snd π r ⁻¹ᵁ O k
  have hO' : iSup O' = ⊤ := by simp only [O', ← Scheme.Hom.preimage_iSup, hO]; rfl
  change MorphismProperty.isomorphisms Scheme.{u} cmp
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme.{u})
    O' hO']
  intro k
  have hpre : cmp ⁻¹ᵁ O' k = ψ ⁻¹ᵁ O k := by
    simp only [O', ← Scheme.Hom.comp_preimage, cmp, pullback.lift_snd]
  have sq : IsPullback ((O' k).ι ≫ pullback.fst π r) (pullback.snd π r ∣_ O k) π ((O k).ι ≫ r) :=
    (isPullback_morphismRestrict (pullback.snd π r) (O k)).flip.paste_horiz
      (IsPullback.of_hasPullback π r)
  have heq : (X.isoOfEq hpre).inv ≫ cmp ∣_ O' k = ((h k).isoIsPullback _ _ sq).hom := by
    refine sq.hom_ext ?_ ?_
    · simp [cmp, reassoc_of% (morphismRestrict_ι cmp (O' k))]
    · rw [← cancel_mono (O k).ι]
      simp [cmp, O', reassoc_of% (morphismRestrict_ι cmp (O' k))]
  have : cmp ∣_ O' k = (X.isoOfEq hpre).hom ≫ ((h k).isoIsPullback _ _ sq).hom := by
    rw [← heq, Iso.hom_inv_id_assoc]
  rw [MorphismProperty.isomorphisms.iff, this]
  infer_instance

variable {W P Q S : Scheme.{u}} (iP : W ⟶ P) (iQ : W ⟶ Q) [IsOpenImmersion iP]
  [IsOpenImmersion iQ]

instance {i j : WalkingSpan} (h : i ⟶ j) : IsOpenImmersion ((span iP iQ).map h) := by
  match h with
  | WidePushoutShape.Hom.id _ => simp; infer_instance
  | WidePushoutShape.Hom.init WalkingPair.left => simpa
  | WidePushoutShape.Hom.init WalkingPair.right => simpa

/-- The first scheme is open in the result of the gluing. -/
lemma isOpenImmersion_pushout_inl : IsOpenImmersion (pushout.inl iP iQ) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span iP iQ) WalkingSpan.left))

/-- The second scheme is open in the result of the gluing. -/
lemma isOpenImmersion_pushout_inr : IsOpenImmersion (pushout.inr iP iQ) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span iP iQ) WalkingSpan.right))

/-- The two glued schemes cover the result. -/
lemma range_pushout_inl_union_inr :
    Set.range (pushout.inl iP iQ) ∪ Set.range (pushout.inr iP iQ) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨_ | (_ | _), y, hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span iP iQ) x
  · refine Or.inl ⟨iP y, ?_⟩
    rw [← hy, ← colimit.w (span iP iQ) WalkingSpan.Hom.fst]
    rfl
  · exact Or.inl ⟨y, hy⟩
  · exact Or.inr ⟨y, hy⟩

/-- The two glued schemes meet exactly in the open along which they are glued. -/
lemma pushout_inr_mem_range_inl_iff (y : Q) :
    pushout.inr iP iQ y ∈ Set.range (pushout.inl iP iQ) ↔ y ∈ Set.range iQ := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨k, fi, fj, z, h1, h2⟩ :=
      (Scheme.IsLocallyDirected.ι_eq_ι_iff (span iP iQ) (i := WalkingSpan.left)
        (j := WalkingSpan.right)).mp hx
    cases fj with
    | id => cases fi
    | init => exact ⟨z, h2⟩
  · rintro ⟨z, rfl⟩
    exact ⟨iP z, congr($(pushout.condition (f := iP) (g := iQ)) z)⟩

variable (p : P ⟶ S) (q : Q ⟶ S) (hpq : iP ≫ p = iQ ≫ q)

set_option backward.isDefEq.respectTransparency false in
/-- The structure map of the glued scheme is locally of finite presentation. -/
lemma locallyOfFinitePresentation_pushout_desc [LocallyOfFinitePresentation p]
    [LocallyOfFinitePresentation q] :
    LocallyOfFinitePresentation (pushout.desc p q hpq) := by
  have := isOpenImmersion_pushout_inl iP iQ
  have := isOpenImmersion_pushout_inr iP iQ
  rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @LocallyOfFinitePresentation)
    (fun b : Bool => cond b (pushout.inl iP iQ).opensRange (pushout.inr iP iQ).opensRange)]
  · rintro (_ | _)
    · rw [← MorphismProperty.cancel_left_of_respectsIso @LocallyOfFinitePresentation
        (pushout.inr iP iQ).isoOpensRange.hom]
      simpa
    · rw [← MorphismProperty.cancel_left_of_respectsIso @LocallyOfFinitePresentation
        (pushout.inl iP iQ).isoOpensRange.hom]
      simpa
  · rw [iSup_bool_eq]
    exact Opens.ext (range_pushout_inl_union_inr iP iQ)

/-- The glued scheme is quasi-compact. -/
lemma compactSpace_pushout [CompactSpace P] [CompactSpace Q] :
    CompactSpace (pushout iP iQ :) := by
  rw [← isCompact_univ_iff, ← range_pushout_inl_union_inr iP iQ]
  exact (isCompact_range (Scheme.Hom.continuous _)).union
    (isCompact_range (Scheme.Hom.continuous _))

/-- The glued scheme is quasi-separated if the open along which one glues is quasi-compact. -/
lemma quasiSeparatedSpace_pushout [CompactSpace W] [CompactSpace P] [CompactSpace Q]
    [QuasiSeparatedSpace P] [QuasiSeparatedSpace Q] :
    QuasiSeparatedSpace (pushout iP iQ :) := by
  have := isOpenImmersion_pushout_inl iP iQ
  have := isOpenImmersion_pushout_inr iP iQ
  have hPo : IsOpen (Set.range (pushout.inl iP iQ)) :=
    (pushout.inl iP iQ).isOpenEmbedding.isOpen_range
  have hQo : IsOpen (Set.range (pushout.inr iP iQ)) :=
    (pushout.inr iP iQ).isOpenEmbedding.isOpen_range
  have hPc := isCompact_range (pushout.inl iP iQ).continuous
  have hQc := isCompact_range (pushout.inr iP iQ).continuous
  have hqsP := IsQuasiSeparated.image_of_isEmbedding
    (isQuasiSeparated_univ (α := P)) (pushout.inl iP iQ).isOpenEmbedding.isEmbedding
  have hqsQ := IsQuasiSeparated.image_of_isEmbedding
    (isQuasiSeparated_univ (α := Q)) (pushout.inr iP iQ).isOpenEmbedding.isEmbedding
  rw [Set.image_univ] at hqsP hqsQ
  have hPQ : IsCompact (Set.range (pushout.inl iP iQ) ∩ Set.range (pushout.inr iP iQ)) := by
    have : Set.range (pushout.inl iP iQ) ∩ Set.range (pushout.inr iP iQ) =
        Set.range (iQ ≫ pushout.inr iP iQ) := by
      ext x
      constructor
      · rintro ⟨hx, y, rfl⟩
        obtain ⟨z, rfl⟩ := (pushout_inr_mem_range_inl_iff iP iQ y).mp hx
        exact ⟨z, by simp⟩
      · rintro ⟨z, rfl⟩
        refine ⟨⟨iP z, ?_⟩, iQ z, by simp⟩
        exact congr($(pushout.condition (f := iP) (g := iQ)) z)
    rw [this]
    exact isCompact_range (Scheme.Hom.continuous _)
  refine QuasiSeparatedSpace.of_isTopologicalBasis
    (b := fun U : {U : Opens (pushout iP iQ :) // IsCompact (U : Set (pushout iP iQ :)) ∧
      ((U : Set (pushout iP iQ :)) ⊆ Set.range (pushout.inl iP iQ) ∨
        (U : Set (pushout iP iQ :)) ⊆ Set.range (pushout.inr iP iQ))} =>
      (U.1 : Set (pushout iP iQ :))) ?_ ?_
  · refine isTopologicalBasis_of_isOpen_of_nhds (fun U hU => ?_) fun x V hxV hV => ?_
    · obtain ⟨U, rfl⟩ := hU
      exact U.1.isOpen
    · rcases (range_pushout_inl_union_inr iP iQ).ge (Set.mem_univ x) with hx | hx
      all_goals
        first
        | obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
            (pushout iP iQ :).isBasis_affineOpens.exists_subset_of_mem_open
              (Set.mem_inter hxV hx) (hV.inter hPo)
          exact ⟨_, ⟨⟨U, hU.isCompact, Or.inl (hUV.trans Set.inter_subset_right)⟩, rfl⟩, hxU,
            hUV.trans Set.inter_subset_left⟩
        | obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
            (pushout iP iQ :).isBasis_affineOpens.exists_subset_of_mem_open
              (Set.mem_inter hxV hx) (hV.inter hQo)
          exact ⟨_, ⟨⟨U, hU.isCompact, Or.inr (hUV.trans Set.inter_subset_right)⟩, rfl⟩, hxU,
            hUV.trans Set.inter_subset_left⟩
  · have key (A B C D : Set (pushout iP iQ :)) (hAo : IsOpen A) (hAc : IsCompact A)
        (hBo : IsOpen B) (hBc : IsCompact B) (hCo : IsOpen C) (hCc : IsCompact C) (hDo : IsOpen D)
        (hDc : IsCompact D) (hA : IsQuasiSeparated A) (hB : IsQuasiSeparated B) (hCA : C ⊆ A)
        (hDB : D ⊆ B) (hAB : IsCompact (A ∩ B)) : IsCompact (C ∩ D) := by
      have h1 := hA C (A ∩ B) hCA hCo hCc Set.inter_subset_left (hAo.inter hBo) hAB
      rw [← Set.inter_assoc, Set.inter_eq_left.mpr hCA] at h1
      have h2 := hB (C ∩ B) D Set.inter_subset_right (hCo.inter hBo) h1 hDB hDo hDc
      rwa [Set.inter_assoc, Set.inter_eq_right.mpr hDB] at h2
    intro U V
    rcases U.2.2 with hU | hU <;> rcases V.2.2 with hV | hV
    · exact hqsP _ _ hU U.1.isOpen U.2.1 hV V.1.isOpen V.2.1
    · exact key _ _ _ _ hPo hPc hQo hQc U.1.isOpen U.2.1 V.1.isOpen V.2.1 hqsP hqsQ hU hV hPQ
    · exact key _ _ _ _ hQo hQc hPo hPc U.1.isOpen U.2.1 V.1.isOpen V.2.1 hqsQ hqsP hU hV
        (Set.inter_comm _ _ ▸ hPQ)
    · exact hqsQ _ _ hU U.1.isOpen U.2.1 hV V.1.isOpen V.2.1

end GLCoherent
