import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InnerAnodyne
import Mathlib.Order.Interval.Finset.Fin

/-!
# Two consecutive faces of a simplex

For a vertex `v` of a simplex, every class of maps that contains the inner horn inclusions, is
closed under composition and cobase change and respects isomorphisms contains the inclusion of
the union of the face on the vertices up to `v` and the face on those from `v` on; in particular
this holds of the inner anodyne extensions.
-/

open CategoryTheory Limits Simplicial SSet.stdSimplex
open Canon.SimplicialSpace (nonempty_arrowIso_image range_stdSimplexMap image_face
  subcomplex_sup_inf)

universe u

namespace Export.Higher

variable {n : ℕ} (W : MorphismProperty SSet.{u}) [W.IsMultiplicative] [W.RespectsIso]
  [W.IsStableUnderCobaseChange]

/-- A class of maps that contains the inner horns, is closed under composition and cobase change
and respects isomorphisms contains the inclusion into a face of its parts below and above a
vertex joined with some facets opposite other vertices. -/
theorem mem_facets (hW : SSet.innerHornInclusions ≤ W) : ∀ (c k : ℕ) (T S : Finset (Fin (n + 1))) {p : Fin (n + 1)},
    T.card ≤ c → p ∈ T → S ⊆ T.erase p → (T.erase p \ S).card = k →
      ∃ h : face (T.filter (· ≤ p)) ⊔ face (T.filter (p ≤ ·)) ⊔
          S.sup (fun j ↦ face (T.erase j)) ≤ (face T : (Δ[n] : SSet.{u}).Subcomplex),
        W (SSet.Subcomplex.homOfLE h)
  | 0, _, T, _, _, hc, hp, _, _ => by
    exact absurd hp (by simp [Finset.card_eq_zero.1 (Nat.le_zero.1 hc)])
  | c + 1, k, T, S, p, hc, hp, hS, hk => by
    have hle : face (T.filter (· ≤ p)) ⊔ face (T.filter (p ≤ ·)) ⊔
        S.sup (fun j ↦ face (T.erase j)) ≤ (face T : (Δ[n] : SSet.{u}).Subcomplex) :=
      sup_le (sup_le ((face_le_face_iff _ _).2 (T.filter_subset _))
        ((face_le_face_iff _ _).2 (T.filter_subset _)))
        (Finset.sup_le fun j _ ↦ (face_le_face_iff _ _).2 (T.erase_subset _))
    refine ⟨hle, ?_⟩
    match k with
    | k + 1 =>
      obtain ⟨j, hj⟩ := Finset.card_pos.1 (hk.symm ▸ k.succ_pos : 0 < (T.erase p \ S).card)
      obtain ⟨hjT', hjS⟩ := Finset.mem_sdiff.1 hj
      obtain ⟨hjp, hjT⟩ := Finset.mem_erase.1 hjT'
      have hS' : S ⊆ (T.erase j).erase p := fun x hx ↦ by
        obtain ⟨hxp, hxT⟩ := Finset.mem_erase.1 (hS hx)
        simp [hxp, hxT, ne_of_mem_of_not_mem hx hjS]
      obtain ⟨hi, hi'⟩ := mem_facets hW c _ (T.erase j) S
        (by rw [Finset.card_erase_of_mem hjT]; omega) (Finset.mem_erase.2 ⟨hjp.symm, hp⟩) hS' rfl
      obtain ⟨hn, hn'⟩ := mem_facets hW (c + 1) k T (insert j S) hc hp
        (Finset.insert_subset hjT' hS)
        (by rw [Finset.sdiff_insert, Finset.card_erase_of_mem hj, hk, Nat.add_sub_cancel])
      have e : (face (T.filter (· ≤ p)) ⊔ face (T.filter (p ≤ ·)) ⊔
          S.sup (fun i ↦ face (T.erase i))) ⊓ face (T.erase j) =
          (face ((T.erase j).filter (· ≤ p)) ⊔ face ((T.erase j).filter (p ≤ ·)) ⊔
            S.sup (fun i ↦ face ((T.erase j).erase i)) : (Δ[n] : SSet.{u}).Subcomplex) := by
        rw [subcomplex_sup_inf, subcomplex_sup_inf, face_inter_face, face_inter_face,
          Finset.apply_sup_eq_sup_comp (· ⊓ face (T.erase j))
            (fun _ _ ↦ subcomplex_sup_inf _ _ _) (bot_inf_eq _)]
        congr 1
        · congr 2 <;>
          · ext x
            simp only [Finset.inf_eq_inter, Finset.mem_inter, Finset.mem_erase, Finset.mem_filter]
            tauto
        · refine Finset.sup_congr rfl fun i _ ↦ (face_inter_face _ _).trans (congrArg face ?_)
          ext x
          simp only [Finset.inf_eq_inter, Finset.mem_inter, Finset.mem_erase]
          tauto
      have hsup : (face (T.filter (· ≤ p)) ⊔ face (T.filter (p ≤ ·)) ⊔
          S.sup (fun i ↦ face (T.erase i))) ⊔ face (T.erase j) =
          (face (T.filter (· ≤ p)) ⊔ face (T.filter (p ≤ ·)) ⊔
            (insert j S).sup (fun i ↦ face (T.erase i)) : (Δ[n] : SSet.{u}).Subcomplex) := by
        rw [Finset.sup_insert, sup_assoc, sup_comm (S.sup _)]
      have sq : SSet.Subcomplex.BicartSq
          (face ((T.erase j).filter (· ≤ p)) ⊔ face ((T.erase j).filter (p ≤ ·)) ⊔
            S.sup (fun i ↦ face ((T.erase j).erase i)))
          (face (T.filter (· ≤ p)) ⊔ face (T.filter (p ≤ ·)) ⊔
            S.sup (fun i ↦ face (T.erase i)))
          (face (T.erase j)) (face (T.filter (· ≤ p)) ⊔ face (T.filter (p ≤ ·)) ⊔
            (insert j S).sup (fun i ↦ face (T.erase i))) := ⟨hsup, e⟩
      rw [← SSet.Subcomplex.homOfLE_comp sq.le₂₄ hn]
      exact MorphismProperty.comp_mem _ _ _
        (MorphismProperty.of_isPushout sq.isPushout hi') hn'
    | 0 =>
      obtain rfl : S = T.erase p :=
        Finset.Subset.antisymm hS (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hk))
      by_cases hpT : T.filter (· ≤ p) = T ∨ T.filter (p ≤ ·) = T
      · have : IsIso (SSet.Subcomplex.homOfLE hle) := by
          have : Epi (SSet.Subcomplex.homOfLE hle) := by
            have : ∀ d, Epi ((SSet.Subcomplex.homOfLE hle).app d) := fun d ↦
              (epi_iff_surjective _).2 fun ⟨x, hx⟩ ↦ ⟨⟨x, Or.inl (hpT.imp
                (fun h ↦ show x ∈ (face (T.filter (· ≤ p))).obj d by rw [h]; exact hx)
                (fun h ↦ show x ∈ (face (T.filter (p ≤ ·))).obj d by rw [h]; exact hx))⟩, rfl⟩
            exact NatTrans.epi_of_epi_app _
          exact isIso_of_mono_of_epi _
        exact MorphismProperty.of_isIso W _
      rw [not_or] at hpT
      obtain ⟨b, hb, hb'⟩ : ∃ b ∈ T, p < b := by
        by_contra h
        push Not at h
        exact hpT.1 (Finset.filter_true_of_mem h)
      obtain ⟨a, ha, ha'⟩ : ∃ a ∈ T, a < p := by
        by_contra h
        push Not at h
        exact hpT.2 (Finset.filter_true_of_mem h)
      obtain ⟨l, hl⟩ : ∃ l, T.card = l + 1 + 1 := ⟨T.card - 2, by
        have := Finset.card_le_card (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb))
        rw [Finset.card_pair (ha'.trans hb').ne] at this
        omega⟩
      let o := T.orderEmbOfFin hl
      let f : (⦋l + 1⦌ : SimplexCategory) ⟶ ⦋n⦌ := SimplexCategory.Hom.mk o.toOrderHom
      have : Mono f := SimplexCategory.mono_iff_injective.2 o.injective
      have hT : Finset.univ.image o = T := T.image_orderEmbOfFin_univ hl
      have surj : ∀ x ∈ T, ∃ i, o i = x := fun x hx ↦ by
        obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hT.symm ▸ hx)
        exact ⟨i, hi⟩
      obtain ⟨q, rfl⟩ := surj p hp
      obtain ⟨a, rfl⟩ := surj a ha
      obtain ⟨b, rfl⟩ := surj b hb
      have hq₀ : 0 < q := (Fin.zero_le a).trans_lt (o.lt_iff_lt.1 ha')
      have hq₁ : q < Fin.last (l + 1) := (o.lt_iff_lt.1 hb').trans_le (Fin.le_last b)
      obtain ⟨hh, ⟨e⟩⟩ := nonempty_arrowIso_image f Λ[l + 1, q]
      have hin := (W.arrow_mk_iso_iff e).1
        (hW _ (SSet.horn_ι_mem_innerHornInclusions hq₀ hq₁))
      have hr : SSet.Subcomplex.range (SSet.stdSimplex.{u}.map f) = face T :=
        (range_stdSimplexMap f).trans (congrArg face hT)
      have hface : ∀ i, SSet.Subcomplex.image (face {i}ᶜ) (SSet.stdSimplex.{u}.map f) =
          face (T.erase (o i)) := fun i ↦ by
        rw [image_face, Finset.compl_singleton]
        exact congrArg face ((Finset.image_erase o.injective _ _).trans
          (congrArg (fun F ↦ F.erase (o i)) hT))
      have hA : SSet.Subcomplex.image Λ[l + 1, q] (SSet.stdSimplex.{u}.map f) =
          face (T.filter (· ≤ o q)) ⊔ face (T.filter (o q ≤ ·)) ⊔
            (T.erase (o q)).sup (fun j ↦ face (T.erase j)) := by
        rw [SSet.horn_eq_iSup, SSet.Subcomplex.image_iSup]
        simp only [hface]
        refine le_antisymm (iSup_le fun i ↦ le_sup_of_le_right (Finset.le_sup
          (f := fun j ↦ face (T.erase j)) (Finset.mem_erase.2
            ⟨fun h ↦ i.2 (o.injective h), T.orderEmbOfFin_mem hl _⟩)))
          (sup_le (sup_le ?_ ?_) (Finset.sup_le fun j hj ↦ ?_))
        · refine le_iSup_of_le ⟨Fin.last _, fun h ↦ hq₁.ne (Set.mem_singleton_iff.1 h).symm⟩
            ((face_le_face_iff _ _).2 fun x hx ↦ ?_)
          obtain ⟨hx, hx'⟩ := Finset.mem_filter.1 hx
          exact Finset.mem_erase.2 ⟨(hx'.trans_lt (o.lt_iff_lt.2 hq₁)).ne, hx⟩
        · refine le_iSup_of_le ⟨0, fun h ↦ hq₀.ne (Set.mem_singleton_iff.1 h)⟩
            ((face_le_face_iff _ _).2 fun x hx ↦ ?_)
          obtain ⟨hx, hx'⟩ := Finset.mem_filter.1 hx
          exact Finset.mem_erase.2 ⟨((o.lt_iff_lt.2 hq₀).trans_le hx').ne', hx⟩
        · obtain ⟨hjp, hjT⟩ := Finset.mem_erase.1 hj
          obtain ⟨i, rfl⟩ := surj j hjT
          exact le_iSup_of_le ⟨i, fun h ↦ hjp (by rw [Set.mem_singleton_iff.1 h])⟩ le_rfl
      have key : ∀ (A B : (Δ[n] : SSet.{u}).Subcomplex) (h : A ≤ B),
          A = SSet.Subcomplex.image Λ[l + 1, q] (SSet.stdSimplex.{u}.map f) →
          B = SSet.Subcomplex.range (SSet.stdSimplex.{u}.map f) →
          W (SSet.Subcomplex.homOfLE h) := fun A B h hA hB ↦ by
        subst hA hB
        exact hin
      exact key _ _ hle hA.symm hr.symm

/-- Such a class contains the inclusion of the union of the face on the vertices up to `v` and
the face on the vertices from `v` on. -/
theorem mem_initialFace_sup_finalFace (hW : SSet.innerHornInclusions ≤ W) (v : Fin (n + 1)) :
    W (face (Finset.Iic v) ⊔ face (Finset.Ici v) : (Δ[n] : SSet.{u}).Subcomplex).ι := by
  obtain ⟨h, hh⟩ := mem_facets W hW (n := n) _ _ Finset.univ ∅ le_rfl
    (Finset.mem_univ v) (Finset.empty_subset _) rfl
  have htop : (face Finset.univ : (Δ[n] : SSet.{u}).Subcomplex) = ⊤ := face_univ _
  have : IsIso (face Finset.univ : (Δ[n] : SSet.{u}).Subcomplex).ι := by
    rw [htop]
    infer_instance
  have key := W.comp_mem _ _ hh (W.of_isIso
    (face Finset.univ : (Δ[n] : SSet.{u}).Subcomplex).ι)
  rw [SSet.Subcomplex.homOfLE_ι] at key
  have e : (face (Finset.Iic v) ⊔ face (Finset.Ici v) : (Δ[n] : SSet.{u}).Subcomplex) =
      face (Finset.univ.filter (· ≤ v)) ⊔ face (Finset.univ.filter (v ≤ ·)) ⊔
        (∅ : Finset (Fin (n + 1))).sup (fun j ↦ face (Finset.univ.erase j)) := by
    rw [Finset.sup_empty, sup_bot_eq]
    refine congrArg₂ (· ⊔ ·) (congrArg face ?_) (congrArg face ?_) <;>
    · ext x
      simp
  exact e ▸ key

end Export.Higher
