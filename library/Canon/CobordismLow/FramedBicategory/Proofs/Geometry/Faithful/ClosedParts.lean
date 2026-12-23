import Canon.CobordismLow.Framed.Composition
import Canon.CobordismLow.Framed.Examples
import Canon.CobordismLow.Framed.TwoCell
import Canon.Lemmas.CobordismLow.Pieces
import Mathlib.Data.Set.Card

/-!
# Products of connected closed surfaces

A closed framed surface has, for each class, a number of connected parts in that class. This number
is an invariant of the class of the surface and is additive under vertical composition, so a
product of classes of connected closed surfaces determines its factors up to order.

## Main definitions

* `CobordismLow.FramedTwoBordism.parts`: the connected parts of a given class.

## Main results

* `CobordismLow.FramedTwoCell.perm_of_foldr_eq`
-/

open Set CategoryTheory

noncomputable section

namespace CobordismLow

open FramedSurface

/-- The identity of the empty framed point set. -/
private abbrev U₀ := FramedBordism.id FramedPoints.empty

namespace FramedTwoBordism

/-- The empty line has no points. -/
theorem notMem_id_empty (q : SurfaceSpace) : q ∉ (U₀).toSurface.carrier :=
  Finset.notMem_empty _

variable (S : FramedTwoBordism U₀ U₀)

/-- The points of a surface without ends form a closed set. -/
theorem isClosed_carrier : IsClosed S.toSurface.carrier :=
  isClosed_of_isCompact_inter S.isCompact_inter

/-- A piece of a closed surface is a closed surface. -/
theorem exists_piece {V : Set SurfaceSpace} (hV : IsOpen V)
    (hcl : IsClosed (S.toSurface.carrier ∩ V)) :
    ∃ R : FramedTwoBordism U₀ U₀, R.toSurface = S.toSurface.restrict hV := by
  have hag : ∀ {W : Set SurfaceSpace}, AgreeOn W S.toSurface (U₀).toSurface →
      AgreeOn W (S.toSurface.restrict hV) (U₀).toSurface := fun {W} h q hq ↦ by
    have hq' : q ∉ (S.toSurface.restrict hV).carrier := fun hm ↦
      notMem_id_empty q ((h q hq).1.1 ((mem_restrict hV).1 hm).1)
    exact ⟨iff_of_false hq' (notMem_id_empty q),
      ((S.toSurface.restrict hV).frame_eq_zero q hq').trans
      ((U₀).toSurface.frame_eq_zero q (notMem_id_empty q)).symm⟩
  exact ⟨{
    toSurface := S.toSurface.restrict hV
    isCompact_inter := fun K hK ↦ by
      rw [carrier_restrict hV]
      exact (S.isCompact_inter K hK).of_isClosed_subset
        (hcl.inter (hK.isClosed.preimage continuous_heightTime))
        (inter_subset_inter_left _ inter_subset_left)
    exists_bottom := S.exists_bottom.imp fun _ h ↦ hag h
    exists_top := S.exists_top.imp fun _ h ↦ hag h
    exists_left := S.exists_left.imp fun _ h ↦ ⟨h.1, hag h.2⟩
    exists_right := S.exists_right.imp fun _ h ↦ hag h }, rfl⟩

/-- The connected parts of a closed surface that are in a given class. -/
def parts (a : U₀ ⟶ U₀) : Set (Set SurfaceSpace) :=
  {A | IsConnected A ∧ IsClosed A ∧ ∃ (V : Set SurfaceSpace) (hV : IsOpen V)
    (R : FramedTwoBordism U₀ U₀), S.toSurface.carrier ∩ V = A ∧
      R.toSurface = S.toSurface.restrict hV ∧ FramedTwoCell.mk R = a}

variable {S} {T W : FramedTwoBordism U₀ U₀} {a : U₀ ⟶ U₀}

/-- A part is a set of points of the surface. -/
theorem subset_of_mem_parts {A : Set SurfaceSpace} (h : A ∈ S.parts a) :
    A ⊆ S.toSurface.carrier := by
  obtain ⟨-, -, V, -, -, rfl, -⟩ := h
  exact inter_subset_left

/-- An equivalence does not lower the number of parts in a class. -/
theorem encard_parts_le (h : S.IsEquivalent T) (a : U₀ ⟶ U₀) :
    (S.parts a).encard ≤ (T.parts a).encard := by
  obtain ⟨K, hK, f, g, hfg⟩ := h
  have hinj : InjOn (image f) (S.parts a) := fun A hA B hB e ↦ by
    have hback : ∀ X ∈ S.parts a, g '' (f '' X) = X := fun X hX ↦
      (hfg.invOn.1.mono (subset_of_mem_parts hX)).image_image
    rw [← hback A hA, ← hback B hB, e]
  rw [← hinj.encard_image]
  refine encard_mono ?_
  rintro _ ⟨A, ⟨hA, hAc, V, hV, R, rfl, hR, rfl⟩, rfl⟩
  obtain ⟨V', hV', hV'e⟩ := continuousOn_iff'.1 hfg.contDiffOn_inv.continuousOn V hV
  have himg : f '' (S.toSurface.carrier ∩ V) =
      T.toSurface.carrier ∩ g ⁻¹' (S.toSurface.carrier ∩ V) := by
    refine Subset.antisymm ?_ fun q hq ↦ ⟨g q, hq.2, hfg.invOn.2 hq.1⟩
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hfg.mapsTo hp.1, show g (f p) ∈ _ by rwa [hfg.invOn.1 hp.1]⟩
  have himg' : f '' (S.toSurface.carrier ∩ V) = T.toSurface.carrier ∩ V' := by
    rw [himg]
    ext q
    refine ⟨fun hq ↦ ⟨hq.1, ?_⟩, fun hq ↦ ⟨hq.1, hfg.mapsTo_inv hq.1, ?_⟩⟩
    · exact (hV'e.le ⟨hq.2.2, hq.1⟩).1
    · exact (hV'e.ge ⟨hq.2, hq.1⟩).1
  have hfV : ∀ p ∈ S.toSurface.carrier, f p ∈ V' ↔ p ∈ V := fun p hp ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' := (hV'e.ge ⟨h, hfg.mapsTo hp⟩).1
      rwa [mem_preimage, hfg.invOn.1 hp] at h'
    · exact (hV'e.le ⟨show g (f p) ∈ V by rwa [hfg.invOn.1 hp], hfg.mapsTo hp⟩).1
  have hcl : IsClosed (f '' (S.toSurface.carrier ∩ V)) := himg ▸
    hfg.contDiffOn_inv.continuousOn.preimage_isClosed_of_isClosed T.isClosed_carrier hAc
  obtain ⟨R', hR'⟩ := T.exists_piece hV' (himg' ▸ hcl)
  refine ⟨hA.image f (hfg.contDiffOn.continuousOn.mono inter_subset_left), hcl, V', hV', R',
    himg'.symm, hR', FramedTwoCell.mk_eq_mk_iff.2 ⟨K, hK, g, f, ?_⟩⟩
  rw [hR, hR']
  exact (hfg.restrict hV hV' hfV).symm

/-- Equivalent surfaces have the same number of parts in each class. -/
theorem encard_parts_eq (h : S.IsEquivalent T) (a : U₀ ⟶ U₀) :
    (S.parts a).encard = (T.parts a).encard :=
  (encard_parts_le h a).antisymm (encard_parts_le (equivalence_isEquivalent.symm h) a)

/-- The parts of a piece are those parts of the surface that lie in it. -/
theorem parts_eq_of_restrict {O : Set SurfaceSpace} (hO : IsOpen O)
    (hS : S.toSurface = W.toSurface.restrict hO) (a : U₀ ⟶ U₀) :
    S.parts a = {A ∈ W.parts a | A ⊆ O} := by
  have hag : AgreeOn O S.toSurface W.toSurface := hS ▸ agreeOn_restrict hO
  have hSO : ∀ q, q ∈ S.toSurface.carrier ↔ q ∈ W.toSurface.carrier ∧ q ∈ O := fun q ↦ by
    rw [hS, mem_restrict]
  ext A
  constructor
  · rintro ⟨hA, hAc, V, hV, R, rfl, hR, hRa⟩
    refine ⟨⟨hA, hAc, O ∩ V, hO.inter hV, R, ?_, ?_, hRa⟩, fun q hq ↦ ((hSO q).1 hq.1).2⟩
    · ext q
      simp only [mem_inter_iff, hSO]
      tauto
    · rw [hR]
      refine (restrict_eq_of_agreeOn _ (((agreeOn_restrict hV).mono inter_subset_right).trans
        (hag.mono inter_subset_left)) fun q hq ↦ ?_).symm
      obtain ⟨hqS, hqV⟩ := (mem_restrict hV).1 hq
      exact ⟨((hSO q).1 hqS).2, hqV⟩
  · rintro ⟨⟨hA, hAc, V, hV, R, rfl, hR, hRa⟩, hAO⟩
    refine ⟨hA, hAc, V, hV, R, ?_, ?_, hRa⟩
    · ext q
      simp only [mem_inter_iff, hSO]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, hAO h⟩, h.2⟩⟩
    · rw [hR]
      refine (restrict_eq_of_agreeOn hV (fun q hq ↦ ?_) fun q hq ↦ ?_).symm
      · rw [(agreeOn_restrict hV q hq).2, mem_restrict hV, and_iff_left hq]
        by_cases hqO : q ∈ O
        · exact ⟨(hag q hqO).1.symm, (hag q hqO).2.symm⟩
        · have hqS : q ∉ S.toSurface.carrier := fun h ↦ hqO ((hSO q).1 h).2
          have hqW : q ∉ W.toSurface.carrier := fun h ↦ hqO (hAO ⟨h, hq⟩)
          exact ⟨iff_of_false hqW hqS, (W.toSurface.frame_eq_zero q hqW).trans
            (S.toSurface.frame_eq_zero q hqS).symm⟩
      · exact ((mem_restrict hV).1 hq).2

/-- In a vertical composite of closed surfaces the numbers of parts add up. -/
theorem encard_parts_vcomp (h : IsVertComp S T W) (a : U₀ ⟶ U₀) :
    (W.parts a).encard = (S.parts a).encard + (T.parts a).encard := by
  obtain ⟨c, k₁, k₂, hk, hS, hT, h₁, h₂⟩ := h
  have hSlow : ∀ q ∈ S.toSurface.carrier, q.1 ≤ k₁ := fun q hq ↦
    not_lt.1 fun hlt ↦ notMem_id_empty q ((hS q hlt).1.1 hq)
  have hTcs : ∀ q ∈ (T.toSurface.translate c 0).carrier, k₂ ≤ q.1 := fun q hq ↦
    not_lt.1 fun hlt ↦ notMem_id_empty q ((hT q hlt).1.1 hq)
  have hlow : IsOpen (belowHeight k₂) := isOpen_lt continuous_fst continuous_const
  have hup : IsOpen (aboveHeight k₁) := isOpen_lt continuous_const continuous_fst
  have hrlow : W.toSurface.restrict hlow = S.toSurface :=
    restrict_eq_of_agreeOn hlow h₁.symm fun q hq ↦ (hSlow q hq).trans_lt hk
  have hrup : W.toSurface.restrict hup = T.toSurface.translate c 0 :=
    restrict_eq_of_agreeOn hup h₂.symm fun q hq ↦ hk.trans_le (hTcs q hq)
  have hcllow : IsClosed (W.toSurface.carrier ∩ belowHeight k₂) := by
    rw [← carrier_restrict hlow, hrlow]
    exact S.isClosed_carrier
  have hclup : IsClosed (W.toSurface.carrier ∩ aboveHeight k₁) := by
    rw [← carrier_restrict hup, hrup]
    exact T.isClosed_carrier.preimage (continuous_id.sub continuous_const)
  obtain ⟨T', hT'⟩ := W.exists_piece hup hclup
  have hTT' : T'.IsEquivalent T := by
    refine FramedTwoCell.mk_eq_mk_iff.1 ?_
    have hcomp : IsVertComp (FramedTwoBordism.id U₀) T T' :=
      ⟨c, k₁, k₂, hk, .refl _ _, hT, by rw [hT', hrup]; exact hT, by
        rw [hT', hrup]; exact .refl _ _⟩
    rw [← FramedTwoCell.vcomp_mk hcomp]
    exact Category.id_comp (X := U₀) (Y := U₀) (FramedTwoCell.mk T)
  have hsplit : W.parts a = S.parts a ∪ T'.parts a := by
    rw [parts_eq_of_restrict hlow hrlow.symm, parts_eq_of_restrict hup hT']
    refine Subset.antisymm (fun A hA ↦ ?_) (union_subset (sep_subset _ _) (sep_subset _ _))
    have hAW := subset_of_mem_parts hA
    obtain ⟨p, hp⟩ := hA.1.nonempty
    rcases lt_or_ge p.1 k₂ with hlt | hge
    · exact Or.inl ⟨hA, fun q hq ↦
        (mem_iff_of_isPreconnected hlow hcllow hA.1.isPreconnected hAW hp hq).1 hlt⟩
    · exact Or.inr ⟨hA, fun q hq ↦ (mem_iff_of_isPreconnected hup hclup hA.1.isPreconnected hAW
        hp hq).1 (hk.trans_le hge)⟩
  have hdisj : Disjoint (S.parts a) (T'.parts a) := disjoint_left.2 fun A hA hA' ↦ by
    obtain ⟨p, hp⟩ := hA.1.nonempty
    have h1 := hSlow p (subset_of_mem_parts hA hp)
    have h2 := subset_of_mem_parts hA' hp
    rw [hT', mem_restrict] at h2
    exact (show k₁ < p.1 from h2.2).not_ge h1
  rw [hsplit, encard_union_eq hdisj, encard_parts_eq hTT']

/-- The empty surface has no parts. -/
theorem parts_id (a : U₀ ⟶ U₀) : (FramedTwoBordism.id U₀).parts a = ∅ :=
  eq_empty_of_forall_notMem fun _ hA ↦
    notMem_id_empty _ (subset_of_mem_parts hA hA.1.nonempty.choose_spec)

open scoped Classical in
/-- A connected closed surface is its only part. -/
theorem encard_parts_of_isConnected (hS : IsConnected S.toSurface.carrier) (a : U₀ ⟶ U₀) :
    (S.parts a).encard = if FramedTwoCell.mk S = a then 1 else 0 := by
  have hall : ∀ A ∈ S.parts a, A = S.toSurface.carrier ∧ FramedTwoCell.mk S = a := by
    rintro _ ⟨hA, hAc, V, hV, R, rfl, hR, hRa⟩
    obtain ⟨p, hp⟩ := hA.nonempty
    have hSV : S.toSurface.carrier ⊆ V := fun q hq ↦
      (mem_iff_of_isPreconnected hV hAc hS.isPreconnected subset_rfl hp.1 hq).1 hp.2
    refine ⟨inter_eq_left.2 hSV, ?_⟩
    obtain rfl : R = S := FramedTwoBordism.ext (hR.trans
      (restrict_eq_of_agreeOn hV (.refl _ _) hSV))
    exact hRa
  split_ifs with h
  · refine encard_eq_one.2 ⟨S.toSurface.carrier,
      Subset.antisymm (fun A hA ↦ (hall A hA).1) ?_⟩
    rintro _ rfl
    exact ⟨hS, S.isClosed_carrier, univ, isOpen_univ, S, inter_univ _,
      (restrict_eq_of_agreeOn _ (.refl _ _) (subset_univ _)).symm, h⟩
  · exact encard_eq_zero.2 (eq_empty_of_forall_notMem fun A hA ↦ h (hall A hA).2)

open scoped Classical in
/-- The parts of a product of connected closed surfaces are counted by the list of factors. -/
theorem encard_parts_foldr {l : List (U₀ ⟶ U₀)}
    (hl : ∀ a ∈ l, ∃ R, IsConnected R.toSurface.carrier ∧ FramedTwoCell.mk R = a) :
    ∀ S : FramedTwoBordism U₀ U₀, FramedTwoCell.mk S = l.foldr (· ≫ ·) (𝟙 U₀) →
      ∀ b, (S.parts b).encard = l.count b := by
  induction l with
  | nil =>
    intro S hS b
    rw [encard_parts_eq (T := FramedTwoBordism.id U₀) (FramedTwoCell.mk_eq_mk_iff.1 hS), parts_id]
    simp
  | cons a l ih =>
    intro S hS b
    obtain ⟨A, hA, rfl⟩ := hl a List.mem_cons_self
    obtain ⟨B, hB⟩ := FramedTwoCell.exists_rep (l.foldr (· ≫ ·) (𝟙 U₀))
    obtain ⟨W, hW⟩ := exists_isVertComp A B
    have hSW : FramedTwoCell.mk S = FramedTwoCell.mk W := by
      rw [hS, ← FramedTwoCell.vcomp_mk hW, hB]
      rfl
    rw [encard_parts_eq (FramedTwoCell.mk_eq_mk_iff.1 hSW), encard_parts_vcomp hW,
      ih (fun c hc ↦ hl c (List.mem_cons_of_mem _ hc)) B hB, encard_parts_of_isConnected hA,
      List.count_cons]
    simp only [beq_iff_eq]
    split_ifs <;> simp [add_comm]

end FramedTwoBordism

/-- A product of classes of connected closed surfaces determines its factors up to order. -/
theorem FramedTwoCell.perm_of_foldr_eq {l l' : List (U₀ ⟶ U₀)}
    (hl : ∀ a ∈ l, ∃ R, IsConnected R.toSurface.carrier ∧ FramedTwoCell.mk R = a)
    (hl' : ∀ a ∈ l', ∃ R, IsConnected R.toSurface.carrier ∧ FramedTwoCell.mk R = a)
    (h : l.foldr (· ≫ ·) (𝟙 U₀) = l'.foldr (· ≫ ·) (𝟙 U₀)) : l.Perm l' := by
  classical
  obtain ⟨S, hS⟩ := FramedTwoCell.exists_rep (l.foldr (· ≫ ·) (𝟙 U₀))
  refine List.perm_iff_count.2 fun b ↦ ?_
  exact_mod_cast (FramedTwoBordism.encard_parts_foldr hl S hS b).symm.trans
    (FramedTwoBordism.encard_parts_foldr hl' S (hS.trans h) b)

end CobordismLow
