/-
Box moves of trees relate string links for every relation to which insertions of realised braids
lead.
-/
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Soundness.Trees

/-!
# Soundness of box moves for a relation of string links

Congruence of tangles modulo heavy box moves goes to `A_k`-equivalence.
The proof uses of that relation only that it is an equivalence relation
coarser than isotopy which holds across the insertion of a realised braid in a box; here the
last steps are carried out for any such relation.

## Main definitions and results

* `Canon.SlabTangle.RelatesInsertions`, `Canon.SlabTangle.rel_of_treeWord`: insertions of a
  braid relate tangles, and with Brunnian braids insertions of every tree do.
* `Canon.SlabMap.RelatesInsertions`: insertions of a braid relate images.
* `Canon.SlabMap.rel_of_isCongruent_two_mul`: congruence modulo heavy box moves relates images.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function

namespace Canon

open BraidGroup (ofWord toPerm inclusion)
open BraidWord (IsTreeWord brunnianWord invWord)
open TracedBraid (Labelled LabelEquiv IsConsistent strandPerm BoxStep)

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {o : ManifoldOrientation (surfaceCylinderModel I) (S × unitInterval)} {n h N : ℕ}
  {x : Fin n → S}

namespace SlabTangle

variable {M : ℕ}

/-- Inserting the braid `b` in boxes, in a form that may depend on the obstacles, relates the
tangles by `R`. -/
def RelatesInsertions (R : SlabTangle n h → SlabTangle n h → Prop) {k : ℕ} (b : BraidWord k) :
    Prop :=
  ∀ obst : Finset (Fin k), obst ≠ Finset.univ →
    ∃ X : Fin k → Set V, IsInsertion obst (BraidGroup.ofWord b) X ∧
      ∀ (e : V → V) (γ γ' : SlabTangle n h), IsInserted e obst X γ γ' → R γ γ'

/-- A braid put in a band with a strand off the obstacles gives a tangle that shows the new traced
braid, related to the first by a relation to which insertion of the braid leads. -/
theorem Shows.exists_rel {e : V → V} {obst : Finset (Fin M)}
    {γ δ : SlabTangle n h} {v w : BraidWord N} {f : ℕ → ℕ}
    (hs : Shows e obst γ v f δ)
    {k : ℕ} {b : BraidWord k} (hb : BraidGroup.toPerm (BraidGroup.ofWord b) = 1)
    {R : SlabTangle n h → SlabTangle n h → Prop} (hbox : RelatesInsertions R b)
    {j : V → V} (hj : Skein.IsPositiveEmbedding (standardOrientation 3) j)
    (hjm : MapsTo j (slotBox k) (slotBox M)) {l : Fin k → ℕ} (hl : ∀ q, l q < M)
    (hfree : ∃ q, ∃ p ∉ obst, ((p : Fin M) : ℕ) = l q)
    (hinter : ∀ s, tracedPart M v f s ∩ j '' slotBox k = j '' ⋃ (q : Fin k) (_ : l q ∈ s), slot q)
    {Ψ : V ≃ₘ⟮𝓡 3, 𝓡 3⟯ V} (hΨ : ∀ y ∉ slotBox M, Ψ y = y)
    (hw : ∀ s, Ψ '' tracedPart M w f s = (tracedPart M v f s \ j '' slotBox k) ∪
      j '' ⋃ (q : Fin k) (_ : l q ∈ s), BraidWord.strand b q '' Icc (-1) 2) :
    ∃ δ' : SlabTangle n h, Shows e obst γ w f δ' ∧ R δ δ' := by
  classical
  obtain ⟨D, hD, hobst, hins⟩ := hs
  set obst' : Finset (Fin k) :=
    Finset.univ.filter fun q => ∃ p ∈ obst, ((p : Fin M) : ℕ) = l q with hobst'
  obtain ⟨q₀, p₀, hp₀, hpq⟩ := hfree
  have hne : obst' ≠ Finset.univ := fun e₀ => by
    obtain ⟨p, hp, hpl⟩ := (Finset.mem_filter.1 (e₀ ▸ Finset.mem_univ q₀ : q₀ ∈ obst')).2
    exact hp₀ (Fin.ext (hpl.trans hpq.symm) ▸ hp)
  obtain ⟨Xb, hXb, hR'⟩ := hbox obst' hne
  have hoff : ∀ q, q ∉ obst' ↔ l q ∈ {i | ∃ p : Fin M, p ∉ obst ∧ (p : ℕ) = i} := fun q => by
    simp only [hobst', Finset.mem_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
    refine ⟨fun hno => ⟨⟨l q, hl q⟩, fun hp => hno ⟨_, hp, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨p, hp, hpl⟩ ⟨p', hp', hpl'⟩
    exact hp (Fin.ext (hpl.trans hpl'.symm) ▸ hp')
  have hon : ∀ q, q ∈ obst' ↔ l q ∈ {i | ∃ p : Fin M, p ∈ obst ∧ (p : ℕ) = i} := fun q => by
    simp [hobst']
  set E : Set ℕ := {i | ∃ p : Fin M, p ∉ obst ∧ (p : ℕ) = i} with hE
  set O : Set ℕ := {i | ∃ p : Fin M, p ∈ obst ∧ (p : ℕ) = i} with hO
  have hpartO : (⋃ p ∈ obst, slot p) = D '' tracedPart M v f O := by
    rw [hO, tracedPart_eq_iUnion, image_iUnion₂]
    exact iUnion₂_congr fun p hp => (hobst p hp).symm
  have hunion : ∀ (u : BraidWord N) (Θ : V → V),
      (⋃ p ∉ obst, Θ '' tracedPart M u f {((p : Fin M) : ℕ)}) = Θ '' tracedPart M u f E := by
    intro u Θ
    rw [hE, tracedPart_eq_iUnion, image_iUnion₂]
  have hDinj : Injective D := D.injective
  set j' : V → V := D ∘ j with hj'
  have hj'm : MapsTo j' (slotBox k) (slotBox M) := fun y hy => mapsTo_support hD (hjm hy)
  have hj'im : ∀ A : Set V, j' '' A = D '' (j '' A) := fun A => image_comp _ _ _
  have hpos : Skein.IsPositiveEmbedding (standardOrientation 3) (e ∘ j') := by
    rw [hj', ← comp_assoc]
    have hp := isPositiveEmbedding_comp_support hins.1 hD
    exact hj.comp hp.2.1 hp.1.injective hp.isOrientationPreserving
  have hcross : Crosses (e ∘ j') obst' δ := by
    refine hins.crosses_sub hpos hj'm ?_ ?_
    · rw [hpartO, hj'im, ← image_inter hDinj, hinter, hj'im]
      simp only [hon]
    · rw [hunion, hj'im, ← image_inter hDinj, hinter, hj'im]
      simp only [hoff]
  obtain ⟨δ', hδ'⟩ := hcross.exists_inserted hXb hb
  obtain ⟨u, Φ, hu, hΦ, hXbs, hXbo⟩ := id hXb
  obtain ⟨D₀, hD₀, hD₀s⟩ := carries_of_ofWord_eq hu.symm
  have hΘ : ∀ y ∉ slotBox k, D₀.trans Φ y = y := fun y hy =>
    trans_eq_self (fun z hz => hD₀ z fun hb => hz (box_subset_slotBox hb)) hΦ hy
  obtain ⟨R, hR, hRout⟩ := exists_conjugate_embedding hj _ (isCompact_slotBox k) hΘ
  set D' := Ψ.trans (R.trans D) with hD'
  have hRfix : ∀ y ∈ (j '' slotBox k)ᶜ, R y = y := hRout
  have hRb : ∀ q : Fin k, R '' (j '' (BraidWord.strand b q '' Icc (-1) 2)) = j '' Xb q := by
    intro q
    simp only [hXbs q, image_image]
    refine image_congr fun z _ => ?_
    simp [hR, hD₀s]
  have hchange : ∀ s, D' '' tracedPart M w f s =
      (D '' tracedPart M v f s \ j' '' slotBox k) ∪ j' '' ⋃ (q : Fin k) (_ : l q ∈ s), Xb q := by
    intro s
    rw [hD', Diffeomorph.coe_trans, image_comp, hw, Diffeomorph.coe_trans, image_comp, image_union,
      image_union, image_congr fun y hy => hRfix y hy.2, image_id', image_sdiff hDinj, hj'im,
      hj'im]
    simp only [image_iUnion₂, hRb]
  refine ⟨δ', ⟨D', fun y hy => trans_eq_self hΨ (fun z hz => trans_eq_self
    (fun t ht => hRout t fun hm => ht (hjm.image_subset hm)) hD hz) hy, fun p hp => ?_, ?_⟩,
    hR' _ _ _ hδ'⟩
  · have hslots : (⋃ (q : Fin k) (_ : l q ∈ ({((p : Fin M) : ℕ)} : Set ℕ)), Xb q) =
        ⋃ (q : Fin k) (_ : l q ∈ ({((p : Fin M) : ℕ)} : Set ℕ)), slot q :=
      iUnion₂_congr fun q hq => hXbo q ((hon q).2 ⟨p, hp, (mem_singleton_iff.1 hq).symm⟩)
    rw [hchange, hslots, hj'im, hj'im, ← hinter, image_inter hDinj, ← hobst p hp,
      sdiff_union_inter]
  · refine hins.trans_sub hδ' hj'm ?_
    rw [hunion, hunion, hchange]
    simp only [hoff]

/-- Every tangle that shows the first labelled traced braid is related to one that shows the
second. -/
def RelatesTraced (e : V → V) (obst : Finset (Fin (N + 2))) (γ : SlabTangle n h)
    (R : SlabTangle n h → SlabTangle n h → Prop) (z z' : Labelled ℕ) : Prop :=
  ∀ δ : SlabTangle n h, (∃ w, ofWord w = z.1.2 ∧ Shows e obst γ w z.2 δ) →
    ∃ δ' : SlabTangle n h, (∃ w, ofWord w = z'.1.2 ∧ Shows e obst γ w z'.2 δ') ∧ R δ δ'

/-- Putting a conjugate of a braid with a strand off the obstacles on top. -/
theorem relatesTraced_mul {e : V → V} {obst : Finset (Fin (N + 2))}
    {γ : SlabTangle n h} {R : SlabTangle n h → SlabTangle n h → Prop}
    {b : BraidWord (N + 2)} (hb : toPerm (ofWord b) = 1) (hbox : RelatesInsertions R b) {m : ℕ}
        (hm : N + 2 ≤ m)
    (c β : BraidGroup m) {f : ℕ → ℕ} (hf : ∀ q < m, f q < N + 2)
    (hfree : ∃ q < N + 2, f (strandPerm m c q) ∈ {i | ∃ p ∉ obst, ((p : Fin (N + 2)) : ℕ) = i}) :
    RelatesTraced e obst γ R (⟨m, β⟩, f) (⟨m, c * inclusion hm (ofWord b) * c⁻¹ * β⟩, f) := by
  rintro δ ⟨v, hv, hs⟩
  obtain ⟨a, rfl⟩ := BraidGroup.ofWord_surjective c
  have hd : 0 + (N + 2) ≤ m := by omega
  obtain ⟨j, hj, hjm, hinter, hband⟩ := exists_tracedBand hd a (invWord a ++ v) f
  obtain ⟨Ψ, hΨ, hw⟩ := hband b hb
  obtain ⟨q, hq, p, hp, hpq⟩ := hfree
  obtain ⟨δ', hs', hLL⟩ := (hs.of_carries (tracedCarries_of_ofWord_eq
    (w := a ++ (invWord a ++ v)) (by simp [BraidGroup.ofWord_append, BraidWord.braid_invWord]) f)
    ).exists_rel hb hbox hj hjm
      (l := fun q : Fin (N + 2) => f (strandPerm m (ofWord a) (0 + q)))
      (fun q => hf _ (TracedBraid.strandPerm_lt _ (by omega)))
      ⟨⟨q, hq⟩, p, hp, by simpa using hpq⟩ hinter hΨ hw
  refine ⟨δ', ⟨_, ?_, hs'⟩, hLL⟩
  rw [BraidGroup.ofWord_append, BraidGroup.ofWord_append, BraidGroup.ofWord_append,
    BraidWord.braid_invWord, SlicedTangle.ofWord_shiftWord, DFunLike.congr_fun
      (BraidGroup.hom_ext (φ := BraidGroup.shift 0 hd) (ψ := inclusion hm) fun i => by simp) _,
    hv, mul_assoc (ofWord a * _)]

/-- Along a chain of equivalences and boxes, the tangles that show either end have images
related to those of tangles that show the other. -/
theorem relatesTraced_of_eqvGen {e : V → V} {obst : Finset (Fin (N + 2))}
    {γ : SlabTangle n h} {R : SlabTangle n h → SlabTangle n h → Prop}
    (hR : Equivalence R) (hbox : RelatesInsertions R (brunnianWord N))
    (hbox' : RelatesInsertions R (invWord (brunnianWord N))) {z z' : Labelled ℕ}
    (hzz : Relation.EqvGen (fun z z' => LabelEquiv (N + 2) z z' ∨
      BoxStep N {i | ∃ p ∉ obst, ((p : Fin (N + 2)) : ℕ) = i} z z') z z') :
    (IsSlotLabelled (N + 2) z ↔ IsSlotLabelled (N + 2) z') ∧ (IsSlotLabelled (N + 2) z →
      RelatesTraced e obst γ R z z' ∧ RelatesTraced e obst γ R z' z) := by
  induction hzz with
  | refl z => exact ⟨Iff.rfl, fun _ => ⟨fun δ hs => ⟨δ, hs, hR.refl _⟩,
      fun δ hs => ⟨δ, hs, hR.refl _⟩⟩⟩
  | symm z z' _ ih => exact ⟨ih.1.symm, fun hz => ((ih.2 (ih.1.2 hz))).symm⟩
  | trans z z' z'' _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun hz => ⟨fun δ hs => ?_, fun δ hs => ?_⟩⟩
    · obtain ⟨δ₁, hs₁, e₁⟩ := (ih.2 hz).1 δ hs
      obtain ⟨δ₂, hs₂, e₂⟩ := (ih'.2 (ih.1.1 hz)).1 δ₁ hs₁
      exact ⟨δ₂, hs₂, hR.trans e₁ e₂⟩
    · obtain ⟨δ₁, hs₁, e₁⟩ := (ih'.2 (ih.1.1 hz)).2 δ hs
      obtain ⟨δ₂, hs₂, e₂⟩ := (ih.2 hz).2 δ₁ hs₁
      exact ⟨δ₂, hs₂, hR.trans e₁ e₂⟩
  | rel z z' hzz =>
    rcases hzz with hl | ⟨m, hm, c, β, f, hfree, rfl, rfl⟩
    · refine ⟨isSlotLabelled_iff_of_labelEquiv hl, fun hz => ?_⟩
      exact ⟨fun δ ⟨v, hv, hs⟩ => by
          obtain ⟨w, hw⟩ := BraidGroup.ofWord_surjective z'.1.2
          exact ⟨δ, ⟨w, hw, hs.of_carries (tracedCarries_of_labelEquiv hl hz.1 hz.2.1 hv hw)⟩,
            hR.refl _⟩,
        fun δ ⟨v, hv, hs⟩ => by
          obtain ⟨w, hw⟩ := BraidGroup.ofWord_surjective z.1.2
          exact ⟨δ,
            ⟨w, hw, hs.of_carries (tracedCarries_of_labelEquiv hl hz.1 hz.2.1 hw hv).symm⟩,
            hR.refl _⟩⟩
    have hB := BraidWord.toPerm_brunnianWord N
    have hB' : toPerm (ofWord (invWord (brunnianWord N))) = 1 := by
      rw [BraidWord.braid_invWord, map_inv, hB, inv_one]
    have hperm : strandPerm m (c * inclusion hm (ofWord (brunnianWord N)) * c⁻¹) = 1 := by
      rw [strandPerm, MonoidHom.comp_apply, map_mul toPerm, map_mul toPerm,
        BraidGroup.toPerm_inclusion _ _ hB,
        map_inv, mul_one, mul_inv_cancel, map_one]
    have hcons : IsConsistent (N + 2)
        ((⟨m, c * inclusion hm (ofWord (brunnianWord N)) * c⁻¹ * β⟩ : Σ k, BraidGroup k), f) ↔
        IsConsistent (N + 2) ((⟨m, β⟩ : Σ k, BraidGroup k), f) := by
      simp only [IsConsistent, map_mul (strandPerm m) _ β, hperm, one_mul]
    refine ⟨and_congr Iff.rfl (and_congr hcons Iff.rfl), fun hz => ⟨?_,
      relatesTraced_mul hB hbox hm c β hz.2.2 hfree⟩⟩
    have := relatesTraced_mul (e := e) (γ := γ) hB' hbox'
      hm c (c * inclusion hm (ofWord (brunnianWord N)) * c⁻¹ * β) hz.2.2 hfree
    rwa [show c * inclusion hm (ofWord (invWord (brunnianWord N))) * c⁻¹ *
        (c * inclusion hm (ofWord (brunnianWord N)) * c⁻¹ * β) = β by
      rw [BraidWord.braid_invWord, map_inv]; group] at this

/-- A box move of a tree with `N` nodes relates tangles as the Brunnian braid on as many slots and
its inverse do. -/
theorem rel_of_treeWord {γ γ' : SlabTangle n h}
    {t : BraidWord (N + 2)} (ht : BraidWord.IsTreeWord N t)
    {obst : Finset (Fin (N + 2))} (hobst : obst ≠ Finset.univ) {X : Fin (N + 2) → Set V}
    {e : V → V} (hX : IsInsertion obst (ofWord t) X) (hI : IsInserted e obst X γ γ')
    {R : SlabTangle n h → SlabTangle n h → Prop} (hR : Equivalence R)
    (hiso : ∀ {a b : SlabTangle n h}, a.IsIsotopic b → R a b)
    (hbox : RelatesInsertions R (brunnianWord N))
    (hbox' : RelatesInsertions R (invWord (brunnianWord N))) :
    R γ γ' := by
  obtain ⟨p, hp⟩ : ∃ p, p ∉ obst := by
    by_contra! hall
    exact hobst (Finset.eq_univ_of_forall hall)
  set u := BraidGroup.toLast (N + 1) (p : ℕ)
  have hu := BraidGroup.conj_treeWord_mem_loopTerm ht u
  have hlast : id (strandPerm (N + 2) u⁻¹ (N + 1)) ∈
      {i | ∃ p' ∉ obst, ((p' : Fin (N + 2)) : ℕ) = i} := by
    refine ⟨p, hp, ?_⟩
    rw [TracedBraid.strandPerm_apply _ (show N + 1 < N + 2 by omega), map_inv,
      Equiv.Perm.inv_def]
    exact congrArg Fin.val
      ((Equiv.symm_apply_eq _).2 (BraidGroup.toPerm_toLast (N + 1) p).symm).symm
  obtain ⟨w, hw, hs⟩ := hI.exists_shows hX
  have key := (relatesTraced_of_eqvGen (e := e) (γ := γ) hR hbox hbox'
    (TracedBraid.eqvGen_of_conj_mem_loopTerm hu hlast)).2
    ⟨le_rfl, fun q hq hq' => absurd hq (not_le.2 hq'), fun q hq => hq⟩
  obtain ⟨δ, ⟨v, hv, hsδ⟩, e₁⟩ := key.1 γ' ⟨w, hw, hs⟩
  exact hR.trans (hiso (.symm _ _ (hsδ.isIsotopic hv)))
    (hR.symm e₁)

end SlabTangle

namespace SlabMap

open SlabTangle (IsCongruent IsRealised toPerm_treeWord isRealised_brunnianWord
  isRealised_invWord_brunnianWord)

/-- Inserting the braid `b` in boxes, in a form that may depend on the obstacles, relates the
images by `R`. -/
def RelatesInsertions (F : SlabMap o x h)
    (R : SurfaceStringLink I x → SurfaceStringLink I x → Prop) {k : ℕ} (b : BraidWord k) : Prop :=
  ∀ obst : Finset (Fin k), obst ≠ Finset.univ →
    ∃ X : Fin k → Set (V), SlabTangle.IsInsertion obst (BraidGroup.ofWord b) X ∧
      ∀ (e : V → V) (γ γ' : SlabTangle n h)
        (L L' : SurfaceStringLink I x), F.IsImage γ L → F.IsImage γ' L' →
          SlabTangle.IsInserted e obst X γ γ' → R L L'

/-- A box move of a tree with `N` nodes relates images as the Brunnian braid on as many slots and
its inverse do. -/
theorem rel_of_treeWord {F : SlabMap o x h} {γ γ' : SlabTangle n h}
    {L L' : SurfaceStringLink I x} (hL : F.IsImage γ L) (hL' : F.IsImage γ' L')
    {t : BraidWord (N + 2)} (ht : BraidWord.IsTreeWord N t)
    {obst : Finset (Fin (N + 2))} (hobst : obst ≠ Finset.univ) {X : Fin (N + 2) → Set V}
    {e : V → V} (hX : SlabTangle.IsInsertion obst (ofWord t) X)
    (hI : SlabTangle.IsInserted e obst X γ γ')
    {R : SurfaceStringLink I x → SurfaceStringLink I x → Prop} (hR : Equivalence R)
    (hiso : ∀ {a b : SurfaceStringLink I x}, a.IsIsotopic b → R a b)
    (hbox : F.RelatesInsertions R (brunnianWord N))
    (hbox' : F.RelatesInsertions R (invWord (brunnianWord N))) :
    R L L' := by
  let R' : SlabTangle n h → SlabTangle n h → Prop := fun a b =>
    ∀ A B, F.IsImage a A → F.IsImage b B → R A B
  have hR' : Equivalence R' :=
    ⟨fun a A B hA hB => hiso (F.isIsotopic_of_isImage (.refl a) hA hB),
      fun hab A B hA hB => hR.symm (hab B A hB hA), fun {a b c} hab hbc A C hA hC => by
        obtain ⟨B, hB⟩ := F.exists_isImage b
        exact hR.trans (hab A B hA hB) (hbc B C hB hC)⟩
  have hins : ∀ {b : BraidWord (N + 2)}, F.RelatesInsertions R b →
      SlabTangle.RelatesInsertions R' b := fun h obst hobst => by
    obtain ⟨X, hX, hrel⟩ := h obst hobst
    exact ⟨X, hX, fun e a b hI A B hA hB => hrel e a b A B hA hB hI⟩
  exact SlabTangle.rel_of_treeWord ht hobst hX hI hR'
    (fun hab A B hA hB => hiso (F.isIsotopic_of_isImage hab hA hB)) (hins hbox) (hins hbox')
    L L' hL hL'

open SlabTangle (IsInsertion IsInserted)

/-- If every insertion of the braid of a tree of weight at least `w` relates the images, tangles
congruent modulo box moves of weight at least `w` have related images. -/
theorem rel_of_isCongruent (F : SlabMap o x h)
    {R : SurfaceStringLink I x → SurfaceStringLink I x → Prop} (hR : Equivalence R)
    (hiso : ∀ {a b : SurfaceStringLink I x}, a.IsIsotopic b → R a b) {w : ℕ}
    (htree : ∀ (N : ℕ) (t : BraidWord (N + 2)) (obst : Finset (Fin (N + 2)))
      (X : Fin (N + 2) → Set V) (e : V → V) (γ γ' : SlabTangle n h) (L L' : SurfaceStringLink I x),
      IsTreeWord N t → obst ≠ Finset.univ → w ≤ N + (N + 2 - obst.card) →
      IsInsertion obst (BraidGroup.ofWord t) X → IsInserted e obst X γ γ' →
      F.IsImage γ L → F.IsImage γ' L' → R L L')
    {γ γ' : SlabTangle n h} (hc : IsCongruent w γ γ') {L L' : SurfaceStringLink I x}
    (hL : F.IsImage γ L) (hL' : F.IsImage γ' L') : R L L' := by
  induction hc generalizing L L' with
  | rel a b hab =>
    rcases hab with ⟨N, t, obst, X, e, ht, hobst, hw, hX, hI⟩ | hj
    · rcases ht with ht | ht
      · exact htree N t obst X e _ _ L L' ht hobst hw hX hI hL hL'
      -- the inverse tree takes the moved tangle back to one isotopic to the first
      have hp := toPerm_treeWord (Or.inr ht)
      have hY := hX.mirror hp
      obtain ⟨e', δ, hδ, hδi⟩ := hI.exists_back hX hp hY
      obtain ⟨M, hM⟩ := F.exists_isImage δ
      rw [← BraidWord.braid_invWord] at hY
      exact hR.symm (hR.trans (htree N _ obst _ e' _ _ L' M ht hobst hw hY hδ hL' hM)
        (hiso (F.isIsotopic_of_isImage hδi hM hL)))
    · exact hiso (F.isIsotopic_of_isImage (.rel _ _ hj) hL hL')
  | refl a => exact hiso (F.isIsotopic_of_isImage (.refl _) hL hL')
  | symm a b _ ih => exact hR.symm (ih hL' hL)
  | trans a b c _ _ ih₁ ih₂ =>
    obtain ⟨M, hM⟩ := F.exists_isImage b
    exact hR.trans (ih₁ hL hM) (ih₂ hM hL')

/-- Tangles congruent modulo box moves of weight at least `2 * k` have related images, when
insertions of realised braids on at least `k + 1` slots relate images. -/
theorem rel_of_isCongruent_two_mul (F : SlabMap o x h)
    {R : SurfaceStringLink I x → SurfaceStringLink I x → Prop} (hR : Equivalence R)
    (hiso : ∀ {a b : SurfaceStringLink I x}, a.IsIsotopic b → R a b) {k w : ℕ} (hw : 2 * k ≤ w)
    (hbox : ∀ N, k ≤ N + 1 → ∀ b : BraidWord (N + 2), IsRealised N b → F.RelatesInsertions R b)
    {γ γ' : SlabTangle n h} (hc : IsCongruent w γ γ')
    {L L' : SurfaceStringLink I x} (hL : F.IsImage γ L) (hL' : F.IsImage γ' L') : R L L' :=
  rel_of_isCongruent F hR hiso (fun N _ _ _ _ _ _ _ _ ht hobst hwt hX hI hL hL' =>
    rel_of_treeWord hL hL' ht hobst hX hI hR hiso
      (hbox N (by omega) _ (isRealised_brunnianWord N))
      (hbox N (by omega) _ (isRealised_invWord_brunnianWord N))) hc hL hL'

end SlabMap

end Canon
