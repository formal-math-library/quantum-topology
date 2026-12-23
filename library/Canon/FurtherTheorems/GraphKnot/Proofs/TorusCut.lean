/-
Families of tori that cut an open set into Seifert fibred pieces.
-/
import Canon.Bridge.Proofs.Manifold3.CompressibleTorus.Filling
import Canon.Lemmas.Manifold3.SeifertFibred.Basic

/-!
# Cutting along incompressible tori

An open set is cut along disjoint bicollared tori, no essential curve of which is null-homotopic in
it, into Seifert fibred pieces.  Such a family of tori is carried along by homeomorphisms, and the
tori in a smaller open set cut it in the same way, provided that it is made of whole pieces and of
smaller Seifert fibred ones.

## Main definitions

* `FurtherTheorems.GraphKnot.IsTorusCut W e`: the tori of the bicollars `e i` cut `W` into Seifert
  fibred pieces.

## Main results

* `FurtherTheorems.GraphKnot.IsTorusCut.of_homeomorph`, `FurtherTheorems.GraphKnot.IsTorusCut.restrict`
-/

noncomputable section

open Set Topology
open Canon (Torus)
open Manifold3 (SeifertFibration)
open scoped Function

namespace FurtherTheorems.GraphKnot

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {ι : Type*} {W O : Set X}

/-- The union of the tori `e i (S¹ × S¹ × {0})`. -/
def tori (e : ι → Torus × ℝ → X) : Set X := ⋃ i, range fun y => e i (y, 0)

/-- The set `A` is a Seifert fibred piece of `W` cut along `T`: a connected open subset of `W ∖ T`
that is closed in it, and admits a Seifert fibration. -/
structure IsSeifertPiece (W T A : Set X) : Prop where
  /-- The piece is open. -/
  isOpen : IsOpen A
  /-- The piece is connected. -/
  isPreconnected : IsPreconnected A
  /-- The piece lies in `W`, off `T`. -/
  subset : A ⊆ W \ T
  /-- The piece is closed in `W ∖ T`. -/
  closure_inter_subset : closure A ∩ W ⊆ A ∪ T
  /-- The piece is Seifert fibred. -/
  nonempty_seifertFibration : Nonempty (SeifertFibration A)

/-- The tori of the bicollars `e i` cut the set `W` into Seifert fibred pieces, and none of them
has an essential curve that is null-homotopic in `W`. -/
structure IsTorusCut (W : Set X) (e : ι → Torus × ℝ → X) : Prop where
  /-- The tori are bicollared. -/
  isOpenEmbedding : ∀ i, IsOpenEmbedding (e i)
  /-- The bicollars lie in `W`. -/
  mem : ∀ i p, e i p ∈ W
  /-- The bicollars are disjoint. -/
  disjoint : Pairwise (Disjoint on fun i => range (e i))
  /-- A curve on a torus that is null-homotopic in `W` is null-homotopic on the torus. -/
  nullhomotopic : ∀ i (γ : C(Circle, Torus)) (c : C(Circle, W)), (∀ z, (c z : X) = e i (γ z, 0)) →
    c.Nullhomotopic → γ.Nullhomotopic
  /-- The pieces are Seifert fibred. -/
  exists_piece : ∀ x ∈ W, x ∉ tori e → ∃ A, IsSeifertPiece W (tori e) A ∧ x ∈ A

variable {e : ι → Torus × ℝ → X}

/-- A connected set off the tori that meets a piece lies in it. -/
theorem IsSeifertPiece.subset_of_nonempty {T A B : Set X} (hA : IsSeifertPiece W T A)
    (hB : IsPreconnected B) (hBW : B ⊆ W \ T) (hne : (B ∩ A).Nonempty) : B ⊆ A := by
  refine (hB.subset_or_subset hA.isOpen isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) fun x hx => ?_).resolve_right fun h => ?_
  · rcases em (x ∈ closure A) with h | h
    · exact Or.inl ((hA.closure_inter_subset ⟨h, (hBW hx).1⟩).resolve_right (hBW hx).2)
    · exact Or.inr h
  · obtain ⟨x, hx, hxA⟩ := hne
    exact h hx (subset_closure hxA)

/-- A homeomorphism carries a family of tori that cuts a set into Seifert fibred pieces along. -/
theorem IsTorusCut.of_homeomorph (h : IsTorusCut W e) (hW : IsOpen W) {W' : Set Y}
    (hW' : IsOpen W') (φ : W ≃ₜ W') : IsTorusCut W' fun i p => (φ ⟨e i p, h.mem i p⟩ : Y) := by
  have hψ : IsOpenEmbedding fun x : W => (φ x : Y) :=
    hW'.isOpenEmbedding_subtypeVal.comp φ.isOpenEmbedding
  have hT : ∀ x : W,
      (φ x : Y) ∈ tori (fun i p => (φ ⟨e i p, h.mem i p⟩ : Y)) ↔ (x : X) ∈ tori e := by
    intro x
    simp only [tori, mem_iUnion, mem_range]
    refine exists_congr fun i => exists_congr fun y => ⟨fun hy => ?_, fun hy => ?_⟩
    · exact congrArg Subtype.val (hψ.injective hy)
    · exact congrArg (fun x => (φ x : Y)) (Subtype.ext hy)
  refine ⟨fun i => hψ.comp (IsOpenEmbedding.of_comp _ hW.isOpenEmbedding_subtypeVal
    (h.isOpenEmbedding i)), fun i p => (φ _).2, fun i j hij => ?_, fun i γ c hc hn => ?_, ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact disjoint_left.1 (h.disjoint hij) (mem_range_self p)
      ⟨q, congrArg Subtype.val (hψ.injective hq)⟩
  · refine h.nullhomotopic i γ ((φ.symm : C(W', W)).comp c) (fun z => ?_) (hn.comp_right _)
    have : c z = φ ⟨e i (γ z, 0), h.mem _ _⟩ := Subtype.ext (hc z)
    simp [this]
  · intro y hy hyT
    obtain ⟨x, hx⟩ := φ.surjective ⟨y, hy⟩
    obtain rfl : (φ x : Y) = y := congrArg Subtype.val hx
    obtain ⟨A, hA, hxA⟩ := h.exists_piece x x.2 fun hx => hyT ((hT x).2 hx)
    have hAW : Subtype.val '' (Subtype.val ⁻¹' A : Set W) = A :=
      image_preimage_eq_of_subset fun z hz => ⟨⟨z, (hA.subset hz).1⟩, rfl⟩
    refine ⟨(fun x : W => (φ x : Y)) '' (Subtype.val ⁻¹' A), ⟨?_, ?_, ?_, ?_, ?_⟩, x, hxA, rfl⟩
    · exact hψ.isOpenMap _ (hA.isOpen.preimage continuous_subtype_val)
    · refine IsPreconnected.image ?_ _ hψ.continuous.continuousOn
      rw [← IsInducing.subtypeVal.isPreconnected_image, hAW]
      exact hA.isPreconnected
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨(φ z).2, fun hzT => (hA.subset hz).2 ((hT z).1 hzT)⟩
    · rintro _ ⟨hz, hz'⟩
      obtain ⟨z, hz''⟩ := φ.surjective ⟨_, hz'⟩
      obtain rfl := congrArg Subtype.val hz''
      have h1 : z ∈ closure (Subtype.val ⁻¹' A : Set W) := by
        rw [hψ.isEmbedding.isInducing.closure_eq_preimage_closure_image]
        exact hz
      have h2 : (z : X) ∈ closure A := by
        rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, hAW] at h1
        exact h1
      exact (hA.closure_inter_subset ⟨h2, z.2⟩).imp (fun h3 => ⟨z, h3, rfl⟩) (hT z).2
    · refine (Manifold3.nonempty_seifertFibration_congr ?_).1 hA.nonempty_seifertFibration
      exact ((Homeomorph.setCongr hAW.symm).trans
        (IsEmbedding.subtypeVal.homeomorphImage _).symm).trans (hψ.isEmbedding.homeomorphImage _)

/-- **Restriction.**  Let the tori of the bicollars `e i` cut `W` into Seifert fibred pieces, and
let `O` be an open subset of `W` that holds or misses each of the tori, and that meets each piece
in the whole piece or in a connected Seifert fibred set, if it meets it at all.  Then the tori in
`O` cut it into Seifert fibred pieces. -/
theorem IsTorusCut.restrict (h : IsTorusCut W e) (hO : IsOpen O) (hOW : O ⊆ W)
    (hT : ∀ i, (∀ y, e i (y, 0) ∈ O) ∨ ∀ y, e i (y, 0) ∉ O)
    (hP : ∀ A, IsSeifertPiece W (tori e) A → (A ∩ O).Nonempty → A ⊆ O ∨
      IsPreconnected (A ∩ O) ∧ Nonempty (SeifertFibration ↥(A ∩ O))) :
    ∃ e' : {i // ∀ y, e i (y, 0) ∈ O} → Torus × ℝ → X, IsTorusCut O e' := by
  choose r hr hr0 _ _ hrO using fun i : {i // ∀ y, e i (y, 0) ∈ O} =>
    Manifold3.CompressibleTorus.exists_shrink (h.isOpenEmbedding i) hO i.2
  let e' : {i // ∀ y, e i (y, 0) ∈ O} → Torus × ℝ → X := fun i p => e i (p.1, r i p.2)
  have hT' : ∀ x ∈ O, x ∈ tori e' ↔ x ∈ tori e := by
    intro x hx
    simp only [tori, mem_iUnion, mem_range, e', hr0]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, hi⟩
    · rintro ⟨i, y, rfl⟩
      exact ⟨⟨i, (hT i).resolve_right fun h' => h' y hx⟩, y, rfl⟩
  refine ⟨e', hr, hrO, fun i j hij => ?_, fun i γ c hc hn => ?_, fun x hx hxT => ?_⟩
  · have hs : ∀ i, range (e' i) ⊆ range (e i) := fun i => range_subset_iff.2 fun p =>
      mem_range_self (f := e i) (p.1, r i p.2)
    exact Disjoint.mono (hs i) (hs j) (h.disjoint fun hh => hij (Subtype.ext hh))
  · refine h.nullhomotopic i γ ((⟨inclusion hOW, continuous_inclusion hOW⟩ : C(O, W)).comp c)
      (fun z => (hc z).trans (congrArg (fun t => e i (γ z, t)) (hr0 i))) (hn.comp_right _)
  · obtain ⟨A, hA, hxA⟩ := h.exists_piece x (hOW hx) fun h' => hxT ((hT' x hx).2 h')
    have hAO : IsPreconnected (A ∩ O) ∧ Nonempty (SeifertFibration ↥(A ∩ O)) :=
      (hP A hA ⟨x, hxA, hx⟩).elim (fun h' => by
        rw [inter_eq_left.2 h']
        exact ⟨hA.isPreconnected, hA.nonempty_seifertFibration⟩) id
    refine ⟨A ∩ O, ⟨hA.isOpen.inter hO, hAO.1, fun y hy => ⟨hy.2, fun h' =>
      (hA.subset hy.1).2 ((hT' y hy.2).1 h')⟩, fun y hy => ?_, hAO.2⟩, hxA, hx⟩
    exact (hA.closure_inter_subset ⟨closure_mono inter_subset_left hy.1, hOW hy.2⟩).imp
      (fun h' => ⟨h', hy.2⟩) (hT' y hy.2).2

end FurtherTheorems.GraphKnot
