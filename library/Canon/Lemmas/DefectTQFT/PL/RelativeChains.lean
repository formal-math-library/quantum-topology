/-
Complexes with a common subdivision over their boundary are joined relative to it.
-/
import Canon.Lemmas.DefectTQFT.PL.Push
import Canon.Lemmas.DefectTQFT.PL.SubdivisionLink
import Mathlib.Data.Set.Card

/-!
# A common subdivision over the boundary gives a relative chain

Two complexes with the same faces in `P` have a common subdivision over `P` when they are linked,
by starrings of edges that keep carriers, to one complex on which the two systems of carriers
agree wherever one of them lies in `P`. Then their staircase collars are joined relative to `P`.
A complex with a common subdivision over `P` with the cone on its boundary is coneable, by
induction on its vertices, since the links of boundary vertices inherit the common subdivision.
So two manifolds with boundary with such a subdivision are joined by exchanges off the boundary.

* `DefectTQFT.HaveCommonSubdivision`: the relation.
* `DefectTQFT.HaveCommonSubdivision.isConeable`: coneable complexes.
* `DefectTQFT.HaveCommonSubdivision.relChain`: the chain.
-/

open Finset Pachner

namespace DefectTQFT

variable {V : Type*} [DecidableEq V]

/-- `ι` renames the vertices of `K` and of `P` off `P`, and `car` carries each new name by its
vertex. -/
def IsStart (P : Finset V) (K : Set (Finset V)) (car : V → Finset V) (ι : Equiv.Perm V) : Prop :=
  (∀ x ∈ P, ι x ∉ P) ∧ ∀ x ∈ vertexSet K, ι x ∉ P ∧ car (ι x) = {x}

/-- The complexes are linked to one complex with carriers in both that agree over `P`. -/
def HaveCommonSubdivision (P : Finset V) (K K' : Set (Finset V)) : Prop :=
  ∃ (A : Set (Finset V)) (car car' : V → Finset V) (ι ι' : Equiv.Perm V),
    IsStart P K car ι ∧ IsStart P K' car' ι' ∧ CarEquiv P car (rename ι K) A ∧
      CarEquiv P car' (rename ι' K') A ∧
      ∀ x ∈ vertexSet A, car x ⊆ P ∨ car' x ⊆ P → car x = car' x

variable {P : Finset V} {K K' : Set (Finset V)} {car : V → Finset V} {ι : Equiv.Perm V}

/-- Linked to a finite complex, so finite. -/
theorem CarEquiv.isFiniteComplex {A B : Set (Finset V)} (h : CarEquiv P car A B)
    (hA : IsFiniteComplex A) : IsFiniteComplex B := by
  have key : IsFiniteComplex A ↔ IsFiniteComplex B := by
    clear hA
    induction h with
    | rel _ _ h =>
      obtain ⟨hB, -, ⟨u, v, w, -, -, -, -, -, rfl⟩ | ⟨π, -, -, rfl⟩⟩ := h
      · exact iff_of_true hB (hB.exchange (insert_nonempty u {v}) _)
      · exact iff_of_true hB (hB.rename π)
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact key.1 hA

/-- The carrier of a renamed face is the face. -/
theorem IsStart.biUnion_image (h : IsStart P K car ι) (hK : IsFiniteComplex K) {t : Finset V}
    (ht : t ∈ K) : (t.image ι).biUnion car = t := by
  rw [image_biUnion]
  conv_rhs => rw [← biUnion_singleton_eq_self (s := t)]
  exact biUnion_congr rfl fun x hx => (h.2 x (hK.subset_vertexSet ht hx)).2

/-- The starting complex is narrow. -/
theorem IsStart.isNarrow (h : IsStart P K car ι) (hK : IsFiniteComplex K) :
    IsNarrow car (rename ι K) := by
  rintro _ ⟨t, ht, rfl⟩
  show (t.image ι).card ≤ ((t.image ι).biUnion car).card
  rw [h.biUnion_image hK ht, card_image_of_injective _ ι.injective]

/-- In the starting complex the spanning faces are the renamed ones. -/
theorem IsStart.isSpanning_iff (h : IsStart P K car ι) (hK : IsFiniteComplex K) {σ X : Finset V} :
    IsSpanning car σ (rename ι K) X ↔ σ ∈ K ∧ X = σ.image ι := by
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, h1, -⟩
    change (t.image ι).biUnion car = σ at h1
    rw [h.biUnion_image hK ht] at h1
    exact ⟨h1 ▸ ht, h1 ▸ rfl⟩
  · rintro ⟨hσ, rfl⟩
    exact ⟨⟨σ, hσ, rfl⟩, h.biUnion_image hK hσ, card_image_of_injective _ ι.injective⟩

/-- The staircase collar of the starting complex, with the carriers read from `ι`. -/
theorem IsStart.staircase_eq (h : IsStart P K car ι) (hK : IsFiniteComplex K) (r : V → ℕ) :
    staircase P (boundaryPart P K) car r (rename ι K) =
      staircase P (boundaryPart P K) (fun y => {ι.symm y}) r (rename ι K) := by
  refine staircase_congr (hK.rename ι) (fun b hb => hb.2) fun x hx _ => ?_
  obtain ⟨s, hs, hsx⟩ := hx
  obtain ⟨z, rfl⟩ := ι.surjective x
  have e : s = {z} := image_injective ι.injective (hsx.trans (image_singleton ι z).symm)
  rw [(h.2 z (show {z} ∈ K by rw [← e]; exact hs)).2, Equiv.symm_apply_apply]

/-- The collar of the starting complex is joined to the complex. -/
theorem IsStart.relChain [Infinite V] (h : IsStart P K car ι) (hK : IsFiniteComplex K)
    {r : V → ℕ} (hr : Set.InjOn r P) (hlink : ∀ u ∈ P, {u} ∈ K → IsConeable P (link K {u})) :
    RelChain P (staircase P (boundaryPart P K) car r (rename ι K)) K := by
  rw [h.staircase_eq hK r]
  exact relChain_staircase_self hK h.1
    (fun x hx => (h.2 x hx).1) hr hlink

omit [DecidableEq V] in
/-- A finite set can be numbered. -/
theorem exists_injOn_nat (P : Finset V) : ∃ r : V → ℕ, Set.InjOn r P := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert x S hx ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨fun y => if y = x then 0 else r y + 1, fun a ha b hb e => ?_⟩
    simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
    simp only at e
    split_ifs at e with h1 h2
    · rw [h1, h2]
    · exact hr (ha.resolve_left h1) (hb.resolve_left ‹_›) (by omega)

/-- The links of boundary faces of two complexes with a common subdivision have one. -/
theorem HaveCommonSubdivision.link (h : HaveCommonSubdivision P K K') (hK : IsFiniteComplex K)
    (hK' : IsFiniteComplex K') {σ : Finset V} (hσK : σ ∈ K) (hσP : σ ⊆ P) :
    HaveCommonSubdivision P (Pachner.link K σ) (Pachner.link K' σ) := by
  obtain ⟨A, car, car', ι, ι', hι, hι', hA, hA', hagree⟩ := h
  obtain ⟨X, hX, hlX⟩ := ((hA.links σ).2 (hι.isNarrow hK)).1 (σ.image ι)
    ((hι.isSpanning_iff hK).2 ⟨hσK, rfl⟩)
  have hXA : IsFiniteComplex A := hA.isFiniteComplex (hK.rename ι)
  have hXP : ∀ x ∈ X, car x ⊆ P ∧ car' x = car x := fun x hx => by
    have h1 : car x ⊆ P := (subset_biUnion_of_mem car hx).trans (hX.2.1.le.trans hσP)
    exact ⟨h1, (hagree x (hXA.subset_vertexSet hX.1 hx) (Or.inl h1)).symm⟩
  have hX' : IsSpanning car' σ A X :=
    ⟨hX.1, (biUnion_congr rfl fun x hx => (hXP x hx).2).trans hX.2.1, hX.2.2⟩
  obtain ⟨X₀, hX₀, hlX'⟩ := ((hA'.links σ).2 (hι'.isNarrow hK')).2 X hX'
  obtain ⟨-, rfl⟩ := (hι'.isSpanning_iff hK').1 hX₀
  rw [link_rename] at hlX hlX'
  have hstart : ∀ {L : Set (Finset V)} {c : V → Finset V} {κ : Equiv.Perm V}, IsFiniteComplex L →
      IsStart P L c κ → IsStart P (Pachner.link L σ) (linkCarrier c σ) κ := by
    refine fun hL hc => ⟨hc.1, fun x hx => ?_⟩
    obtain ⟨hd, hm⟩ := hx
    obtain ⟨h1, h2⟩ := hc.2 x (hL.mem_of_subset hm subset_union_right)
    exact ⟨h1, by rw [linkCarrier, h2, sdiff_eq_self_of_disjoint hd.symm]⟩
  refine ⟨Pachner.link A X, linkCarrier car σ, linkCarrier car' σ, ι, ι', hstart hK hι,
    hstart hK' hι', hlX, hlX', fun x hx hor => ?_⟩
  have hxA : x ∈ vertexSet A := hXA.mem_of_subset hx.2 subset_union_right
  have key : ∀ c : V → Finset V, linkCarrier c σ x ⊆ P → c x ⊆ P := fun c hc y hy => by
    by_cases hyσ : y ∈ σ
    · exact hσP hyσ
    · exact hc (mem_sdiff.2 ⟨hy, hyσ⟩)
  simp only [linkCarrier, hagree x hxA (hor.imp (key car) (key car'))]

/-- A cone on a boundary has coneable links at the boundary. -/
theorem isConeable_link_coneOn {L : Set (Finset V)} (hLP : ∀ t ∈ L, t ⊆ P) {d : V} (hd : d ∉ P)
    {u : V} (hu : u ∈ P) : IsConeable P (Pachner.link (coneOn d L) {u}) := by
  have e : Pachner.link (coneOn d L) {u} = coneOn d (Pachner.link L {u}) := by
    ext t
    have hdu : d ≠ u := fun h => hd (h ▸ hu)
    rw [mem_coneOn, Pachner.mem_link, Pachner.mem_link, disjoint_singleton_left,
      disjoint_singleton_left, mem_coneOn, mem_erase,
      show ({u} ∪ t).erase d = {u} ∪ t.erase d by grind]
    exact and_congr_left' ⟨fun h hh => h hh.2, fun h hh => h ⟨hdu.symm, hh⟩⟩
  have hL : ∀ t ∈ Pachner.link L {u}, t ⊆ P := fun t ht =>
    subset_union_right.trans (hLP _ ht.2)
  refine ⟨d, hd, ?_⟩
  rw [e, boundaryPart_coneOn hL hd]
  exact RelChain.refl _ _

/-- The collars of two complexes with a common subdivision are joined, so the complexes are when
their links at the boundary are coneable. -/
theorem HaveCommonSubdivision.relChain_of_isConeable [Infinite V]
    (h : HaveCommonSubdivision P K K') (hK : IsFiniteComplex K) (hK' : IsFiniteComplex K')
    (hB : boundaryPart P K = boundaryPart P K')
    (hlink : ∀ u ∈ P, {u} ∈ K → IsConeable P (Pachner.link K {u}))
    (hlink' : ∀ u ∈ P, {u} ∈ K' → IsConeable P (Pachner.link K' {u})) :
    RelChain P K K' := by
  obtain ⟨A, car, car', ι, ι', hι, hι', hA, hA', hagree⟩ := h
  obtain ⟨r, hr⟩ := exists_injOn_nat P
  have hfin := isFiniteComplex_boundaryPart hK P
  have c1 := hA.relChain_staircase hfin r
  have c2 := hA'.relChain_staircase hfin r
  have hAfin : IsFiniteComplex A := hA.isFiniteComplex (hK.rename ι)
  rw [staircase_congr hAfin (fun b hb => hb.2) hagree] at c1
  refine (hι.relChain hK hr hlink).symm.trans (c1.trans (c2.symm.trans ?_))
  rw [hB]
  exact hι'.relChain hK' hr hlink'

/-- A complex with a common subdivision with a cone on its boundary is coneable. -/
theorem HaveCommonSubdivision.isConeable [Infinite V] {d : V} (hd : d ∉ P)
    (hK : IsFiniteComplex K)
    (h : HaveCommonSubdivision P K (coneOn d (boundaryPart P K))) : IsConeable P K := by
  obtain ⟨n, hn⟩ : ∃ n, (vertexSet K).ncard = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing K with
  | _ n ih =>
  subst hn
  have hL := isFiniteComplex_boundaryPart hK P
  have hC := isFiniteComplex_coneOn hL d
  have hLP : ∀ t ∈ boundaryPart P K, t ⊆ P := fun t ht => ht.2
  refine ⟨d, hd, (h.relChain_of_isConeable hK hC (boundaryPart_coneOn hLP hd).symm
    (fun u hu huK => ?_) fun u hu _ => isConeable_link_coneOn hLP hd hu).symm⟩
  have huP : {u} ⊆ P := singleton_subset_iff.2 hu
  have huC : {u} ∈ coneOn d (boundaryPart P K) := by
    rw [mem_coneOn, erase_eq_of_notMem fun h => hd (by rw [mem_singleton.1 h]; exact hu)]
    exact ⟨huK, huP⟩
  refine ih _ ?_ (hK.link huK) ?_ rfl
  · refine Set.ncard_lt_ncard ⟨fun x hx => hK.mem_of_subset hx.2 subset_union_right, fun hs => ?_⟩
      hK.finite_vertexSet
    exact disjoint_singleton_left.1 (hs huK).1 (mem_singleton_self u)
  have hl := h.link hK hC huK huP
  have e : Pachner.link (coneOn d (boundaryPart P K)) {u} =
      coneOn d (boundaryPart P (Pachner.link K {u})) := by
    ext t
    have hdu : d ≠ u := fun h => hd (h ▸ hu)
    rw [mem_coneOn, Pachner.mem_link, mem_boundaryPart, Pachner.mem_link, disjoint_singleton_left,
      disjoint_singleton_left, mem_coneOn, mem_boundaryPart, mem_erase,
      show ({u} ∪ t).erase d = {u} ∪ t.erase d by grind, union_subset_iff]
    simp [huP, Ne.symm hdu, and_assoc]
  rwa [e] at hl

/-- Complexes with the same faces in `P` and a common subdivision over `P`, the links at whose
boundary vertices have common subdivisions with cones, are joined relative to `P`. -/
theorem HaveCommonSubdivision.relChain [Infinite V] (h : HaveCommonSubdivision P K K')
    (hK : IsFiniteComplex K) (hK' : IsFiniteComplex K')
    (hB : boundaryPart P K = boundaryPart P K')
    (hlink : ∀ u ∈ P, {u} ∈ K → ∃ d, d ∉ P ∧ HaveCommonSubdivision P (Pachner.link K {u})
      (coneOn d (boundaryPart P (Pachner.link K {u}))))
    (hlink' : ∀ u ∈ P, {u} ∈ K' → ∃ d, d ∉ P ∧ HaveCommonSubdivision P (Pachner.link K' {u})
      (coneOn d (boundaryPart P (Pachner.link K' {u})))) :
    RelChain P K K' :=
  h.relChain_of_isConeable hK hK' hB
    (fun u hu huK => let ⟨_, hd, hc⟩ := hlink u hu huK; hc.isConeable hd (hK.link huK))
    fun u hu huK => let ⟨_, hd, hc⟩ := hlink' u hu huK; hc.isConeable hd (hK'.link huK)

end DefectTQFT
