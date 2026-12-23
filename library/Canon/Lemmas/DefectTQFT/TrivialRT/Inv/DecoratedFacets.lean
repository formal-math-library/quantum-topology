/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Bord.ModelFacets
import Canon.Lemmas.DefectTQFT.Bord.Frontier

/-!
# Decorated bordisms have the cofaces of manifolds with boundary

In a decorated bordism a simplex of codimension one in its stratum has one coface if it lies in
one of the ends and otherwise two, with opposite signs.

## Main results

* `DefectTQFT.Prebordism.IsDecorated.hasFacets`.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c}

/-- A marking carries the weights of a marked simplex to its vertices. -/
theorem markPoint_apply_of_injOn {h : ℕ → ℕ} {s : Finset ℕ} (hh : Set.InjOn h s) (w : ℕ → ℝ)
    {v : ℕ} (hv : v ∈ s) : markPoint h s w (h v) = w v := by
  rw [markPoint, show s.filter (h · = h v) = {v} from ?_, sum_singleton]
  ext u
  simp only [mem_filter, mem_singleton]
  exact ⟨fun ⟨hu, e⟩ => hh hu hv e, fun e => ⟨e ▸ hv, e ▸ rfl⟩⟩

/-- A marking puts no weight outside the marked simplex. -/
theorem markPoint_apply_of_notMem {h : ℕ → ℕ} {s : Finset ℕ} (w : ℕ → ℝ) {p : ℕ}
    (hp : p ∉ s.image h) : markPoint h s w p = 0 :=
  sum_eq_zero fun _ hv =>
    (hp (mem_image.2 ⟨_, (mem_filter.1 hv).1, (mem_filter.1 hv).2⟩)).elim

/-- A point over a marked simplex has positive weights there. -/
theorem exists_markPoint_eq {h : ℕ → ℕ} {s : Finset ℕ} (hh : Set.InjOn h s) (a : P.Space)
    (ha : P.support a.1 = s.image h) :
    ∃ w : ℕ → ℝ, (∀ v, 0 ≤ w v) ∧ (∀ v ∈ s, 0 < w v) ∧ ∑ v ∈ s, w v = 1 ∧
      a.1 = markPoint h s w := by
  refine ⟨fun v => a.1 (h v), fun v => a.2.1 _, fun v hv => (a.2.1 _).lt_of_ne'
    ((P.ne_zero_iff_mem_support a _).2 (ha ▸ mem_image_of_mem h hv)), ?_, funext fun p => ?_⟩
  · rw [← sum_image hh]
    exact sum_eq_one P a (ha ▸ filter_subset _ _) ha.le
  · by_cases hp : p ∈ s.image h
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hp
      rw [markPoint_apply_of_injOn hh _ hv]
    · rw [markPoint_apply_of_notMem _ hp, eq_zero_of_support_subset a ha.le hp]

/-- The simplex of a marked point with positive weights. -/
theorem support_eq_image_of_markPoint {h : ℕ → ℕ} {s : Finset ℕ} (hh : Set.InjOn h s) (a : P.Space)
    {w : ℕ → ℝ} (hw : ∀ v ∈ s, 0 < w v) (ha : a.1 = markPoint h s w) :
    P.support a.1 = s.image h := by
  ext p
  rw [← P.ne_zero_iff_mem_support, ha]
  refine ⟨fun hp => by_contra fun hp' => hp (markPoint_apply_of_notMem w hp'), fun hp => ?_⟩
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hp
  rw [markPoint_apply_of_injOn hh w hv]
  exact (hw v hv).ne'

/-- An isomorphism that is the identity on marked simplices takes the points over such a simplex
to points over it. -/
theorem Iso.Fixes.support_iff {e : Iso P Q} {B : Set (Finset ℕ)} {f g : ℕ → ℕ}
    (he : e.Fixes B f g) {s : Finset ℕ} (hs : s ∈ B) (hf : Set.InjOn f s) (hg : Set.InjOn g s)
    (a : P.Space) :
    P.support a.1 = s.image f ↔ Q.support (e.toHomeomorph a).1 = s.image g := by
  constructor <;> intro ha
  · obtain ⟨w, hw0, hw, hw1, haw⟩ := exists_markPoint_eq hf a ha
    obtain ⟨x, hx, hex⟩ := he s hs w hw0 hw1
    rw [Subtype.ext (hx.trans haw.symm)] at hex
    exact support_eq_image_of_markPoint hg _ hw hex
  · obtain ⟨w, hw0, hw, hw1, haw⟩ := exists_markPoint_eq hg _ ha
    obtain ⟨x, hx, hex⟩ := he s hs w hw0 hw1
    rw [e.toHomeomorph.injective (Subtype.ext (hex.trans haw.symm))] at hx
    exact support_eq_image_of_markPoint hf _ hw hx

end StratifiedComplex

open StratifiedComplex

variable {n : ℕ} {D : DefectData.{u} n} {M N : DefectObj D}

namespace Prebordism

/-- At a vertex of an end a simplex of codimension one lies in the end, and has one coface, or
has two. -/
theorem hasCofaces_at_end {K : StratifiedComplex D.Label 0} {m : ℕ → ℕ} {κ : ℤˣ}
    (hm : Set.InjOn m M.complex.vertices)
    (hlab : ∀ s ∈ M.complex.faces, K.label (s.image m) = M.complex.label s) {v : ℕ}
    (hv : v ∈ M.complex.vertices)
    (hcone : EquivalentRel (M.complex.link v).faces (K.link (m v), m)
      (M.complex.endCone v κ, (· + 1)))
    {f : Finset ℕ} {y : Σ i, D.Label i} (hf : K.label f = some y) (hfc : f.card = y.1)
    (hvf : m v ∈ f) :
    (∃ s ∈ M.complex.faces, s.image m = f) ∧ K.HasOneCoface f ∨
      (∀ s ∈ M.complex.faces, s.image m ≠ f) ∧ K.HasTwoCofaces f := by
  obtain ⟨e, he⟩ := hcone
  dsimp only at e he
  have hinj : ∀ {s : Finset ℕ}, s ∈ M.complex.faces → Set.InjOn m s := fun hs =>
    hm.mono fun _ hu => mem_vertices_of_mem hs hu
  by_cases hne : (f.erase (m v)).Nonempty
  swap
  · obtain rfl : f = {m v} := ((erase_eq_empty_iff _ _).1
      (not_nonempty_iff_eq_empty.1 hne)).resolve_left (ne_empty_of_mem hvf)
    have hMv : M.complex.label {v} = some y := by
      rw [← hlab {v} hv, image_singleton, hf]
    rw [card_singleton] at hfc
    exact .inl ⟨⟨{v}, hv, image_singleton m v⟩, HasOnePoint.hasOneCoface hf
      ((hasOnePoint_endCone hMv (by omega)).of_iso e (by omega))⟩
  set u := f.erase (m v) with hu
  have hlu : (K.link (m v)).label u = some y := by
    have hmem : u ∈ (K.link (m v)).faces := mem_faces_link.2 ⟨notMem_erase _ _, hne,
      by rw [hu, insert_erase hvf, mem_faces, hf]; rfl⟩
    rw [label_link_of_mem hmem, hu, insert_erase hvf, hf]
  have hcard := card_erase_add_one hvf
  rw [← hu] at hcard
  have hlink := sameCofaces_link hf hvf (by omega) hne
  obtain ⟨a, ha, hat⟩ := e.exists_cofaces hlu (by omega)
  set t := (M.complex.endCone v κ).support (e.toHomeomorph a).1
  have hlt : (M.complex.endCone v κ).label t = some y := by
    have h := e.labelAt_eq a
    rw [labelAt, labelAt, ha, hlu] at h
    exact h
  have hins : insert (m v) u = f := insert_erase hvf
  -- simplices of the end do not go to the apex
  have himage : ∀ s ∈ M.complex.faces, s.image m = f → 0 ∉ t ∧ t.card = u.card := by
    intro s hs hsf
    obtain ⟨w, hws, hwv⟩ := mem_image.1 (hsf.symm ▸ hvf : m v ∈ s.image m)
    obtain rfl := hm (mem_vertices_of_mem hs hws) hv hwv
    have huw : (s.erase w).image m = u := by
      rw [hu, ← hsf]
      ext p
      simp only [mem_image, mem_erase]
      exact ⟨fun ⟨q, ⟨hqw, hq⟩, hp⟩ => ⟨fun h => hqw (hinj hs hq hws (hp.trans h)), q, hq, hp⟩,
        fun ⟨hpv, q, hq, hp⟩ => ⟨q, ⟨fun h => hpv (by rw [← hp, h]), hq⟩, hp⟩⟩
    have hmem : s.erase w ∈ (M.complex.link w).faces := mem_faces_link.2 ⟨notMem_erase _ _,
      image_nonempty.1 (huw.symm ▸ hne), by rwa [insert_erase hws]⟩
    have hfi := (hinj hs).mono (coe_subset.2 (erase_subset w s))
    have ht : t = (s.erase w).image (· + 1) :=
      (he.support_iff hmem hfi (fun p _ q _ h => Nat.succ_injective h) a).1 (ha.trans huw.symm)
    refine ⟨by simp [ht], ?_⟩
    rw [ht, card_image_of_injective _ Nat.succ_injective, ← huw, card_image_of_injOn hfi]
  rcases hat with ⟨⟨z, hz, htop⟩, h⟩ | ⟨htu, h⟩
  · refine .inr ⟨fun s hs hsf => ?_, hlink.hasTwoCofaces h⟩
    obtain rfl : y = z := Option.some_inj.1 (hlt.symm.trans hz)
    have := (himage s hs hsf).2
    omega
  · by_cases h0 : 0 ∈ t
    · exact .inr ⟨fun s hs hsf => (himage s hs hsf).1 h0, hlink.hasTwoCofaces (h.hasTwoCofaces
        (hasTwoCofaces_endCone (isClosedFacets_of_isModelledAt D.exists_isDefectSphere M.complex
          M.isModelled) hlt (by omega) h0))⟩
    · refine .inl ⟨?_, hlink.hasOneCoface (h.hasOneCoface (hasOneCoface_endCone hlt (by omega) h0))⟩
      obtain ⟨ht0, hvt, hlM, -⟩ := label_endCone_eq hlt
      rw [erase_eq_of_notMem h0] at hvt hlM
      have hfs : insert v (t.image (· - 1)) ∈ M.complex.faces := by rw [mem_faces, hlM]; rfl
      have hmem : t.image (· - 1) ∈ (M.complex.link v).faces :=
        mem_faces_link.2 ⟨hvt, (nonempty_iff_ne_empty.2 ht0).image _, hfs⟩
      have ht : t = (t.image (· - 1)).image (· + 1) := by
        rw [image_image]
        conv_lhs => rw [← image_id (s := t)]
        refine image_congr fun w hw => ?_
        have : w ≠ 0 := fun e => h0 (e ▸ hw)
        simp only [id, Function.comp_apply]
        omega
      have hut : u = (t.image (· - 1)).image m := ha.symm.trans ((he.support_iff hmem
        ((hinj hfs).mono (coe_subset.2 (subset_insert _ _)))
        (fun p _ q _ h => Nat.succ_injective h) a).2 ht)
      exact ⟨_, hfs, by rw [image_insert, ← hut, hins]⟩

/-- Decorated bordisms have the facets of manifolds with their ends. -/
theorem IsDecorated.hasFacets {W : Prebordism M N} (hW : W.IsDecorated) :
    W.complex.HasFacets
      ((·.image W.inMap) '' M.complex.faces ∪ (·.image W.outMap) '' N.complex.faces) := by
  have hsub : ∀ {M : DefectObj D} {m : ℕ → ℕ},
      (∀ s ∈ M.complex.faces, W.complex.label (s.image m) = M.complex.label s) →
      ∀ s ∈ M.complex.faces, s.image m ∈ W.complex.faces := fun h s hs => by
    rw [mem_faces, h s hs]
    exact hs
  refine ⟨DefectBordism.frontier ⟨W.complex, W.inMap, W.outMap, hW.injOn_in, hW.injOn_out,
    hW.label_in, hW.label_out, hW.disjoint_ends, hW.isModelled, hW.cone_in, hW.cone_out⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    exacts [hsub hW.label_in s hs, hsub hW.label_out s hs]
  · rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) t ht htne <;>
      obtain ⟨t', ht', rfl⟩ := subset_image_iff.1 ht
    exacts [.inl ⟨t', M.complex.isSome_of_subset hs ht' (image_nonempty.1 htne), rfl⟩,
      .inr ⟨t', N.complex.isSome_of_subset hs ht' (image_nonempty.1 htne), rfl⟩]
  · rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) x hx
    · rw [hW.label_in s hs] at hx
      show (s.image W.inMap).card ≤ _
      have := M.complex.card_le hx
      have := card_image_le (f := W.inMap) (s := s)
      omega
    · rw [hW.label_out s hs] at hx
      show (s.image W.outMap).card ≤ _
      have := N.complex.card_le hx
      have := card_image_le (f := W.outMap) (s := s)
      omega
  · rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) x hx hc
    · obtain ⟨v, hv⟩ := nonempty_of_mem_faces hs
      exact ((hasCofaces_at_end hW.injOn_in hW.label_in (mem_vertices_of_mem hs hv)
        (hW.cone_in v (mem_vertices_of_mem hs hv)) hx hc (mem_image_of_mem _ hv)).resolve_right
          fun h => h.1 s hs rfl).2
    · obtain ⟨v, hv⟩ := nonempty_of_mem_faces hs
      exact ((hasCofaces_at_end hW.injOn_out hW.label_out (mem_vertices_of_mem hs hv)
        (hW.cone_out v (mem_vertices_of_mem hs hv)) hx hc (mem_image_of_mem _ hv)).resolve_right
          fun h => h.1 s hs rfl).2
  · intro f hfE x hx hc
    have hff : f ∈ W.complex.faces := mem_faces.2 (by rw [hx]; rfl)
    obtain ⟨p, hp⟩ := nonempty_of_mem_faces hff
    by_cases hin : p ∈ W.inMap '' M.complex.vertices
    · obtain ⟨v, hv, rfl⟩ := hin
      exact ((hasCofaces_at_end hW.injOn_in hW.label_in hv (hW.cone_in v hv) hx hc hp).resolve_left
        fun h => hfE (.inl h.1)).2
    by_cases hout : p ∈ W.outMap '' N.complex.vertices
    · obtain ⟨v, hv, rfl⟩ := hout
      exact ((hasCofaces_at_end hW.injOn_out hW.label_out hv
          (hW.cone_out v hv) hx hc hp).resolve_left
        fun h => hfE (.inr h.1)).2
    refine hasTwoCofaces_of_isModelledAt (fun i w ε _ S hS => ?_)
      (hW.isModelled p (mem_vertices_of_mem hff hp) hin hout) hx (by omega) hp
    obtain ⟨S', hS', hmod, -⟩ := D.exists_isDefectSphere i w ε
    obtain ⟨e⟩ := class_mk_eq_mk_iff.1 (hS.trans hS'.symm)
    exact (isClosedFacets_of_isModelledAt D.exists_isDefectSphere S' hmod).of_iso e

end Prebordism

end DefectTQFT

end
