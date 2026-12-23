/-
Removing an inner end vertex of a thin collar.
-/
import Canon.Lemmas.DefectTQFT.Bord.Bisect
import Canon.Lemmas.DefectTQFT.Bord.SphereCone
import Canon.Lemmas.DefectTQFT.Bord.Relabel
import Canon.Lemmas.DefectTQFT.Bord.Suspension

/-!
# Contraction of a double cone

Let `D` be isomorphic, relative to the link of a vertex `v` of `M`, to an end cone on that link,
and let `E` be the opposite end cone with apex `u`.  The cone on `D ∪ E` with apex `x` is
isomorphic to the cone on `D` with apex `u`, by an isomorphism fixing `D ∪ E`.

* `DefectTQFT.StratifiedComplex.apexMap u o`: the renaming of an end cone with apex `u` and base
  marked by `o`.
* `DefectTQFT.StratifiedComplex.exists_iso_contract`: the contraction.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

/-- The sign of moving one vertex to a new name, the others keeping theirs. -/
theorem relabelSign_update {x b : ℕ} {s : Finset ℕ} (hx : x ∉ s) (hb : b ∉ s) :
    relabelSign (Function.update id x b) (insert x s) = shuffleSign s {x} * shuffleSign s {b} := by
  have hid : ∀ p ∈ s, Function.update id x b p = p := fun p hp =>
    Function.update_of_ne (fun h => hx (by rw [← h]; exact hp)) _ _
  have hinj : Set.InjOn (Function.update id x b) (insert x s : Finset ℕ) := by
    intro p hp q hq h
    by_cases hpx : p = x <;> by_cases hqx : q = x
    · exact hpx.trans hqx.symm
    · have hqs := (mem_insert.1 (mem_coe.1 hq)).resolve_left hqx
      rw [hpx, Function.update_self, hid q hqs] at h
      exact absurd (h ▸ hqs) hb
    · have hps := (mem_insert.1 (mem_coe.1 hp)).resolve_left hpx
      rw [hqx, Function.update_self, hid p hps] at h
      exact absurd (h ▸ hps) hb
    · rwa [hid p ((mem_insert.1 (mem_coe.1 hp)).resolve_left hpx),
        hid q ((mem_insert.1 (mem_coe.1 hq)).resolve_left hqx)] at h
  have h := relabelSign_insert hx hinj
  rw [Function.update_self, (image_congr hid).trans image_id,
    show relabelSign (Function.update id x b) s = 1 by
      rw [relabelSign, filter_eq_empty_iff.2 fun q hq hlt => ?_]
      · simp
      · obtain ⟨h1, h2⟩ := mem_product.1 hq
        rw [hid _ h1, hid _ h2] at hlt
        omega, mul_one] at h
  rw [← h, mul_assoc, Int.units_mul_self, mul_one]

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

/-- The renaming of an end cone with apex `u` whose base is marked by `o`. -/
def apexMap (u : ℕ) (o : ℕ → ℕ) (p : ℕ) : ℕ := if p = 0 then u else o (p - 1)

theorem apexMap_zero (u : ℕ) (o : ℕ → ℕ) : apexMap u o 0 = u := rfl

theorem apexMap_succ (u : ℕ) (o : ℕ → ℕ) (p : ℕ) : apexMap u o (p + 1) = o p := by
  simp [apexMap]

variable {M : StratifiedComplex L (c + 1)} {v : ℕ} {κ : ℤˣ} {o : ℕ → ℕ} {b : ℕ}

/-- The simplices below an end cone at `v`: those of the link of `v`, or none. -/
def coneBase (M : StratifiedComplex L (c + 1)) (v : ℕ) : Set (Finset ℕ) :=
  {t | v ∉ t ∧ insert v t ∈ M.faces}

theorem empty_mem_coneBase (hv : v ∈ M.vertices) : ∅ ∈ coneBase M v :=
  ⟨notMem_empty v, hv⟩

theorem mem_vertices_link_of_mem_coneBase {t : Finset ℕ} (ht : t ∈ coneBase M v) {p : ℕ}
    (hp : p ∈ t) : p ∈ (M.link v).vertices :=
  mem_faces_link.2 ⟨fun h => ht.1 (mem_singleton.1 h ▸ hp), singleton_nonempty p,
    M.isSome_of_subset ht.2 (insert_subset_insert v (singleton_subset_iff.2 hp))
      (insert_nonempty v _)⟩

theorem mem_faces_endCone {σ : Finset ℕ} : σ ∈ (M.endCone v κ).faces ↔
    σ.Nonempty ∧ (σ.erase 0).image (· - 1) ∈ coneBase M v := by
  show (if σ = ∅ ∨ v ∈ (σ.erase 0).image (· - 1) then none
    else M.label (insert v ((σ.erase 0).image (· - 1)))).isSome ↔ _
  split_ifs with h
  · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact fun ⟨h1, h2, _⟩ => h.elim h1.ne_empty h2
  · obtain ⟨h1, h2⟩ := not_or.1 h
    exact ⟨fun hs => ⟨nonempty_iff_ne_empty.2 h1, h2, hs⟩, fun hs => hs.2.2⟩

theorem label_endCone {σ : Finset ℕ} (h : σ ∈ (M.endCone v κ).faces) :
    (M.endCone v κ).label σ = M.label (insert v ((σ.erase 0).image (· - 1))) := by
  obtain ⟨hne, hvs, -⟩ := mem_faces_endCone.1 h
  exact if_neg (not_or.2 ⟨hne.ne_empty, hvs⟩)

theorem erase_zero_eq_image (σ : Finset ℕ) :
    σ.erase 0 = ((σ.erase 0).image (· - 1)).image (· + 1) := by
  rw [image_image]
  exact ((image_congr fun p hp => Nat.sub_add_cancel
    (Nat.pos_of_ne_zero (mem_erase.1 hp).1)).trans image_id).symm

section ApexCone

variable (ho : Set.InjOn o (M.link v).vertices) (hb : ∀ p ∈ (M.link v).vertices, o p ≠ b)
include ho hb

theorem injOn_apexMap : Set.InjOn (apexMap b o) (M.endCone v κ).vertices := by
  have key : ∀ p ∈ (M.endCone v κ).vertices, p ≠ 0 → p - 1 ∈ (M.link v).vertices :=
    fun p hp hp0 => mem_vertices_link_of_mem_coneBase (mem_faces_endCone.1 hp).2
      (mem_image.2 ⟨p, mem_erase.2 ⟨hp0, mem_singleton_self p⟩, rfl⟩)
  intro p hp q hq h
  simp only [apexMap] at h
  split_ifs at h with hp0 hq0 hq0
  · omega
  · exact absurd h.symm (hb _ (key q hq hq0))
  · exact absurd h (hb _ (key p hp hp0))
  · have := ho (key p hp hp0) (key q hq hq0) h
    omega

omit ho in
/-- The apex is not among the marked vertices. -/
theorem notMem_image_coneBase {t : Finset ℕ} (ht : t ∈ coneBase M v) : b ∉ t.image o := fun h => by
  obtain ⟨p, hp, hpb⟩ := mem_image.1 h
  exact hb p (mem_vertices_link_of_mem_coneBase ht hp) hpb

/-- The simplices of an end cone with apex `b`. -/
theorem mem_faces_apexCone {σ : Finset ℕ} : σ ∈ ((M.endCone v κ).map (apexMap b o)).faces ↔
    σ.Nonempty ∧ ∃ t ∈ coneBase M v, σ.erase b = t.image o := by
  have himg : ∀ t : Finset ℕ, (t.image (· + 1)).image (apexMap b o) = t.image o := fun t => by
    rw [image_image]
    exact image_congr fun p _ => apexMap_succ b o p
  rw [mem_faces_map (injOn_apexMap ho hb)]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨hne, ht⟩ := mem_faces_endCone.1 hs
    refine ⟨hne.image _, _, ht, ?_⟩
    rw [← himg, ← erase_zero_eq_image]
    by_cases h0 : 0 ∈ s
    · have hbn : b ∉ (s.erase 0).image (apexMap b o) := by
        rw [erase_zero_eq_image, himg]
        exact notMem_image_coneBase hb ht
      conv_lhs => rw [← insert_erase h0, image_insert, apexMap_zero, erase_insert hbn]
    · rw [erase_eq_of_notMem h0, erase_eq_of_notMem]
      rw [← erase_eq_of_notMem h0, erase_zero_eq_image, himg]
      exact notMem_image_coneBase hb ht
  · rintro ⟨hne, t, ht, hσ⟩
    have h0 : 0 ∉ t.image (· + 1) := by simp
    have hproj : ((insert 0 (t.image (· + 1))).erase 0).image (· - 1) = t := by
      rw [erase_insert h0, image_image]
      exact (image_congr fun p _ => Nat.add_sub_cancel p 1).trans image_id
    by_cases hbσ : b ∈ σ
    · refine ⟨insert 0 (t.image (· + 1)),
        mem_faces_endCone.2 ⟨insert_nonempty _ _, hproj.symm ▸ ht⟩, ?_⟩
      rw [image_insert, himg, apexMap_zero, ← hσ, insert_erase hbσ]
    · rw [erase_eq_of_notMem hbσ] at hσ
      refine ⟨t.image (· + 1), mem_faces_endCone.2 ⟨?_, ?_⟩, (himg t).trans hσ.symm⟩
      · exact (image_nonempty.1 (hσ ▸ hne)).image _
      · rw [← hproj, erase_insert h0] at ht
        rwa [erase_eq_of_notMem h0]

theorem label_apexCone {σ : Finset ℕ} (hσ : σ ∈ ((M.endCone v κ).map (apexMap b o)).faces)
    {t : Finset ℕ} (ht : t ∈ coneBase M v) (he : σ.erase b = t.image o) :
    ((M.endCone v κ).map (apexMap b o)).label σ = M.label (insert v t) := by
  obtain ⟨s, hs, rfl⟩ := exists_of_mem_faces_map hσ
  rw [label_map_image (injOn_apexMap ho hb) (subset_vertexFinset hs), label_endCone hs]
  obtain ⟨-, ht'⟩ := mem_faces_endCone.1 hs
  congr 2
  have h1 : (s.erase 0).image (apexMap b o) = ((s.erase 0).image (· - 1)).image o := by
    rw [image_image]
    exact image_congr fun p hp => by
      simp [apexMap, (mem_erase.1 hp).1]
  have h2 : (s.image (apexMap b o)).erase b = (s.erase 0).image (apexMap b o) := by
    have hbn : b ∉ (s.erase 0).image (apexMap b o) := h1 ▸ notMem_image_coneBase hb ht'
    by_cases h0 : 0 ∈ s
    · conv_lhs => rw [← insert_erase h0, image_insert, apexMap_zero, erase_insert hbn]
    · rw [erase_eq_of_notMem h0] at hbn ⊢
      rw [erase_eq_of_notMem hbn]
  rw [h2, h1] at he
  refine subset_antisymm (fun p hp => ?_) fun p hp => ?_
  · obtain ⟨q, hq, hqp⟩ := mem_image.1 (he ▸ mem_image_of_mem o hp)
    rwa [← ho (mem_vertices_link_of_mem_coneBase ht hq)
      (mem_vertices_link_of_mem_coneBase ht' hp) hqp]
  · obtain ⟨q, hq, hqp⟩ := mem_image.1 (he.symm ▸ mem_image_of_mem o hp)
    rwa [← ho (mem_vertices_link_of_mem_coneBase ht' hq)
      (mem_vertices_link_of_mem_coneBase ht hp) hqp]

/-- A top simplex of an end cone with apex `b` holds `b`. -/
theorem mem_of_isTop_apexCone (hv : v ∈ M.vertices) {σ : Finset ℕ}
    (hσ : ((M.endCone v κ).map (apexMap b o)).IsTop σ) : b ∈ σ := by
  obtain ⟨s, hs, -, rfl, -, -⟩ := exists_of_isTop_map (injOn_apexMap ho hb) hσ
  exact mem_image.2 ⟨0, (isConeAt_endCone M hv κ).mem_of_isTop hs, rfl⟩

/-- The sign of a top simplex of an end cone with apex `b`. -/
theorem orient_apexCone (hv : v ∈ M.vertices) {σ : Finset ℕ}
    (hσ : ((M.endCone v κ).map (apexMap b o)).IsTop σ) {t : Finset ℕ} (ht : t ∈ coneBase M v)
    (he : σ.erase b = t.image o) :
    ((M.endCone v κ).map (apexMap b o)).orient σ =
      κ * (M.orient (insert v t) * shuffleSign t {v} * relabelSign o t) *
        shuffleSign (t.image o) {b} := by
  have hinj := injOn_apexMap (κ := κ) ho hb
  obtain ⟨s, hs, -, rfl, -, hor⟩ := exists_of_isTop_map hinj hσ
  have h0 := (isConeAt_endCone M hv κ).mem_of_isTop hs
  obtain ⟨-, ht'⟩ := mem_faces_endCone.1 hs.mem_faces
  have h1 : (s.erase 0).image (apexMap b o) = ((s.erase 0).image (· - 1)).image o := by
    rw [image_image]
    exact image_congr fun p hp => by simp [apexMap, (mem_erase.1 hp).1]
  have heq : (s.erase 0).image (· - 1) = t := by
    rw [← insert_erase h0, image_insert, apexMap_zero, h1,
      erase_insert (notMem_image_coneBase hb ht')] at he
    refine subset_antisymm (fun p hp => ?_) fun p hp => ?_
    · obtain ⟨q, hq, hqp⟩ := mem_image.1 (he ▸ mem_image_of_mem o hp)
      rwa [← ho (mem_vertices_link_of_mem_coneBase ht hq)
        (mem_vertices_link_of_mem_coneBase ht' hp) hqp]
    · obtain ⟨q, hq, hqp⟩ := mem_image.1 (he.symm ▸ mem_image_of_mem o hp)
      rwa [← ho (mem_vertices_link_of_mem_coneBase ht' hq)
        (mem_vertices_link_of_mem_coneBase ht hp) hqp]
  have hcard : (s.erase 0).card = t.card := by
    rw [← heq, card_image_of_injOn]
    intro p hp q hq h
    have := (mem_erase.1 (mem_coe.1 hp)).1
    have := (mem_erase.1 (mem_coe.1 hq)).1
    simp only at h
    omega
  have ht1 : s.erase 0 = t.image (· + 1) := heq ▸ erase_zero_eq_image s
  have hrel : relabelSign (apexMap b o) s =
      (-1) ^ t.card * relabelSign o t * shuffleSign (t.image o) {b} := by
    have h := relabelSign_insert (f := apexMap b o) (notMem_erase 0 s)
      (by rw [insert_erase h0]; exact hinj.mono (coe_subset_vertices hs.mem_faces))
    rw [insert_erase h0, apexMap_zero, h1, heq] at h
    have hsh : shuffleSign (s.erase 0) {0} = (-1) ^ t.card := by
      rw [shuffleSign_singleton_right,
        filter_true_of_mem fun p hp => Nat.pos_of_ne_zero (mem_erase.1 hp).1, hcard]
    have hsucc : relabelSign (apexMap b o) (s.erase 0) = relabelSign o t := by
      have hI : Set.InjOn (apexMap b o) (t.image (· + 1) : Finset ℕ) := ht1 ▸
        hinj.mono ((coe_subset.2 (erase_subset _ _)).trans (coe_subset_vertices hs.mem_faces))
      have hcomp := relabelSign_comp (f := (· + 1)) (g := apexMap b o) (s := t)
        (fun a _ b _ h => by simpa using h) hI
      rw [show (apexMap b o ∘ fun p => p + 1) = o from funext (apexMap_succ b o),
        show relabelSign (fun p => p + 1) t = 1 by
          rw [relabelSign, filter_eq_empty_iff.2 fun p _ h => absurd h.2 (by omega)]; simp,
        one_mul] at hcomp
      rw [ht1, hcomp]
    rw [hsh, hsucc] at h
    rw [← h, mul_assoc, Int.units_mul_self, mul_one]
  obtain ⟨σ', hσ', hc⟩ := hs
  rw [hor, hrel]
  simp only [endCone, topOrient]
  rw [if_pos ⟨σ', hσ', hc⟩, heq, hcard]
  rcases Int.units_eq_one_or κ with rfl | rfl <;>
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ t.card) with h | h <;> rw [h] <;> simp [mul_assoc]

/-- An end cone with apex `b` meets a complex carrying the labels of the link, but not `b`, along
the link. -/
theorem meetAlong_apexCone {D : StratifiedComplex L (c + 1)} (hv : v ∈ M.vertices)
    (hbD : b ∉ D.vertices)
    (hlab : ∀ t ∈ (M.link v).faces, D.label (t.image o) = (M.link v).label t) :
    MeetAlong D ((M.endCone v κ).map (apexMap b o)) (M.link v).faces o := by
  have key : ∀ s ∈ D.faces, s ∈ ((M.endCone v κ).map (apexMap b o)).faces →
      ∃ t ∈ (M.link v).faces, t.image o = s ∧ Set.InjOn o t ∧
        ((M.endCone v κ).map (apexMap b o)).label s = (M.link v).label t := by
    intro s hsD hsE
    obtain ⟨hne, t, ht, he⟩ := (mem_faces_apexCone ho hb).1 hsE
    have hbs : b ∉ s := fun h => hbD (mem_vertices_of_mem hsD h)
    have hl := label_apexCone ho hb hsE ht he
    rw [erase_eq_of_notMem hbs] at he
    have htne : t.Nonempty := image_nonempty.1 (he ▸ hne)
    have htl : t ∈ (M.link v).faces := mem_faces_link.2 ⟨ht.1, htne, ht.2⟩
    exact ⟨t, htl, he.symm, ho.mono fun p hp => mem_vertices_link_of_mem_coneBase ht hp,
      hl.trans (label_link_of_mem htl).symm⟩
  refine ⟨fun s h1 h2 => ?_, fun s h1 h2 => ?_, fun s h1 h2 => ?_⟩
  · obtain ⟨t, ht, hts, hinj, -⟩ := key s h1 h2
    exact ⟨t, ht, hts, hinj⟩
  · obtain ⟨t, ht, hts, -, hl⟩ := key s h1 h2
    rw [hl, ← hts, hlab t ht]
  · exact absurd (mem_vertices_of_mem h1.mem_faces (mem_of_isTop_apexCone ho hb hv h2)) hbD

/-- The labels on the marked link of an end cone. -/
theorem label_apexCone_link {t : Finset ℕ} (ht : t ∈ (M.link v).faces) :
    ((M.endCone v κ).map (apexMap b o)).label (t.image o) = (M.link v).label t := by
  obtain ⟨hvt, hne, hins⟩ := mem_faces_link.1 ht
  have hbt := notMem_image_coneBase hb ⟨hvt, hins⟩
  have he : (t.image o).erase b = t.image o := erase_eq_of_notMem hbt
  rw [label_apexCone ho hb ((mem_faces_apexCone ho hb).2 ⟨hne.image o, t, ⟨hvt, hins⟩, he⟩)
    ⟨hvt, hins⟩ he, label_link_of_mem ht]

end ApexCone

/-- The cone on two opposite end cones with apexes `a` and `u` divides the edge between these in
the cone from `u` on the first. -/
theorem isBisection_coneOver (hv : v ∈ M.vertices) {a u x : ℕ}
    (ho : Set.InjOn o (M.link v).vertices) (ha : ∀ p ∈ (M.link v).vertices, o p ≠ a)
    (hu : ∀ p ∈ (M.link v).vertices, o p ≠ u) (hx : ∀ p ∈ (M.link v).vertices, o p ≠ x)
    (hau : a ≠ u) (hax : a ≠ x) (hux : u ≠ x) {ℓ : Σ i, L i} (hℓ : c ≤ ℓ.1)
    (hlab : M.label {v} = some ℓ) :
    IsBisection
      (coneOver (((M.endCone v κ).map (apexMap a o)).union
        ((M.endCone v (-κ)).map (apexMap u o))) x ℓ hℓ)
      (coneOver ((M.endCone v κ).map (apexMap a o)) u ℓ hℓ) a u x := by
  set C := (M.endCone v κ).map (apexMap a o)
  set E := (M.endCone v (-κ)).map (apexMap u o)
  set P := coneOver (C.union E) x ℓ hℓ
  set Q := coneOver C u ℓ hℓ
  have houtside : ∀ t ∈ coneBase M v, ∀ p ∈ t.image o, p ≠ a ∧ p ≠ u ∧ p ≠ x := fun t ht p hp => by
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
    have := mem_vertices_link_of_mem_coneBase ht hq
    exact ⟨ha q this, hu q this, hx q this⟩
  have hinjT : ∀ t ∈ coneBase M v, ∀ t' ∈ coneBase M v, t.image o = t'.image o → t = t' := by
    intro t ht t' ht' h
    refine subset_antisymm (fun p hp => ?_) fun p hp => ?_
    · obtain ⟨q, hq, hqp⟩ := mem_image.1 (h ▸ mem_image_of_mem o hp)
      rwa [← ho (mem_vertices_link_of_mem_coneBase ht' hq)
        (mem_vertices_link_of_mem_coneBase ht hp) hqp]
    · obtain ⟨q, hq, hqp⟩ := mem_image.1 (h.symm ▸ mem_image_of_mem o hp)
      rwa [← ho (mem_vertices_link_of_mem_coneBase ht hq)
        (mem_vertices_link_of_mem_coneBase ht' hp) hqp]
  -- the simplices and labels of the two cones in terms of the base simplex below
  have hC : ∀ {s t}, t ∈ coneBase M v → s ∈ C.faces → s.erase a = t.image o →
      C.label s = M.label (insert v t) := fun ht hs he => label_apexCone ho ha hs ht he
  have hE : ∀ {s t}, t ∈ coneBase M v → s ∈ E.faces → s.erase u = t.image o →
      E.label s = M.label (insert v t) := fun ht hs he => label_apexCone ho hu hs ht he
  have hPmem : ∀ s, s ∈ P.faces ↔ s.Nonempty ∧ ¬(a ∈ s ∧ u ∈ s) ∧
      ∃ t ∈ coneBase M v, ((s.erase x).erase a).erase u = t.image o := by
    intro s
    rw [mem_faces_coneOver, faces_union, Set.mem_union, mem_faces_apexCone ho ha,
      mem_faces_apexCone ho hu]
    constructor
    · rintro (rfl | ⟨hne, t, ht, he⟩ | ⟨hne, t, ht, he⟩)
      · refine ⟨singleton_nonempty x, fun h => hax (mem_singleton.1 h.1), ∅,
          empty_mem_coneBase hv, ?_⟩
        simp
      · have hus : u ∉ s := fun h =>
          (houtside t ht u (he ▸ mem_erase.2 ⟨Ne.symm hau, mem_erase.2 ⟨hux, h⟩⟩)).2.1 rfl
        refine ⟨hne.mono (erase_subset _ _), fun h => hus h.2, t, ht, ?_⟩
        rw [he, erase_eq_of_notMem fun h => (houtside t ht u h).2.1 rfl]
      · have has : a ∉ s := fun h =>
          (houtside t ht a (he ▸ mem_erase.2 ⟨hau, mem_erase.2 ⟨hax, h⟩⟩)).1 rfl
        refine ⟨hne.mono (erase_subset _ _), fun h => has h.1, t, ht, ?_⟩
        rw [erase_eq_of_notMem fun h => has (mem_of_mem_erase h), he]
    · rintro ⟨hne, hnot, t, ht, he⟩
      by_cases hsx : s = {x}
      · exact Or.inl hsx
      have hne' : (s.erase x).Nonempty := by
        by_contra h0
        exact hsx (eq_singleton_iff_nonempty_unique_mem.2 ⟨hne, fun p hp => by_contra fun hpx =>
          h0 ⟨p, mem_erase.2 ⟨hpx, hp⟩⟩⟩)
      by_cases hus : u ∈ s
      · have has : a ∉ s := fun h => hnot ⟨h, hus⟩
        rw [erase_eq_of_notMem fun h => has (mem_of_mem_erase h)] at he
        exact Or.inr (Or.inr ⟨hne', t, ht, he⟩)
      · rw [erase_eq_of_notMem fun h => hus (mem_of_mem_erase (mem_of_mem_erase h))] at he
        exact Or.inr (Or.inl ⟨hne', t, ht, he⟩)
  have hQmem : ∀ s, s ∈ Q.faces ↔ s.Nonempty ∧
      ∃ t ∈ coneBase M v, (s.erase u).erase a = t.image o := by
    intro s
    rw [mem_faces_coneOver, mem_faces_apexCone ho ha]
    constructor
    · rintro (rfl | ⟨hne, t, ht, he⟩)
      · exact ⟨singleton_nonempty u, ∅, empty_mem_coneBase hv, by simp⟩
      · exact ⟨hne.mono (erase_subset _ _), t, ht, he⟩
    · rintro ⟨hne, t, ht, he⟩
      by_cases hsu : s = {u}
      · exact Or.inl hsu
      · refine Or.inr ⟨?_, t, ht, he⟩
        by_contra h0
        exact hsu (eq_singleton_iff_nonempty_unique_mem.2 ⟨hne, fun p hp => by_contra fun hpu =>
          h0 ⟨p, mem_erase.2 ⟨hpu, hp⟩⟩⟩)
  have hPlab : ∀ s ∈ P.faces, ∀ t ∈ coneBase M v,
      ((s.erase x).erase a).erase u = t.image o → P.label s = M.label (insert v t) := by
    intro s hs t ht he
    obtain ⟨-, hnot, -⟩ := (hPmem s).1 hs
    rw [label_coneOver]
    split_ifs with hsx
    · subst hsx
      obtain rfl := hinjT t ht ∅ (empty_mem_coneBase hv) (by simpa using he.symm)
      simpa using hlab.symm
    · have hsK := (mem_faces_coneOver.1 hs).resolve_left hsx
      have h1 : ∀ {r : Finset ℕ}, r ∈ (C.union E).faces → r ∈ C.faces →
          (C.union E).label r = C.label r := fun _ h => Option.or_of_isSome h
      by_cases hus : u ∈ s
      · have has : a ∉ s := fun h => hnot ⟨h, hus⟩
        rw [erase_eq_of_notMem fun h => has (mem_of_mem_erase h)] at he
        have hrE : s.erase x ∈ E.faces := (mem_faces_apexCone ho hu).2
          ⟨nonempty_of_mem_faces hsK, t, ht, he⟩
        by_cases hrC : s.erase x ∈ C.faces
        · obtain ⟨-, t', ht', he'⟩ := (mem_faces_apexCone ho ha).1 hrC
          exact absurd rfl (houtside t' ht' u
            (he' ▸ mem_erase.2 ⟨Ne.symm hau, mem_erase.2 ⟨hux, hus⟩⟩)).2.1
        · show (C.label _).or (E.label _) = _
          rw [Option.not_isSome_iff_eq_none.1 hrC, Option.none_or, hE ht hrE he]
      · rw [erase_eq_of_notMem fun h => hus (mem_of_mem_erase (mem_of_mem_erase h))] at he
        have hrC : s.erase x ∈ C.faces := (mem_faces_apexCone ho ha).2
          ⟨nonempty_of_mem_faces hsK, t, ht, he⟩
        rw [h1 hsK hrC, hC ht hrC he]
  have hQlab : ∀ s ∈ Q.faces, ∀ t ∈ coneBase M v,
      (s.erase u).erase a = t.image o → Q.label s = M.label (insert v t) := by
    intro s hs t ht he
    rw [label_coneOver]
    split_ifs with hsu
    · subst hsu
      obtain rfl := hinjT t ht ∅ (empty_mem_coneBase hv) (by simpa using he.symm)
      simpa using hlab.symm
    · exact hC ht ((mem_faces_coneOver.1 hs).resolve_left hsu) he
  have hcore : ∀ s : Finset ℕ, x ∉ s → ((s.erase x).erase a).erase u = (s.erase u).erase a :=
    fun s h => by rw [erase_eq_of_notMem h, erase_right_comm]
  have hpull : ∀ s : Finset ℕ, ((insert a (insert u (s.erase x))).erase u).erase a =
      ((s.erase x).erase a).erase u := fun s => by
    ext p
    simp only [mem_erase, mem_insert]
    tauto
  refine ⟨hau, hax, hux, fun hxQ => ?_, (hQmem _).2 ⟨insert_nonempty _ _, ∅, empty_mem_coneBase hv,
      by simp [erase_insert_of_ne hau]⟩, fun s => ?_, fun s hs hxs => ?_, fun s hs hxs => ?_,
    fun s hs hxs => ?_, fun s hs hxs has => ?_, fun s hs hxs hus => ?_⟩
  · obtain ⟨-, t, ht, he⟩ := (hQmem {x}).1 hxQ
    have : x ∈ t.image o := he ▸ mem_erase.2 ⟨Ne.symm hax,
      mem_erase.2 ⟨Ne.symm hux, mem_singleton_self x⟩⟩
    exact (houtside t ht x this).2.2 rfl
  · rw [hPmem]
    constructor
    · rintro ⟨hne, hnot, t, ht, he⟩
      refine ⟨hnot, ?_⟩
      by_cases hxs : x ∈ s
      · exact Or.inr ⟨hxs, (hQmem _).2 ⟨insert_nonempty _ _, t, ht, (hpull s).trans he⟩⟩
      · exact Or.inl ⟨hxs, (hQmem _).2 ⟨hne, t, ht, (hcore s hxs).symm.trans he⟩⟩
    · rintro ⟨hnot, ⟨hxs, hs⟩ | ⟨hxs, hs⟩⟩ <;> obtain ⟨hne, t, ht, he⟩ := (hQmem _).1 hs
      · exact ⟨hne, hnot, t, ht, (hcore s hxs).trans he⟩
      · exact ⟨⟨x, hxs⟩, hnot, t, ht, (hpull s).symm.trans he⟩
  · obtain ⟨hne, -, t, ht, he⟩ := (hPmem s).1 hs
    rw [hPlab s hs t ht he, hQlab s ((hQmem s).2 ⟨hne, t, ht, (hcore s hxs).symm.trans he⟩) t ht
      ((hcore s hxs).symm.trans he)]
  · obtain ⟨hne, -, t, ht, he⟩ := (hPmem s).1 hs
    rw [hPlab s hs t ht he, hQlab _ ((hQmem _).2 ⟨insert_nonempty _ _, t, ht, (hpull s).trans he⟩)
      t ht ((hpull s).trans he)]
  · exact absurd ((isConeAt_coneOver _ x ℓ hℓ).mem_of_isTop hs) hxs
  · -- a top simplex at the side of `a`
    obtain ⟨-, hnot, t, ht, he⟩ := (hPmem s).1 hs.mem_faces
    have hus : u ∉ s := fun h => hnot ⟨has, h⟩
    rw [erase_eq_of_notMem fun h => hus (mem_of_mem_erase (mem_of_mem_erase h))] at he
    set r := s.erase x
    have har : a ∈ r := mem_erase.2 ⟨hax, has⟩
    have hsne : s ≠ {x} := fun h => hax (mem_singleton.1 (h ▸ has))
    have hsins : insert x r = s := insert_erase hxs
    have hxr : x ∉ r := notMem_erase x s
    have hur : u ∉ r := fun h => hus (mem_of_mem_erase h)
    have hrC : r ∈ C.faces := (mem_faces_apexCone ho ha).2 ⟨⟨a, har⟩, t, ht, he⟩
    have himg : s.image (Function.update id x u) = insert u r := by
      rw [← hsins, image_insert, Function.update_self]
      exact congrArg _ ((image_congr fun p hp => Function.update_of_ne
        (fun h : p = x => hxr (h ▸ mem_coe.1 hp)) _ _).trans image_id)
    obtain ⟨σ, hσ, hσc⟩ := hs
    have hlabr : C.label r = some σ := by
      rw [label_coneOver, if_neg hsne] at hσ
      exact (Option.or_of_isSome hrC).symm.trans hσ
    have hcard : r.card + 1 = s.card := card_erase_add_one hxs
    have hCT : C.IsTop r := ⟨σ, hlabr, by omega⟩
    have hne : insert u r ≠ {u} := fun h => hau (mem_singleton.1 (h ▸ mem_insert_of_mem har))
    have hQT : Q.IsTop (insert u r) := ⟨σ, by
      rw [label_coneOver, if_neg hne, erase_insert hur]; exact hlabr,
      by rw [card_insert_of_notMem hur]; omega⟩
    rw [orient_coneOver ⟨σ, hσ, hσc⟩ hsne, himg, orient_coneOver hQT hne, erase_insert hur,
      ← hsins, relabelSign_update hxr hur, hsins,
      show (C.union E).orient r = C.orient r from (Sub.union_left C E).orient_eq r hCT]
    calc C.orient r * shuffleSign r {x}
        = C.orient r * shuffleSign r {x} * (shuffleSign r {u} * shuffleSign r {u}) := by
          rw [Int.units_mul_self, mul_one]
      _ = _ := by ac_rfl
  · -- a top simplex at the side of `u`
    obtain ⟨-, hnot, t, ht, he⟩ := (hPmem s).1 hs.mem_faces
    have has : a ∉ s := fun h => hnot ⟨h, hus⟩
    rw [erase_eq_of_notMem fun h => has (mem_of_mem_erase h)] at he
    set r := s.erase x
    have hur : u ∈ r := mem_erase.2 ⟨hux, hus⟩
    have hsne : s ≠ {x} := fun h => hux (mem_singleton.1 (h ▸ hus))
    have hsins : insert x r = s := insert_erase hxs
    have hxr : x ∉ r := notMem_erase x s
    have har : a ∉ r := fun h => has (mem_of_mem_erase h)
    have hrins : insert u (t.image o) = r := he ▸ insert_erase hur
    have hut : u ∉ t.image o := fun h => (houtside t ht u h).2.1 rfl
    have hat : a ∉ t.image o := fun h => (houtside t ht a h).1 rfl
    have hrE : r ∈ E.faces := (mem_faces_apexCone ho hu).2 ⟨⟨u, hur⟩, t, ht, he⟩
    have hrC : r ∉ C.faces := fun h => by
      obtain ⟨-, t', ht', he'⟩ := (mem_faces_apexCone ho ha).1 h
      exact (houtside t' ht' u (he' ▸ mem_erase.2 ⟨Ne.symm hau, hur⟩)).2.1 rfl
    have himg : s.image (Function.update id x a) = insert a r := by
      rw [← hsins, image_insert, Function.update_self]
      exact congrArg _ ((image_congr fun p hp => Function.update_of_ne
        (fun h : p = x => hxr (h ▸ mem_coe.1 hp)) _ _).trans image_id)
    obtain ⟨σ, hσ, hσc⟩ := hs
    have hlabr : E.label r = some σ := by
      rw [label_coneOver, if_neg hsne] at hσ
      change (C.label r).or (E.label r) = some σ at hσ
      rwa [Option.not_isSome_iff_eq_none.1 hrC, Option.none_or] at hσ
    have hcard : r.card + 1 = s.card := card_erase_add_one hxs
    have hET : E.IsTop r := ⟨σ, hlabr, by omega⟩
    set r' := insert a (t.image o)
    have her' : r'.erase a = t.image o := erase_insert hat
    have hr'C : r' ∈ C.faces := (mem_faces_apexCone ho ha).2 ⟨insert_nonempty _ _, t, ht, her'⟩
    have hlabr' : C.label r' = some σ := by
      rw [hC ht hr'C her', ← hE ht hrE he]
      exact hlabr
    have hcard' : r'.card = r.card := by
      rw [← hrins, card_insert_of_notMem hat, card_insert_of_notMem hut]
    have hCT : C.IsTop r' := ⟨σ, hlabr', by omega⟩
    have hur' : u ∉ r' := fun h => (mem_insert.1 h).elim (fun h => hau h.symm) hut
    have hins : insert a r = insert u r' := by rw [← hrins]; exact Finset.insert_comm _ _ _
    have hne : insert u r' ≠ {u} := fun h => hau
      (mem_singleton.1 (h ▸ mem_insert_of_mem (mem_insert_self a _)))
    have hQT : Q.IsTop (insert u r') := ⟨σ, by
      rw [label_coneOver, if_neg hne, erase_insert hur']; exact hlabr',
      by rw [card_insert_of_notMem hur']; omega⟩
    rw [orient_coneOver ⟨σ, hσ, hσc⟩ hsne, himg, hins, orient_coneOver hQT hne, erase_insert hur',
      ← hsins, relabelSign_update hxr har, hsins,
      show (C.union E).orient r = E.orient r from if_neg hrC,
      orient_apexCone ho hu hv hET ht he, orient_apexCone ho ha hv hCT ht her']
    have hsplit : ∀ p q, p ∉ t.image o → shuffleSign (insert p (t.image o)) {q} =
        shuffleSign {p} {q} * shuffleSign (t.image o) {q} := fun p q hp => by
      rw [insert_eq, shuffleSign_union_left (disjoint_singleton_left.2 hp)]
    rw [show shuffleSign r' {u} = shuffleSign {a} {u} * shuffleSign (t.image o) {u} from
        hsplit a u hat,
      show shuffleSign r {a} = shuffleSign {u} {a} * shuffleSign (t.image o) {a} from
        hrins ▸ hsplit u a hut, shuffleSign_singleton_swap hau]
    generalize M.orient (insert v t) * shuffleSign t {v} * relabelSign o t = Z
    generalize shuffleSign (t.image o) {u} = A
    generalize shuffleSign (t.image o) {a} = B
    generalize shuffleSign r {x} = X
    generalize shuffleSign ({u} : Finset ℕ) {a} = S
    calc -κ * Z * A * X = -κ * Z * A * X * (B * B * (S * S)) := by
          rw [Int.units_mul_self, Int.units_mul_self, mul_one, mul_one]
      _ = _ := by simp only [neg_mul, mul_neg]; ac_rfl

/-- The cone on `D` and the opposite end cone with apex `u` is, relative to both, the cone from
`u` on `D`. -/
theorem exists_iso_contract {D : StratifiedComplex L (c + 1)} (hv : v ∈ M.vertices) {u x : ℕ}
    (ho : Set.InjOn o (M.link v).vertices) (hu : ∀ p ∈ (M.link v).vertices, o p ≠ u)
    (hx : ∀ p ∈ (M.link v).vertices, o p ≠ x) (hux : u ≠ x) (huD : u ∉ D.vertices)
    (hxD : x ∉ D.vertices) {ℓ : Σ i, L i} (hℓ : c ≤ ℓ.1) (hlab : M.label {v} = some ℓ)
    (hD : EquivalentRel (M.link v).faces (D, o) (M.endCone v κ, (· + 1))) :
    MeetAlong D ((M.endCone v (-κ)).map (apexMap u o)) (M.link v).faces o ∧
    ∃ e : Iso (coneOver (D.union ((M.endCone v (-κ)).map (apexMap u o))) x ℓ hℓ)
        (coneOver D u ℓ hℓ),
      e.Fixes (D.union ((M.endCone v (-κ)).map (apexMap u o))).faces id id := by
  classical
  set Y := (M.link v).faces
  set E := (M.endCone v (-κ)).map (apexMap u o)
  -- a fresh apex
  set a := (D.vertexFinset ∪ {u, x} ∪ (M.link v).vertexFinset.image o).sup id + 1
  have hfresh : ∀ p ∈ D.vertexFinset ∪ {u, x} ∪ (M.link v).vertexFinset.image o, p ≠ a :=
    fun p hp h => by
      have : p ≤ (D.vertexFinset ∪ {u, x} ∪ (M.link v).vertexFinset.image o).sup id :=
        le_sup (f := id) hp
      omega
  have ha : ∀ p ∈ (M.link v).vertices, o p ≠ a := fun p hp => hfresh _
    (mem_union_right _ (mem_image_of_mem o (mem_vertexFinset.2 hp)))
  have hau : a ≠ u := fun h => hfresh u (by simp) h.symm
  have hax : a ≠ x := fun h => hfresh x (by simp) h.symm
  have haD : a ∉ D.vertices := fun h => hfresh a
    (mem_union_left _ (mem_union_left _ (mem_vertexFinset.2 h))) rfl
  set C := (M.endCone v κ).map (apexMap a o)
  obtain ⟨h, hh⟩ : ∃ h : Iso D C, h.Fixes Y o o := by
    obtain ⟨e, he⟩ := hD
    have hex := exists_fixes_map e (Set.injOn_id _) (injOn_apexMap (κ := κ) ho ha)
    rw [map_id] at hex
    obtain ⟨e', he'⟩ := hex
    refine ⟨e', ?_⟩
    have := he' Y o (· + 1) he
    rwa [show apexMap a o ∘ (fun p => p + 1) = o from funext (apexMap_succ a o)] at this
  have hoT : ∀ t ∈ Y, Set.InjOn o t := fun t ht => ho.mono (coe_subset_vertices ht)
  have hdata := fun t (ht : t ∈ Y) => hh.image_data ht (nonempty_of_mem_faces ht) (hoT t ht)
  have hDlab : ∀ t ∈ Y, D.label (t.image o) = (M.link v).label t := fun t ht => by
    rw [← (hdata t ht).2.1]
    exact label_apexCone_link ho ha ht
  have hmeetD : MeetAlong D E Y o := meetAlong_apexCone ho hu hv huD hDlab
  have huC : u ∉ C.vertices := fun h => by
    obtain ⟨-, t, ht, he⟩ := (mem_faces_apexCone ho ha).1 h
    exact notMem_image_coneBase hu ht (he ▸ mem_erase.2 ⟨Ne.symm hau, mem_singleton_self u⟩)
  have hmeetC : MeetAlong C E Y o :=
    meetAlong_apexCone ho hu hv huC fun t ht => label_apexCone_link ho ha ht
  refine ⟨hmeetD, ?_⟩
  -- the iso of the links of `x`
  have hCs := Sub.union_left C E
  have hEC := Sub.union_right hmeetC.label_eq hmeetC.orient_eq
  have hDs := Sub.union_left D E
  have hED := Sub.union_right hmeetD.label_eq hmeetD.orient_eq
  have hcommon : ∀ {R : StratifiedComplex L (c + 1)}, MeetAlong R E Y o →
      ∀ (y : R.Space) (z : E.Space), y.1 = z.1 → ∃ t ∈ Y, R.support y.1 = t.image o := by
    intro R hR y z hyz
    have hsupp : R.support y.1 = E.support z.1 := by
      ext p
      rw [← ne_zero_iff_mem_support y, ← ne_zero_iff_mem_support z, hyz]
    obtain ⟨t, ht, hts, -⟩ := hR.exists_image _ y.2.2.2.1 (hsupp ▸ z.2.2.2.1)
    exact ⟨t, ht, hts.symm⟩
  have hfixed : ∀ {R S : StratifiedComplex L (c + 1)} (f : Iso R S), f.Fixes Y o o →
      ∀ y : R.Space, ∀ t ∈ Y, R.support y.1 ⊆ t.image o → (f.toHomeomorph y).1 = y.1 := by
    intro R S f hf y t ht hy
    obtain ⟨hyt, -, happ⟩ := hf.image_data ht (nonempty_of_mem_faces ht) (hoT t ht)
    rw [happ y hy]
    exact (eq_markPoint_of_support y hyt hy (hoT t ht)).1.symm
  obtain ⟨g, hg₁, hg₂⟩ := exists_iso_of_cover hDs hED hCs hEC h (Iso.refl E)
    (faces_union _ _).subset (faces_union _ _).subset
    (fun y z hyz => by
      obtain ⟨t, ht, hts⟩ := hcommon hmeetD y z hyz
      exact (hfixed h hh y t ht hts.le).trans hyz)
    (fun y z hyz => by
      obtain ⟨t, ht, hts⟩ := hcommon hmeetC y z hyz
      exact (hfixed h.symm hh.symm y t ht hts.le).trans hyz)
  have hxE : ∀ (R : StratifiedComplex L (c + 1)), x ∉ R.vertices → x ∉ (R.union E).vertices := by
    intro R hxR
    rw [vertices_union]
    rintro (h' | h')
    · exact hxR h'
    · obtain ⟨-, t, ht, he⟩ := (mem_faces_apexCone ho hu).1 h'
      exact notMem_image_coneBase hx ht (he ▸ mem_erase.2 ⟨Ne.symm hux, mem_singleton_self x⟩)
  have hxC : x ∉ C.vertices := fun h' => by
    obtain ⟨-, t, ht, he⟩ := (mem_faces_apexCone ho ha).1 h'
    exact notMem_image_coneBase hx ht (he ▸ mem_erase.2 ⟨Ne.symm hax, mem_singleton_self x⟩)
  obtain ⟨E₁, -, hE₁⟩ := exists_iso_coneOver g (hxE D hxD) (hxE C hxC) ℓ hℓ
  obtain ⟨E₂, hE₂⟩ := (isBisection_coneOver (κ := κ) hv ho ha hu hx hau hax hux hℓ hlab).exists_iso
  obtain ⟨E₃, hE₃top, hE₃⟩ := exists_iso_coneOver h huD huC ℓ hℓ
  refine ⟨E₁.trans (E₂.trans E₃.symm), fun s hs w hw0 hw1 => ?_⟩
  have hxs : x ∉ s := fun h' => hxE D hxD (mem_vertices_of_mem hs h')
  set y₀ : ℕ → ℝ := markPoint id s w
  have hy₀ : ∀ p ∉ s, y₀ p = 0 := fun p hp => sum_eq_zero fun q hq =>
    (hp ((mem_filter.1 hq).2 ▸ (mem_filter.1 hq).1)).elim
  have hy₀0 : ∀ p, 0 ≤ y₀ p := fun p => sum_nonneg fun q _ => hw0 q
  have hy₀1 : ∑ p ∈ s, y₀ p = 1 := by
    refine Eq.trans (sum_congr rfl fun p hp => ?_) hw1
    simp [y₀, markPoint, filter_eq', hp]
  let z : (D.union E).Space := ⟨y₀, mem_points_of_mem_faces hs hy₀0 hy₀ hy₀1⟩
  have hsP : s ∈ (coneOver (D.union E) x ℓ hℓ).faces :=
    (mem_faces_coneOver_of_notMem hxs).2 hs
  let y : (coneOver (D.union E) x ℓ hℓ).Space :=
    ⟨y₀, mem_points_of_mem_faces hsP hy₀0 hy₀ hy₀1⟩
  have hyx : y.1 x = 0 := hy₀ x hxs
  -- the point after coning and after bisection
  set z' := g.toHomeomorph z
  have h1 : (E₁.toHomeomorph y).1 = z'.1 := funext fun p => by
    rw [hE₁ y z (hyx ▸ one_pos) (fun q _ => by rw [hyx, sub_zero, one_mul]) p, hyx]
    split_ifs with hp
    · rw [hp]
      exact (z'.2.2.1 x fun h' => hxE C hxC (mem_vertexFinset.1 h')).symm
    · rw [sub_zero, one_mul]
  set s' := (C.union E).support z'.1
  have hs' : s' ∈ (C.union E).faces := z'.2.2.2.1
  have hxs' : x ∉ s' := fun h' => hxE C hxC (mem_vertices_of_mem hs' h')
  have h2 : (E₂.toHomeomorph (E₁.toHomeomorph y)).1 = z'.1 := by
    obtain ⟨y', hy', hy''⟩ := hE₂ s' ⟨(mem_faces_coneOver_of_notMem hxs').2 hs', hxs'⟩ z'.1
      z'.2.1 (sum_eq_one _ z' (filter_subset _ _) subset_rfl)
    have hm : markPoint id s' z'.1 = z'.1 := by
      funext p
      simp only [markPoint_id]
      split_ifs with hp
      · rfl
      · exact (eq_zero_of_support_subset z' subset_rfl hp).symm
    rw [hm] at hy' hy''
    rw [show E₁.toHomeomorph y = y' from Subtype.ext (h1.trans hy'.symm), hy'']
  refine ⟨y, rfl, ?_⟩
  suffices hkey : ∃ q : (coneOver D u ℓ hℓ).Space,
      q.1 = y₀ ∧ (E₃.toHomeomorph q).1 = z'.1 by
    obtain ⟨q, hq, hq'⟩ := hkey
    show (E₃.toHomeomorph.symm (E₂.toHomeomorph (E₁.toHomeomorph y))).1 = y₀
    rw [show E₂.toHomeomorph (E₁.toHomeomorph y) = E₃.toHomeomorph q from
      Subtype.ext (h2.trans hq'.symm), Homeomorph.symm_apply_apply, hq]
  rcases exists_point_of_cover hDs hED (faces_union D E).subset z with ⟨d, hd⟩ | ⟨r, hr⟩
  · have hdv : d.1 = y₀ := (hDs.val_point d).symm.trans (congrArg Subtype.val hd)
    have hud : d.1 u = 0 := d.2.2.1 u fun h' => huD (mem_vertexFinset.1 h')
    let q : (coneOver D u ℓ hℓ).Space := ⟨d.1, mem_points_of_mem_faces
      ((mem_faces_coneOver_of_notMem fun h' => (ne_zero_iff_mem_support d u).2 h' hud).2
        d.2.2.2.1) d.2.1 (fun _ hp => eq_zero_of_support_subset d subset_rfl hp)
      (sum_eq_one D d (filter_subset _ _) subset_rfl)⟩
    refine ⟨q, hdv, funext fun p => ?_⟩
    rw [hE₃ q d (hud ▸ one_pos) (fun q' _ => by
      show d.1 q' = _
      rw [show q.1 u = 0 from hud, sub_zero, one_mul]) p,
      show z'.1 = (h.toHomeomorph d).1 by
        show (g.toHomeomorph z).1 = _
        rw [← hd, hg₁, Sub.val_point]]
    show (if p = u then d.1 u else (1 - d.1 u) * _) = _
    rw [hud]
    split_ifs with hp
    · rw [hp]
      exact ((h.toHomeomorph d).2.2.1 u fun h' => huC (mem_vertexFinset.1 h')).symm
    · rw [sub_zero, one_mul]
  · have hrv : r.1 = y₀ := (hED.val_point r).symm.trans (congrArg Subtype.val hr)
    have hz' : z'.1 = y₀ := by
      show (g.toHomeomorph z).1 = _
      rw [← hr, hg₂, Sub.val_point]
      exact hrv
    obtain ⟨-, t, ht, he⟩ := (mem_faces_apexCone ho hu).1 r.2.2.2.1
    have hru : r.1 u ≤ 1 := IsConeAt.apex_weight_le_one r
    rcases hru.lt_or_eq with hlt | h1u
    · have htne : t.Nonempty := by
        by_contra h0
        rw [not_nonempty_iff_eq_empty.1 h0, image_empty] at he
        have hsub : E.support r.1 ⊆ {u} := fun p hp => mem_singleton.2 (by_contra fun hpu => by
          simpa [he] using mem_erase.2 ⟨hpu, hp⟩)
        have huE : E.support r.1 = {u} :=
          (subset_singleton_iff.1 hsub).resolve_left (nonempty_of_mem_faces r.2.2.2.1).ne_empty
        have h1 := sum_eq_one E r (singleton_subset_iff.2
          (subset_vertexFinset r.2.2.2.1 (huE ▸ mem_singleton_self u))) hsub
        rw [sum_singleton] at h1
        linarith
      have htY : t ∈ Y := mem_faces_link.2 ⟨ht.1, htne, ht.2⟩
      have htD : t.image o ∈ D.faces := by
        rw [mem_faces, hDlab t htY]
        exact htY
      have hout : ∀ p, p ≠ u → p ∉ t.image o → r.1 p = 0 := fun p hpu hp =>
        eq_zero_of_support_subset r subset_rfl fun h' => hp (he ▸ mem_erase.2 ⟨hpu, h'⟩)
      have hut : u ∉ t.image o := notMem_image_coneBase hu ht
      have hsum : r.1 u + ∑ p ∈ t.image o, r.1 p = 1 := by
        rw [← sum_insert hut, ← sum_subset (s₁ := E.support r.1) (fun p hp => ?_)
          fun p _ hp => eq_zero_of_support_subset r subset_rfl hp]
        · exact sum_eq_one E r (filter_subset _ _) subset_rfl
        · by_cases hpu : p = u
          · simp [hpu]
          · exact mem_insert_of_mem (he ▸ mem_erase.2 ⟨hpu, hp⟩)
      have hpos : 0 < 1 - r.1 u := sub_pos.2 hlt
      let d : D.Space := ⟨fun p => if p = u then 0 else r.1 p / (1 - r.1 u),
        mem_points_of_mem_faces htD
          (fun p => by split_ifs; exacts [le_rfl, div_nonneg (r.2.1 p) hpos.le])
          (fun p hp => by
            split_ifs with hpu
            · rfl
            · rw [hout p hpu hp, zero_div])
          (by
            rw [sum_congr rfl fun p hp => if_neg fun hpu : p = u => hut (hpu ▸ hp), ← sum_div,
              div_eq_one_iff_eq hpos.ne']
            linarith)⟩
      have hq : insert u (t.image o) ∈ (coneOver D u ℓ hℓ).faces := by
        refine mem_faces_coneOver.2 (Or.inr ?_)
        rwa [erase_insert hut]
      let q : (coneOver D u ℓ hℓ).Space := ⟨r.1, mem_points_of_mem_faces hq r.2.1
        (fun p hp => by
          obtain ⟨h1, h2⟩ := not_or.1 (mt mem_insert.2 hp)
          exact hout p h1 h2)
        (by rw [sum_insert hut]; exact hsum)⟩
      refine ⟨q, hrv, funext fun p => ?_⟩
      have hd : (h.toHomeomorph d).1 = d.1 := hfixed h hh d t htY fun p hp => by
        by_contra hp'
        refine (ne_zero_iff_mem_support d p).2 hp ?_
        show (if p = u then (0 : ℝ) else _) = 0
        split_ifs with hpu
        · rfl
        · rw [hout p hpu hp', zero_div]
      rw [hE₃ q d hlt (fun p' hp' => by
        show r.1 p' = (1 - r.1 u) * (if p' = u then 0 else _)
        rw [if_neg hp', mul_div_cancel₀ _ hpos.ne']) p, hd, hz', ← hrv]
      show (if p = u then r.1 u else (1 - r.1 u) * if p = u then 0 else _) = r.1 p
      split_ifs with hpu
      · rw [hpu]
      · exact mul_div_cancel₀ _ hpos.ne'
    · have hq : ({u} : Finset ℕ) ∈ (coneOver D u ℓ hℓ).faces :=
        mem_faces_coneOver.2 (Or.inl rfl)
      have huV : u ∈ E.vertexFinset := by
        by_contra h'
        rw [r.2.2.1 u h'] at h1u
        exact zero_ne_one h1u
      have hsingle : r.1 = Pi.single u 1 := funext fun p => by
        by_cases hp : p = u
        · rw [hp, h1u, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hp]
          by_cases hpV : p ∈ E.vertexFinset
          · have := sum_le_sum_of_subset_of_nonneg (s := ({p, u} : Finset ℕ))
              (t := E.vertexFinset) (f := r.1)
              (insert_subset hpV (singleton_subset_iff.2 huV)) fun q _ _ => r.2.1 q
            rw [sum_pair hp, r.2.2.2.2, h1u] at this
            linarith [r.2.1 p]
          · exact r.2.2.1 p hpV
      let q : (coneOver D u ℓ hℓ).Space := ⟨r.1, mem_points_of_mem_faces hq r.2.1
        (fun p hp => by rw [hsingle, Pi.single_eq_of_ne (fun h' => hp (by simp [h']))])
        (by simp [h1u])⟩
      exact ⟨q, hrv, by rw [hE₃top q h1u, hz', ← hrv, hsingle]⟩

end StratifiedComplex

end DefectTQFT

end
