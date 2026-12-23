/-
Contracting an edge whose end has a coneable link.
-/
import Canon.Lemmas.DefectTQFT.PL.Fold

/-!
# Contractions

Let the link of a vertex `x` be a complex `D`, with boundary the faces in `R`, together with the
cone at `v` on that boundary, and let no other face at `v` meet `D` in its interior. If `D` is
joined relative to `R` to a cone on its boundary then the complex folds onto the one in which `x`
has been moved onto `v`.

* `DefectTQFT.boundaryPart`, `DefectTQFT.coneOn`: faces in a set of vertices, cones.
* `DefectTQFT.collapseVertex`: moving a vertex onto another one.
* `DefectTQFT.folds_collapse`: the contraction.
-/

open Finset Pachner

namespace DefectTQFT

variable {V : Type*} [DecidableEq V]

/-- The faces contained in `R`. -/
def boundaryPart (R : Finset V) (K : Set (Finset V)) : Set (Finset V) :=
  {t | t ∈ K ∧ t ⊆ R}

/-- The cone at `d` on `L`. -/
def coneOn (d : V) (L : Set (Finset V)) : Set (Finset V) :=
  {t | t.erase d ∈ L}

/-- The image of a complex when `x` is moved onto `v`. -/
def collapseVertex (x v : V) (K : Set (Finset V)) : Set (Finset V) :=
  rename (Function.update id x v) K

/-- `D` is joined, relative to its boundary in `R`, to a cone on that boundary. -/
def IsConeable (R : Finset V) (D : Set (Finset V)) : Prop :=
  ∃ d, d ∉ R ∧ RelChain R (coneOn d (boundaryPart R D)) D

variable {R P : Finset V} {K D L : Set (Finset V)} {x v : V}

omit [DecidableEq V] in
/-- Membership in the boundary. -/
theorem mem_boundaryPart {t : Finset V} : t ∈ boundaryPart R K ↔ t ∈ K ∧ t ⊆ R :=
  Iff.rfl

/-- Membership in a cone. -/
theorem mem_coneOn {d : V} {t : Finset V} : t ∈ coneOn d L ↔ t.erase d ∈ L :=
  Iff.rfl

omit [DecidableEq V] in
/-- The boundary of a finite complex is a finite complex. -/
theorem isFiniteComplex_boundaryPart (hK : IsFiniteComplex K) (R : Finset V) :
    IsFiniteComplex (boundaryPart R K) where
  empty_mem := ⟨hK.empty_mem, empty_subset R⟩
  mem_of_subset hs hts := ⟨hK.mem_of_subset hs.1 hts, hts.trans hs.2⟩
  bounded := ⟨R, fun _ ht => ht.2⟩

/-- A cone on a finite complex is a finite complex. -/
theorem isFiniteComplex_coneOn (hL : IsFiniteComplex L) (d : V) :
    IsFiniteComplex (coneOn d L) where
  empty_mem := by simpa [mem_coneOn] using hL.empty_mem
  mem_of_subset hs hts := hL.mem_of_subset hs (erase_subset_erase d hts)
  bounded := by
    obtain ⟨U, hU⟩ := hL.bounded
    refine ⟨insert d U, fun t ht y hy => ?_⟩
    by_cases h : y = d
    · exact h ▸ mem_insert_self d U
    · exact mem_insert_of_mem (hU _ ht (mem_erase.2 ⟨h, hy⟩))

/-- Chains keep the boundary. -/
theorem RelChain.boundaryPart_eq {K' : Set (Finset V)} (h : RelChain R K K') :
    boundaryPart R K' = boundaryPart R K :=
  Set.ext fun _ => and_congr_left fun ht => h.mem_iff_of_subset ht

/-- A complex with the link of `x` as in a contraction, seen with `x` moved onto `v`. -/
theorem mem_collapse_iff (hxv : x ≠ v)
    (hlink : link K {x} = D ∪ coneOn v (boundaryPart R D)) (hvD : ∀ t ∈ D, v ∉ t)
    (t : Finset V) :
    t ∈ collapseVertex x v K ↔ x ∉ t ∧ (t ∈ K ∨ v ∈ t ∧ t.erase v ∈ D) := by
  have himg : ∀ s : Finset V, s.image (Function.update id x v) =
      if x ∈ s then insert v (s.erase x) else s := by
    intro s
    ext y
    split_ifs with h <;> simp only [mem_image, mem_insert, mem_erase, Function.update_apply, id_eq]
      <;> grind
  constructor
  · rintro ⟨s, hs, rfl⟩
    show x ∉ s.image (Function.update id x v) ∧ (s.image (Function.update id x v) ∈ K ∨
      v ∈ s.image (Function.update id x v) ∧ (s.image (Function.update id x v)).erase v ∈ D)
    rw [himg]
    split_ifs with h
    · refine ⟨by simp [hxv], ?_⟩
      have hm : s.erase x ∈ link K {x} :=
        ⟨disjoint_singleton_left.2 (notMem_erase x s), by rwa [← insert_eq, insert_erase h]⟩
      rw [hlink] at hm
      obtain hm | hm := hm
      · exact Or.inr ⟨mem_insert_self _ _, by rwa [erase_insert (hvD _ hm)]⟩
      · refine Or.inr ⟨mem_insert_self _ _, ?_⟩
        have := hm.1
        rwa [erase_insert_eq_erase]
    · exact ⟨h, Or.inl hs⟩
  · rintro ⟨hxt, ht | ⟨hvt, ht⟩⟩
    · exact ⟨t, ht, (himg t).trans (if_neg hxt)⟩
    · have hm : t.erase v ∈ link K {x} := hlink ▸ Or.inl ht
      refine ⟨{x} ∪ t.erase v, hm.2, (himg _).trans ?_⟩
      rw [if_pos (mem_union_left _ (mem_singleton_self x)), ← insert_eq,
        erase_insert fun h => hxt (mem_of_mem_erase h), insert_erase hvt]

/-- The conditions for moving `x` onto `v`. -/
structure IsContractible (P R : Finset V) (K : Set (Finset V)) (x v : V) (D : Set (Finset V)) :
    Prop where
  /-- The complex is finite. -/
  isFiniteComplex : IsFiniteComplex K
  /-- The vertex is inner. -/
  notMem : x ∉ P
  /-- The two vertices differ. -/
  ne : x ≠ v
  /-- The vertex is not in the boundary of `D`. -/
  notMem_left : x ∉ R
  /-- Neither is `v`. -/
  notMem_right : v ∉ R
  /-- The link of the vertex. -/
  link_eq : link K {x} = D ∪ coneOn v (boundaryPart R D)
  /-- A face of `D` that makes a face with `v` is in the boundary. -/
  subset_of_insert_mem : ∀ t ∈ D, insert v t ∈ K → t ⊆ R
  /-- The inner vertices of `D` are new to `P`. -/
  inner : ∀ y, {y} ∈ D → y ∉ R → y ∉ P ∧ y ≠ x ∧ y ≠ v

namespace IsContractible

variable (h : IsContractible P R K x v D)
include h

/-- `v` lies in no face of `D`. -/
theorem notMem_of_mem (hD : IsFiniteComplex D) {t : Finset V} (ht : t ∈ D) : v ∉ t := fun hv =>
  (h.inner v (hD.mem_of_subset ht (singleton_subset_iff.2 hv)) h.notMem_right).2.2 rfl

/-- Faces of `D` make faces with `x`. -/
theorem union_mem {t : Finset V} (ht : t ∈ D) : {x} ∪ t ∈ K :=
  ((Set.ext_iff.1 h.link_eq t).2 (Or.inl ht)).2

/-- `x` lies in no face of `D`. -/
theorem notMem_of_mem' {t : Finset V} (ht : t ∈ D) : x ∉ t :=
  disjoint_singleton_left.1 ((Set.ext_iff.1 h.link_eq t).2 (Or.inl ht)).1

/-- Membership after moving `x` onto `v`. -/
theorem mem_collapse (hD : IsFiniteComplex D) {t : Finset V} :
    t ∈ collapseVertex x v K ↔ x ∉ t ∧ (t ∈ K ∨ v ∈ t ∧ t.erase v ∈ D) :=
  mem_collapse_iff h.ne h.link_eq (fun _ ht => h.notMem_of_mem hD ht) t

/-- A face that is none of `D` can be starred without harm. -/
theorem star (hD : IsFiniteComplex D) {Q : Finset V} {f : V} (hQ : Q.Nonempty) (hQD : Q ∉ D)
    (hxQ : x ∉ Q) (hvQ : v ∉ Q) (hf : ∀ t ∈ K, f ∉ t) (hfx : f ≠ x) (hfv : f ≠ v) :
    IsContractible P R (exchange K Q {f}) x v D ∧
      exchange (collapseVertex x v K) Q {f} = collapseVertex x v (exchange K Q {f}) := by
  have hK := h.isFiniteComplex
  have hQf : ¬({f} : Finset V) ⊆ {x} := by simpa using hfx
  have hlink : link (exchange K Q {f}) {x} = D ∪ coneOn v (boundaryPart R D) := by
    by_cases hQK : Q ∈ K
    · refine (link_exchange_of_not_mem (isExchange_singleton hQ hQK hf) hK hQf fun hm => ?_).trans
        h.link_eq
      have hm' : Q ∈ link K {x} := ⟨disjoint_singleton_left.2 hxQ, hm⟩
      rw [h.link_eq] at hm'
      rcases hm' with hm' | hm'
      · exact hQD hm'
      · rw [mem_coneOn, erase_eq_of_notMem hvQ] at hm'
        exact hQD hm'.1
    · rw [← h.link_eq]
      ext t
      simp only [Pachner.mem_link, mem_exchange]
      refine and_congr_right fun hxt => ⟨fun hm => hm.2.resolve_right fun hq => hQK
        (hK.mem_of_subset hq subset_union_left), fun hm => ⟨fun hs => hQK
        (hK.mem_of_subset hm hs), Or.inl hm⟩⟩
  have hcon : IsContractible P R (exchange K Q {f}) x v D := by
    refine ⟨hK.exchange hQ _, h.notMem, h.ne, h.notMem_left, h.notMem_right, hlink,
      fun t ht hm => ?_, h.inner⟩
    refine h.subset_of_insert_mem t ht (hm.2.elim id fun hm' => hK.mem_of_subset hm' ?_)
    have hft : f ∉ insert v t := by
      rw [mem_insert, not_or]
      exact ⟨hfv, fun hft => hf _ (h.union_mem ht) (mem_union_right _ hft)⟩
    rw [sdiff_singleton_eq_erase, erase_eq_of_notMem hft]
    exact subset_union_right
  refine ⟨hcon, Set.ext fun t => ?_⟩
  have hnot : v ∈ t → t.erase v ∈ D → ¬Q ⊆ t := fun _ ht hs =>
    hQD (hD.mem_of_subset ht fun y hy => mem_erase.2 ⟨fun e => hvQ (e ▸ hy), hs hy⟩)
  rw [mem_exchange, hcon.mem_collapse hD, h.mem_collapse hD, h.mem_collapse hD, mem_exchange]
  constructor
  · rintro ⟨hQt, ⟨hxt, hm⟩ | ⟨hxt, hm | ⟨-, hm⟩⟩⟩
    · exact ⟨hxt, hm.imp (fun hm => ⟨hQt, Or.inl hm⟩) id⟩
    · exact ⟨fun hx => hxt (mem_union_right _ (mem_sdiff.2 ⟨hx,
        fun e => hfx (mem_singleton.1 e).symm⟩)), Or.inl ⟨hQt, Or.inr hm⟩⟩
    · exact absurd (hD.mem_of_subset hm fun y hy => mem_erase.2
        ⟨fun e => hvQ (e ▸ hy), mem_union_left _ hy⟩) hQD
  · rintro ⟨hxt, ⟨hQt, hm | hm⟩ | ⟨hvt, hm⟩⟩
    · exact ⟨hQt, Or.inl ⟨hxt, Or.inl hm⟩⟩
    · refine ⟨hQt, Or.inr ⟨fun hx => ?_, Or.inl hm⟩⟩
      exact (mem_union.1 hx).elim hxQ fun hx => hxt (mem_sdiff.1 hx).1
    · exact ⟨hnot hvt hm, Or.inl ⟨hxt, Or.inr ⟨hvt, hm⟩⟩⟩

/-- A face containing an inner face of `D` makes a face with `x` exactly when it is in `D`. -/
theorem union_mem_iff {A t : Finset V} (hA : A ∈ D) (hAR : ¬A ⊆ R) (hD : IsFiniteComplex D)
    (hs : A ⊆ t) (hxt : x ∉ t) : {x} ∪ t ∈ K ↔ t ∈ D := by
  refine ⟨fun hm => ?_, h.union_mem⟩
  have hm' : t ∈ link K {x} := ⟨disjoint_singleton_left.2 hxt, hm⟩
  rw [h.link_eq] at hm'
  refine hm'.resolve_right fun hc => hAR fun y hy => hc.2 (mem_erase.2 ⟨?_, hs hy⟩)
  exact fun e => h.notMem_of_mem hD hA (e ▸ hy)

variable {A Q : Finset V}

/-- An exchange in `D` can be made at `x`. -/
theorem isExchange_insert (hD : IsFiniteComplex D) (hAQ : IsExchange D A Q) (hAR : ¬A ⊆ R)
    (hQK : Q ∉ K) (hxQ : x ∉ Q) : IsExchange K (insert x A) Q where
  nonempty_left := insert_nonempty _ _
  nonempty_right := hAQ.nonempty_right
  disjoint := disjoint_insert_left.2 ⟨hxQ, hAQ.disjoint⟩
  mem := insert_eq x A ▸ h.union_mem hAQ.mem
  not_mem := hQK
  union_mem t ht hQt hm := by
    rw [disjoint_insert_left] at ht
    rw [insert_eq, union_assoc] at hm ⊢
    have hxA := h.notMem_of_mem' hAQ.mem
    rw [h.union_mem_iff hAQ.mem hAR hD subset_union_left (by simp [hxA, ht.1])] at hm
    exact h.union_mem (hAQ.union_mem t ht.2 hQt hm)

/-- After the exchange the contraction is possible with the exchanged link. -/
theorem exchange (hD : IsFiniteComplex D) (hAQ : IsExchange D A Q) (hAR : ¬A ⊆ R)
    (hQR : ¬Q ⊆ R) (hQK : Q ∉ K) (hQin : ∀ y ∈ Q, y ∉ R → y ∉ P ∧ y ≠ x ∧ y ≠ v)
    (hxQ : x ∉ Q) (hvQ : v ∉ Q) :
    IsContractible P R (exchange K (insert x A) Q) x v (Pachner.exchange D A Q) := by
  have hK := h.isFiniteComplex
  have hxA : x ∉ A := h.notMem_of_mem' hAQ.mem
  have hvA : v ∉ A := h.notMem_of_mem hD hAQ.mem
  have hex := h.isExchange_insert hD hAQ hAR hQK hxQ
  have hA' : ∀ {t : Finset V}, A ⊆ t → t ∉ coneOn v (boundaryPart R D) := fun {t} hs ht =>
    hAR fun y hy => ht.2 (mem_erase.2 ⟨fun e => hvA (e ▸ hy), hs hy⟩)
  obtain ⟨q, hq⟩ := hAQ.nonempty_right
  have hQx : ¬Q ⊆ {x} := fun hs => hxQ (mem_singleton.1 (hs hq) ▸ hq)
  have hsame : boundaryPart R (Pachner.exchange D A Q) = boundaryPart R D :=
    (RelChain.of_exchange hD hAQ hAR hQR).boundaryPart_eq
  have hD' := hD.exchange hAQ.nonempty_left Q
  have hinner : ∀ y, {y} ∈ Pachner.exchange D A Q → y ∉ R → y ∉ P ∧ y ≠ x ∧ y ≠ v := by
    intro y hy hyR
    by_cases hyQ : y ∈ Q
    · exact hQin y hyQ hyR
    refine h.inner y (hy.2.elim id fun hm => hD.mem_of_subset hm ?_) hyR
    rw [singleton_subset_iff]
    exact mem_union_right _ (mem_sdiff.2 ⟨mem_singleton_self y, hyQ⟩)
  have hlink : link (Pachner.exchange K (insert x A) Q) {x} =
      Pachner.exchange D A Q ∪ coneOn v (boundaryPart R (Pachner.exchange D A Q)) := by
    have e1 : insert x A \ {x} = A := by rw [sdiff_singleton_eq_erase, erase_insert hxA]
    have e2 : Q \ {x} = Q := by rw [sdiff_singleton_eq_erase, erase_eq_of_notMem hxQ]
    rw [link_exchange hex hK hQx, e1, e2, h.link_eq, hsame]
    ext t
    have h3 : A ∪ t \ Q ∉ coneOn v (boundaryPart R D) := hA' subset_union_left
    simp only [mem_exchange, Set.mem_union, h3, or_false]
    constructor
    · rintro ⟨hA, (hm | hm) | hm⟩
      · exact Or.inl ⟨hA, Or.inl hm⟩
      · exact Or.inr hm
      · exact Or.inl ⟨hA, Or.inr hm⟩
    · rintro (⟨hA, hm⟩ | hm)
      · exact ⟨hA, hm.imp Or.inl id⟩
      · exact ⟨fun hs => hA' hs hm, Or.inl (Or.inr hm)⟩
  refine ⟨hK.exchange (insert_nonempty _ _) _, h.notMem, h.ne, h.notMem_left, h.notMem_right,
    hlink, fun t ht hm => ?_, hinner⟩
  have hxt : x ∉ t := fun hv =>
    (hinner x (hD'.mem_of_subset ht (singleton_subset_iff.2 hv)) h.notMem_left).2.1 rfl
  rcases hm.2 with hm' | hm'
  · refine h.subset_of_insert_mem t (ht.2.elim id fun h2 => ?_) hm'
    refine hD.mem_of_subset (hAQ.union_mem' (fun hs => hQK ?_) h2) subset_union_right
    exact hK.mem_of_subset hm' (hs.trans (subset_insert _ _))
  · rw [insert_eq, union_assoc, h.union_mem_iff hAQ.mem hAR hD subset_union_left
      (by simp [hxA, hxt, h.ne])] at hm'
    exact absurd (mem_union_right A (mem_sdiff.2 ⟨mem_insert_self v t, hvQ⟩))
      (h.notMem_of_mem hD hm')

/-- The same exchange can be made at `v` after the move, and has the moved exchange as result. -/
theorem exchange_collapse (hD : IsFiniteComplex D) (hAQ : IsExchange D A Q) (hAR : ¬A ⊆ R)
    (hQR : ¬Q ⊆ R) (hQK : Q ∉ K) (hQin : ∀ y ∈ Q, y ∉ R → y ∉ P ∧ y ≠ x ∧ y ≠ v)
    (hxQ : x ∉ Q) (hvQ : v ∉ Q) :
    IsExchange (collapseVertex x v K) (insert v A) Q ∧
      Pachner.exchange (collapseVertex x v K) (insert v A) Q =
        collapseVertex x v (Pachner.exchange K (insert x A) Q) := by
  have hxA : x ∉ A := h.notMem_of_mem' hAQ.mem
  have hvA : v ∉ A := h.notMem_of_mem hD hAQ.mem
  have hcon := h.exchange hD hAQ hAR hQR hQK hQin hxQ hvQ
  have hno : ∀ {s : Finset V}, insert v A ⊆ s → s ∉ K := fun hs hK' =>
    hAR (h.subset_of_insert_mem A hAQ.mem (h.isFiniteComplex.mem_of_subset hK' hs))
  have e3 : ∀ t, (insert v A ∪ t \ Q).erase v = A ∪ t.erase v \ Q := fun t => by
    ext y
    simp only [mem_erase, mem_union, mem_insert, mem_sdiff]
    grind
  have e5 : ∀ t, x ∈ insert v A ∪ t \ Q ↔ x ∈ t := fun t => by simp [h.ne, hxA, hxQ]
  have hC : ∀ t, insert v A ∪ t \ Q ∈ collapseVertex x v K ↔ x ∉ t ∧ A ∪ t.erase v \ Q ∈ D := by
    intro t
    rw [h.mem_collapse hD, e5, e3]
    exact and_congr_right fun _ => ⟨fun hm => (hm.resolve_left (hno subset_union_left)).2,
      fun hm => Or.inr ⟨mem_union_left _ (mem_insert_self v A), hm⟩⟩
  refine ⟨⟨insert_nonempty _ _, hAQ.nonempty_right, disjoint_insert_left.2 ⟨hvQ, hAQ.disjoint⟩,
    ?_, fun hm => ?_, fun t ht hQt hm => ?_⟩, ?_⟩
  · have := (hC ∅).2 ⟨notMem_empty x, by simpa using hAQ.mem⟩
    simpa using this
  · exact ((h.mem_collapse hD).1 hm).2.elim hQK fun hm => hvQ hm.1
  · rw [disjoint_insert_left] at ht
    rw [hC, erase_eq_of_notMem ht.1] at hm
    refine (h.mem_collapse hD).2 ⟨?_, Or.inr ⟨mem_union_left _ (mem_insert_self v A), ?_⟩⟩
    · simp [h.ne, hxA, hm.1]
    · rw [insert_union, erase_insert (by simp [hvA, ht.1])]
      exact hAQ.union_mem t ht.2 hQt hm.2
  ext t
  rw [hcon.mem_collapse (hD.exchange hAQ.nonempty_left Q), mem_exchange, mem_exchange, hC,
    h.mem_collapse hD, mem_exchange]
  have e6 : A ⊆ t.erase v ↔ A ⊆ t := by simp [subset_erase, hvA]
  have e8 : x ∉ t → (insert x A ∪ t \ Q ∈ K ↔ A ∪ t \ Q ∈ D) := fun hxt => by
    rw [insert_eq, union_assoc,
      h.union_mem_iff hAQ.mem hAR hD subset_union_left (by simp [hxA, hxt])]
  constructor
  · rintro ⟨hnA, ⟨hxt, ht | ⟨hvt, ht⟩⟩ | ⟨hxt, ht⟩⟩
    · exact ⟨hxt, Or.inl ⟨fun hs => hxt (hs (mem_insert_self x A)), Or.inl ht⟩⟩
    · exact ⟨hxt, Or.inr ⟨hvt, fun hs => hnA (insert_subset hvt (e6.1 hs)), Or.inl ht⟩⟩
    · by_cases hvt : v ∈ t
      · exact ⟨hxt, Or.inr ⟨hvt, fun hs => hnA (insert_subset hvt (e6.1 hs)), Or.inr ht⟩⟩
      · rw [erase_eq_of_notMem hvt] at ht
        exact ⟨hxt, Or.inl ⟨fun hs => hxt (hs (mem_insert_self x A)), Or.inr ((e8 hxt).2 ht)⟩⟩
  · rintro ⟨hxt, ⟨-, ht | ht⟩ | ⟨hvt, hnA, ht | ht⟩⟩
    · exact ⟨fun hs => hno hs ht, Or.inl ⟨hxt, Or.inl ht⟩⟩
    · rw [e8 hxt] at ht
      have hvt : v ∉ t := fun hvt =>
        h.notMem_of_mem hD ht (mem_union_right _ (mem_sdiff.2 ⟨hvt, hvQ⟩))
      exact ⟨fun hs => hvt (hs (mem_insert_self v A)),
        Or.inr ⟨hxt, by rwa [erase_eq_of_notMem hvt]⟩⟩
    · exact ⟨fun hs => hnA (e6.2 ((insert_subset_iff.1 hs).2)), Or.inl ⟨hxt, Or.inr ⟨hvt, ht⟩⟩⟩
    · exact ⟨fun hs => hnA (e6.2 ((insert_subset_iff.1 hs).2)), Or.inr ⟨hxt, ht⟩⟩

end IsContractible

/-- Renamings that fix the boundary rename the apex of a cone. -/
theorem rename_coneOn {π : Equiv.Perm V} (hπ : ∀ y ∈ R, π y = y) (hL : ∀ t ∈ L, t ⊆ R) (d : V) :
    rename π (coneOn d L) = coneOn (π d) L := by
  ext t
  obtain ⟨s, rfl⟩ : ∃ s : Finset V, s.image π = t :=
    ⟨t.image π.symm, by rw [image_image, Equiv.self_comp_symm, image_id]⟩
  have hfix : ∀ u : Finset V, u ⊆ R → u.image π = u := fun u hu =>
    (image_congr fun y hy => hπ y (hu hy)).trans image_id
  rw [Pachner.rename, (image_injective π.injective).mem_set_image, mem_coneOn, mem_coneOn,
    ← image_erase π.injective]
  refine ⟨fun hm => (hfix _ (hL _ hm)).symm ▸ hm, fun hm => ?_⟩
  have hsub := hL _ hm
  have : s.erase d = (s.erase d).image π := by
    refine (image_injective π.injective ?_).symm
    rw [hfix _ hsub]
  rwa [this]

/-- The boundary of a cone with its apex off the boundary. -/
theorem boundaryPart_coneOn (hL : ∀ t ∈ L, t ⊆ R) {d : V} (hd : d ∉ R) :
    boundaryPart R (coneOn d L) = L := by
  ext t
  rw [mem_boundaryPart, mem_coneOn]
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · rw [erase_eq_of_notMem fun h => hd (hm.2 h)] at hm
    exact hm.1
  · rw [erase_eq_of_notMem fun h => hd (hL t hm h)]
    exact ⟨hm, hL t hm⟩

/-- The contraction when the link is already a cone: one exchange. -/
theorem folds_collapse_of_cone {d : V} (hd : d ∉ R) (hL : IsFiniteComplex L)
    (hLR : ∀ t ∈ L, t ⊆ R) (h : IsContractible P R K x v (coneOn d L)) :
    Folds P K (Function.update id x v) := by
  have hB := boundaryPart_coneOn hLR hd
  have hD := isFiniteComplex_coneOn hL d
  have hd1 : {d} ∈ coneOn d L := by
    rw [mem_coneOn, erase_singleton]
    exact hL.empty_mem
  obtain ⟨hdP, hdx, hdv⟩ := h.inner d hd1 hd
  have hdvK : {d, v} ∉ K := fun hm =>
    hd (singleton_subset_iff.1 (h.subset_of_insert_mem _ hd1 (by rwa [pair_comm] at hm)))
  have hlink : ∀ s, Disjoint {d, v} s → x ∉ s → ({x} ∪ s ∈ K ↔ s ∈ L) := by
    intro s hs hxs
    rw [disjoint_insert_left, disjoint_singleton_left] at hs
    have e := Set.ext_iff.1 h.link_eq s
    rw [Set.mem_union, hB, mem_coneOn, mem_coneOn, erase_eq_of_notMem hs.1,
      erase_eq_of_notMem hs.2, or_self] at e
    exact ⟨fun hm => e.1 ⟨disjoint_singleton_left.2 hxs, hm⟩, fun hm => (e.2 hm).2⟩
  have hx : {x} ∈ K := by
    have := h.union_mem hD.empty_mem
    rwa [union_empty] at this
  have hex : IsExchange K {x} {d, v} :=
    { nonempty_left := singleton_nonempty x
      nonempty_right := insert_nonempty _ _
      disjoint := by simp [Ne.symm hdx, h.ne]
      mem := hx
      not_mem := hdvK
      union_mem := fun t ht hQt hm => by
        rw [disjoint_singleton_left] at ht
        rw [hlink _ disjoint_sdiff fun hh => ht (mem_sdiff.1 hh).1] at hm
        refine ((Set.ext_iff.1 h.link_eq t).2 ?_).2
        rw [hB]
        by_cases hdt : d ∈ t
        · refine Or.inl ?_
          have hvt : v ∉ t := fun hvt => hQt (insert_subset hdt (singleton_subset_iff.2 hvt))
          have e : t \ {d, v} = t.erase d := by grind
          rwa [e] at hm
        · refine Or.inr ?_
          have e : t \ {d, v} = t.erase v := by grind
          rwa [e] at hm }
  suffices e : exchange K {x} {d, v} = collapseVertex x v K from
    .fold hex h.notMem hdP e fun s hs hxs hvs hds => by
      have hm : s.erase x ∈ link K {x} :=
        ⟨disjoint_singleton_left.2 (notMem_erase x s), by rwa [← insert_eq, insert_erase hxs]⟩
      have hmL : s.erase x ∈ L := by
        rw [h.link_eq, hB, Set.mem_union, mem_coneOn, mem_coneOn,
          erase_eq_of_notMem fun h => hds (mem_of_mem_erase h),
          erase_eq_of_notMem fun h => hvs (mem_of_mem_erase h), or_self] at hm
        exact hm
      have := h.union_mem (t := insert d (s.erase x)) <| by
        rwa [mem_coneOn, erase_insert fun h => hds (mem_of_mem_erase h)]
      convert this using 1
      rw [← insert_eq, Finset.insert_comm, insert_erase hxs]
  ext t
  rw [mem_exchange, h.mem_collapse hD, singleton_subset_iff, mem_coneOn]
  refine and_congr_right fun hxt => ?_
  rw [hlink _ disjoint_sdiff fun hh => hxt (mem_sdiff.1 hh).1]
  have e : t \ {d, v} = (t.erase v).erase d := by grind
  rw [e]
  constructor
  · rintro (hm | hm)
    · exact Or.inl hm
    · by_cases hvt : v ∈ t
      · exact Or.inr ⟨hvt, hm⟩
      · rw [erase_eq_of_notMem hvt] at hm
        exact Or.inl (h.isFiniteComplex.mem_of_subset (h.union_mem (mem_coneOn.2 hm))
          subset_union_right)
  · exact fun hm => hm.imp id fun hm => hm.2

/-- Moving a vertex with coneable link onto its neighbour in the boundary cone is a chain. -/
theorem folds_collapse [Infinite V] (h : IsContractible P R K x v D) (hDfin : IsFiniteComplex D)
    (hD : IsConeable R D) : Folds P K (Function.update id x v) := by
  obtain ⟨d, hdR, hch⟩ := hD
  have hL := isFiniteComplex_boundaryPart hDfin R
  suffices key : ∀ D', RelChain R (coneOn d (boundaryPart R D)) D' →
      ∀ π : Equiv.Perm V, (∀ y ∈ R, π y = y) → ∀ K,
      IsContractible P R K x v (rename π D') → Folds P K (Function.update id x v) from
    key D hch (Equiv.refl V) (fun _ _ => rfl) K (by rwa [Equiv.coe_refl, rename_id])
  clear hch h
  intro D' hch
  induction hch with
  | refl =>
    intro π hπ K h
    rw [rename_coneOn hπ (fun t ht => ht.2)] at h
    exact folds_collapse_of_cone (fun hd => hdR (by rwa [π.injective (hπ _ hd)] at hd)) hL
      (fun t ht => ht.2) h
  | @tail D₀ D₁ h₀ hstep ih =>
    intro π hπ K h
    obtain ⟨hD₁, ⟨A, Q, hAQ, hA, hQ, rfl⟩ | ⟨τ, hτ, rfl⟩⟩ := hstep.symm
    swap
    · refine ih (τ.symm.trans π) (fun y hy => ?_) K ?_
      · rw [Equiv.trans_apply, (Equiv.symm_apply_eq τ).2 (hτ y hy).symm, hπ y hy]
      · rwa [rename_rename, Equiv.coe_trans, Function.comp_assoc, Equiv.symm_comp_self,
          Function.comp_id]
    -- give the new vertex of the exchange, if there is one, a name new to all
    obtain ⟨π', hπ', heq, hQin⟩ : ∃ π' : Equiv.Perm V, (∀ y ∈ R, π' y = y) ∧
        rename π' D₁ = rename π D₁ ∧
        ∀ y ∈ Q.image π', y ∉ R → y ∉ P ∧ y ≠ x ∧ y ≠ v := by
      by_cases hQ2 : 2 ≤ Q.card
      · refine ⟨π, hπ, rfl, fun y hy hyR => h.inner y ?_ hyR⟩
        obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
        exact ⟨{z}, hAQ.mem_vertexSet hD₁ hQ2 hz, image_singleton _ _⟩
      · obtain ⟨q, rfl⟩ : ∃ q, Q = {q} := card_eq_one.1 (by
          have := hAQ.nonempty_right.card_pos
          omega)
        rw [singleton_subset_iff] at hQ
        obtain ⟨f, hfS, hf⟩ := h.isFiniteComplex.exists_fresh (P ∪ R ∪ {x, v})
        simp only [mem_union, mem_insert, mem_singleton, not_or] at hfS
        refine ⟨π.trans (Equiv.swap (π q) f), fun y hy => ?_, ?_, fun y hy _ => ?_⟩
        · rw [Equiv.trans_apply, hπ y hy, Equiv.swap_apply_of_ne_of_ne]
          · exact fun e => hQ (π.injective ((hπ y hy).trans e) ▸ hy)
          · exact fun e => hfS.1.2 (e ▸ hy)
        · refine rename_congr hD₁ fun y hy => ?_
          rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne]
          · exact fun e => hAQ.not_mem (π.injective e ▸ hy)
          · intro e
            exact hf _ (h.union_mem ⟨{y}, hy, image_singleton _ _⟩)
              (mem_union_right _ (e ▸ mem_singleton_self _))
        · rw [image_singleton, mem_singleton, Equiv.trans_apply, Equiv.swap_apply_left] at hy
          exact hy ▸ ⟨hfS.1.1, hfS.2⟩
    rw [← heq] at h
    have hinj : Set.InjOn π' (Set.univ : Set V) := π'.injective.injOn
    have hU : ∀ t ∈ D₁, (t : Set V) ⊆ Set.univ := fun _ _ => Set.subset_univ _
    have hren := rename_exchange (A := A) (Q := Q) hinj hU (Set.subset_univ _) (Set.subset_univ _)
    have hAQ' := hAQ.rename hinj hU (Set.subset_univ _)
    have hD' := hD₁.rename π'
    have hfix : ∀ {s : Finset V}, ¬s ⊆ R → ¬s.image π' ⊆ R := fun {s} hs hsub => hs fun y hy => by
      have hy' := hsub (mem_image_of_mem π' hy)
      rwa [π'.injective (hπ' _ hy')] at hy'
    obtain ⟨q, hq, hqR⟩ := not_subset.1 (hfix hQ)
    have hxQ : x ∉ Q.image π' := fun hx => (hQin x hx h.notMem_left).2.1 rfl
    have hvQ : v ∉ Q.image π' := fun hv => (hQin v hv h.notMem_right).2.2 rfl
    have hQP : ¬Q.image π' ⊆ P := fun hs => (hQin q hq hqR).1 (hs hq)
    have hxf : ∀ {S : Finset V}, x ∉ S → S.image (Function.update id x v) = S := fun {S} hS => by
      conv_rhs => rw [← image_id (s := S)]
      exact image_congr fun y hy => Function.update_of_ne (fun e : y = x => hS (e ▸ hy)) _ _
    -- the exchange on both sides, once the new face is free
    have hstep : ∀ {K₁}, IsContractible P R K₁ x v (rename π' D₁) → Q.image π' ∉ K₁ →
        Folds P K₁ (Function.update id x v) := by
      intro K₁ h1 hQK
      obtain ⟨a, ha, haR⟩ := not_subset.1 (hfix hA)
      have haP := (h1.inner a (hD'.mem_of_subset hAQ'.mem (singleton_subset_iff.2 ha)) haR).1
      have hex := h1.isExchange_insert hD' hAQ' (hfix hA) hQK hxQ
      have hcon := h1.exchange hD' hAQ' (hfix hA) (hfix hQ) hQK hQin hxQ hvQ
      obtain ⟨hexC, heC⟩ := h1.exchange_collapse hD' hAQ' (hfix hA) (hfix hQ) hQK hQin hxQ hvQ
      have eA : (insert x (A.image π')).image (Function.update id x v) = insert v (A.image π') := by
        rw [image_insert, Function.update_self, hxf (h1.notMem_of_mem' hAQ'.mem)]
      rw [← hren] at hcon
      refine Folds.square hex (fun hs => h.notMem (hs (mem_insert_self x _))) hQP
        (ih π' hπ' _ hcon) ?_ (fun hs => haP (hs ?_)) ?_ ?_
      · rw [eA, hxf hxQ]
        exact hexC
      · rw [eA]
        exact mem_insert_of_mem ha
      · rwa [hxf hxQ]
      · rw [eA, hxf hxQ]
        exact heC
    by_cases hQK : Q.image π' ∈ K
    swap
    · exact hstep h hQK
    obtain ⟨g, hgS, hg⟩ := h.isFiniteComplex.exists_fresh (P ∪ {x, v})
    simp only [mem_union, mem_insert, mem_singleton, not_or] at hgS
    have hne := hAQ'.nonempty_right
    obtain ⟨hcon, e⟩ := h.star hD' hne hAQ'.not_mem hxQ hvQ hg hgS.2.1 hgS.2.2
    have hgP : ¬({g} : Finset V) ⊆ P := fun hs => hgS.1 (singleton_subset_iff.1 hs)
    have hgf : ({g} : Finset V).image (Function.update id x v) = {g} :=
      hxf fun hm => hgS.2.1 (mem_singleton.1 hm).symm
    refine Folds.square (isExchange_singleton hne hQK hg) hQP hgP
      (hstep hcon fun hm => hm.1 subset_rfl) ?_ ?_ ?_ ?_
    · rw [hxf hxQ, hgf]
      refine isExchange_singleton hne ((h.mem_collapse hD').2 ⟨hxQ, Or.inl hQK⟩) ?_
      intro t ht hgt
      rcases ((h.mem_collapse hD').1 ht).2 with hm | ⟨-, hm⟩
      · exact hg t hm hgt
      · exact hg _ (h.union_mem hm) (mem_union_right _ (mem_erase.2 ⟨hgS.2.2, hgt⟩))
    · rwa [hxf hxQ]
    · rwa [hgf]
    · rw [hxf hxQ, hgf]
      exact e

end DefectTQFT
