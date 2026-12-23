/-
Every nodal surface has a stable representative.
-/
import Canon.Lemmas.ChainFactorization.Cellular.RelationSurface

/-!
# Stable representatives of nodal surfaces

A nodal surface with a small disc at a node, other than the exceptional components of Costello's
`G(α, β)`, is related by an absorption to a shorter one or to zero.  So its class is zero or, up to
sign, the class of a stable surface, one with `ChainFactorization.CellList.IsStable`.

## Main results

* `ChainFactorization.nodalClass_eq_zero_or_exists_isStable`: stable representatives.
* `ChainFactorization.span_nodalClass_isStable`: the classes of stable surfaces span.
-/

universe w u

namespace ChainFactorization

open List CellItem

variable {L : Type u} {α β : OpenClosedBoundary L}

namespace CellList

/-- Two units joined by an edge carry a brane. -/
theorem IsNodal.unitPair_label {a b : ℕ} {la lb : Option L} {R : CellList α β}
    (h : IsNodal (disc [(b, lb)] :: edge a b :: disc [(a, la)] :: R)) : la ≠ none := by
  rintro rfl
  set l : CellList α β := disc [(b, lb)] :: edge a b :: disc [(a, none)] :: R with hl
  have hA : disc [(a, none)] ∈ l := by simp [hl]
  have hB : disc [(b, lb)] ∈ l := by simp [hl]
  have hE : edge a b ∈ l := by simp [hl]
  have hn : ∀ x v, disc [(x, v)] ∈ l → l.next x = x := fun x v hx => by
    have hs := h.nodup_slots
    rw [slots_eq_flatten] at hs
    rw [next_eq, prod_formPerm_apply_of_mem hs (mem_map_of_mem hx) (by simp [word])]
    simp [word]
  have ha : l.faceStep a = b := by
    rw [faceStep, Equiv.Perm.mul_apply, hn a _ hA, (h.opposite_edge hE).1]
  have hb : l.faceStep b = a := by
    rw [faceStep, Equiv.Perm.mul_apply, hn b _ hB, (h.opposite_edge hE).2]
  obtain ⟨z, hz, i, rfl⟩ := h.closed_face a (by simp [hl, slots, word])
    (labelAfter_eq h.nodup_slots hA (by simp [word]))
  have hi : ∀ i : ℤ, (l.faceStep ^ i) a = a ∨ (l.faceStep ^ i) a = b := by
    intro i
    induction i using Int.induction_on with
    | zero => simp
    | succ i ih =>
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      rcases ih with e | e <;> rw [e]
      · exact .inr ha
      · exact .inl hb
    | pred i ih =>
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      rcases ih with e | e <;> rw [e, Equiv.Perm.inv_def, Equiv.symm_apply_eq,
        Equiv.symm_apply_eq]
      · exact .inr hb.symm
      · exact .inl ha.symm
  obtain ⟨c, hc⟩ := mem_closedInSlots.1 hz
  have : (l.faceStep ^ i) a ∈ (edge a b : CellItem L (Fin β.numClosed) (Fin α.numClosed)
      (Fin α.numOpen) (Fin β.numOpen)).ends := by
    rcases hi i with e | e <;> simp [e, ends]
  exact absurd (h.eq_of_mem_ends hc hE (by simp [ends]) this) (by simp)

end CellList

variable {K : Type w} [CommRing K] {d : ℤ} {m : ℤ}

/-- A list that is no nodal surface of the degree has class zero. -/
theorem nodalClass_eq_zero {l : CellList α β} (h : ¬ (l.IsNodal ∧ l.degree d = m)) :
    nodalClass K d m l = 0 := by
  rw [nodalClass, freeCell, dif_neg h, Submodule.Quotient.mk_zero]

/-- A relation with a non-zero coefficient leads from nodal surfaces to nodal surfaces of the same
degree. -/
theorem nodalClass_step {l l' : CellList α β} {c : ℤ} (hl : l.IsNodal ∧ l.degree d = m)
    (h : CellRelation d l c l') (hc : c ≠ 0) :
    (l'.IsNodal ∧ l'.degree d = m) ∧ nodalClass K d m l = (c : K) • nodalClass K d m l' :=
  ⟨⟨h.isNodal hl.1 hc, (h.degree_eq hc).trans hl.2⟩, nodalClass_eq_of_relation hl h⟩

variable (K d m) in
/-- The list `l'` is a nodal surface with the class of `l` up to sign. -/
private def Represents (l' l : CellList α β) : Prop :=
  (l'.IsNodal ∧ l'.degree d = m) ∧
    ∃ u : ℤˣ, nodalClass K d m l = ((u : ℤ) : K) • nodalClass K d m l'

private theorem Represents.trans {l l' l'' : CellList α β} (h : Represents K d m l' l)
    (h' : Represents K d m l'' l') : Represents K d m l'' l := by
  obtain ⟨-, u, hu⟩ := h
  obtain ⟨hl, v, hv⟩ := h'
  exact ⟨hl, u * v, by rw [hu, hv, smul_smul, Units.val_mul, Int.cast_mul]⟩

private theorem Represents.refl {l : CellList α β} (h : l.IsNodal ∧ l.degree d = m) :
    Represents K d m l l :=
  ⟨h, 1, by simp⟩

private theorem Represents.step {l l' : CellList α β} (hl : l.IsNodal ∧ l.degree d = m) {u : ℤˣ}
    (h : CellRelation d l (u : ℤ) l') : Represents K d m l' l :=
  ⟨(nodalClass_step (K := K) hl h u.ne_zero).1, u, (nodalClass_step hl h u.ne_zero).2⟩

private theorem represents_perm {l l' : CellList α β} (p : l.Perm l') : ∀ pre : CellList α β,
    (pre ++ l).IsNodal ∧ (pre ++ l).degree d = m →
      Represents K d m (pre ++ l') (pre ++ l) := by
  induction p with
  | nil => exact fun pre h => Represents.refl h
  | cons x _ ih =>
    intro pre h
    simpa using ih (pre ++ [x]) (by simpa using h)
  | swap x y l => exact fun pre h => Represents.step h (CellRelation.exchange pre l y x)
  | trans _ _ ih₁ ih₂ => exact fun pre h => (ih₁ pre h).trans (ih₂ pre (ih₁ pre h).1)

private theorem represents_rotate (v t : List (ℕ × Option L)) (R : CellList α β)
    (h : CellList.IsNodal (disc (v ++ t) :: R) ∧
      CellList.degree (disc (v ++ t) :: R : CellList α β) d = m) :
    Represents K d m (disc (t ++ v) :: R) (disc (v ++ t) :: R) := by
  induction v generalizing t with
  | nil => simpa using Represents.refl (K := K) h
  | cons q v ih =>
    have h₁ : Represents K d m (disc (v ++ (t ++ [q])) :: R) (disc (q :: v ++ t) :: R) :=
      Represents.step (u := ((((q :: (v ++ t)).length - 3 : ℕ) : ℤ)).negOnePow) h
        (by simpa [rotationSign] using CellRelation.rotate (d := d) [] R q (v ++ t))
    simpa using h₁.trans (ih (t ++ [q]) h₁.1)

private theorem represents_cons_of_mem {l : CellList α β} (h : l.IsNodal ∧ l.degree d = m)
    {x y} (hx : x ∈ l) (hy : y ∈ l) (hxy : y ≠ x) :
    ∃ R : CellList α β, l.Perm (x :: y :: R) ∧ Represents K d m (x :: y :: R) l := by
  classical
  have p := (perm_cons_erase hx).trans
    ((perm_cons_erase ((mem_erase_of_ne hxy).2 hy)).cons x)
  exact ⟨_, p, represents_perm p [] h⟩

/-- A disc with two slots meeting an edge at one of them is absorbed. -/
private theorem exists_shorter_bivalent {l : CellList α β} (h : l.IsNodal ∧ l.degree d = m)
    {w : List (ℕ × Option L)} (hw : disc w ∈ l) (hlen : w.length = 2) {a b : ℕ}
    (he : edge a b ∈ l ∨ edge b a ∈ l) (hb : b ∈ w.map Prod.fst) (ha : a ∉ w.map Prod.fst) :
    ∃ l' : CellList α β, l'.length < l.length ∧ Represents K d m l' l := by
  obtain ⟨q, hq, rfl⟩ := mem_map.1 hb
  obtain ⟨v, t, rfl⟩ := append_of_mem hq
  obtain ⟨R, hp, h₁⟩ : ∃ R : CellList α β, R.length + 2 = l.length ∧
      Represents K d m (disc (v ++ q :: t) :: edge a q.1 :: R) l := by
    rcases he with he | he
    · obtain ⟨R, p, hR⟩ := represents_cons_of_mem (K := K) h hw he (by simp)
      exact ⟨R, by simp [p.length_eq], hR⟩
    · obtain ⟨R, p, hR⟩ := represents_cons_of_mem (K := K) h hw he (by simp)
      exact ⟨R, by simp [p.length_eq], hR.trans (Represents.step hR.1
        (CellRelation.reverse [disc (v ++ q :: t)] R q.1 a))⟩
  have h₂ := h₁.trans (represents_rotate v (q :: t) _ h₁.1)
  obtain ⟨r, hr⟩ : ∃ r, t ++ v = [r] := List.length_eq_one_iff.1 (by simp at hlen ⊢; omega)
  have har : a ≠ r.1 := fun e => ha (mem_map.2 ⟨r, by
    have : r ∈ t ++ v := by simp [hr]
    simp only [mem_append, mem_cons] at this ⊢
    tauto, e.symm⟩)
  rw [cons_append, hr] at h₂
  exact ⟨_, by simp; omega, h₂.trans
    (Represents.step (u := 1) h₂.1 (CellRelation.absorbBivalent [] R q.1 r.1 a q.2 r.2 har))⟩

/-- A list that is not stable is zero or has a shorter representative. -/
private theorem exists_shorter {l : CellList α β} (h : l.IsNodal ∧ l.degree d = m)
    (hs : ¬ l.IsStable) :
    nodalClass K d m l = 0 ∨ ∃ l' : CellList α β, l'.length < l.length ∧ Represents K d m l' l := by
  simp only [CellList.IsStable, not_forall, not_or] at hs
  obtain ⟨w, hw, hlen, a, b, he, hb, ha, hann⟩ := hs
  have hne := List.length_pos_iff.2 (h.1.disc_ne_nil w hw)
  rcases (by omega : w.length = 2 ∨ w.length = 1) with hlen | hlen
  · exact .inr (exists_shorter_bivalent h hw hlen he hb ha)
  obtain ⟨⟨b₀, lb⟩, rfl⟩ := List.length_eq_one_iff.1 hlen
  obtain rfl : b = b₀ := by simpa using hb
  replace ha : a ≠ b := by simpa using ha
  -- the item with the slot at the other end of the edge
  have hae : ∃ e ∈ l, a ∈ e.ends := he.elim (fun he => ⟨_, he, by simp [ends]⟩)
    fun he => ⟨_, he, by simp [ends]⟩
  obtain ⟨e, hel, hea⟩ := hae
  obtain ⟨⟨a', la⟩, hq, ha'⟩ := mem_map.1 (h.1.end_mem_slots hel hea)
  obtain rfl : a = a' := ha'.symm
  obtain ⟨x, hxl, hxa⟩ := mem_flatMap.1 hq
  obtain ⟨R, hp, h₁⟩ : ∃ R : CellList α β,
      l.length = (disc [(b, lb)] :: edge a b :: x :: R).length ∧
      Represents K d m (disc [(b, lb)] :: edge a b :: x :: R) l := by
    have hxd : x ≠ disc [(b, lb)] := by rintro rfl; simp [word, ha] at hxa
    classical
    rcases he with he | he <;>
    · obtain ⟨R₀, p, hR⟩ := represents_cons_of_mem (K := K) h hw he (by simp)
      have hx₀ : x ∈ R₀ := by
        have := p.mem_iff.1 hxl
        simp only [mem_cons] at this
        rcases this with e | e | e
        · exact absurd e hxd
        · simp [e, word] at hxa
        · exact e
      have p₀ := perm_cons_erase hx₀
      refine ⟨R₀.erase x, by simpa [p.length_eq] using p₀.length_eq, ?_⟩
      first
        | exact hR.trans (represents_perm p₀ [disc [(b, lb)], edge a b] hR.1)
        | have h' := hR.trans (Represents.step hR.1
              (CellRelation.reverse [disc [(b, lb)]] R₀ b a))
          exact h'.trans (represents_perm p₀ [disc [(b, lb)], edge a b] h'.1)
  have zero : ∀ {l₁ l₂ : CellList α β}, Represents K d m l₁ l → CellRelation d l₁ 0 l₂ →
      nodalClass K d m l = 0 := fun hr r => by
    obtain ⟨hc, u, hu⟩ := hr
    rw [hu, nodalClass_eq_of_relation hc r, Int.cast_zero, zero_smul, smul_zero]
  cases x with
  | freeDisc => simp [word] at hxa
  | edge => simp [word] at hxa
  | closedIn => simp [word] at hxa
  | openIn => simp [word] at hxa
  | openOut => simp [word] at hxa
  | annulus c v =>
    obtain ⟨v, t, rfl⟩ := append_of_mem hxa
    have hv : v ≠ [] := by rintro rfl; exact hann ⟨rfl, c, (a, la), t, hxl, rfl⟩
    have ht := h₁.1.1.unit_labels (a := a) (la := la) (lb := lb) (b := b) (v := v) (w := t)
      (x := .annulus c (v ++ (a, la) :: t)) (by simp) (by simp) (by simp) rfl (by simp [hv])
    exact .inl (zero h₁ (CellRelation.unitAtAnnulus [] R a b la lb c v t hv ht.1
      (by simpa [List.getLast?_append_of_ne_nil _ hv] using ht.2)))
  | disc w' =>
    obtain ⟨v, t, rfl⟩ := append_of_mem hxa
    have p : (disc [(b, lb)] :: edge a b :: disc (v ++ (a, la) :: t) :: R : CellList α β).Perm
        (disc (v ++ (a, la) :: t) :: disc [(b, lb)] :: edge a b :: R) :=
      ((Perm.swap _ _ R).cons _).trans (Perm.swap _ _ _)
    have h₂ := h₁.trans (represents_perm p [] h₁.1)
    have h₃ := h₂.trans (represents_rotate v ((a, la) :: t) _ h₂.1)
    have p' : (disc ((a, la) :: t ++ v) :: disc [(b, lb)] :: edge a b :: R : CellList α β).Perm
        (disc [(b, lb)] :: edge a b :: disc ((a, la) :: (t ++ v)) :: R) :=
      (Perm.swap _ _ _).trans ((Perm.swap _ _ R).cons _)
    have h₄ := h₃.trans (represents_perm p' [] h₃.1)
    match hr : t ++ v, h₄ with
    | [], h₄ =>
      cases la with
      | none => exact absurd rfl h₄.1.1.unitPair_label
      | some la =>
        exact .inr ⟨_, by simp [hp], h₄.trans (Represents.step (u := 1) h₄.1
          (CellRelation.absorbUnitPair [] R a b la lb
          (h₄.1.1.unit_label_eq (a := a) (la := some la) (lb := lb) (b := b)
            (x := .disc [(a, some la)]) (by simp) (by simp) (by simp) (by simp [word])).symm))⟩
    | [r], h₄ =>
      obtain ⟨hnd₁, hnd₂⟩ : b ≠ a ∧ b ≠ r.1 := by
        have := h₄.1.1.nodup_slots
        simp [CellList.slots, word] at this
        exact ⟨this.1.1, this.1.2.1⟩
      obtain ⟨l', hl', hr'⟩ := exists_shorter_bivalent (K := K) h₄.1
        (w := [(a, la), r]) (by simp) rfl (a := b) (b := a) (.inr (by simp)) (by simp)
        (by simp [hnd₁, hnd₂])
      exact .inr ⟨l', hl'.trans_eq (by simp [hp]), h₄.trans hr'⟩
    | [r, s], h₄ =>
      exact .inr ⟨_, by simp [hp], h₄.trans
        (have ht := h₄.1.1.unit_labels (v := []) (a := a) (la := la) (lb := lb) (b := b)
          (w := [r, s]) (x := .disc [(a, la), r, s]) (by simp) (by simp) (by simp) rfl (by simp)
         Represents.step (u := 1) h₄.1 (CellRelation.absorbUnit [] R a b la lb r s ht.1
          (by simpa using ht.2)))⟩
    | r :: s :: z :: w', h₄ =>
      have ht := h₄.1.1.unit_labels (v := []) (a := a) (la := la) (lb := lb) (b := b)
        (w := r :: s :: z :: w') (x := .disc ((a, la) :: r :: s :: z :: w')) (by simp) (by simp)
        (by simp) rfl (by simp)
      exact .inl (zero h₄ (CellRelation.unitAtDisc [] R a b la lb _ (by simp) ht.1
        (by simpa using ht.2)))

/-- **Stable representatives**: the class of a nodal surface is zero or, up to sign, that of a
stable one of the same degree. -/
theorem nodalClass_eq_zero_or_exists_isStable (l : CellList α β) :
    nodalClass K d m l = 0 ∨ ∃ l' : CellList α β, ((l'.IsNodal ∧ l'.degree d = m) ∧ l'.IsStable) ∧
      ∃ u : ℤˣ, nodalClass K d m l = ((u : ℤ) : K) • nodalClass K d m l' := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    by_cases h : l.IsNodal ∧ l.degree d = m
    swap
    · exact .inl (nodalClass_eq_zero h)
    by_cases hs : l.IsStable
    · exact .inr ⟨l, ⟨h, hs⟩, 1, by simp⟩
    rcases exists_shorter (K := K) h hs with h₀ | ⟨l', hlt, hl', u, hu⟩
    · exact .inl h₀
    rcases ih _ (hn ▸ hlt) l' rfl with h₀ | ⟨l'', hl'', v, hv⟩
    · exact .inl (by rw [hu, h₀, smul_zero])
    · exact .inr ⟨l'', hl'', u * v, by rw [hu, hv, smul_smul, Units.val_mul, Int.cast_mul]⟩

/-- **The classes of stable surfaces span** in each degree. -/
theorem span_nodalClass_isStable :
    Submodule.span K (nodalClass K d m '' {l : CellList α β |
      (l.IsNodal ∧ l.degree d = m) ∧ l.IsStable}) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun x => ?_
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ x
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simpa only [map_add] using add_mem hf hg
  | single z k =>
    have e : (cellRelations K d α β m).mkQ (Finsupp.single z k) = k • nodalClass K d m z.1 := by
      rw [← Finsupp.smul_single_one, map_smul, nodalClass, freeCell, dif_pos z.2]
      rfl
    rw [e]
    rcases nodalClass_eq_zero_or_exists_isStable (K := K) (d := d) (m := m) z.1 with
      h | ⟨l', hl', u, hu⟩
    · simp [h]
    · rw [hu]
      exact Submodule.smul_mem _ _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨l', hl', rfl⟩))

end ChainFactorization
