/-
The plumbing link of a weighted tree is unique.
-/
import Canon.Lemmas.Checks.Plumbing.EarlierNeighbour
import Canon.Lemmas.Checks.Plumbing.MeridianOrder
import Mathlib.Data.Fin.Tuple.Embedding

/-!
# Uniqueness of the plumbing link

The plumbing link of a tree is built from an unknot by adding meridians, one vertex after the other
and in some tubes.  Neither the order nor the tubes matter: a leaf of the tree can always be added
last, and the link without it is isotopic to any other one by induction.  So a weighted tree has one
plumbing link, up to isotopy and the orientations of the components.

Gukov and Manolescu, *A two-variable series for knot complements*, Section 3.1.

## Main results

* `Checks.Plumbing.exists_isotopicB_reorient`: chained links along the same tree are isotopic.
* `Checks.Plumbing.isPlumbingLink_iff`: the plumbing links of a weighted tree.
-/

open scoped Manifold ContDiff
open Metric Knot

noncomputable section

namespace Checks.Plumbing

variable {n : ℕ} {G : SimpleGraph (Fin n)}
  {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {S S' : Set (Fin n)}
  {x y z w : Fin n}

/-- The component `x` of the link is a meridian of the component `y`, as far as the components in
`S` are concerned. -/
def IsMeridianOver (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (S : Set (Fin n))
    (x y : Fin n) : Prop :=
  ∀ (m : ℕ) (e : Fin (m + 1) ↪ Fin n) (i : Fin m), (∀ a : Fin m, e a.castSucc ∈ S) →
    e (Fin.last m) = x → e i.castSucc = y → EndsInMeridian (L.sublink e) i

/-- A meridian over some components is one over fewer components. -/
theorem IsMeridianOver.mono (h : IsMeridianOver L S x y) (hS : S' ⊆ S) : IsMeridianOver L S' x y :=
  fun _ e i ha => h _ e i fun a => hS (ha a)

/-- It suffices to look at one numbering of the components. -/
theorem isMeridianOver_of_endsInMeridian {m : ℕ} {e : Fin (m + 1) ↪ Fin n} {i : Fin m}
    (h : EndsInMeridian (L.sublink e) i) (hS : ∀ z ∈ S, ∃ a : Fin m, e a.castSucc = z) :
    IsMeridianOver L S (e (Fin.last m)) (e i.castSucc) := by
  intro k f j hf hlast hj
  have hex : ∀ a, ∃ b, e b = f a := fun a => by
    induction a using Fin.lastCases with
    | last => exact ⟨_, hlast.symm⟩
    | cast a =>
      obtain ⟨b, hb⟩ := hS _ (hf a)
      exact ⟨_, hb⟩
  choose g hg using hex
  have := h.sublink ⟨g, fun a b hab => f.injective (by rw [← hg, ← hg, hab])⟩ (i := j)
    (e.injective ((hg _).trans hlast)) (e.injective ((hg _).trans hj))
  refine this.of_isotopicB (Link.IsotopicB.of_eq (Link.ext fun a t => ?_))
  rw [Link.sublink_apply, Link.sublink_apply, Link.sublink_apply]
  exact congrArg (fun a => L a t) (hg a).symm

/-- The components in a set can be numbered. -/
theorem exists_embedding_range_eq (S : Set (Fin n)) :
    ∃ (m : ℕ) (e : Fin m ↪ Fin n), Set.range e = S := by
  classical
  refine ⟨_, S.toFinset.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
  rw [Function.Embedding.coe_trans, Set.range_comp, Equiv.coe_toEmbedding, Equiv.range_eq_univ,
    Set.image_univ, Function.Embedding.coe_subtype, Subtype.range_coe]
  exact Set.coe_toFinset S

/-- **Meridians can be added in any order.** -/
theorem IsMeridianOver.swap (h : IsMeridianOver L S x y) (h' : IsMeridianOver L (insert x S) z w)
    (hy : y ∈ S) (hw : w ∈ S) (hx : x ∉ S) (hz : z ∉ S) (hxz : x ≠ z) :
    IsMeridianOver L (insert z S) x y := by
  obtain ⟨m, e, rfl⟩ := exists_embedding_range_eq S
  obtain ⟨i, rfl⟩ := hy
  obtain ⟨j, rfl⟩ := hw
  set E₁ := Fin.Embedding.snoc e hx
  have hr : ∀ a, E₁ a ∈ insert x (Set.range e) := fun a => by
    induction a using Fin.lastCases with
    | last => exact Or.inl Fin.Embedding.snoc_last
    | cast a => exact Or.inr ⟨a, Fin.Embedding.snoc_castSucc.symm⟩
  have hz' : z ∉ Set.range E₁ := by
    rintro ⟨a, rfl⟩
    exact (hr a).elim (fun e => hxz e.symm) hz
  set E := Fin.Embedding.snoc E₁ hz'
  have h1 : EndsInMeridian (L.sublink E) j.castSucc :=
    h' _ E j.castSucc (fun a => by rw [Fin.Embedding.snoc_castSucc]; exact hr a)
      Fin.Embedding.snoc_last (by rw [Fin.Embedding.snoc_castSucc, Fin.Embedding.snoc_castSucc])
  have h2 : EndsInMeridian ((L.sublink E).sublink Fin.castSuccEmb) i := by
    refine (h _ E₁ i (fun a => ⟨a, Fin.Embedding.snoc_castSucc.symm⟩) Fin.Embedding.snoc_last
      Fin.Embedding.snoc_castSucc).of_isotopicB (Link.IsotopicB.of_eq (Link.ext fun a t => ?_))
    rw [Link.sublink_apply, Link.sublink_apply, Link.sublink_apply]
    exact congrArg (fun a => L a t) Fin.Embedding.snoc_castSucc
  have hlast : E (swapLast m (Fin.last _)) = x := by
    rw [swapLast_last, Fin.Embedding.snoc_castSucc, Fin.Embedding.snoc_last]
  have hold : ∀ a : Fin m, E (swapLast m a.castSucc.castSucc) = e a := fun a => by
    rw [swapLast_castSucc_castSucc, Fin.Embedding.snoc_castSucc, Fin.Embedding.snoc_castSucc]
  have hnew : E (swapLast m (Fin.last m).castSucc) = z := by
    rw [swapLast_castSucc_last, Fin.Embedding.snoc_last]
  have := isMeridianOver_of_endsInMeridian (S := insert z (Set.range e))
    (e := (swapLast m).trans E) (h1.swap h2) fun a ha => ?_
  · rwa [Function.Embedding.trans_apply, Function.Embedding.trans_apply, hlast, hold] at this
  · rcases ha with rfl | ⟨a, rfl⟩
    exacts [⟨_, hnew⟩, ⟨_, hold a⟩]

/-- An unknot and its meridian can be exchanged. -/
theorem IsMeridianOver.swap_two (h : IsMeridianOver L {x} y x) (hxy : x ≠ y)
    (hx : (L.component x).IsotopicB unknot.toSphere) :
    IsMeridianOver L {y} x y ∧ (L.component y).IsotopicB unknot.toSphere := by
  let e : Fin 2 ↪ Fin n := ⟨![x, y], by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [hxy, hxy.symm]⟩
  have h1 : EndsInMeridian (L.sublink e) 0 := h 1 e 0 (fun a => by
    rw [Fin.fin_one_eq_zero a]; rfl) rfl rfl
  have h2 := h1.isotopicB_swap hx
  refine ⟨?_, ?_⟩
  · exact isMeridianOver_of_endsInMeridian (e := (Equiv.swap 0 1).toEmbedding.trans e)
      (i := (0 : Fin 1)) (h1.of_isotopicB h2.symm) fun a ha => ⟨0, ha.symm⟩
  · exact (h2.component 0).symm.trans hx

/-- The components of `L` in the list, added from the last one to the first, are chained along the
graph `G`: the last one is an unknot, and each other one is a meridian of the only component behind
it to which it is joined. -/
inductive Grows (G : SimpleGraph (Fin n))
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) : List (Fin n) → Prop
  | single {x : Fin n} : (L.component x).IsotopicB unknot.toSphere → Grows G L [x]
  | cons {x y : Fin n} {l : List (Fin n)} : Grows G L l → x ∉ l → y ∈ l →
      (∀ z ∈ l, G.Adj x z ↔ z = y) → IsMeridianOver L {z | z ∈ l} x y → Grows G L (x :: l)

variable {l : List (Fin n)}

/-- Each component of a chain is joined to another one, unless it is alone. -/
theorem Grows.eq_or_exists_adj (h : Grows G L l) (hx : x ∈ l) : l = [x] ∨ ∃ y ∈ l, G.Adj x y := by
  induction h with
  | single _ => exact Or.inl (by rw [List.mem_singleton.1 hx])
  | @cons a b l hl ha hb hadj _ ih =>
    right
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨b, List.mem_cons_of_mem _ hb, (hadj b hb).2 rfl⟩
    · rcases ih hx with rfl | ⟨y, hy, hxy⟩
      · exact ⟨a, List.mem_cons_self, ((hadj x hx).2 (List.mem_singleton.1 hb).symm).symm⟩
      · exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

/-- **A leaf can be added last.** -/
theorem Grows.exists_perm (h : Grows G L l) (hx : x ∈ l) (hy : y ∈ l)
    (hxy : ∀ z ∈ l, G.Adj x z ↔ z = y) : ∃ l', l.Perm (x :: l') ∧ Grows G L (x :: l') := by
  induction h with
  | @single a _ =>
    obtain rfl := List.mem_singleton.1 hx
    obtain rfl := List.mem_singleton.1 hy
    exact absurd ((hxy _ hy).2 rfl) (G.loopless.irrefl _)
  | @cons a b l hl ha hb hadj hm ih =>
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact ⟨l, List.Perm.refl _, hl.cons ha hb hadj hm⟩
    have hxa : x ≠ a := fun e => ha (e ▸ hx')
    by_cases hya : y = a
    · -- the list has two members
      subst hya
      obtain rfl := (hadj x hx').1 ((hxy y hy).2 rfl).symm
      obtain rfl : l = [x] := by
        refine (hl.eq_or_exists_adj hx').resolve_right ?_
        rintro ⟨z, hz, hxz⟩
        exact ha ((hxy z (List.mem_cons_of_mem _ hz)).1 hxz ▸ hz)
      have h0 : (L.component x).IsotopicB unknot.toSphere := by
        cases hl with
        | single h => exact h
        | cons _ _ h => exact absurd h List.not_mem_nil
      obtain ⟨h1, h2⟩ := IsMeridianOver.swap_two (hm.mono fun z hz => by simpa using hz) hxa h0
      exact ⟨[y], List.Perm.swap _ _ _, (Grows.single h2).cons (by simpa using hxa)
        (List.mem_singleton_self y) (fun z hz => hxy z (by simp_all)) (h1.mono fun z hz => by
          simpa using hz)⟩
    · have hy' : y ∈ l := (List.mem_cons.1 hy).resolve_left hya
      have hna : ¬ G.Adj x a := fun h => hya ((hxy a List.mem_cons_self).1 h).symm
      obtain ⟨l', hp, h'⟩ := ih hx' hy' fun z hz => hxy z (List.mem_cons_of_mem _ hz)
      have hb' : b ∈ l' := by
        refine (List.mem_cons.1 (hp.mem_iff.1 hb)).resolve_left ?_
        rintro rfl
        exact hna ((hadj b hb).2 rfl).symm
      have hsub : ∀ z ∈ l', z ∈ l := fun z hz => hp.mem_iff.2 (List.mem_cons_of_mem _ hz)
      refine ⟨a :: l', (hp.cons a).trans (List.Perm.swap _ _ _), ?_⟩
      cases h' with
      | single _ => exact absurd hb' List.not_mem_nil
      | @cons _ c _ hl' hx'' hc hadj' hm' =>
        refine (hl'.cons (fun h => ha (hsub a h)) hb' (fun z hz => hadj z (hsub z hz))
          (hm.mono fun z hz => hsub z hz)).cons (fun h => ?_) (List.mem_cons_of_mem _ hc)
          (fun z hz => ?_)
          ((hm'.swap (hm.mono ?_) hc hb' hx'' (fun h => ha (hsub a h)) hxa).mono ?_)
        · exact (List.mem_cons.1 h).elim hxa hx''
        · rcases List.mem_cons.1 hz with rfl | hz
          · exact iff_of_false hna fun e => ha (hsub z (e ▸ hc))
          · exact hadj' z hz
        · rintro z (rfl | hz)
          exacts [hx', hsub z hz]
        · exact fun z hz => List.mem_cons.1 hz

/-- **Uniqueness.**  Two chains of unknots along the same graph and with the same components are
isotopic. -/
theorem Grows.exists_isotopicB {l' : List (Fin n)} (h : Grows G L l) (h' : Grows G L' l')
    (hl : l.Perm l') : ∃ (m : ℕ) (e : Fin m ↪ Fin n), Set.range e = {x | x ∈ l} ∧
      (L.sublink e).IsotopicB (L'.sublink e) := by
  induction h generalizing l' with
  | @single x hx =>
    obtain rfl := List.perm_singleton.1 hl.symm
    have hx' : (L'.component x).IsotopicB unknot.toSphere := by
      cases h' with
      | single h => exact h
      | cons _ _ h => exact absurd h List.not_mem_nil
    exact ⟨1, ⟨fun _ => x, fun _ _ _ => Subsingleton.elim _ _⟩, Set.ext fun y =>
      ⟨fun ⟨_, h⟩ => List.mem_singleton.2 h.symm, fun h => ⟨0, (List.mem_singleton.1 h).symm⟩⟩,
      hx.trans hx'.symm⟩
  | @cons x y l hl' hx hy hadj hm ih =>
    obtain ⟨l₂, hp, h₂⟩ := h'.exists_perm (x := x) (y := y) (hl.mem_iff.1 List.mem_cons_self)
      (hl.mem_iff.1 (List.mem_cons_of_mem _ hy)) fun z hz => by
        rcases List.mem_cons.1 (hl.mem_iff.2 hz) with rfl | hz
        · exact iff_of_false (G.loopless.irrefl _) fun e => hx (e ▸ hy)
        · exact hadj z hz
    have hl₂ : l.Perm l₂ := (hl.trans hp).cons_inv
    cases h₂ with
    | single _ => exact absurd (hl₂.mem_iff.1 hy) List.not_mem_nil
    | @cons _ y₂ _ h₂ hx₂ hy₂ hadj₂ hm₂ =>
      obtain rfl : y = y₂ := (hadj₂ y (hl₂.mem_iff.1 hy)).1 ((hadj y hy).2 rfl)
      obtain ⟨m, e, he, hiso⟩ := ih h₂ hl₂
      have hmem : ∀ z, z ∈ Set.range e ↔ z ∈ l := fun z => by rw [he]; rfl
      obtain ⟨i, rfl⟩ := (hmem y).2 hy
      have hx' : x ∉ Set.range e := fun h => hx ((hmem x).1 h)
      set E := Fin.Embedding.snoc e hx'
      have hE : ∀ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
          (K.sublink E).sublink Fin.castSuccEmb = K.sublink e := fun K => Link.ext fun a t =>
        congrArg (fun a => K a t) Fin.Embedding.snoc_castSucc
      refine ⟨m + 1, E, ?_, EndsInMeridian.isotopicB (j := i) (hm _ E i (fun a => ?_)
        Fin.Embedding.snoc_last Fin.Embedding.snoc_castSucc) (hm₂ _ E i (fun a => ?_)
        Fin.Embedding.snoc_last Fin.Embedding.snoc_castSucc) (by rw [hE, hE]; exact hiso)⟩
      · ext z
        rw [Fin.Embedding.coe_snoc, Fin.range_snoc, Set.mem_insert_iff, hmem]
        exact List.mem_cons.symm
      · rw [Fin.Embedding.snoc_castSucc]
        exact (hmem _).1 ⟨a, rfl⟩
      · rw [Fin.Embedding.snoc_castSucc]
        exact hl₂.mem_iff.1 ((hmem _).1 ⟨a, rfl⟩)

/-- The members of a chain are distinct. -/
theorem Grows.nodup (h : Grows G L l) : l.Nodup := by
  induction h with
  | single _ => exact List.nodup_singleton _
  | cons _ hx _ _ _ ih => exact List.nodup_cons.2 ⟨hx, ih⟩

/-- The components of a chained link of unknots, linked once along each edge, form a chain. -/
theorem exists_grows (h : Plumbing.IsChainedLink G L)
    (hlk : ∀ x y, G.Adj x y → L.sphereLinkingNumber x y = 1) :
    ∃ (L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (l : List (Fin n)),
      L.IsotopicB L' ∧ (∀ x, x ∈ l) ∧ Grows G L' l := by
  obtain ⟨hG, L', σ, hiso, hstep⟩ := h
  have hn : 0 < n := Fin.pos_iff_nonempty.2 hG.connected.nonempty
  have huniq : ∀ i : Fin n, i.val ≠ 0 → ∃! j, j < i ∧ G.Adj (σ j) (σ i) := fun i hi =>
    existsUnique_earlier_neighbour hG σ (fun k hk => by
      obtain ⟨T, j, hj, -⟩ := (hstep k).2 hk
      exact ⟨Fin.castLE k.isLt.le j, j.isLt, hj⟩) hi
  have key : ∀ i, 1 ≤ i → i ≤ n → ∃ l : List (Fin n),
      (∀ z, z ∈ l ↔ ∃ a : Fin n, a.val < i ∧ σ a = z) ∧ Grows G L' l := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro _
      refine ⟨[σ ⟨0, hn⟩], fun z => ⟨fun hz =>
        ⟨⟨0, hn⟩, zero_lt_one, (List.mem_singleton.1 hz).symm⟩, ?_⟩,
        .single ((hstep ⟨0, hn⟩).1 rfl)⟩
      rintro ⟨a, ha, rfl⟩
      obtain rfl : a = ⟨0, hn⟩ := Fin.ext (Nat.lt_one_iff.1 ha)
      exact List.mem_singleton_self _
    | succ i hi ih =>
      intro hin
      obtain ⟨l, hl, hgrows⟩ := ih (by omega)
      set k : Fin n := ⟨i, hin⟩
      have hk : k.val ≠ 0 := by simp only [k]; omega
      obtain ⟨T, j, hadj, hc⟩ := (hstep k).2 hk
      let e : Fin (i + 1) ↪ Fin n := (Fin.castLEEmb hin).trans σ.toEmbedding
      have hm : EndsInMeridian (L'.sublink e) j := by
        refine endsInMeridian_of_carrier_eq (T.copy _ fun a t => rfl) hc ?_
        rw [Link.sphereLinkingNumber_sublink, ← hiso.sphereLinkingNumber_eq]
        exact hlk _ _ hadj
      refine ⟨σ k :: l, fun z => ?_, hgrows.cons (y := σ (Fin.castLE k.isLt.le j)) (fun h => ?_)
        ((hl _).2 ⟨_, j.isLt, rfl⟩) (fun z hz => ?_)
        (isMeridianOver_of_endsInMeridian hm fun z hz => ?_)⟩
      · rw [List.mem_cons, hl]
        constructor
        · rintro (rfl | ⟨a, ha, rfl⟩)
          exacts [⟨k, Nat.lt_succ_self i, rfl⟩, ⟨a, Nat.lt_succ_of_lt ha, rfl⟩]
        · rintro ⟨a, ha, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | ha
          exacts [Or.inr ⟨a, ha, rfl⟩, Or.inl (congrArg σ (Fin.ext ha))]
      · obtain ⟨a, ha, he⟩ := (hl _).1 h
        exact absurd (congrArg Fin.val (σ.injective he)) ha.ne
      · obtain ⟨a, ha, rfl⟩ := (hl _).1 hz
        refine ⟨fun h => congrArg σ ((huniq k hk).unique ⟨ha, h.symm⟩ ⟨j.isLt, hadj⟩), fun h => ?_⟩
        rw [h]
        exact hadj.symm
      · obtain ⟨a, ha, rfl⟩ := (hl _).1 hz
        exact ⟨⟨a, ha⟩, rfl⟩
  obtain ⟨l, hl, h⟩ := key n hn le_rfl
  exact ⟨L', l, hiso, fun x => (hl x).2 ⟨σ.symm x, Fin.isLt _, σ.apply_symm_apply x⟩, h⟩

/-- Chained links of unknots along the same tree are isotopic, if in both each edge links once. -/
theorem isotopicB_of_eq_one (h : Plumbing.IsChainedLink G L)
    (h' : Plumbing.IsChainedLink G L')
    (hlk : ∀ x y, G.Adj x y → L.sphereLinkingNumber x y = 1)
    (hlk' : ∀ x y, G.Adj x y → L'.sphereLinkingNumber x y = 1) : L.IsotopicB L' := by
  obtain ⟨K, l, hK, hl, hgrows⟩ := exists_grows h hlk
  obtain ⟨K', l', hK', hl', hgrows'⟩ := exists_grows h' hlk'
  obtain ⟨m, e, he, hiso⟩ := hgrows.exists_isotopicB hgrows'
    ((List.perm_ext_iff_of_nodup hgrows.nodup hgrows'.nodup).2 fun x =>
      iff_of_true (hl x) (hl' x))
  have hex : ∀ x, ∃ a, e a = x := fun x => he.ge (hl x)
  choose f hf using hex
  have hsub : ∀ J : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
      (J.sublink e).sublink ⟨f, fun x y hxy => by rw [← hf x, hxy, hf]⟩ = J := fun J =>
    Link.ext fun x t => congrArg (fun a => J a t) (hf x)
  refine hK.trans (Link.IsotopicB.trans ?_ hK'.symm)
  rw [← hsub K, ← hsub K']
  exact hiso.sublink _

/-- The components of a chained link of unknots can be oriented so that each edge links once. -/
theorem exists_reorient_eq_one (h : Plumbing.IsChainedLink G L) :
    ∃ ε, ∀ x y, G.Adj x y → (L.reorient ε).sphereLinkingNumber x y = 1 := by
  classical
  obtain ⟨δ, hδ, hL⟩ := FurtherTheory.exists_signs_of_isChainedLink h
  have hsign : ∀ x, (bif decide (δ x = -1) then -1 else 1) = δ x := fun x => by
    rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ (hδ x)) with h | h <;> simp [h]
  refine ⟨fun x => decide (δ x = -1), fun x y hxy => ?_⟩
  rw [Link.sphereLinkingNumber_reorient, hsign, hsign, hL x y hxy.ne, if_pos hxy]
  linear_combination δ y * δ y * hδ x + hδ y

/-- **Chained links of unknots along the same tree are isotopic**, up to the orientations of their
components. -/
theorem exists_isotopicB_reorient (h : Plumbing.IsChainedLink G L)
    (h' : Plumbing.IsChainedLink G L') : ∃ ε, L.IsotopicB (L'.reorient ε) := by
  obtain ⟨ε, hε⟩ := exists_reorient_eq_one h
  obtain ⟨ε', hε'⟩ := exists_reorient_eq_one h'
  have := (isotopicB_of_eq_one (FurtherTheory.isChainedLink_reorient h ε)
    (FurtherTheory.isChainedLink_reorient h' ε') hε hε').reorient ε
  rw [Link.reorient_reorient_self, Link.reorient_reorient] at this
  exact ⟨_, this⟩

/-- **The plumbing link of a weighted tree is unique**: the plumbing links of `Γ` are the links that
are isotopic to one of them, up to the orientations of the components, and have the same framing
numbers. -/
theorem isPlumbingLink_iff {Γ : Plumbing.Graph n} {T : Tube L}
    (h : Plumbing.IsPlumbingLink Γ T) (T' : Tube L') :
    Plumbing.IsPlumbingLink Γ T' ↔ (∃ ε, L.IsotopicB (L'.reorient ε)) ∧
      ∀ i, (T'.corePair i).sphereLinkingNumber 0 1 = (T.corePair i).sphereLinkingNumber 0 1 := by
  refine ⟨fun h' => ⟨exists_isotopicB_reorient h.1 h'.1, fun i => (h'.2 i).trans (h.2 i).symm⟩, ?_⟩
  rintro ⟨⟨ε, hε⟩, hf⟩
  refine ⟨?_, fun i => (hf i).trans (h.2 i)⟩
  obtain ⟨hG, K, σ, hK, hstep⟩ := h.1
  rw [← L'.reorient_reorient_self ε]
  exact FurtherTheory.isChainedLink_reorient ⟨hG, K, σ, hε.symm.trans hK, hstep⟩ ε

end Checks.Plumbing
