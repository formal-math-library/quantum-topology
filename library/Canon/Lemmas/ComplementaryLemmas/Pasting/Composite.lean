import Canon.CategoryTheory.TwoCategory.Mates
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The composite of a pasting diagram is unique

A pasting diagram in a strict bicategory is pasted by steps, each of which replaces the source path
of a cell by its target path. In a diagram without cycles in which no cell lies on a point, two
sequences of steps between the same two paths apply the same cells and have the same composite.

## Main results

* `ComplementaryLemmas.Pasting.composite_eq_of_perm`: sequences of the same cells have the same composite.
* `ComplementaryLemmas.Pasting.perm_of_sweep`: two sequences between the same paths apply the same cells.
* `ComplementaryLemmas.Pasting.composite_eq`: they have the same composite.
-/

open CategoryTheory Bicategory

universe w v u

namespace ComplementaryLemmas.Pasting

/-- If a path is cut at two places, a path joins the first place to the second. -/
theorem exists_comp_of_comp_eq_comp {V : Type*} [Quiver V] {a b c d : V} {p : Quiver.Path a b}
    {q : Quiver.Path b d} {r : Quiver.Path a c} {s : Quiver.Path c d} (h : p.comp q = r.comp s)
    (hl : p.length ≤ r.length) : ∃ m : Quiver.Path b c, r = p.comp m ∧ q = m.comp s := by
  induction s with
  | nil => exact ⟨q, h.symm, rfl⟩
  | cons s e ih =>
    cases q with
    | nil =>
      have := congrArg Quiver.Path.length h
      simp only [Quiver.Path.comp_nil, Quiver.Path.comp_cons, Quiver.Path.length_cons,
        Quiver.Path.length_comp] at this
      omega
    | cons q f =>
      simp only [Quiver.Path.comp_cons, Quiver.Path.cons.injEq] at h
      obtain ⟨rfl, h, h'⟩ := h
      obtain ⟨m, hm, hm'⟩ := ih h.eq
      exact ⟨m, hm, by rw [hm', Quiver.Path.comp_cons, h'.eq]⟩

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- 2-cells on two parts of a 1-cell that do not meet may be applied in either order. -/
theorem whisker_comm {a b c d e z : B} (u : a ⟶ b) {s t : b ⟶ c} (α : s ⟶ t) (m : c ⟶ d)
    {s' t' : d ⟶ e} (β : s' ⟶ t') (w : e ⟶ z) :
    u ◁ (α ▷ (m ≫ s' ≫ w)) ≫ eqToHom (by simp only [Category.assoc]) ≫
        (u ≫ t ≫ m) ◁ (β ▷ w) =
      eqToHom (by simp only [Category.assoc]) ≫ (u ≫ s ≫ m) ◁ (β ▷ w) ≫
        eqToHom (by simp only [Category.assoc]) ≫ u ◁ (α ▷ (m ≫ t' ≫ w)) ≫
          eqToHom (by simp only [Category.assoc]) := by
  have key := whisker_exchange α (m ◁ (β ▷ w))
  have h := congrArg (fun x => u ◁ x) key
  simp only [Bicategory.whiskerLeft_comp] at h
  simp only [comp_whiskerLeft, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    whiskerLeft_comp, whiskerLeft_eqToHom, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
    eqToHom_refl, Category.id_comp]
  rw [reassoc_of% h]

/-- Steps on two parts of a 1-cell that do not meet may be applied in either order. -/
theorem toHom_comm {a b c d e z : B} (u : a ⟶ b) {s t : b ⟶ c} (α : s ⟶ t) (m : c ⟶ d)
    {s' t' : d ⟶ e} (β : s' ⟶ t') (w : e ⟶ z) {w₀ w₁ : c ⟶ z} {u₀ u₁ : a ⟶ d}
    (hw₀ : w₀ = m ≫ s' ≫ w) (hw₁ : w₁ = m ≫ t' ≫ w) (hu₀ : u₀ = u ≫ s ≫ m)
    (hu₁ : u₁ = u ≫ t ≫ m) {f f' f₁ f₁' f₂ f₂' g g' : a ⟶ z} (h₁ : u ≫ s ≫ w₀ = f)
    (h₂ : u ≫ t ≫ w₀ = f₁) (e₁ : f₁ = f₁') (h₃ : u₁ ≫ s' ≫ w = f₁') (h₄ : u₁ ≫ t' ≫ w = g)
    (e₀ : f = f') (h₅ : u₀ ≫ s' ≫ w = f') (h₆ : u₀ ≫ t' ≫ w = f₂) (e₂ : f₂ = f₂')
    (h₇ : u ≫ s ≫ w₁ = f₂') (h₈ : u ≫ t ≫ w₁ = g') (e₃ : g' = g) :
    PastingStep.toHom ⟨b, c, u, s, t, α, w₀, h₁, h₂⟩ ≫ eqToHom e₁ ≫
        PastingStep.toHom ⟨d, e, u₁, s', t', β, w, h₃, h₄⟩ =
      eqToHom e₀ ≫ PastingStep.toHom ⟨d, e, u₀, s', t', β, w, h₅, h₆⟩ ≫ eqToHom e₂ ≫
        PastingStep.toHom ⟨b, c, u, s, t, α, w₁, h₇, h₈⟩ ≫ eqToHom e₃ := by
  subst hw₀ hw₁ hu₀ hu₁ e₀ h₁ h₂ h₃ h₄ h₆ h₇ h₈
  simp only [PastingStep.toHom, Category.assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact whisker_comm u α m β w

variable {D : PastingDiagram B}

/-- The edges of a composite path. -/
theorem edges_comp {x y z : D.V} (p : Quiver.Path x y) (q : Quiver.Path y z) :
    D.edges (p.comp q) = D.edges p ++ D.edges q := by
  induction q with
  | nil => simp [PastingDiagram.edges]
  | cons q e ih => simp [PastingDiagram.edges, ih]

/-- A path of length `n` has `n` edges. -/
theorem length_edges {x y : D.V} (p : Quiver.Path x y) : (D.edges p).length = p.length := by
  induction p with
  | nil => rfl
  | cons q e ih => simp [PastingDiagram.edges, ih]

/-- Change of the source path along an equality. -/
theorem exists_sweep_congr {x y : D.V} {p p' q : Quiver.Path x y} {l : List (Fin D.n)} (h : p = p')
    (S : D.Sweep p q l) :
    ∃ S' : D.Sweep p' q l, S.composite = eqToHom (congrArg D.pathComp h) ≫ S'.composite ∧
      S'.composite = eqToHom (congrArg D.pathComp h.symm) ≫ S.composite := by
  subst h
  exact ⟨S, by simp, by simp⟩

/-- Two cells whose source paths do not meet may be applied in either order. -/
theorem step_comm {x y : D.V} (i j : Fin D.n) (p : Quiver.Path x (D.cellSrc i))
    (m : Quiver.Path (D.cellTgt i) (D.cellSrc j)) (q : Quiver.Path (D.cellTgt j) y) :
    (D.step i p ((m.comp (D.dom j)).comp q)).toHom ≫
        eqToHom (congrArg D.pathComp (by simp only [Quiver.Path.comp_assoc])) ≫
        (D.step j ((p.comp (D.cod i)).comp m) q).toHom =
      eqToHom (congrArg D.pathComp (by simp only [Quiver.Path.comp_assoc])) ≫
        (D.step j ((p.comp (D.dom i)).comp m) q).toHom ≫
        eqToHom (congrArg D.pathComp (by simp only [Quiver.Path.comp_assoc])) ≫
        (D.step i p ((m.comp (D.cod j)).comp q)).toHom ≫
        eqToHom (congrArg D.pathComp (by simp only [Quiver.Path.comp_assoc])) :=
  toHom_comm (D.pathComp p) (D.cell i) (D.pathComp m) (D.cell j) (D.pathComp q)
    (by simp only [PastingDiagram.pathComp, Prefunctor.mapPath_comp, composePath_comp,
      Category.assoc])
    (by simp only [PastingDiagram.pathComp, Prefunctor.mapPath_comp, composePath_comp,
      Category.assoc])
    (by simp only [PastingDiagram.pathComp, Prefunctor.mapPath_comp, composePath_comp,
      Category.assoc])
    (by simp only [PastingDiagram.pathComp, Prefunctor.mapPath_comp, composePath_comp,
      Category.assoc])
    _ _ _ _ _ _ _ _ _ _ _ _

/-- Two parts of a path without a common edge lie beside each other. -/
theorem exists_between {x y a b c d : D.V} {p : Quiver.Path x a} {s : Quiver.Path a b}
    {q : Quiver.Path b y} {p' : Quiver.Path x c} {s' : Quiver.Path c d} {q' : Quiver.Path d y}
    (h : (p.comp s).comp q = (p'.comp s').comp q') (hs' : 0 < s'.length)
    (hss' : ∀ e ∈ D.edges s, e ∉ D.edges s') (hl : p.length ≤ p'.length) :
    ∃ m : Quiver.Path b c, p' = (p.comp s).comp m ∧ q = (m.comp s').comp q' := by
  rw [Quiver.Path.comp_assoc, Quiver.Path.comp_assoc] at h
  obtain ⟨m₀, rfl, h₀⟩ := exists_comp_of_comp_eq_comp h hl
  rcases le_or_gt s.length m₀.length with hm | hm
  · obtain ⟨m, rfl, rfl⟩ := exists_comp_of_comp_eq_comp h₀ hm
    exact ⟨m, by rw [Quiver.Path.comp_assoc], by rw [Quiver.Path.comp_assoc]⟩
  · obtain ⟨r, hr, h₁⟩ := exists_comp_of_comp_eq_comp h₀.symm hm.le
    have hrl : 0 < r.length := by
      have := congrArg Quiver.Path.length hr
      rw [Quiver.Path.length_comp] at this
      omega
    have h₂ := congrArg D.edges h₁
    rw [edges_comp, edges_comp] at h₂
    rw [← length_edges] at hrl hs'
    match hd : D.edges s', hr' : D.edges r with
    | [], _ => simp [hd] at hs'
    | _, [] => simp [hr'] at hrl
    | e :: t, e' :: t' =>
      rw [hd, hr', List.cons_append, List.cons_append, List.cons_eq_cons] at h₂
      refine absurd (hd ▸ List.mem_cons_self) (hss' e ?_)
      rw [hr, edges_comp, hr', h₂.1]
      simp

/-- A cell that can be applied at once may be applied first. -/
theorem exists_front (hac : ∀ (x : D.V) (p : Quiver.Path x x), p.length = 0)
    (hpos : ∀ i, 0 < (D.dom i).length)
    (hdom : ∀ i j, ∀ e ∈ D.edges (D.dom i), e ∈ D.edges (D.dom j) → i = j)
    {x y : D.V} {p q : Quiver.Path x y} {l : List (Fin D.n)} (S : D.Sweep p q l)
    (j : Fin D.n) (hj : j ∈ l) (pre : Quiver.Path x (D.cellSrc j))
    (post : Quiver.Path (D.cellTgt j) y) (h : p = (pre.comp (D.dom j)).comp post) :
    ∃ S' : D.Sweep ((pre.comp (D.cod j)).comp post) q (l.erase j),
      S.composite =
        eqToHom (congrArg D.pathComp h) ≫ (D.step j pre post).toHom ≫ S'.composite := by
  induction S generalizing pre post with
  | nil => simp at hj
  | @cons i pre' post' q l S ih =>
    by_cases hij : i = j
    · subst hij
      have h₀ := h
      rw [Quiver.Path.comp_assoc, Quiver.Path.comp_assoc] at h₀
      have hlen : pre'.length = pre.length := by
        rcases le_total pre'.length pre.length with hl | hl
        · obtain ⟨m, rfl, -⟩ := exists_comp_of_comp_eq_comp h₀ hl
          rw [Quiver.Path.length_comp, hac _ m, Nat.add_zero]
        · obtain ⟨m, rfl, -⟩ := exists_comp_of_comp_eq_comp h₀.symm hl
          rw [Quiver.Path.length_comp, hac _ m, Nat.add_zero]
      have h' := h
      rw [Quiver.Path.comp_assoc, Quiver.Path.comp_assoc, Quiver.Path.comp_inj' hlen] at h'
      obtain ⟨rfl, h'⟩ := h'
      rw [Quiver.Path.comp_inj_right] at h'
      subst h'
      rw [List.erase_cons_head]
      exact ⟨S, by simp [PastingDiagram.Sweep.composite]⟩
    · have hj' : j ∈ l := (List.mem_cons.1 hj).resolve_left (Ne.symm hij)
      rw [List.erase_cons_tail (by simpa using hij)]
      rcases le_total pre'.length pre.length with hl | hl
      · obtain ⟨m, rfl, rfl⟩ := exists_between h (hpos j)
          (fun e he he' => hij (hdom i j e he he')) hl
        obtain ⟨S₁, h₁⟩ := ih hj' ((pre'.comp (D.cod i)).comp m) post
          (by simp only [Quiver.Path.comp_assoc])
        obtain ⟨S₂, h₂, -⟩ := exists_sweep_congr
          (p' := (pre'.comp (D.cod i)).comp ((m.comp (D.cod j)).comp post))
          (by simp only [Quiver.Path.comp_assoc]) S₁
        obtain ⟨S₃, h₃, -⟩ := exists_sweep_congr
          (p' := ((((pre'.comp (D.dom i)).comp m).comp (D.cod j)).comp post))
          (by simp only [Quiver.Path.comp_assoc]) (.cons i pre' _ S₂)
        refine ⟨S₃, ?_⟩
        have h₄ := step_comm i j pre' m post
        rw [PastingDiagram.Sweep.composite] at h₃ ⊢
        rw [h₁, h₂, reassoc_of% h₄]
        simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [h₃]
        simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      · obtain ⟨m, rfl, rfl⟩ := exists_between h.symm (hpos i)
          (fun e he he' => hij (hdom i j e he' he)) hl
        obtain ⟨S₁, h₁⟩ := ih hj' pre ((m.comp (D.cod i)).comp post')
          (by simp only [Quiver.Path.comp_assoc])
        obtain ⟨S₂, h₂, -⟩ := exists_sweep_congr
          (p' := ((((pre.comp (D.cod j)).comp m).comp (D.cod i)).comp post'))
          (by simp only [Quiver.Path.comp_assoc]) S₁
        obtain ⟨S₃, -, h₃⟩ := exists_sweep_congr
          (p' := (pre.comp (D.cod j)).comp ((m.comp (D.dom i)).comp post'))
          (by simp only [Quiver.Path.comp_assoc]) (.cons i ((pre.comp (D.cod j)).comp m) _ S₂)
        refine ⟨S₃, ?_⟩
        have h₄ := step_comm j i pre m post'
        rw [PastingDiagram.Sweep.composite] at h₃ ⊢
        rw [h₃, h₁, h₂, reassoc_of% h₄]
        simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]


/-- Two ways of applying the same cells have the same composite. -/
theorem composite_eq_of_perm (hac : ∀ (x : D.V) (p : Quiver.Path x x), p.length = 0)
    (hpos : ∀ i, 0 < (D.dom i).length)
    (hdom : ∀ i j, ∀ e ∈ D.edges (D.dom i), e ∈ D.edges (D.dom j) → i = j)
    {x y : D.V} {p q : Quiver.Path x y} {l l' : List (Fin D.n)} (S : D.Sweep p q l)
    (S' : D.Sweep p q l') (h : l.Perm l') : S.composite = S'.composite := by
  induction S' generalizing l with
  | nil =>
    obtain rfl := h.eq_nil
    cases S
    rfl
  | @cons j pre post q l' S' ih =>
    obtain ⟨S₁, h₁⟩ := exists_front hac hpos hdom S j (h.mem_iff.2 List.mem_cons_self) pre post rfl
    rw [h₁, eqToHom_refl, Category.id_comp, PastingDiagram.Sweep.composite,
      ih S₁ (by simpa using h.erase j)]

open scoped Classical in
/-- The number of times that an edge occurs changes by the cells that are applied. -/
theorem count_edges {x y : D.V} {p q : Quiver.Path x y} {l : List (Fin D.n)} (S : D.Sweep p q l)
    (e : Σ u v : D.V, u ⟶ v) :
    (D.edges q).count e + (l.map fun i => (D.edges (D.dom i)).count e).sum =
      (D.edges p).count e + (l.map fun i => (D.edges (D.cod i)).count e).sum := by
  induction S with
  | nil => rfl
  | cons i pre post S ih =>
    simp only [edges_comp, List.count_append, List.map_cons, List.sum_cons] at ih ⊢
    omega


/-- An edge of a path cuts it in two. -/
theorem exists_eq_of_mem_edges {x y : D.V} {p : Quiver.Path x y} {u v : D.V} {e : u ⟶ v}
    (h : (⟨u, v, e⟩ : Σ u v : D.V, u ⟶ v) ∈ D.edges p) :
    ∃ (p₁ : Quiver.Path x u) (p₂ : Quiver.Path v y), p = (p₁.cons e).comp p₂ := by
  induction p with
  | nil => simp [PastingDiagram.edges] at h
  | cons p f ih =>
    rw [PastingDiagram.edges, List.mem_append, List.mem_singleton] at h
    rcases h with h | h
    · obtain ⟨p₁, p₂, rfl⟩ := ih h
      exact ⟨p₁, p₂.cons f, rfl⟩
    · cases h
      exact ⟨p, .nil, rfl⟩

/-- Without cycles a path uses no edge twice. -/
theorem nodup_edges (hac : ∀ (x : D.V) (p : Quiver.Path x x), p.length = 0) {x y : D.V}
    (p : Quiver.Path x y) : (D.edges p).Nodup := by
  induction p with
  | nil => exact List.nodup_nil
  | cons p f ih =>
    rw [PastingDiagram.edges]
    refine List.nodup_append.2 ⟨ih, List.nodup_singleton _, fun e he e' he' => ?_⟩
    rintro rfl
    rw [List.mem_singleton] at he'
    subst he'
    obtain ⟨p₁, p₂, -⟩ := exists_eq_of_mem_edges he
    exact absurd (hac _ (p₂.cons f)) (by simp)

open scoped Classical in
/-- If some sequence applies every cell once, an edge lies on the source path of one cell at
most. -/
theorem dom_unique (hac : ∀ (x : D.V) (p : Quiver.Path x x), p.length = 0)
    (hcod : ∀ i j, ∀ e ∈ D.edges (D.cod i), e ∈ D.edges (D.cod j) → i = j) {a z : D.V}
    {src tgt : Quiver.Path a z} (hsrc : ∀ i, ∀ e ∈ D.edges src, e ∉ D.edges (D.cod i))
    {l : List (Fin D.n)} (S : D.Sweep src tgt l) (hl : l.Perm (List.finRange D.n)) (i j : Fin D.n)
    (e) (hi : e ∈ D.edges (D.dom i)) (hj : e ∈ D.edges (D.dom j)) : i = j := by
  by_contra hij
  have h := count_edges S e
  rw [(hl.map _).sum_eq, (hl.map _).sum_eq, ← Fin.sum_univ_def, ← Fin.sum_univ_def] at h
  have h₁ : (D.edges src).count e + ∑ k, (D.edges (D.cod k)).count e ≤ 1 := by
    by_cases he : e ∈ D.edges src
    · rw [Finset.sum_eq_zero fun k _ => List.count_eq_zero.2 (hsrc k e he), Nat.add_zero]
      exact List.nodup_iff_count_le_one.1 (nodup_edges hac src) e
    · rw [List.count_eq_zero.2 he, Nat.zero_add]
      by_cases hk : ∃ k, e ∈ D.edges (D.cod k)
      · obtain ⟨k, hk⟩ := hk
        rw [Finset.sum_eq_single k
          (fun m _ hm => List.count_eq_zero.2 fun h' => hm (hcod m k e h' hk)) (by simp)]
        exact List.nodup_iff_count_le_one.1 (nodup_edges hac (D.cod k)) e
      · push Not at hk
        rw [Finset.sum_eq_zero fun k _ => List.count_eq_zero.2 (hk k)]
        exact Nat.zero_le _
  have h₂ : ∑ k ∈ {i, j}, (D.edges (D.dom k)).count e ≤ ∑ k, (D.edges (D.dom k)).count e :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_pair hij] at h₂
  have := List.count_pos_iff.2 hi
  have := List.count_pos_iff.2 hj
  omega

/-- A sum along a list, with multiplicities. -/
theorem sum_map_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (l : List ι) (f : ι → ℕ) :
    (l.map f).sum = ∑ k, l.count k * f k := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.count_cons, add_mul, Finset.sum_add_distrib]
    simp [add_comm]

open scoped Classical in
/-- Two ways between the same paths apply the same cells. -/
theorem perm_of_sweep (hac : ∀ (x : D.V) (p : Quiver.Path x x), p.length = 0)
    (hpos : ∀ i, 0 < (D.dom i).length)
    (hcod : ∀ i j, ∀ e ∈ D.edges (D.cod i), e ∈ D.edges (D.cod j) → i = j) {a z : D.V}
    {src tgt : Quiver.Path a z} (hsrc : ∀ i, ∀ e ∈ D.edges src, e ∉ D.edges (D.cod i))
    {L : List (Fin D.n)} (S₀ : D.Sweep src tgt L) (hL : L.Perm (List.finRange D.n)) {x y : D.V}
    {p q : Quiver.Path x y} {l l' : List (Fin D.n)} (S : D.Sweep p q l) (S' : D.Sweep p q l') :
    l.Perm l' := by
  have hdom := dom_unique hac hcod hsrc S₀ hL
  have key : ∀ {s t : Quiver.Path a z} {M : List (Fin D.n)} (T : D.Sweep s t M),
      (∀ e ∈ D.edges s, ∀ j, e ∈ D.edges (D.cod j) → l.count j = l'.count j) →
        ∀ i ∈ M, l.count i = l'.count i := by
    intro s t M T
    induction T with
    | nil => intro _ i hi; simp at hi
    | @cons i pre post t M T ih =>
      intro hs
      have hi : l.count i = l'.count i := by
        have hi := hpos i
        rw [← length_edges] at hi
        obtain ⟨e, he⟩ := List.exists_mem_of_length_pos hi
        have h₁ := count_edges S e
        have h₂ := count_edges S' e
        simp only [sum_map_eq] at h₁ h₂
        have h₃ : ∑ k, l.count k * (D.edges (D.cod k)).count e =
            ∑ k, l'.count k * (D.edges (D.cod k)).count e := by
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : e ∈ D.edges (D.cod k)
          · rw [hs e (by simp [edges_comp, he]) k hk]
          · rw [List.count_eq_zero.2 hk, Nat.mul_zero, Nat.mul_zero]
        have h₄ : ∀ m : List (Fin D.n), ∑ k, m.count k * (D.edges (D.dom k)).count e =
            m.count i * (D.edges (D.dom i)).count e := fun m =>
          Finset.sum_eq_single i (fun k _ hk => by
            rw [List.count_eq_zero.2 fun h' => hk (hdom k i e h' he), Nat.mul_zero]) (by simp)
        rw [h₄] at h₁ h₂
        have := List.count_pos_iff.2 he
        exact Nat.eq_of_mul_eq_mul_right this (by omega)
      intro j hj
      rcases List.mem_cons.1 hj with rfl | hj
      · exact hi
      refine ih (fun e he k hk => ?_) j hj
      rw [edges_comp, edges_comp, List.mem_append, List.mem_append] at he
      rcases he with (he | he) | he
      · exact hs e (by simp [edges_comp, he]) k hk
      · exact hcod i k e he hk ▸ hi
      · exact hs e (by simp [edges_comp, he]) k hk
  refine List.perm_iff_count.2 fun i => key S₀ (fun e he j hj => absurd hj (hsrc j e he)) i ?_
  exact hL.mem_iff.2 (List.mem_finRange i)

/-- **The pasting theorem**, uniqueness: in a diagram without cycles, in which no cell lies on a
point, every edge is in the target of one cell at most and never in one if it is on the source path,
and some sequence of steps applies every cell once, any two sequences of steps between the same two
paths have the same composite. -/
theorem composite_eq (hac : ∀ (x : D.V) (p : Quiver.Path x x), p.length = 0)
    (hpos : ∀ i, 0 < (D.dom i).length)
    (hcod : ∀ i j, ∀ e ∈ D.edges (D.cod i), e ∈ D.edges (D.cod j) → i = j) {a z : D.V}
    {src tgt : Quiver.Path a z} (hsrc : ∀ i, ∀ e ∈ D.edges src, e ∉ D.edges (D.cod i))
    {L : List (Fin D.n)} (S₀ : D.Sweep src tgt L) (hL : L.Perm (List.finRange D.n)) {x y : D.V}
    {p q : Quiver.Path x y} {l l' : List (Fin D.n)} (S : D.Sweep p q l) (S' : D.Sweep p q l') :
    S.composite = S'.composite :=
  composite_eq_of_perm hac hpos (dom_unique hac hcod hsrc S₀ hL) S S'
    (perm_of_sweep hac hpos hcod hsrc S₀ hL S S')

end ComplementaryLemmas.Pasting
