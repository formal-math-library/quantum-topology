/-
Subdivision keeps simple connectivity.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Ideal
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Simple connectivity of fine patterns

Simple connectivity is meant combinatorially: a labelling of the edges by elements of a group
that is inverse on reversed edges and trivial around triangles is a coboundary. It passes to the
fine subdivision and, with squares added to the triangles, to what is left after deleting chosen
inner edges, at most one in each triangle. Connected components are respected too.

## Main results

* `FinePattern.IsSimplyConnectedComplex`, `FinePattern.fineGraph_cocycle`.
* `FinePattern.deleteEdges_cocycle`.
* `FinePattern.fineGraph_reachable`, `FinePattern.deleteEdges_reachable`.
-/

universe u v

namespace FinePattern

variable {V : Type u}

/-- A complex contains the edges of its triangles. -/
def IsClosedComplex (K : Set (Finset V)) : Prop :=
  ∀ t ∈ K, t.card = 3 → ∀ e ⊆ t, e.card = 2 → e ∈ K

theorem isClosedComplex_cliques (G : SimpleGraph V) : IsClosedComplex (cliques G) :=
  fun _ ht _ _ he hc => ⟨by omega, ht.2.subset (Finset.coe_subset.2 he)⟩

/-- Every labelling of a complex by a group that is trivial around its triangles is a
coboundary. -/
def IsSimplyConnectedComplex [DecidableEq V] (K : Set (Finset V)) : Prop :=
  ∀ (H : Type v) [Group H] (ω : V → V → H),
    (∀ a c, a ≠ c → ({a, c} : Finset V) ∈ K → ω a c * ω c a = 1) →
    (∀ a c d, a ≠ c → c ≠ d → a ≠ d → ({a, c, d} : Finset V) ∈ K →
      ω a c * ω c d * ω d a = 1) →
    ∃ f : V → H, ∀ a c, a ≠ c → ({a, c} : Finset V) ∈ K → ω a c = (f a)⁻¹ * f c

section

variable [DecidableEq V] {K : Set (Finset V)}

/-- The middle of an edge. -/
def midVertex (a c : V) (hne : a ≠ c) (h : ({a, c} : Finset V) ∈ K) : FineVertex K :=
  ⟨.mid {a, c}, h, Finset.card_pair hne⟩

/-- An old vertex. -/
def oldVertex (a : V) : FineVertex K := ⟨.old a, trivial⟩

/-- The inner vertex of a triangle at a corner. -/
def innerVertex (t : Finset V) (ht : t ∈ K ∧ t.card = 3) (a : V) (ha : a ∈ t) : FineVertex K :=
  ⟨.inner t a, ht.1, ht.2, ha⟩

/-- At a corner of a triangle the old vertex, the middle of an edge there and the inner vertex
form a small triangle. -/
theorem exists_corner_triangle (hc : IsClosedComplex K) {t : Finset V} (ht : t ∈ K ∧ t.card = 3)
    {a : V} (ha : a ∈ t) : ∃ (e : Finset V) (he : Node.IsValid K (.mid e)), a ∈ e ∧ e ⊆ t ∧
      ({oldVertex a, ⟨.mid e, he⟩, innerVertex t ht a ha} : Finset (FineVertex K)) ∈
        cliques (fineGraph K) := by
  obtain ⟨b, hb, hne⟩ := t.exists_mem_ne (by omega) a
  have hsub : ({a, b} : Finset V) ⊆ t :=
    Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb)
  have h2 : ({a, b} : Finset V).card = 2 := Finset.card_pair hne.symm
  refine ⟨{a, b}, ⟨hc t ht.1 ht.2 _ hsub h2, h2⟩, by simp, hsub, Finset.card_le_three, ?_⟩
  simp [SimpleGraph.isClique_insert, fineGraph_adj, oldVertex, innerVertex, Node.Adjacent, hsub]

variable {H : Type v} [Group H] {ω : FineVertex K → FineVertex K → H}

omit [DecidableEq V] in
/-- A labelling trivial around triangles may pass either side of one. -/
theorem eq_mul_of_triangle
    (h₂ : ∀ p q, (fineGraph K).Adj p q → ω p q * ω q p = 1)
    (h₃ : ∀ p q r, (fineGraph K).Adj p q → (fineGraph K).Adj q r → (fineGraph K).Adj r p →
      ω p q * ω q r * ω r p = 1)
    {p q r : FineVertex K} (hpq : (fineGraph K).Adj p q) (hqr : (fineGraph K).Adj q r)
    (hpr : (fineGraph K).Adj p r) : ω p r = ω p q * ω q r := by
  rw [mul_eq_one_iff_eq_inv.1 (h₃ p q r hpq hqr hpr.symm),
    eq_inv_of_mul_eq_one_left (h₂ p r hpr)]

/-- The fine subdivision of a simply connected complex is simply connected. -/
theorem fineGraph_cocycle (hc : IsClosedComplex K) (hK : IsSimplyConnectedComplex.{u, v} K)
    (h₂ : ∀ p q, (fineGraph K).Adj p q → ω p q * ω q p = 1)
    (h₃ : ∀ p q r, (fineGraph K).Adj p q → (fineGraph K).Adj q r → (fineGraph K).Adj r p →
      ω p q * ω q r * ω r p = 1) :
    ∃ f : FineVertex K → H, ∀ p q, (fineGraph K).Adj p q → ω p q = (f p)⁻¹ * f q := by
  classical
  let Ω : V → V → H := fun a c => if h : a ≠ c ∧ ({a, c} : Finset V) ∈ K then
    ω (oldVertex a) (midVertex a c h.1 h.2) * ω (midVertex a c h.1 h.2) (oldVertex c) else 1
  have hmid : ∀ a c hne h, (midVertex (K := K) a c hne h) =
      midVertex c a hne.symm (Finset.pair_comm a c ▸ h) := fun a c hne h =>
    Subtype.ext (congrArg Node.mid (Finset.pair_comm a c))
  have hΩ : ∀ a c (hne : a ≠ c) (h : ({a, c} : Finset V) ∈ K), Ω a c =
      ω (oldVertex a) (midVertex a c hne h) * ω (midVertex a c hne h) (oldVertex c) :=
    fun a c hne h => dif_pos ⟨hne, h⟩
  have hΩ' : ∀ a c, a ≠ c → ({a, c} : Finset V) ∈ K → Ω a c * Ω c a = 1 := fun a c hne h => by
    rw [hΩ a c hne h, hΩ c a hne.symm (Finset.pair_comm a c ▸ h), ← hmid a c hne h]
    have e₁ := h₂ (midVertex a c hne h) (oldVertex c) (by simp [fineGraph_adj, oldVertex, midVertex, Node.Adjacent])
    have e₂ := h₂ (oldVertex a) (midVertex a c hne h) (by simp [fineGraph_adj, oldVertex, midVertex, Node.Adjacent])
    rw [mul_assoc, ← mul_assoc (ω _ (oldVertex c)), e₁, one_mul, e₂]
  have tri := @eq_mul_of_triangle V K H _ ω h₂ h₃
  have hside : ∀ t (ht : t ∈ K ∧ t.card = 3) a c (hne : a ≠ c) (ha : a ∈ t) (hc' : c ∈ t)
      (h : ({a, c} : Finset V) ∈ K), Ω a c = ω (oldVertex a) (innerVertex t ht a ha) *
        ω (innerVertex t ht a ha) (innerVertex t ht c hc') *
          ω (innerVertex t ht c hc') (oldVertex c) := by
    intro t ht a c hne ha hc' h
    have hsub : ({a, c} : Finset V) ⊆ t := by simp [Finset.insert_subset_iff, ha, hc']
    rw [hΩ a c hne h, tri (p := oldVertex a) (q := innerVertex t ht a ha)
        (r := midVertex a c hne h)
        (by simp [fineGraph_adj, oldVertex, innerVertex, Node.Adjacent])
        (by simp [fineGraph_adj, midVertex, innerVertex, Node.Adjacent, hsub])
        (by simp [fineGraph_adj, oldVertex, midVertex, Node.Adjacent]),
      tri (p := midVertex a c hne h) (q := innerVertex t ht c hc') (r := oldVertex c)
        (by simp [fineGraph_adj, midVertex, innerVertex, Node.Adjacent, hsub])
        (by simp [fineGraph_adj, oldVertex, innerVertex, Node.Adjacent])
        (by simp [fineGraph_adj, oldVertex, midVertex, Node.Adjacent]),
      tri (p := innerVertex t ht a ha) (q := midVertex a c hne h)
        (r := innerVertex t ht c hc')
        (by simp [fineGraph_adj, midVertex, innerVertex, Node.Adjacent, hsub])
        (by simp [fineGraph_adj, midVertex, innerVertex, Node.Adjacent, hsub])
        (by simp [fineGraph_adj, innerVertex, Node.Adjacent, hne])]
    simp only [mul_assoc]
  have hΩ₃ : ∀ a c d, a ≠ c → c ≠ d → a ≠ d → ({a, c, d} : Finset V) ∈ K →
      Ω a c * Ω c d * Ω d a = 1 := by
    intro a c d hac hcd had h
    have hcard : ({a, c, d} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hac, had]), Finset.card_pair hcd]
    have mem : ∀ u w, u ≠ w → u ∈ ({a, c, d} : Finset V) → w ∈ ({a, c, d} : Finset V) →
        ({u, w} : Finset V) ∈ K := fun u w huw hu hw =>
      hc _ h hcard _ (by simp [Finset.insert_subset_iff] at hu hw ⊢; tauto) (Finset.card_pair huw)
    rw [hside _ ⟨h, hcard⟩ a c hac (by simp) (by simp) (mem a c hac (by simp) (by simp)),
      hside _ ⟨h, hcard⟩ c d hcd (by simp) (by simp) (mem c d hcd (by simp) (by simp)),
      hside _ ⟨h, hcard⟩ d a had.symm (by simp) (by simp) (mem d a had.symm (by simp) (by simp))]
    set A := oldVertex (K := K) a
    set C := oldVertex (K := K) c
    set D := oldVertex (K := K) d
    set α := innerVertex _ ⟨h, hcard⟩ a (by simp)
    set γ := innerVertex _ ⟨h, hcard⟩ c (by simp)
    set δ := innerVertex _ ⟨h, hcard⟩ d (by simp)
    have eA := h₂ α A (by simp [fineGraph_adj, α, A, oldVertex, innerVertex, Node.Adjacent])
    have eA' := h₂ A α (by simp [fineGraph_adj, α, A, oldVertex, innerVertex, Node.Adjacent])
    have eC := h₂ γ C (by simp [fineGraph_adj, γ, C, oldVertex, innerVertex, Node.Adjacent])
    have eD := h₂ δ D (by simp [fineGraph_adj, δ, D, oldVertex, innerVertex, Node.Adjacent])
    have e₃ := h₃ α γ δ (by simp [fineGraph_adj, α, γ, innerVertex, Node.Adjacent, hac])
      (by simp [fineGraph_adj, γ, δ, innerVertex, Node.Adjacent, hcd])
      (by simp [fineGraph_adj, α, δ, innerVertex, Node.Adjacent, had.symm])
    calc ω A α * ω α γ * ω γ C * (ω C γ * ω γ δ * ω δ D) * (ω D δ * ω δ α * ω α A)
        = ω A α * ω α γ * (ω γ C * ω C γ) * ω γ δ * (ω δ D * ω D δ) * ω δ α * ω α A := by
          simp only [mul_assoc]
      _ = ω A α * (ω α γ * ω γ δ * ω δ α) * ω α A := by
          rw [eC, eD]; simp only [mul_one, mul_assoc]
      _ = 1 := by rw [e₃, mul_one, eA']
  obtain ⟨f₀, hf₀⟩ := hK H Ω hΩ' hΩ₃
  have hval : ∀ a c (hne : a ≠ c) (h : ({a, c} : Finset V) ∈ K),
      f₀ c * ω (oldVertex c) (midVertex a c hne h) =
        f₀ a * ω (oldVertex a) (midVertex a c hne h) := fun a c hne h => by
    have e := hf₀ a c hne h
    rw [hΩ a c hne h, eq_inv_mul_iff_mul_eq] at e
    rw [← e, mul_assoc, mul_assoc, h₂ (midVertex a c hne h) (oldVertex c)
      (by simp [fineGraph_adj, oldVertex, midVertex, Node.Adjacent]), mul_one]
  have hpick : ∀ p : FineVertex K, ∃ a : V, p.1 = .old a ∨ (fineGraph K).Adj (oldVertex a) p := by
    rintro ⟨p, hp⟩
    cases p with
    | old a => exact ⟨a, .inl rfl⟩
    | mid e =>
      obtain ⟨a, c, -, rfl⟩ := Finset.card_eq_two.1 hp.2
      exact ⟨a, .inr (by simp [fineGraph_adj, oldVertex, Node.Adjacent])⟩
    | inner t a => exact ⟨a, .inr rfl⟩
  choose pick hpick using hpick
  let f : FineVertex K → H := fun p =>
    match p.1 with
    | .old a => f₀ a
    | _ => f₀ (pick p) * ω (oldVertex (pick p)) p
  have hf : ∀ p a, (fineGraph K).Adj (oldVertex a) p → f p = f₀ a * ω (oldVertex a) p := by
    rintro ⟨p, hp⟩ a h
    cases p with
    | old c => exact absurd h (by simp [fineGraph_adj, oldVertex, Node.Adjacent])
    | inner t c =>
      have hb : pick ⟨.inner t c, hp⟩ = c := by
        rcases hpick ⟨.inner t c, hp⟩ with e | e
        · simp at e
        · exact e
      show f₀ (pick ⟨.inner t c, hp⟩) * _ = _
      rw [hb, show a = c from h]
    | mid e =>
      have hb : pick ⟨.mid e, hp⟩ ∈ e := by
        rcases hpick ⟨.mid e, hp⟩ with e' | e'
        · simp at e'
        · exact e'
      show f₀ (pick ⟨.mid e, hp⟩) * _ = _
      generalize pick ⟨.mid e, hp⟩ = c at hb ⊢
      rcases eq_or_ne a c with rfl | hne
      · rfl
      · have he : e = {a, c} := pair_eq_of_mem hp.2 (Finset.card_pair hne) hne h hb (by simp)
          (by simp)
        subst he
        exact hval a c hne hp.1
  refine ⟨f, ?_⟩
  have key : ∀ p a, (fineGraph K).Adj (oldVertex a) p → ω (oldVertex a) p = (f₀ a)⁻¹ * f p :=
    fun p a h => by rw [hf p a h, inv_mul_cancel_left]
  have key' : ∀ p a, (fineGraph K).Adj (oldVertex a) p → ω p (oldVertex a) = (f p)⁻¹ * f₀ a :=
    fun p a h => by
      rw [eq_inv_of_mul_eq_one_left (h₂ p (oldVertex a) h.symm), key p a h, mul_inv_rev, inv_inv]
  have away : ∀ (p q : FineVertex K) (a : V), (fineGraph K).Adj p q →
      (fineGraph K).Adj (oldVertex a) p → (fineGraph K).Adj (oldVertex a) q →
      ω p q = (f p)⁻¹ * f q := fun p q a hpq hp hq => by
    rw [tri hp.symm hq hpq, key' p a hp, key q a hq, mul_assoc, mul_inv_cancel_left]
  rintro ⟨p, hp⟩ ⟨q, hq⟩ h
  cases p <;> cases q <;> simp only [fineGraph_adj, Node.Adjacent] at h
  · exact key _ _ h
  · exact key _ _ h
  · exact key' _ _ h
  · exact away _ _ _ (show (fineGraph K).Adj ⟨_, hp⟩ ⟨_, hq⟩ from h) h.2 rfl
  · exact key' _ _ (show (fineGraph K).Adj (oldVertex _) ⟨_, hp⟩ from h)
  · exact away _ _ _ (show (fineGraph K).Adj ⟨_, hp⟩ ⟨_, hq⟩ from h) rfl h.2
  · -- two inner vertices of one triangle, past their middle
    rename_i t a s c
    obtain ⟨rfl, hne⟩ := h
    have hmem : ({a, c} : Finset V) ∈ K := hc t hp.1 hp.2.1 _
      (by simp [Finset.insert_subset_iff, hp.2.2, hq.2.2]) (Finset.card_pair hne)
    have hsub : ({a, c} : Finset V) ⊆ t := by simp [Finset.insert_subset_iff, hp.2.2, hq.2.2]
    have hpm : (fineGraph K).Adj ⟨.inner t a, hp⟩ (midVertex a c hne hmem) :=
      ⟨hsub, by simp⟩
    have hmq : (fineGraph K).Adj (midVertex a c hne hmem) ⟨.inner t c, hq⟩ :=
      ⟨hsub, by simp⟩
    rw [tri hpm hmq ⟨rfl, hne⟩,
      away _ _ a hpm rfl (by simp [fineGraph_adj, oldVertex, midVertex, Node.Adjacent]),
      away _ _ c hmq (by simp [fineGraph_adj, oldVertex, midVertex, Node.Adjacent]) rfl,
      mul_assoc, mul_inv_cancel_left]

/-- In a deleted set, no two edges lie in one triangle. -/
def IsSparse (E : Set (Sym2 (FineVertex K))) : Prop :=
  (∀ e ∈ E, IsInnerEdge e) ∧ ∀ p q r, s(p, q) ∈ E → s(p, r) ∈ E → q = r

/-- Where inner edges are deleted, going round by the middle extends a labelling that is trivial
around the triangles and squares left. -/
theorem deleteEdges_cocycle (hc : IsClosedComplex K) (hK : IsSimplyConnectedComplex.{u, v} K)
    {E : Set (Sym2 (FineVertex K))} (hE : IsSparse E)
    (h₂ : ∀ p q, ((fineGraph K).deleteEdges E).Adj p q → ω p q * ω q p = 1)
    (h₃ : ∀ p q r, ((fineGraph K).deleteEdges E).Adj p q → ((fineGraph K).deleteEdges E).Adj q r →
      ((fineGraph K).deleteEdges E).Adj r p → ω p q * ω q r * ω r p = 1)
    (h₄ : ∀ p q r s, p ≠ r → q ≠ s → ((fineGraph K).deleteEdges E).Adj p q →
      ((fineGraph K).deleteEdges E).Adj q r → ((fineGraph K).deleteEdges E).Adj r s →
      ((fineGraph K).deleteEdges E).Adj s p → ¬((fineGraph K).deleteEdges E).Adj p r →
      ¬((fineGraph K).deleteEdges E).Adj q s → ω p q * ω q r * ω r s * ω s p = 1) :
    ∃ f : FineVertex K → H, ∀ p q, ((fineGraph K).deleteEdges E).Adj p q →
      ω p q = (f p)⁻¹ * f q := by
  classical
  have hinner : ∀ p q, s(p, q) ∈ E → ∃ t a c, p.1 = .inner t a ∧ q.1 = .inner t c ∧ a ≠ c := by
    intro p q h
    obtain ⟨p', q', t, a, c, e, hp, hq, hne⟩ := hE.1 _ h
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨t, a, c, hp, hq, hne⟩
    · exact ⟨t, c, a, hq, hp, hne.symm⟩
  have hmidE : ∀ (m p : FineVertex K) (e : Finset V), m.1 = .mid e → s(p, m) ∉ E := by
    intro m p e hm h
    obtain ⟨t, a, c, -, hq, -⟩ := hinner p m h
    simp [hm] at hq
  have hbetween : ∀ p q, s(p, q) ∈ E → ∃ m : FineVertex K, (∃ e, m.1 = .mid e) ∧
      (fineGraph K).Adj p m ∧ (fineGraph K).Adj m q ∧
        ∀ m' : FineVertex K, (∃ e, m'.1 = .mid e) → (fineGraph K).Adj p m' →
          (fineGraph K).Adj m' q → m' = m := by
    intro p q h
    obtain ⟨t, a, c, hp, hq, hne⟩ := hinner p q h
    have hp' := hp ▸ p.2
    have hq' := hq ▸ q.2
    have hsub : ({a, c} : Finset V) ⊆ t := by simp [Finset.insert_subset_iff, hp'.2.2, hq'.2.2]
    refine ⟨midVertex a c hne (hc t hp'.1 hp'.2.1 _ hsub (Finset.card_pair hne)), ⟨_, rfl⟩,
      ?_, ?_, ?_⟩
    · simp [fineGraph_adj, hp, midVertex, Node.Adjacent, hsub]
    · simp [fineGraph_adj, hq, midVertex, Node.Adjacent, hsub]
    · rintro ⟨m', hm'⟩ ⟨e, rfl⟩ h₁ h₂
      simp only [fineGraph_adj, hp, hq, Node.Adjacent] at h₁ h₂
      exact Subtype.ext (congrArg Node.mid (pair_eq_of_mem hm'.2 (Finset.card_pair hne) hne h₁.2
        h₂.2 (by simp) (by simp)))
  choose mb hmb₀ hmb₁ hmb₂ hmb₃ using hbetween
  have hkeep₁ : ∀ p q h, ((fineGraph K).deleteEdges E).Adj p (mb p q h) := fun p q h =>
    SimpleGraph.deleteEdges_adj.2 ⟨hmb₁ p q h, hmidE _ p _ (hmb₀ p q h).choose_spec⟩
  have hkeep₂ : ∀ p q h, ((fineGraph K).deleteEdges E).Adj (mb p q h) q := fun p q h =>
    (SimpleGraph.deleteEdges_adj.2
      ⟨(hmb₂ p q h).symm, hmidE _ q _ (hmb₀ p q h).choose_spec⟩).symm
  let ω' : FineVertex K → FineVertex K → H := fun p q =>
    if h : s(p, q) ∈ E then ω p (mb p q h) * ω (mb p q h) q else ω p q
  have hsymm : ∀ p q (h : s(p, q) ∈ E) (h' : s(q, p) ∈ E), mb q p h' = mb p q h := fun p q h h' =>
    hmb₃ p q h _ (hmb₀ q p h') (hmb₂ q p h').symm (hmb₁ q p h').symm
  have h₂' : ∀ p q, (fineGraph K).Adj p q → ω' p q * ω' q p = 1 := by
    intro p q hpq
    by_cases h : s(p, q) ∈ E
    · have h' : s(q, p) ∈ E := Sym2.eq_swap ▸ h
      simp only [ω', dif_pos h, dif_pos h', hsymm p q h h']
      rw [mul_assoc, ← mul_assoc (ω _ q), h₂ _ _ (hkeep₂ p q h), one_mul, h₂ _ _ (hkeep₁ p q h)]
    · have h' : s(q, p) ∉ E := fun e => h (Sym2.eq_swap ▸ e)
      simp only [ω', dif_neg h, dif_neg h']
      exact h₂ p q (SimpleGraph.deleteEdges_adj.2 ⟨hpq, h⟩)
  have hrot : ∀ p q r : FineVertex K, (fineGraph K).Adj p q → (fineGraph K).Adj q r →
      (fineGraph K).Adj r p → s(p, q) ∈ E → ω' p q * ω' q r * ω' r p = 1 := by
    intro p q r hpq hqr hrp h
    have n₁ : s(q, r) ∉ E := fun e => (hrp.ne (hE.2 q p r (Sym2.eq_swap ▸ h) e).symm)
    have n₂ : s(r, p) ∉ E := fun e => hqr.ne (hE.2 p q r h (Sym2.eq_swap ▸ e))
    have kqr := SimpleGraph.deleteEdges_adj.2 ⟨hqr, n₁⟩
    have krp := SimpleGraph.deleteEdges_adj.2 ⟨hrp, n₂⟩
    simp only [ω', dif_pos h, dif_neg n₁, dif_neg n₂]
    obtain ⟨t, a, c, hp, hq, hne⟩ := hinner p q h
    rcases common_neighbour_inner hp hq hne hrp.symm hqr with ⟨d, hr, -, -⟩ | ⟨e, hr, -, -⟩
    · have hmr : mb p q h ≠ r := fun e => by
        obtain ⟨e', he'⟩ := hmb₀ p q h
        rw [e, hr] at he'
        cases he'
      refine h₄ p (mb p q h) q r hpq.ne hmr (hkeep₁ p q h) (hkeep₂ p q h) kqr krp
        (fun k => (SimpleGraph.deleteEdges_adj.1 k).2 h) fun k => ?_
      have k' := (SimpleGraph.deleteEdges_adj.1 k).1
      obtain ⟨e, he⟩ := hmb₀ p q h
      rw [fineGraph_adj, he, hr] at k'
      have hmem₁ := hmb₁ p q h
      have hmem₂ := hmb₂ p q h
      rw [fineGraph_adj, he, hp] at hmem₁
      rw [fineGraph_adj, he, hq] at hmem₂
      simp only [Node.Adjacent] at k' hmem₁ hmem₂
      rcases (eq_of_mem_pair
        (show e.card = 2 from (he ▸ (mb p q h).2 : Node.IsValid K (.mid e)).2) hmem₁.2 hmem₂.2 k'.2
        hne) with rfl | rfl
      · exact hrp.ne (Subtype.ext (hr.trans hp.symm))
      · exact hqr.ne (Subtype.ext (hq.trans hr.symm))
    · have hmr : r = mb p q h := hmb₃ p q h r ⟨e, hr⟩ hrp.symm hqr.symm
      subst hmr
      rw [mul_assoc, mul_assoc, ← mul_assoc (ω _ q), h₂ _ _ (hkeep₂ p q h), one_mul,
        h₂ _ _ (hkeep₁ p q h)]
  have h₃' : ∀ p q r, (fineGraph K).Adj p q → (fineGraph K).Adj q r → (fineGraph K).Adj r p →
      ω' p q * ω' q r * ω' r p = 1 := by
    intro p q r hpq hqr hrp
    by_cases a₁ : s(p, q) ∈ E
    · exact hrot p q r hpq hqr hrp a₁
    by_cases a₂ : s(q, r) ∈ E
    · have e := mul_eq_one_iff_eq_inv.1 (hrot q r p hqr hrp hpq a₂)
      rw [mul_assoc, e, mul_inv_cancel]
    by_cases a₃ : s(r, p) ∈ E
    · have e := eq_inv_of_mul_eq_one_left (mul_assoc (ω' r p) _ _ ▸ hrot r p q hrp hpq hqr a₃)
      rw [e]
      simp only [mul_inv_rev, mul_assoc, mul_inv_cancel_left, mul_inv_cancel]
    simp only [ω', dif_neg a₁, dif_neg a₂, dif_neg a₃]
    exact h₃ p q r (SimpleGraph.deleteEdges_adj.2 ⟨hpq, a₁⟩)
      (SimpleGraph.deleteEdges_adj.2 ⟨hqr, a₂⟩) (SimpleGraph.deleteEdges_adj.2 ⟨hrp, a₃⟩)
  obtain ⟨f, hf⟩ := fineGraph_cocycle (ω := ω') hc hK h₂' h₃'
  refine ⟨f, fun p q h => ?_⟩
  obtain ⟨h₁, h'⟩ := SimpleGraph.deleteEdges_adj.1 h
  simpa only [ω', dif_neg h'] using hf p q h₁

/-- Vertices joined by an edge of the complex are connected in the fine graph. -/
theorem fineGraph_reachable_of_edge {a c : V} (hne : a ≠ c) (h : ({a, c} : Finset V) ∈ K) :
    (fineGraph K).Reachable (oldVertex a) (oldVertex c) :=
  (SimpleGraph.Adj.reachable (G := fineGraph K) (u := oldVertex a) (v := midVertex a c hne h)
    (by simp [fineGraph_adj, oldVertex, midVertex, Node.Adjacent])).trans
    (SimpleGraph.Adj.reachable
      (by simp [fineGraph_adj, oldVertex, midVertex, Node.Adjacent]))

/-- Every fine vertex is next to an old one or is one. -/
theorem fineGraph_reachable (p : FineVertex K) :
    ∃ a, (p.1 = .old a ∨ (fineGraph K).Adj (oldVertex a) p) ∧
      (fineGraph K).Reachable (oldVertex a) p := by
  obtain ⟨p, hp⟩ := p
  cases p with
  | old a => exact ⟨a, .inl rfl, SimpleGraph.Reachable.refl _⟩
  | mid e =>
    obtain ⟨a, c, -, rfl⟩ := Finset.card_eq_two.1 hp.2
    have h : (fineGraph K).Adj (oldVertex a) ⟨.mid {a, c}, hp⟩ := by
      simp [fineGraph_adj, oldVertex, Node.Adjacent]
    exact ⟨a, .inr h, h.reachable⟩
  | inner t a => exact ⟨a, .inr rfl, SimpleGraph.Adj.reachable rfl⟩

/-- Deleting chosen inner edges keeps connected vertices connected. -/
theorem deleteEdges_reachable (hc : IsClosedComplex K) {E : Set (Sym2 (FineVertex K))}
    (hE : IsSparse E) {p q : FineVertex K} (h : (fineGraph K).Reachable p q) :
    ((fineGraph K).deleteEdges E).Reachable p q := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | @cons p q r hpq _ ih =>
    refine SimpleGraph.Reachable.trans ?_ ih
    by_cases h : s(p, q) ∈ E
    · obtain ⟨p', q', t, a, c, e, hp, hq, hne⟩ := hE.1 _ h
      have hp' := hp ▸ p'.2
      have hq' := hq ▸ q'.2
      have hsub : ({a, c} : Finset V) ⊆ t := by
        simp [Finset.insert_subset_iff, hp'.2.2, hq'.2.2]
      set m := midVertex a c hne (hc t hp'.1 hp'.2.1 _ hsub (Finset.card_pair hne))
      have hk : ∀ x : FineVertex K, (fineGraph K).Adj x m →
          ((fineGraph K).deleteEdges E).Adj x m := fun x hx =>
        SimpleGraph.deleteEdges_adj.2 ⟨hx, fun hE' => by
          obtain ⟨u, v, t', a', c', e', hu, hv, -⟩ := hE.1 _ hE'
          rcases Sym2.eq_iff.1 e' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [m, midVertex] at hv
          · simp [m, midVertex] at hu⟩
      have r₁ := (hk p' (by simp [fineGraph_adj, hp, m, midVertex, Node.Adjacent, hsub])).reachable
      have r₂ := (hk q' (by simp [fineGraph_adj, hq, m, midVertex, Node.Adjacent, hsub])).reachable
      rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact r₁.trans r₂.symm
      · exact r₂.trans r₁.symm
    · exact (SimpleGraph.deleteEdges_adj.2 ⟨hpq, h⟩ : ((fineGraph K).deleteEdges E).Adj p q).reachable

end

end FinePattern
