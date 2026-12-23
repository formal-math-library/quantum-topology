/-
Surfaces in a barycentric subdivision, with connected links at their vertices.
-/
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-!
# Surfaces of chains

In a barycentric subdivision take the chains of at most three simplices that have a common vertex
`a` and lie in a subcomplex `X a`.  If the link of `a` in `X a` is connected, and of any two of
these subcomplexes one contains the other, then the chains form a complex of pure dimension two with
connected links at its vertices.

## Main definitions

* `DefectTQFT.IsLinked X`: the complex `X` is connected and has more than one vertex.
* `DefectTQFT.linkAt X a`: the link of a vertex.
* `DefectTQFT.surfaceChains I V X`: the complex of chains.

## Main results

* `DefectTQFT.exists_insert_mem_surfaceChains`: it has pure dimension two.
* `DefectTQFT.reflTransGen_linkStep`: its links are connected.
-/

open Finset Relation

namespace DefectTQFT

/-- The complex `X` is connected and has more than one vertex. -/
structure IsLinked (X : Set (Finset ℕ)) : Prop where
  nontrivial : ∃ a b, a ≠ b ∧ {a} ∈ X ∧ {b} ∈ X
  connected : ∀ a b, {a} ∈ X → {b} ∈ X → ReflTransGen (fun x y => {x, y} ∈ X) a b

/-- A complex is connected if all its vertices are linked to one of them. -/
theorem IsLinked.of_forall {X : Set (Finset ℕ)} {a b : ℕ} (hab : a ≠ b) (ha : {a} ∈ X)
    (hb : {b} ∈ X) (h : ∀ v, {v} ∈ X → ReflTransGen (fun x y => {x, y} ∈ X) a v) : IsLinked X :=
  ⟨⟨a, b, hab, ha, hb⟩, fun v w hv hw => by
    have : Std.Symm fun x y => {x, y} ∈ X := ⟨fun x y hxy => pair_comm x y ▸ hxy⟩
    exact (Std.Symm.symm _ _ (h v hv)).trans (h w hw)⟩

/-- In a connected complex every vertex lies on an edge. -/
theorem IsLinked.exists_edge {X : Set (Finset ℕ)} (h : IsLinked X) {a : ℕ} (ha : {a} ∈ X) :
    ∃ b, b ≠ a ∧ {a, b} ∈ X := by
  obtain ⟨c, hca, hc⟩ : ∃ c, c ≠ a ∧ {c} ∈ X := by
    obtain ⟨c, d, hcd, hc, hd⟩ := h.nontrivial
    by_cases hca : c = a
    · exact ⟨d, fun e => hcd (hca.trans e.symm), hd⟩
    · exact ⟨c, hca, hc⟩
  have key : ∀ x, ReflTransGen (fun x y => {x, y} ∈ X) a x → x ≠ a → ∃ b, b ≠ a ∧ {a, b} ∈ X :=
    fun x hx => by
      induction hx with
      | refl => exact fun h => (h rfl).elim
      | @tail x y _ hxy ih =>
        intro hy
        by_cases hxa : x = a
        · exact ⟨y, hy, hxa ▸ hxy⟩
        · exact ih hxa
  exact key c (h.connected a c ha hc) hca

/-- The link of the vertex `a` in the complex `X`. -/
def linkAt (X : Set (Finset ℕ)) (a : ℕ) : Set (Finset ℕ) :=
  {s | a ∉ s ∧ s.Nonempty ∧ insert a s ∈ X}

theorem singleton_mem_linkAt {X : Set (Finset ℕ)} {a b : ℕ} :
    {b} ∈ linkAt X a ↔ b ≠ a ∧ {a, b} ∈ X := by
  simp [linkAt, eq_comm]

theorem pair_mem_linkAt {X : Set (Finset ℕ)} {a b c : ℕ} :
    {b, c} ∈ linkAt X a ↔ b ≠ a ∧ c ≠ a ∧ {a, b, c} ∈ X := by
  simp [linkAt, eq_comm, and_assoc]

section Chains

variable {I : Set ℕ} {V : ℕ → Finset ℕ} {X : ℕ → Set (Finset ℕ)}

/-- The chains of at most three simplices with a common vertex `a` in the complex `X a`, where the
vertex `i` stands for the simplex `V i`. -/
def surfaceChains (I : Set ℕ) (V : ℕ → Finset ℕ) (X : ℕ → Set (Finset ℕ)) : Set (Finset ℕ) :=
  {s | s.Nonempty ∧ (∀ i ∈ s, i ∈ I) ∧ (∀ i ∈ s, ∀ j ∈ s, V i ⊆ V j ∨ V j ⊆ V i) ∧ s.card ≤ 3 ∧
    ∃ a, ∀ j ∈ s, a ∈ V j ∧ V j ∈ X a}

variable (hV : Set.InjOn V I) (hI : ∀ a, ∀ σ ∈ X a, ∃ i ∈ I, V i = σ)
  (hdown : ∀ a, ∀ s ∈ X a, ∀ t ⊆ s, t.Nonempty → t ∈ X a)
  (hlink : ∀ a, {a} ∈ X a → IsLinked (linkAt (X a) a))

include hV hI hdown hlink in
theorem exists_insert_mem_surfaceChains {s : Finset ℕ} (hs : s ∈ surfaceChains I V X)
    (hc : s.card ≠ 3) : ∃ i ∉ s, insert i s ∈ surfaceChains I V X := by
  obtain ⟨hne, hsI, hch, hc3, a, ha⟩ := hs
  -- it is enough to find a further simplex
  suffices h : ∃ σ ∈ X a, a ∈ σ ∧ ∀ j ∈ s, V j ≠ σ ∧ (V j ⊆ σ ∨ σ ⊆ V j) by
    obtain ⟨σ, hσ, haσ, h⟩ := h
    obtain ⟨i, hi, rfl⟩ := hI a σ hσ
    have his : i ∉ s := fun h' => (h i h').1 rfl
    refine ⟨i, his, insert_nonempty _ _, ?_, ?_, by rw [card_insert_of_notMem his]; omega, a, ?_⟩
    · exact fun j hj => (mem_insert.1 hj).elim (fun e => e ▸ hi) (hsI j)
    · intro j hj k hk
      rcases mem_insert.1 hj with rfl | hj' <;> rcases mem_insert.1 hk with rfl | hk'
      exacts [.inl subset_rfl, (h k hk').2.symm, (h j hj').2, hch j hj' k hk']
    · exact fun j hj => (mem_insert.1 hj).elim (fun e => e ▸ ⟨haσ, hσ⟩) (ha j)
  obtain ⟨i, hi⟩ := hne
  have h1 : {a} ∈ X a := hdown a _ (ha i hi).2 _ (singleton_subset_iff.2 (ha i hi).1)
    (singleton_nonempty a)
  by_cases hmin : ∀ j ∈ s, V j ≠ {a}
  · exact ⟨{a}, h1, mem_singleton_self a,
      fun j hj => ⟨hmin j hj, .inr (singleton_subset_iff.2 (ha j hj).1)⟩⟩
  push Not at hmin
  obtain ⟨i, hi, hia⟩ := hmin
  by_cases hs1 : ∀ j ∈ s, j = i
  · obtain ⟨b, -, -, hab, -⟩ := (hlink a h1).nontrivial
    obtain ⟨hb, hab⟩ := singleton_mem_linkAt.1 hab
    refine ⟨{a, b}, hab, mem_insert_self a _, fun j hj => ?_⟩
    rw [hs1 j hj, hia]
    refine ⟨fun h => hb ?_, .inl (by simp)⟩
    simpa using h.ge (mem_insert_of_mem (mem_singleton_self b))
  push Not at hs1
  obtain ⟨j, hj, hji⟩ := hs1
  obtain rfl : s = {i, j} := (eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.2 hj))
    (by rw [card_pair hji.symm]; omega)).symm
  have hja : V j ≠ {a} := fun h => hji (hV (hsI j hj) (hsI i hi) (h.trans hia.symm))
  obtain ⟨b, hb, hba⟩ : ∃ b ∈ V j, b ≠ a := by
    by_contra! h
    exact hja (eq_singleton_iff_unique_mem.2 ⟨(ha j hj).1, h⟩)
  have hab : {a, b} ⊆ V j := insert_subset (ha j hj).1 (singleton_subset_iff.2 hb)
  have hab' : {a, b} ∈ X a := hdown a _ (ha j hj).2 _ hab (insert_nonempty _ _)
  by_cases hjab : V j = {a, b}
  · obtain ⟨c, hcb, habc⟩ := (hlink a h1).exists_edge (singleton_mem_linkAt.2 ⟨hba, hab'⟩)
    obtain ⟨-, hca, habc⟩ := pair_mem_linkAt.1 habc
    refine ⟨{a, b, c}, habc, mem_insert_self a _, fun k hk => ?_⟩
    have hcV : ∀ {σ : Finset ℕ}, σ ⊆ {a, b} → σ ≠ {a, b, c} := fun {σ} hσ h => by
      have h' := hσ (h.ge (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self c))))
      simp [hca, hcb] at h'
    have hsub : V k ⊆ {a, b} := by
      rcases mem_insert.1 hk with rfl | hk
      · rw [hia]
        simp
      · rw [mem_singleton.1 hk, hjab]
    exact ⟨hcV hsub, .inl (hsub.trans fun x hx => by
      rcases mem_insert.1 hx with rfl | hx
      · simp
      · simp [mem_singleton.1 hx])⟩
  · refine ⟨{a, b}, hab', mem_insert_self a _, fun k hk => ?_⟩
    rcases mem_insert.1 hk with rfl | hk
    · rw [hia]
      refine ⟨fun h => hba ?_, .inl (by simp)⟩
      simpa using h.ge (mem_insert_of_mem (mem_singleton_self b))
    · rw [mem_singleton.1 hk]
      exact ⟨hjab, .inr hab⟩

include hV hI hdown hlink in
/-- Every chain of the complex lies in a triangle. -/
theorem exists_card_eq_three {s : Finset ℕ} (hs : s ∈ surfaceChains I V X) :
    ∃ t ∈ surfaceChains I V X, s ⊆ t ∧ t.card = 3 := by
  have h3 : s.card ≤ 3 := hs.2.2.2.1
  induction hk : 3 - s.card generalizing s with
  | zero => exact ⟨s, hs, subset_rfl, by omega⟩
  | succ k ih =>
    obtain ⟨i, hi, his⟩ := exists_insert_mem_surfaceChains hV hI hdown hlink hs (by omega)
    obtain ⟨t, ht, hst, ht3⟩ := ih his his.2.2.2.1 (by rw [card_insert_of_notMem hi]; omega)
    exact ⟨t, ht, (subset_insert i s).trans hst, ht3⟩

omit hV hI hdown hlink in
theorem mem_surfaceChains_of_subset {s t : Finset ℕ} (hs : s ∈ surfaceChains I V X) (hts : t ⊆ s)
    (ht : t.Nonempty) : t ∈ surfaceChains I V X := by
  obtain ⟨-, hsI, hch, hc, a, ha⟩ := hs
  exact ⟨ht, fun i hi => hsI i (hts hi), fun i hi j hj => hch i (hts hi) j (hts hj),
    (card_le_card hts).trans hc, a, fun j hj => ha j (hts hj)⟩

include hV in
/-- A chain of simplices that lie in the complexes of all their vertices. -/
theorem mem_surfaceChains_of_forall {s : Finset ℕ} (hs : s.Nonempty) (hsI : ∀ i ∈ s, i ∈ I)
    (hch : ∀ i ∈ s, ∀ j ∈ s, V i ⊆ V j ∨ V j ⊆ V i) (hne : ∀ i ∈ s, (V i).Nonempty)
    (hc : ∀ i ∈ s, (V i).card ≤ 3) (h : ∀ i ∈ s, ∀ a ∈ V i, V i ∈ X a) :
    s ∈ surfaceChains I V X := by
  obtain ⟨i, hi, hmin⟩ := exists_min_image s (fun i => (V i).card) hs
  obtain ⟨a, ha⟩ := hne i hi
  have hle : ∀ j ∈ s, V i ⊆ V j := fun j hj => (hch i hi j hj).elim id
    fun h => (eq_of_subset_of_card_le h (hmin j hj)).ge
  refine ⟨hs, hsI, hch, ?_, a, fun j hj => ⟨hle j hj ha, h j hj a (hle j hj ha)⟩⟩
  have := card_le_card_of_injOn (t := Icc 1 3) (fun i => (V i).card)
    (fun i hi => mem_coe.2 (mem_Icc.2 ⟨(hne i hi).card_pos, hc i hi⟩)) fun i hi j hj hij =>
      hV (hsI i hi) (hsI j hj) ((hch i hi j hj).elim
        (fun h => eq_of_subset_of_card_le h hij.ge)
        fun h => (eq_of_subset_of_card_le h hij.le).symm)
  simpa using this

/-- Three comparable simplices with a common vertex. -/
theorem mem_surfaceChains_triple {v i j a : ℕ} (hv : v ∈ I) (hi : i ∈ I) (hj : j ∈ I)
    (hvi : V v ⊆ V i ∨ V i ⊆ V v) (hvj : V v ⊆ V j ∨ V j ⊆ V v) (hij : V i ⊆ V j ∨ V j ⊆ V i)
    (hav : a ∈ V v ∧ V v ∈ X a) (hai : a ∈ V i ∧ V i ∈ X a) (haj : a ∈ V j ∧ V j ∈ X a) :
    {v, i, j} ∈ surfaceChains I V X := by
  refine ⟨insert_nonempty _ _, ?_, ?_, card_le_three, a, ?_⟩
  · simpa using ⟨hv, hi, hj⟩
  · simp only [mem_insert, mem_singleton]
    rintro k (rfl | rfl | rfl) l (rfl | rfl | rfl)
    exacts [.inl subset_rfl, hvi, hvj, hvi.symm, .inl subset_rfl, hij, hvj.symm, hij.symm,
      .inl subset_rfl]
  · simpa using ⟨hav, hai, haj⟩

/-- Two simplices are neighbours in the link of the vertex `v` of the complex of chains. -/
def LinkStep (I : Set ℕ) (V : ℕ → Finset ℕ) (X : ℕ → Set (Finset ℕ)) (v x y : ℕ) : Prop :=
  x ≠ v ∧ y ≠ v ∧ {v, x, y} ∈ surfaceChains I V X

theorem LinkStep.symm {v x y : ℕ} (h : LinkStep I V X v x y) : LinkStep I V X v y x :=
  ⟨h.2.1, h.1, by rw [pair_comm]; exact h.2.2⟩

include hV hI hdown hlink in
theorem reflTransGen_linkStep (hnest : ∀ a b, X a ⊆ X b ∨ X b ⊆ X a) {v i j : ℕ} (hiv : i ≠ v)
    (hjv : j ≠ v) (hi : {v, i} ∈ surfaceChains I V X) (hj : {v, j} ∈ surfaceChains I V X) :
    ReflTransGen (LinkStep I V X v) i j := by
  have : Std.Symm (LinkStep I V X v) := ⟨fun _ _ => LinkStep.symm⟩
  have hsymm {x y : ℕ} (h : ReflTransGen (LinkStep I V X v) x y) :
      ReflTransGen (LinkStep I V X v) y x := Std.Symm.symm _ _ h
  obtain ⟨-, hIi, hci, -, a, ha⟩ := hi
  obtain ⟨-, hIj, hcj, -, a', ha'⟩ := hj
  have hv : v ∈ I := hIi v (mem_insert_self v _)
  have hi : i ∈ I := hIi i (mem_insert_of_mem (mem_singleton_self i))
  have hj : j ∈ I := hIj j (mem_insert_of_mem (mem_singleton_self j))
  have hci : V v ⊆ V i ∨ V i ⊆ V v :=
    hci v (mem_insert_self v _) i (mem_insert_of_mem (mem_singleton_self i))
  have hcj : V v ⊆ V j ∨ V j ⊆ V v :=
    hcj v (mem_insert_self v _) j (mem_insert_of_mem (mem_singleton_self j))
  have hav : a ∈ V v ∧ V v ∈ X a := ha v (mem_insert_self v _)
  have hai : a ∈ V i ∧ V i ∈ X a := ha i (mem_insert_of_mem (mem_singleton_self i))
  have hav' : a' ∈ V v ∧ V v ∈ X a' := ha' v (mem_insert_self v _)
  have haj : a' ∈ V j ∧ V j ∈ X a' := ha' j (mem_insert_of_mem (mem_singleton_self j))
  -- from a simplex at the vertex `b` to a smaller one at it
  have hstep {b k l : ℕ} (hk : k ∈ I) (hl : l ∈ I) (hkv : k ≠ v) (hlv : l ≠ v)
      (hvk : V v ⊆ V k ∨ V k ⊆ V v) (hvl : V v ⊆ V l ∨ V l ⊆ V v) (hkl : V k ⊆ V l ∨ V l ⊆ V k)
      (hbv : b ∈ V v ∧ V v ∈ X b) (hbk : b ∈ V k ∧ V k ∈ X b) (hbl : b ∈ V l ∧ V l ∈ X b) :
      ReflTransGen (LinkStep I V X v) k l :=
    .single ⟨hkv, hlv, mem_surfaceChains_triple hv hk hl hvk hvl hkl hbv hbk hbl⟩
  have hone {b : ℕ} {σ : Finset ℕ} (hb : b ∈ σ ∧ σ ∈ X b) : {b} ∈ X b :=
    hdown b _ hb.2 _ (singleton_subset_iff.2 hb.1) (singleton_nonempty b)
  choose! ν hνI hνV using hI
  have hν {b b' : ℕ} {σ : Finset ℕ} (h : σ ∈ X b) (h' : σ ∈ X b') : ν b σ = ν b' σ :=
    hV (hνI b σ h) (hνI b' σ h') ((hνV b σ h).trans (hνV b' σ h').symm)
  have hne {b : ℕ} {σ : Finset ℕ} (h : σ ∈ X b) (hσ : V v ≠ σ) : ν b σ ≠ v :=
    fun e => hσ (e ▸ hνV b σ h)
  -- comparable simplices at a vertex `b`
  have hstep' {b k : ℕ} {σ : Finset ℕ} (hk : k ∈ I) (hkv : k ≠ v) (hσv : V v ≠ σ)
      (hvk : V v ⊆ V k ∨ V k ⊆ V v) (hvσ : V v ⊆ σ ∨ σ ⊆ V v) (hkσ : V k ⊆ σ ∨ σ ⊆ V k)
      (hbv : b ∈ V v ∧ V v ∈ X b) (hbk : b ∈ V k ∧ V k ∈ X b) (hbσ : b ∈ σ ∧ σ ∈ X b) :
      ReflTransGen (LinkStep I V X v) k (ν b σ) := by
    have h := hνV b σ hbσ.2
    exact hstep hk (hνI b σ hbσ.2) hkv (hne hbσ.2 hσv) hvk (h.symm ▸ hvσ) (h.symm ▸ hkσ) hbv hbk
      (h.symm ▸ hbσ)
  have hpair {b : ℕ} {σ τ : Finset ℕ} (hσv : V v ≠ σ) (hτv : V v ≠ τ) (hvσ : V v ⊆ σ ∨ σ ⊆ V v)
      (hvτ : V v ⊆ τ ∨ τ ⊆ V v) (hστ : σ ⊆ τ ∨ τ ⊆ σ) (hbv : b ∈ V v ∧ V v ∈ X b)
      (hbσ : b ∈ σ ∧ σ ∈ X b) (hbτ : b ∈ τ ∧ τ ∈ X b) :
      ReflTransGen (LinkStep I V X v) (ν b σ) (ν b τ) := by
    have h := hνV b σ hbσ.2
    exact hstep' (hνI b σ hbσ.2) (hne hbσ.2 hσv) hτv (h.symm ▸ hvσ) hvτ (h.symm ▸ hστ) hbv
      (h.symm ▸ hbσ) hbτ
  by_cases hva : V v = {a}
  · obtain rfl : a' = a := by simpa [hva] using hav'.1
    have hle {σ : Finset ℕ} (h : a' ∈ σ) : V v ⊆ σ ∨ σ ⊆ V v :=
      .inl (hva ▸ singleton_subset_iff.2 h)
    have hbig {x : ℕ} {σ : Finset ℕ} (hx : x ∈ σ) (hxa : x ≠ a') : V v ≠ σ := fun h =>
      hxa (by simpa [hva] using h.ge hx)
    -- every neighbour is joined to an edge at `a'`
    have hedge {k : ℕ} (hk : k ∈ I) (hkv : k ≠ v) (hak : a' ∈ V k ∧ V k ∈ X a') :
        ∃ b, b ≠ a' ∧ {a', b} ∈ X a' ∧ ReflTransGen (LinkStep I V X v) k (ν a' {a', b}) := by
      obtain ⟨b, hb, hba⟩ : ∃ b ∈ V k, b ≠ a' := by
        by_contra! h
        exact hkv (hV hk hv ((eq_singleton_iff_unique_mem.2 ⟨hak.1, h⟩).trans hva.symm))
      have hab : {a', b} ⊆ V k := insert_subset hak.1 (singleton_subset_iff.2 hb)
      have hab' : {a', b} ∈ X a' := hdown a' _ hak.2 _ hab (insert_nonempty _ _)
      exact ⟨b, hba, hab', hstep' hk hkv (hbig (mem_insert_of_mem (mem_singleton_self b)) hba)
        (hle hak.1) (hle (mem_insert_self _ _)) (.inr hab) hav hak ⟨mem_insert_self _ _, hab'⟩⟩
    obtain ⟨b, hba, hab, hib⟩ := hedge hi hiv hai
    obtain ⟨c, hca, hac, hjc⟩ := hedge hj hjv haj
    refine hib.trans (.trans ?_ (hsymm hjc))
    have hpath := (hlink a' (hone hav)).connected b c (singleton_mem_linkAt.2 ⟨hba, hab⟩)
      (singleton_mem_linkAt.2 ⟨hca, hac⟩)
    clear hjc hca hac
    induction hpath with
    | refl => exact .refl
    | @tail x y _ hxy ih =>
      obtain ⟨hx, hy, hxy⟩ := pair_mem_linkAt.1 hxy
      have hxs : ({a', x} : Finset ℕ) ⊆ {a', x, y} := by simp [insert_subset_iff]
      have hys : ({a', y} : Finset ℕ) ⊆ {a', x, y} := by simp [insert_subset_iff]
      have hsub {σ : Finset ℕ} (hσ : σ ⊆ {a', x, y}) (ha : a' ∈ σ) : a' ∈ σ ∧ σ ∈ X a' :=
        ⟨ha, hdown a' _ hxy _ hσ ⟨a', ha⟩⟩
      refine ih.trans (.trans (hpair (τ := {a', x, y}) (hbig (x := x) (by simp) hx)
        (hbig (x := x) (by simp) hx) (hle (by simp)) (hle (by simp)) (.inl hxs) hav
        (hsub hxs (by simp)) (hsub subset_rfl (by simp))) (hpair (hbig (x := x) (by simp) hx)
        (hbig (x := y) (by simp) hy) (hle (by simp)) (hle (by simp)) (.inr hys) hav
        (hsub subset_rfl (by simp)) (hsub hys (by simp))))
  · have hva' : V v ≠ {a'} := fun h => hva (by rw [h] at hav ⊢; rw [mem_singleton.1 hav.1])
    have hsing {b : ℕ} {σ : Finset ℕ} (h : b ∈ σ) : σ ⊆ {b} ∨ {b} ⊆ σ :=
      .inr (singleton_subset_iff.2 h)
    have hself {b : ℕ} {σ : Finset ℕ} (h : b ∈ σ ∧ σ ∈ X b) : b ∈ ({b} : Finset ℕ) ∧ {b} ∈ X b :=
      ⟨mem_singleton_self b, hone h⟩
    refine (hstep' hi hiv hva hci (hsing hav.1) (hsing hai.1) hav hai (hself hav)).trans (.trans ?_
      (hsymm (hstep' hj hjv hva' hcj (hsing hav'.1) (hsing haj.1) hav' haj (hself hav'))))
    -- from `{a}` to `{a'}` over a simplex that contains both
    have hover {σ : Finset ℕ} (h : a ∈ σ ∧ σ ∈ X a) (h' : a' ∈ σ ∧ σ ∈ X a') (hσ : V v ≠ σ)
        (hvσ : V v ⊆ σ ∨ σ ⊆ V v) : ReflTransGen (LinkStep I V X v) (ν a {a}) (ν a' {a'}) := by
      refine (hpair hva hσ (hsing hav.1) hvσ (hsing h.1).symm hav (hself hav) h).trans ?_
      rw [hν h.2 h'.2]
      exact hpair hσ hva' hvσ (hsing hav'.1) (hsing h'.1) hav' h' (hself hav')
    by_cases haa : a' = a
    · rw [haa]
    have hsub : {a, a'} ⊆ V v := insert_subset hav.1 (singleton_subset_iff.2 hav'.1)
    have hp : {a, a'} ∈ X a := hdown a _ hav.2 _ hsub (insert_nonempty _ _)
    have hp' : {a, a'} ∈ X a' := hdown a' _ hav'.2 _ hsub (insert_nonempty _ _)
    by_cases hvp : V v = {a, a'}
    · obtain ⟨b, hb, hb', h, h'⟩ : ∃ b, b ≠ a ∧ b ≠ a' ∧ {a, a', b} ∈ X a ∧ {a, a', b} ∈ X a' := by
        rcases hnest a a' with hn | hn
        · obtain ⟨b, hb', h⟩ := (hlink a (hone hav)).exists_edge
            (singleton_mem_linkAt.2 ⟨haa, hp⟩)
          obtain ⟨-, hb, h⟩ := pair_mem_linkAt.1 h
          exact ⟨b, hb, hb', h, hn h⟩
        · obtain ⟨b, hb, h⟩ := (hlink a' (hone hav')).exists_edge
            (singleton_mem_linkAt.2 ⟨Ne.symm haa, pair_comm a a' ▸ hp'⟩)
          obtain ⟨-, hb', h⟩ := pair_mem_linkAt.1 h
          rw [insert_comm] at h
          exact ⟨b, hb, hb', hn h, h⟩
      refine hover ⟨by simp, h⟩ ⟨by simp, h'⟩ (fun e => ?_)
        (.inl (by simp [hvp, insert_subset_iff]))
      have := e.ge (by simp : b ∈ ({a, a', b} : Finset ℕ))
      simp [hvp, hb, hb'] at this
    · exact hover ⟨by simp, hp⟩ ⟨by simp, hp'⟩ hvp (.inr hsub)

end Chains

end DefectTQFT
