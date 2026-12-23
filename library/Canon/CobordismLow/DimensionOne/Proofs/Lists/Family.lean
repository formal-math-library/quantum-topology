import Canon.CobordismLow.DimensionOne.Proofs.Lists.Walks
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Nodup
import Mathlib.Data.Real.Basic

/-!
# Labelled families of lists of crossings

A family over `m` labels and `k + 1` levels gives each label a finite set of components, no two
crossings of the whole family having the same level and name.  A map of labels and of levels
sends families to families, strictly functorially: a component is replaced by its pieces and
labels are united.

## Main definitions

* `Lists.Name`, `Lists.Pt k`, `Lists.site`: named crossings, and their level with name.
* `Lists.Family m k`: labelled families.
* `Lists.Family.pull φ θ`: the image of a family.
-/

namespace CobordismLow.DimensionOne.Lists

variable {α : Type*} {k k' k'' m m' m'' : ℕ}

/-- The level and the name of a crossing. -/
def site (p : Crossing k α) : Fin (k + 1) × α := (p.1.1, p.2)

/-- The crossings of a straight walk lie between its ends and go in its direction. -/
theorem mem_straight {u v : ℕ} (hu : u ≤ k + 1) (hv : v ≤ k + 1) {j : Mark k}
    (h : j ∈ straight k u v) :
    (j.2 = true ∧ u ≤ j.1 ∧ (j.1 : ℕ) < v) ∨ (j.2 = false ∧ v ≤ j.1 ∧ (j.1 : ℕ) < u) := by
  rw [straight] at h
  split_ifs at h with huv
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    rw [List.mem_range'_1] at hi
    simp [Fin.ofNat, Nat.mod_eq_of_lt (show i < k + 1 by omega)]
    omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 h)
    rw [List.mem_range'_1] at hi
    simp [Fin.ofNat, Nat.mod_eq_of_lt (show i < k + 1 by omega)]
    omega

/-- A straight walk crosses each level at most once. -/
theorem nodup_straight {u v : ℕ} (hu : u ≤ k + 1) (hv : v ≤ k + 1) :
    ((straight k u v).map Prod.fst).Nodup := by
  have h : ∀ {a b : ℕ}, a ≤ b → b ≤ k + 1 →
      ((List.range' a (b - a)).map (Fin.ofNat (k + 1))).Nodup := by
    intro a b hab hb
    refine List.Nodup.map_on (fun i hi j hj e => ?_) (List.nodup_range' ..)
    rw [List.mem_range'_1] at hi hj
    have := congrArg Fin.val e
    simpa [Fin.ofNat, Nat.mod_eq_of_lt (show i < k + 1 by omega),
      Nat.mod_eq_of_lt (show j < k + 1 by omega)] using this
  rw [straight]
  split_ifs with huv
  · rw [List.map_map]
    exact h huv hv
  · rw [List.map_reverse, List.nodup_reverse, List.map_map]
    exact h (not_le.1 huv).le hu

/-- A crossing of a new level comes from the crossing of its image level, with the same sign. -/
theorem mem_run {θ : Fin (k' + 1) →o Fin (k + 1)} {p : Mark k} {q : Mark k'}
    (h : q ∈ run θ p) : θ q.1 = p.1 ∧ q.2 = p.2 := by
  have hl : ∀ s, (q.1 : ℕ) < slabMap θ s ↔ (θ q.1 : ℕ) < s := fun s => lt_slabMap_iff θ s q.1
  have h' := mem_straight (slabMap_le θ _) (slabMap_le θ _) h
  simp only [← not_lt, hl] at h'
  obtain ⟨ℓ, s⟩ := p
  cases s <;> simp only [Mark.inn, Mark.out, if_true, Bool.false_eq_true, if_false] at h' <;>
    rcases h' with ⟨hq, h₁, h₂⟩ | ⟨hq, h₁, h₂⟩ <;>
    first
      | omega
      | exact ⟨Fin.ext (by simp only; omega), hq⟩

/-- A crossing of a sequence seen by new levels comes from one of the sequence. -/
theorem exists_of_mem_pullSeq {θ : Fin (k' + 1) →o Fin (k + 1)} {l : List (Crossing k α)}
    {q : Crossing k' α} (h : q ∈ pullSeq θ l) : ((θ q.1.1, q.1.2), q.2) ∈ l := by
  obtain ⟨p, hp, hq⟩ := List.mem_flatMap.1 h
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
  obtain ⟨h₁, h₂⟩ := mem_run hr
  simpa [h₁, h₂] using hp

/-- A crossing of a piece comes from one of the component. -/
theorem exists_of_mem_pieces {θ : Fin (k' + 1) →o Fin (k + 1)} {l : List (Crossing k α)}
    {c : List (Crossing k' α)} (hc : c ∈ pieces θ l) {q : Crossing k' α} (hq : q ∈ c) :
    ((θ q.1.1, q.1.2), q.2) ∈ l :=
  exists_of_mem_pullSeq (mem_of_mem_cutAfter hc hq)

/-- New levels cross a component at distinct sites if the old ones do. -/
theorem nodup_site_pullSeq (θ : Fin (k' + 1) →o Fin (k + 1)) {l : List (Crossing k α)}
    (h : (l.map site).Nodup) : ((pullSeq θ l).map site).Nodup := by
  induction l with
  | nil => simp [pullSeq]
  | cons p l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    have hcons : pullSeq θ (p :: l) = runCrossing θ p ++ pullSeq θ l := rfl
    rw [hcons, List.map_append, List.nodup_append]
    refine ⟨?_, ih h.2, ?_⟩
    · have := nodup_straight (slabMap_le θ p.1.inn) (slabMap_le θ p.1.out)
      simpa [runCrossing, run, site, Function.comp_def] using
        this.map (f := fun j => (j, p.2)) fun a b e => congrArg Prod.fst e
    · intro a ha b hb e
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hb
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
      have hlvl := congrArg Prod.fst e
      have hname := congrArg Prod.snd e
      simp only [site] at hlvl hname
      exact h.1 (List.mem_map.2 ⟨_, exists_of_mem_pullSeq hq', by
        simp [site, ← hlvl, ← hname, (mem_run hr).1]⟩)

/-- Two parts of a cut list with a common entry are equal, when the entries have distinct
images. -/
theorem eq_of_mem_mem {γ : Type*} {f : α → γ} {cs : List (List α)}
    (h : (cs.flatten.map f).Nodup) {c c' : List α} (hc : c ∈ cs) (hc' : c' ∈ cs) {x y : α}
    (hx : x ∈ c) (hy : y ∈ c') (e : f x = f y) : c = c' := by
  induction cs with
  | nil => simp at hc
  | cons d cs ih =>
    rw [List.flatten_cons, List.map_append, List.nodup_append] at h
    obtain ⟨-, h₂, h₃⟩ := h
    rcases List.mem_cons.1 hc with hcd | hcs <;> rcases List.mem_cons.1 hc' with hcd' | hcs'
    · exact hcd.trans hcd'.symm
    · subst hcd
      exact absurd e (h₃ _ (List.mem_map_of_mem hx) _
        (List.mem_map_of_mem (List.mem_flatten.2 ⟨_, hcs', hy⟩)))
    · subst hcd'
      exact absurd e.symm (h₃ _ (List.mem_map_of_mem hy) _
        (List.mem_map_of_mem (List.mem_flatten.2 ⟨_, hcs, hx⟩)))
    · exact ih h₂ hcs hcs'

/-- The names of crossings: positions in `ℝ^∞`. -/
abbrev Name : Type := ℕ → ℝ

/-- Named crossings. -/
abbrev Pt (k : ℕ) : Type := Crossing k Name

/-- An `m`-labelled finite family of components over `k + 1` levels, whose crossings have
distinct sites. -/
@[ext]
structure Family (m k : ℕ) where
  /-- The components with each label. -/
  lists : Fin m → Finset (List (Pt k))
  isList : ∀ β, ∀ l ∈ lists β, IsList l
  nodup : ∀ β, ∀ l ∈ lists β, (l.map site).Nodup
  eq_of_site : ∀ β β', ∀ l ∈ lists β, ∀ l' ∈ lists β', ∀ p ∈ l, ∀ q ∈ l',
    site p = site q → β = β' ∧ l = l'

namespace Family

variable (F : Family m k)

/-- The crossings of a family. -/
def points : Set (Pt k) := {p | ∃ β, ∃ l ∈ F.lists β, p ∈ l}

variable {F}

/-- The crossings of a component are crossings of its family. -/
theorem mem_points {β : Fin m} {l : List (Pt k)} (hl : l ∈ F.lists β) {p : Pt k} (hp : p ∈ l) :
    p ∈ F.points :=
  ⟨β, l, hl, hp⟩

open scoped Classical in
/-- The image of a family under maps of labels and of levels. -/
noncomputable def pull (φ : Fin m → Option (Fin m')) (θ : Fin (k' + 1) →o Fin (k + 1))
    (F : Family m k) : Family m' k' where
  lists β' := (Finset.univ.filter fun β => φ β = some β').biUnion fun β =>
    (F.lists β).biUnion fun l => (pieces θ l).toFinset
  isList β' c hc := by
    simp only [Finset.mem_biUnion, List.mem_toFinset] at hc
    obtain ⟨β, -, l, hl, hc⟩ := hc
    exact isList_of_mem_pieces (F.isList _ _ hl) hc
  nodup β' c hc := by
    simp only [Finset.mem_biUnion, List.mem_toFinset] at hc
    obtain ⟨β, -, l, hl, hc⟩ := hc
    refine (nodup_site_pullSeq θ (F.nodup _ _ hl)).sublist (List.Sublist.map _ ?_)
    have hsub := List.sublist_flatten_of_mem hc
    rwa [pieces, split, flatten_cutAfter] at hsub
  eq_of_site β₁ β₂ c hc c' hc' q hq q' hq' e := by
    simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_filter] at hc hc'
    obtain ⟨β, ⟨-, hβ⟩, l, hl, hc⟩ := hc
    obtain ⟨β₀, ⟨-, hβ₀⟩, l₀, hl₀, hc'⟩ := hc'
    have h₁ := congrArg Prod.fst e
    have h₂ := congrArg Prod.snd e
    simp only [site] at h₁ h₂
    obtain ⟨rfl, rfl⟩ := F.eq_of_site _ _ _ hl _ hl₀ _ (exists_of_mem_pieces hc hq) _
      (exists_of_mem_pieces hc' hq') (by simp [site, h₁, h₂])
    refine ⟨Option.some.inj (hβ.symm.trans hβ₀), ?_⟩
    refine eq_of_mem_mem ?_ hc hc' hq hq' e
    rw [pieces, split, flatten_cutAfter]
    exact nodup_site_pullSeq θ (F.nodup _ _ hl)

/-- The components of an image. -/
theorem mem_lists_pull {φ : Fin m → Option (Fin m')} {θ : Fin (k' + 1) →o Fin (k + 1)}
    {β' : Fin m'} {c : List (Pt k')} :
    c ∈ (F.pull φ θ).lists β' ↔ ∃ β, φ β = some β' ∧ ∃ l ∈ F.lists β, c ∈ pieces θ l := by
  simp [pull]

/-- A crossing of an image comes from a crossing of the family. -/
theorem exists_of_mem_points_pull {φ : Fin m → Option (Fin m')}
    {θ : Fin (k' + 1) →o Fin (k + 1)} {q : Pt k'} (h : q ∈ (F.pull φ θ).points) :
    ((θ q.1.1, q.1.2), q.2) ∈ F.points := by
  obtain ⟨β', c, hc, hq⟩ := h
  obtain ⟨β, -, l, hl, hc⟩ := mem_lists_pull.1 hc
  exact mem_points hl (exists_of_mem_pieces hc hq)

/-- The identity maps change no family. -/
theorem pull_id : F.pull some OrderHom.id = F := by
  ext1
  funext β
  ext c
  rw [mem_lists_pull]
  constructor
  · rintro ⟨β', hβ, l, hl, hc⟩
    rw [pieces_id (F.isList _ _ hl), List.mem_singleton] at hc
    cases Option.some.inj hβ
    exact hc ▸ hl
  · exact fun hc =>
        ⟨β, rfl, c, hc, by rw [pieces_id (F.isList _ _ hc)]; exact List.mem_singleton_self _⟩

/-- Images of images are images. -/
theorem pull_pull (φ : Fin m → Option (Fin m')) (ψ : Fin m' → Option (Fin m''))
    (θ : Fin (k' + 1) →o Fin (k + 1)) (η : Fin (k'' + 1) →o Fin (k' + 1)) :
    (F.pull φ θ).pull ψ η = F.pull (fun β => (φ β).bind ψ) (θ.comp η) := by
  ext1
  funext β''
  ext c
  simp only [mem_lists_pull]
  constructor
  · rintro ⟨β', hψ, c', ⟨β, hφ, l, hl, hc'⟩, hc⟩
    refine ⟨β, by simp [hφ, hψ], l, hl, ?_⟩
    rw [← flatMap_pieces θ η (F.isList _ _ hl)]
    exact List.mem_flatMap.2 ⟨c', hc', hc⟩
  · rintro ⟨β, hb, l, hl, hc⟩
    obtain ⟨β', hφ, hψ⟩ := Option.bind_eq_some_iff.1 hb
    rw [← flatMap_pieces θ η (F.isList _ _ hl)] at hc
    obtain ⟨c', hc', hc⟩ := List.mem_flatMap.1 hc
    exact ⟨β', hψ, c', ⟨β, hφ, l, hl, hc'⟩, hc⟩

end Family

end CobordismLow.DimensionOne.Lists
