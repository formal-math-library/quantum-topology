import Canon.Lemmas.DefectTQFT.VectorTheory.Labels

/-!
# Networks of coupons

A network in a space consists of finitely many curves, which carry labels, and of coupons, which
have an entry for every labelling.  Its value is the sum over the labels of the product of the
entries.

## Main definitions

* `DefectTQFT.Network k X`: the networks in the space `X` with entries in `k`.
* `DefectTQFT.Network.value N P`: the sum over the labels with the property `P`.
* `DefectTQFT.Network.map j N`: the image of a network.

## Main results

* `DefectTQFT.Network.value_of_isGlued`: the value of a glued network.
-/

open Set

namespace DefectTQFT

/-- A network of coupons in the space `X`: the points of its curves, with bounds for their labels,
and the coupons, each with its set of points and its entry at every labelling. -/
@[ext]
structure Network (k X : Type*) where
  /-- The points of the curves, with the number of their labels. -/
  points : Set (X × ℕ)
  /-- The coupons. -/
  coupons : Set (Set X × ((X → ℕ) → k))

namespace Network

variable {k X X₁ X₂ M : Type*}

/-- The image of a network under a map of spaces. -/
def map (j : X₁ → X) (N : Network k X₁) : Network k X where
  points := Prod.map j id '' N.points
  coupons := (fun q => (j '' q.1, fun c => q.2 (c ∘ j))) '' N.coupons

/-- A network has finitely many labels and coupons; coupons have points, by which they are told
apart, and their entries depend on the labels of the curves. -/
structure IsRegular [TopologicalSpace X] (N : Network k X) : Prop where
  finite_labels : (labels N.points).Finite
  finite_coupons : N.coupons.Finite
  nonempty : ∀ q ∈ N.coupons, q.1.Nonempty
  injOn : N.coupons.InjOn Prod.fst
  congr : ∀ q ∈ N.coupons, ∀ c c', EqOn c c' (Prod.fst '' N.points) → q.2 c = q.2 c'

variable [TopologicalSpace X₁] {N : Network k X} {N₁ : Network k X₁} {N₂ : Network k X₂}
  {j₁ : X₁ → X} {j₂ : X₂ → X} {m₁ : M → X₁} {m₂ : M → X₂}

theorem IsRegular.injOn_map (h : N₁.IsRegular) (hj : InjOn j₁ (⋃ q ∈ N₁.coupons, q.1)) :
    N₁.coupons.InjOn fun q => (j₁ '' q.1, fun c : X → ℕ => q.2 (c ∘ j₁)) :=
  fun _ hq _ hq' e => h.injOn hq hq' ((hj.image_eq_image_iff (subset_biUnion_of_mem hq)
    (subset_biUnion_of_mem hq')).1 (congrArg Prod.fst e))

variable [CommSemiring k]

/-- The product of the entries of the coupons at a labelling. -/
noncomputable def weight (N : Network k X) (c : X → ℕ) : k :=
  ∏ᶠ q ∈ N.coupons, q.2 c

theorem IsRegular.weight_map (h : N₁.IsRegular) (hj : InjOn j₁ (⋃ q ∈ N₁.coupons, q.1))
    (c : X → ℕ) : (N₁.map j₁).weight c = N₁.weight (onPoints N₁.points (c ∘ j₁)) := by
  rw [weight, map, finprod_mem_image (h.injOn_map hj)]
  exact finprod_mem_congr rfl fun q hq => h.congr q hq _ _ fun x hx => (onPoints_apply hx _).symm

variable [TopologicalSpace X] [TopologicalSpace X₂]

/-- The sum, over the labels with the property `P`, of the products of the entries of the
coupons. -/
noncomputable def value (N : Network k X) (P : (X → ℕ) → Prop) : k :=
  labelSum N.points N.weight P

theorem value_of_unique {N : Network k X} {P : (X → ℕ) → Prop} {c : X → ℕ}
    (hc : c ∈ labels N.points) (hP : P c) (hu : ∀ c' ∈ labels N.points, P c' → c' = c) :
    N.value P = N.weight c := by
  rw [value, labelSum, show {c | c ∈ labels N.points ∧ P c} = {c} from subset_antisymm
    (fun c' hc' => hu c' hc'.1 hc'.2) (singleton_subset_iff.2 ⟨hc, hP⟩), finsum_mem_singleton]

theorem value_eq_zero {N : Network k X} {P : (X → ℕ) → Prop}
    (h : ∀ c ∈ labels N.points, ¬ P c) : N.value P = 0 := by
  rw [value, labelSum, show {c | c ∈ labels N.points ∧ P c} = ∅ from
    eq_empty_of_forall_notMem fun c hc => h c hc.1 hc.2, finsum_mem_empty]

/-- Without coupons the value counts labels. -/
theorem value_of_existsUnique {N : Network k X} (hN : N.coupons = ∅) {P R : (X → ℕ) → Prop}
    (h : ∃! c, c ∈ labels N.points ∧ R c) {Q : Prop}
    [Decidable Q] (hP : ∀ c ∈ labels N.points, P c ↔ R c ∧ Q) : N.value P = if Q then 1 else 0 := by
  obtain ⟨c, hc, hu⟩ := h
  split_ifs with hQ
  · rw [value_of_unique hc.1 ((hP c hc.1).2 ⟨hc.2, hQ⟩) fun c' hc' hP' =>
      hu c' ⟨hc', ((hP c' hc').1 hP').1⟩, weight, hN, finprod_mem_empty]
  · exact value_eq_zero fun c' hc' hP' => hQ ((hP c' hc').1 hP').2

/-- **The value of a glued network**: the labels of the common points are summed over. -/
theorem value_of_isGlued [T2Space X]
    (h : IsGlued N.points N₁.points N₂.points j₁ j₂ m₁ m₂) (h₁ : N₁.IsRegular) (h₂ : N₂.IsRegular)
    (hj₁ : InjOn j₁ (⋃ q ∈ N₁.coupons, q.1)) (hj₂ : InjOn j₂ (⋃ q ∈ N₂.coupons, q.1))
    (hc : N.coupons = (N₁.map j₁).coupons ∪ (N₂.map j₂).coupons)
    (hd : ∀ q₁ ∈ N₁.coupons, ∀ q₂ ∈ N₂.coupons, Disjoint (j₁ '' q₁.1) (j₂ '' q₂.1))
    {P : (X → ℕ) → Prop} {P₁ : (X₁ → ℕ) → Prop} {P₂ : (X₂ → ℕ) → Prop}
    (hP : ∀ c ∈ labels N.points,
      P c ↔ P₁ (onPoints N₁.points (c ∘ j₁)) ∧ P₂ (onPoints N₂.points (c ∘ j₂))) :
    N.value P = ∑ᶠ m : M → ℕ, N₁.value (fun c => P₁ c ∧ c ∘ m₁ = m) *
      N₂.value fun c => P₂ c ∧ c ∘ m₂ = m := by
  refine h.labelSum_eq h₁.finite_labels h₂.finite_labels hP fun c _ => ?_
  rw [← h₁.weight_map hj₁, ← h₂.weight_map hj₂, weight, hc]
  refine finprod_mem_union (disjoint_left.2 ?_) (h₁.finite_coupons.image _)
    (h₂.finite_coupons.image _)
  rintro _ ⟨q₁, hq₁, rfl⟩ ⟨q₂, hq₂, e⟩
  have e : j₂ '' q₂.1 = j₁ '' q₁.1 := congrArg Prod.fst e
  exact ((h₁.nonempty q₁ hq₁).image j₁).ne_empty (disjoint_self.1 (e ▸ hd q₁ hq₁ q₂ hq₂))

/-- **The value of the image of a network.** -/
theorem value_map [T2Space X] (h₁ : N₁.IsRegular) (hc : IsCompact (Prod.fst '' N₁.points))
    (hj : ContinuousOn j₁ (Prod.fst '' N₁.points)) (hi : InjOn j₁ (Prod.fst '' N₁.points))
    (hi' : InjOn j₁ (⋃ q ∈ N₁.coupons, q.1)) {P : (X → ℕ) → Prop} {P₁ : (X₁ → ℕ) → Prop}
    (hP : ∀ c ∈ labels (N₁.map j₁).points, P c ↔ P₁ (onPoints N₁.points (c ∘ j₁))) :
    (N₁.map j₁).value P = N₁.value P₁ := by
  let N₂ : Network k Empty := ⟨∅, ∅⟩
  have h₂ : N₂.IsRegular := ⟨toFinite _, finite_empty, fun _ h => h.elim, injOn_empty _,
    fun _ h => h.elim⟩
  have h : IsGlued (N₁.map j₁).points N₁.points N₂.points j₁ Empty.elim
      (Empty.elim : Empty → X₁) (Empty.elim : Empty → Empty) :=
    { eq := by simp [map, N₂]
      isCompact₁ := hc
      isCompact₂ := by simp [N₂]
      continuousOn₁ := hj
      continuousOn₂ := by simp [N₂]
      injOn₁ := hi
      injOn₂ := by simp [N₂]
      mem₁ := fun m => m.elim
      mem₂ := fun m => m.elim
      comm := fun m => m.elim
      exists_eq := fun _ _ x => x.elim }
  have h1 : N₂.value (fun c => True ∧ c ∘ (Empty.elim : Empty → Empty) = Empty.elim) = 1 := by
    refine (value_of_unique (N := N₂) (c := Empty.elim) ⟨?_, fun x => x.elim, fun _ h => h.elim⟩
      ⟨trivial, Subsingleton.elim _ _⟩ fun _ _ _ => Subsingleton.elim _ _).trans finprod_mem_empty
    simp [N₂]
  refine (value_of_isGlued h h₁ h₂ hi' (by simp [N₂]) (by simp [map, N₂])
    (fun _ _ _ h => h.elim) (P₂ := fun _ => True) fun c hc =>
      (hP c hc).trans (and_iff_left trivial).symm).trans ?_
  rw [finsum_unique]
  refine (congrArg₂ (· * ·) (congrArg _ (funext fun c => propext
    (and_iff_left (Subsingleton.elim _ _)))) ?_).trans (mul_one _)
  exact (congrArg _ (funext fun c => propext (and_congr_right fun _ =>
    iff_of_true (Subsingleton.elim _ _) (Subsingleton.elim _ _)))).trans h1

end Network

end DefectTQFT
