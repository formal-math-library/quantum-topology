/-
Maps of genus zero from maps with fewer darts.
-/
import Canon.Lemmas.CombinatorialMap.EdgeSurgery
import Canon.Lemmas.CombinatorialMap.OrbitCount
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Sphere
import Canon.Lemmas.NormalSurfaces.Knottedness.Product.Potential

/-!
# Refining a map of genus zero

A pair `(σ, α)` of permutations of a finite type of darts, with `α` an involution without fixed
points, is a combinatorial map with the cycles of `σ` and of `σ * α` as vertices and faces.  Here
such a map is compared with a map `(σ', α')` on fewer darts, which an injection `ι` carries to the
old ones among the darts of `(σ, α)`; the others are new.  In each case genus zero of `(σ', α')`
gives genus zero of `(σ, α)`, through the face potentials of the one-cycles.

## Main results

* `CombinatorialMapB.isGenusZero_of_fibres`: genus zero by the pieces of a map.
* `CombinatorialMapB.IsGenusZero.of_vertices`: new vertices on edges.
* `CombinatorialMapB.IsGenusZero.of_edges`: new edges in faces.
* `CombinatorialMapB.IsGenusZero.of_faces`: a sphere is cut along a closed path, and both sides are
  closed by a new cell; here the vertices and the faces change places.
* `CombinatorialMapB.IsGenusZero.of_bigons`: new pieces with faces of at most two sides.
-/

namespace CombinatorialMapB

open Equiv Function

variable {X X' : Type*}

/-- Genus zero by the face potentials of the one-cycles. -/
theorem isGenusZero_iff_hasFacePotentials [Fintype X] {σ α : Perm X} (hα : ∀ x, α (α x) = x)
    (hα' : ∀ x, α x ≠ x) : IsGenusZero σ α ↔ HasFacePotentials σ α := by
  classical
  have h := two_mul_numOrbits_involution α hα hα'
  rw [hasFacePotentials_iff_euler σ α hα hα', IsGenusZero, Nat.card_eq_fintype_card]
  omega

/-- The range of a map that intertwines two permutations is closed. -/
theorem apply_mem_range_iff {ι : X' → X} {τ : Perm X} {τ' : Perm X'}
    (h : ∀ x, ι (τ' x) = τ (ι x)) (x : X) : τ x ∈ Set.range ι ↔ x ∈ Set.range ι := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨τ'.symm y, τ.injective (by rw [← h, τ'.apply_symm_apply, hy])⟩
  · rintro ⟨y, rfl⟩
    exact ⟨τ' y, h y⟩

/-- A function that is kept by a permutation along one of its cycles, except perhaps at one point,
is kept at this point too. -/
theorem apply_eq_of_forall_ne [Finite X] {β : Type*} (τ : Perm X) {g : X → β} {k : X}
    (h : ∀ x, τ.SameCycle k x → x ≠ k → g (τ x) = g x) : g (τ k) = g k := by
  have h₁ : Set.MapsTo τ.symm {x | τ.SameCycle k x ∧ g x = g k} {x | τ.SameCycle k x ∧ g x = g k} :=
    fun x hx => by
      have h₂ : τ.SameCycle k (τ.symm x) := Perm.sameCycle_symm_apply_right.2 hx.1
      refine ⟨h₂, ?_⟩
      by_cases hk : τ.symm x = k
      · rw [hk]
      · rw [← h _ h₂ hk, τ.apply_symm_apply, hx.2]
  exact (Perm.perm_symm_mapsTo_iff_mapsTo.1 h₁ (x := k) ⟨.refl _ _, rfl⟩).2

/-- A function given on a set that meets every cycle at most once extends to a function that is
constant along the cycles. -/
theorem exists_eq_of_forall_sameCycle (τ : Perm X) (s : Set X) (G : X → ℚ)
    (hs : ∀ x ∈ s, ∀ y ∈ s, τ.SameCycle x y → y = x) :
    ∃ f : X → ℚ, (∀ x, f (τ x) = f x) ∧ ∀ x ∈ s, f x = G x := by
  classical
  refine ⟨fun x => if h : ∃ y ∈ s, τ.SameCycle x y then G h.choose else 0, fun x => ?_,
    fun x hx => ?_⟩
  · simp only [Perm.sameCycle_apply_left]
  · have h : ∃ y ∈ s, τ.SameCycle x y := ⟨x, hx, .refl _ _⟩
    simp only [dif_pos h]
    rw [hs x hx _ h.choose_spec.1 h.choose_spec.2]

/-- A function without flow out of the cycles of a permutation is a difference along them. -/
theorem exists_sub_apply_eq [Fintype X] (σ : Perm X) {z : X → ℚ}
    (h : ∀ u : X → ℚ, (∀ x, u (σ x) = u x) → ∑ x, u x * z x = 0) :
    ∃ G : X → ℚ, ∀ x, G x - G (σ x) = z x := by
  classical
  refine NormalSurfaces.Knottedness.exists_sub_apply_eq σ z fun y => ?_
  simpa [Finset.sum_filter] using h (fun x => if σ.SameCycle y x then 1 else 0) (by simp)

/-- The differences along the edges of a function of the faces have no flow out of the vertices. -/
theorem sum_mul_sub_eq_zero [Fintype X] {σ α : Perm X} (hα : ∀ x, α (α x) = x) {u h : X → ℚ}
    (hu : ∀ x, u (σ x) = u x) (hh : ∀ x, h (σ (α x)) = h x) :
    ∑ x, u x * (h x - h (α x)) = 0 := by
  have h₁ : ∑ x, u x * h (α x) = ∑ x, u (α x) * h x := by
    rw [← Equiv.sum_comp α fun x => u x * h (α x)]
    exact Finset.sum_congr rfl fun x _ => by rw [hα]
  have h₂ : ∑ x, u (α x) * h x = ∑ x, u x * h x := by
    rw [← Equiv.sum_comp (σ * α) fun x => u x * h x]
    exact Finset.sum_congr rfl fun x _ => by rw [Perm.mul_apply, hu, hh]
  simp only [mul_sub, Finset.sum_sub_distrib, h₁, h₂, sub_self]

/-- There is no flow out of the vertices of a part either. -/
theorem sum_mul_comp_eq_zero [Fintype X] [Fintype X'] {σ : Perm X} {σ' : Perm X'} {ι : X' → X}
    (hι : Injective ι) (hσ : ∀ x, ι (σ' x) = σ (ι x)) {z : X → ℚ}
    (h : ∀ u : X → ℚ, (∀ x, u (σ x) = u x) → ∑ x, u x * z x = 0) (u : X' → ℚ)
    (hu : ∀ x, u (σ' x) = u x) : ∑ x, u x * z (ι x) = 0 := by
  rw [← h (extend ι u 0) fun x => ?_]
  · refine Fintype.sum_of_injective ι hι _ _ (fun x hx => ?_) fun x => by rw [hι.extend_apply]
    rw [extend_apply' _ _ _ hx, Pi.zero_apply, zero_mul]
  · by_cases hx : x ∈ Set.range ι
    · obtain ⟨x, rfl⟩ := hx
      rw [← hσ, hι.extend_apply, hι.extend_apply, hu]
    · rw [extend_apply' _ _ _ hx, extend_apply' _ _ _ (by
        rwa [← Set.mem_range, apply_mem_range_iff hσ])]
      rfl

/-- Genus zero, with the vertices or with the faces as the cycles of the first permutation. -/
theorem isGenusZero_mul_inv_iff {σ α : Perm X} (hα : ∀ x, α (α x) = x) :
    IsGenusZero (α * σ⁻¹) α ↔ IsGenusZero σ α := by
  replace hα : α⁻¹ = α := inv_eq_of_mul_eq_one_left (Equiv.ext hα)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h₁ := h.symm.rotate.rotate
    rwa [← mul_assoc, mul_eq_one_iff_inv_eq.2 hα, one_mul, inv_inv, inv_mul_cancel_right, hα] at h₁
  · have h₁ := h.rotate.symm
    rwa [mul_inv_rev, hα] at h₁

/-- **A map has genus zero** as soon as all its pieces have. -/
theorem isGenusZero_of_fibres [Finite X] {σ α : Perm X} {C : Type*} (c : X → C)
    (hα : ∀ x, α (α x) = x) (hα₀ : ∀ x, α x ≠ x) (hσc : ∀ x, c (σ x) = c x)
    (hαc : ∀ x, c (α x) = c x)
    (h : ∀ a, IsGenusZero (σ.subtypePerm (p := fun x => c x = a) fun x => by rw [hσc])
      (α.subtypePerm (p := fun x => c x = a) fun x => by rw [hαc])) : IsGenusZero σ α := by
  classical
  have := Fintype.ofFinite X
  rw [isGenusZero_iff_hasFacePotentials hα hα₀]
  rintro z ⟨hz, hu⟩
  have key : ∀ a, ∃ g : {x // c x = a} → ℚ, (∀ x (hx : c x = a) (hx' : c (σ (α x)) = a),
      g ⟨σ (α x), hx'⟩ = g ⟨x, hx⟩) ∧ ∀ x (hx : c x = a) (hx' : c (α x) = a),
        z x = g ⟨x, hx⟩ - g ⟨α x, hx'⟩ := fun a => by
    have h₁ := h a
    rw [isGenusZero_iff_hasFacePotentials (fun x => Subtype.ext (hα x.1))
      fun x hx => hα₀ x.1 (congrArg Subtype.val hx)] at h₁
    obtain ⟨g, hg₁, hg₂⟩ := h₁ (fun x => z x.1) ⟨fun x => hz x.1,
      sum_mul_comp_eq_zero Subtype.val_injective (fun _ => rfl) hu⟩
    exact ⟨g, fun x hx _ => hg₁ ⟨x, hx⟩, fun x hx _ => hg₂ ⟨x, hx⟩⟩
  choose g hg₁ hg₂ using key
  have hg : ∀ {a x} (hx : c x = a), g (c x) ⟨x, rfl⟩ = g a ⟨x, hx⟩ := by
    rintro _ x rfl
    rfl
  refine ⟨fun x => g (c x) ⟨x, rfl⟩, fun x => ?_, fun x => ?_⟩
  · exact (hg ((hσc _).trans (hαc x))).trans (hg₁ _ x rfl _)
  · exact (hg₂ _ x rfl (hαc x)).trans (congrArg _ (hg (hαc x)).symm)

variable [Finite X] [Finite X'] {σ α : Perm X} {σ' α' : Perm X'} {ι : X' → X} (hι : Injective ι)
  (hα : ∀ x, α (α x) = x) (hα₀ : ∀ x, α x ≠ x)

section Vertices

variable (hσι : ∀ x, ι (σ' x) = σ (ι x)) (hσσ : ∀ x ∉ Set.range ι, σ (σ x) = x)
  (hK : ∀ x ∉ Set.range ι, α x ∈ Set.range ι)
  (h₁ : ∀ x, α (ι x) ∈ Set.range ι → ι (α' x) = α (ι x))
  (h₂ : ∀ x, α (ι x) ∉ Set.range ι → ι (α' x) = α (σ (α (ι x))))
include hι hα hσι hK h₁ h₂

omit [Finite X] [Finite X'] in
/-- New vertices on edges do not join the pieces of a map. -/
theorem exists_comp_eq_of_vertices {β : Type*} [Nonempty β] {u : X' → β}
    (hu : ∀ x, u (σ' x) = u x) (hu' : ∀ x, u (α' x) = u x) :
    ∃ v : X → β, (∀ x, v (ι x) = u x) ∧ (∀ x, v (σ x) = v x) ∧ ∀ x, v (α x) = v x := by
  classical
  set v : X → β := extend ι u fun x => extend ι u (fun _ => Classical.arbitrary β) (α x) with hv
  have hvι : ∀ x, v (ι x) = u x := hι.extend_apply _ _
  have hvK : ∀ x ∉ Set.range ι, v (α x) = v x := fun x hx => by
    obtain ⟨y, hy⟩ := hK x hx
    rw [← hy, hvι, hv, extend_apply' _ _ _ hx, ← hy, hι.extend_apply]
  have hvα : ∀ x, v (α x) = v x := fun x => by
    by_cases hx : x ∈ Set.range ι
    · by_cases hx' : α x ∈ Set.range ι
      · obtain ⟨x, rfl⟩ := hx
        rw [← h₁ x hx', hvι, hvι, hu']
      · rw [← hvK _ hx', hα]
    · exact hvK x hx
  refine ⟨v, hvι, fun x => ?_, hvα⟩
  by_cases hx : x ∈ Set.range ι
  · obtain ⟨x, rfl⟩ := hx
    rw [← hσι, hvι, hvι, hu]
  · obtain ⟨y, hy⟩ := hK x hx
    have hy' : α (ι y) = x := by rw [hy, hα]
    rw [← hvα, ← hvα x, ← hy, ← hy', ← h₂ y (by rwa [hy']), hvι, hvι, hu']

include hα₀ hσσ in
/-- **Putting vertices on edges** keeps genus zero: the new darts lie at vertices with two ends, and
the other ends of their edges are old. -/
theorem IsGenusZero.of_vertices (h : IsGenusZero σ' α') (hα' : ∀ x, α' (α' x) = x)
    (hα'₀ : ∀ x, α' x ≠ x) : IsGenusZero σ α := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite X'
  rw [isGenusZero_iff_hasFacePotentials hα hα₀]
  rw [isGenusZero_iff_hasFacePotentials hα' hα'₀] at h
  have hσK : ∀ x ∉ Set.range ι, σ x ∉ Set.range ι := fun x hx => by
    rwa [apply_mem_range_iff hσι]
  rintro z ⟨hz, hu⟩
  -- the flow through a vertex with two ends
  have hzK : ∀ x ∉ Set.range ι, z (σ x) = -z x := by
    intro k hk
    have h₃ := hu (fun x => if x = k ∨ x = σ k then 1 else 0) fun x => by
      refine if_congr ?_ rfl rfl
      rw [σ.injective.eq_iff, or_comm]
      refine or_congr_right ⟨fun e => ?_, fun e => ?_⟩
      · rw [← hσσ k hk] at e
        exact σ.injective e
      · rw [e, hσσ k hk]
    by_cases hkk : σ k = k
    · simp only [hkk, or_self, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] at h₃
      rw [hkk, h₃, neg_zero]
    · rw [← Finset.sum_subset (Finset.subset_univ {k, σ k}) fun x _ hx => by
        rw [if_neg (by simpa using hx), zero_mul], Finset.sum_pair (Ne.symm hkk)] at h₃
      simp only [true_or, or_true, if_true, one_mul] at h₃
      linarith
  obtain ⟨g, hg₁, hg₂⟩ := h (z ∘ ι) ⟨fun x => by
    by_cases hx : α (ι x) ∈ Set.range ι
    · rw [comp_apply, h₁ x hx, hz, comp_apply]
    · rw [comp_apply, h₂ x hx, hz, hzK _ hx, hz, comp_apply, neg_neg],
    sum_mul_comp_eq_zero hι hσι hu⟩
  have hG := hι.extend_apply g
  -- a potential on the new darts
  refine ⟨extend ι g fun x => extend ι g 0 (α x) + z x, fun x => ?_, fun x => ?_⟩
  · by_cases hx : x ∈ Set.range ι
    · obtain ⟨x, rfl⟩ := hx
      by_cases hx' : α (ι x) ∈ Set.range ι
      · rw [← h₁ x hx', ← hσι, hG, hG, hg₁]
      · rw [extend_apply' _ _ _ (hσK _ hx'), ← h₂ x hx', hG, hG, hzK _ hx', hz]
        have := hg₂ x
        rw [comp_apply] at this
        linarith
    · obtain ⟨y, hy⟩ := hK x hx
      rw [extend_apply' _ _ _ hx, ← hy, ← hσι, hG, hG]
      have h₃ := hg₁ (α' y)
      have h₄ := hg₂ y
      rw [hα'] at h₃
      rw [comp_apply, hy, hz] at h₄
      rw [h₃]
      linarith
  · by_cases hx : x ∈ Set.range ι
    · obtain ⟨x, rfl⟩ := hx
      by_cases hx' : α (ι x) ∈ Set.range ι
      · rw [← h₁ x hx', hG, hG, ← hg₂, comp_apply]
      · rw [extend_apply' _ _ _ hx', hα, hG, hG, hz]
        ring
    · obtain ⟨y, hy⟩ := hK x hx
      rw [extend_apply' _ _ _ hx, ← hy, hG, hG]
      ring

end Vertices

section Edges

variable (hαι : ∀ x, ι (α' x) = α (ι x)) (hK : ∀ x ∉ Set.range ι, σ x ∈ Set.range ι)
  (h₁ : ∀ x, σ (ι x) ∈ Set.range ι → ι (σ' x) = σ (ι x))
  (h₂ : ∀ x, σ (ι x) ∉ Set.range ι → ι (σ' x) = σ (σ (ι x)))
  (hf : ∀ x ∉ Set.range ι, ∀ y ∉ Set.range ι, (σ * α).SameCycle x y → y = x)
include hι hαι hK h₁ h₂ hf

omit [Finite X'] in
/-- A function of the old darts extends to new edges in the faces: it stays constant around the
vertices or the faces where it was constant. -/
theorem exists_comp_eq_of_edges {β : Type*} [Nonempty β] (u : X' → β) :
    ∃ v : X → β, (∀ x, v (ι x) = u x) ∧ (∀ x ∉ Set.range ι, v (σ x) = v x) ∧
      ((∀ x, u (σ' x) = u x) → ∀ x, v (σ x) = v x) ∧
      ((∀ x, u (σ' (α' x)) = u x) → ∀ x, v (σ (α x)) = v x) := by
  classical
  set v : X → β := extend ι u fun x => extend ι u (fun _ => Classical.arbitrary β) (σ x) with hv
  have hvι : ∀ x, v (ι x) = u x := hι.extend_apply _ _
  have hvK : ∀ x ∉ Set.range ι, v (σ x) = v x := fun x hx => by
    obtain ⟨y, hy⟩ := hK x hx
    rw [← hy, hvι, hv, extend_apply' _ _ _ hx, ← hy, hι.extend_apply]
  have hvσ : ∀ x, v (σ (ι x)) = u (σ' x) := fun x => by
    by_cases hx : σ (ι x) ∈ Set.range ι
    · rw [← h₁ x hx, hvι]
    · rw [← hvK _ hx, ← h₂ x hx, hvι]
  refine ⟨v, hvι, hvK, fun hu x => ?_, fun hu x => ?_⟩
  · by_cases hx : x ∈ Set.range ι
    · obtain ⟨x, rfl⟩ := hx
      rw [hvσ, hu, hvι]
    · exact hvK x hx
  · have h₃ : ∀ x, v (σ (α (ι x))) = v (ι x) := fun x => by rw [← hαι, hvσ, hu, hvι]
    by_cases hx : x ∈ Set.range ι
    · obtain ⟨x, rfl⟩ := hx
      exact h₃ x
    · refine apply_eq_of_forall_ne (σ * α) fun y hxy hyx => ?_
      obtain ⟨y, rfl⟩ : y ∈ Set.range ι := by
        by_contra hy
        exact hyx (hf x hx y hy hxy)
      exact h₃ y

include hα hα₀ in
/-- **Putting edges into faces** keeps genus zero: no two new darts lie on one face or follow each
other around a vertex. -/
theorem IsGenusZero.of_edges (h : IsGenusZero σ' α') : IsGenusZero σ α := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite X'
  rw [isGenusZero_iff_hasFacePotentials hα hα₀]
  rw [isGenusZero_iff_hasFacePotentials (fun x => hι (by rw [hαι, hαι, hα]))
    fun x hx => hα₀ (ι x) (by rw [← hαι, hx])] at h
  have hext := fun u : X' → ℚ => exists_comp_eq_of_edges hι hαι hK h₁ h₂ hf u
  rintro z ⟨hz, hu⟩
  -- a function of the faces whose differences are the flow along the new edges
  obtain ⟨f, hfσ, hfK⟩ := exists_eq_of_forall_sameCycle (σ * α) (Set.range ι)ᶜ (fun x => z x / 2) hf
  set z₁ : X → ℚ := fun x => z x - (f x - f (α x)) with hz₁
  have hz₁K : ∀ x ∉ Set.range ι, z₁ x = 0 := fun x hx => by
    simp only [hz₁]
    rw [hfK x hx, hfK (α x) (by rwa [Set.mem_compl_iff, apply_mem_range_iff hαι]), hz]
    ring
  obtain ⟨g, hg₁, hg₂⟩ := h (z₁ ∘ ι) ⟨fun x => by
    simp only [comp_apply, hz₁, hαι, hα, hz]
    ring, fun u hu' => by
    obtain ⟨v, hv₁, -, hv₂, -⟩ := hext u
    have h₃ : ∑ x, v x * z₁ x = 0 := by
      simp only [hz₁, mul_sub (v _) (z _), Finset.sum_sub_distrib, hu v (hv₂ hu'),
        sum_mul_sub_eq_zero hα (hv₂ hu') hfσ, sub_self]
    rw [← h₃]
    exact Fintype.sum_of_injective ι hι _ _ (fun x hx => by rw [hz₁K x hx, mul_zero]) fun x => by
      rw [hv₁, comp_apply]⟩
  obtain ⟨G, hG₁, hG₂, -, hG₃⟩ := hext g
  refine ⟨fun x => G x + f x, fun x => congrArg₂ _ (hG₃ hg₁ x) (hfσ x), fun x => ?_⟩
  have h₃ : z₁ x = G x - G (α x) := by
    by_cases hx : x ∈ Set.range ι
    · obtain ⟨x, rfl⟩ := hx
      rw [← hαι, hG₁, hG₁, ← hg₂, comp_apply]
    · rw [hz₁K x hx, ← hG₃ hg₁ (α x), hα, hG₂ x hx, sub_self]
  simp only [hz₁] at h₃
  linarith

end Edges

include hι hα hα₀

/-- **Cutting along closed paths** keeps genus zero: the new darts are the sides of faces that `γ`
glues in pairs, and no two of them start at one vertex.  Here the cycles of `σ` are the faces. -/
theorem IsGenusZero.of_faces (h : IsGenusZero σ' α') (hα' : ∀ x, α' (α' x) = x)
    (hα'₀ : ∀ x, α' x ≠ x) (hσι : ∀ x, ι (σ' x) = σ (ι x))
    (hK : ∀ x ∉ Set.range ι, α x ∈ Set.range ι)
    (γ : X → X) (hγ : ∀ x ∉ Set.range ι, γ x ∉ Set.range ι ∧ γ (γ x) = x)
    (h₁ : ∀ x, α (ι x) ∈ Set.range ι → ι (α' x) = α (ι x))
    (h₂ : ∀ x, α (ι x) ∉ Set.range ι → ι (α' x) = α (γ (α (ι x))))
    (hf : ∀ x ∉ Set.range ι, ∀ y ∉ Set.range ι, (σ * α).SameCycle x y → y = x) :
    IsGenusZero σ α := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite X'
  rw [isGenusZero_iff_hasFacePotentials hα hα₀]
  rw [isGenusZero_iff_hasFacePotentials hα' hα'₀] at h
  have hσK : ∀ x, σ x ∈ Set.range ι ↔ x ∈ Set.range ι := apply_mem_range_iff hσι
  rintro z ⟨hz, hu⟩
  -- the flow along the new faces is a difference
  obtain ⟨G₀, hG₀⟩ := exists_sub_apply_eq σ (z := fun x => if x ∈ Set.range ι then 0 else z x)
    fun u hu' => (Finset.sum_congr rfl fun x _ => by split_ifs <;> simp).trans
      (hu (fun x => if x ∈ Set.range ι then 0 else u x) fun x => by simp only [hσK, hu'])
  obtain ⟨f, hfσ, hfK⟩ := exists_eq_of_forall_sameCycle (σ * α) (Set.range ι)ᶜ G₀ hf
  set z₁ : X → ℚ := fun x => z x - (f x - f (α x)) with hz₁
  have hz₁α : ∀ x, z₁ (α x) = -z₁ x := fun x => by
    simp only [hz₁, hα, hz]
    ring
  have hz₁K : ∀ x ∉ Set.range ι, z₁ x = 0 := fun x hx => by
    have h₃ := hG₀ x
    rw [if_neg hx] at h₃
    have h₄ := hfσ (α x)
    rw [Perm.mul_apply, hα] at h₄
    simp only [hz₁]
    rw [hfK x hx, ← h₄, hfK (σ x) (by rwa [Set.mem_compl_iff, hσK]), h₃, sub_self]
  obtain ⟨g, hg₁, hg₂⟩ := h (z₁ ∘ ι) ⟨fun x => by
    by_cases hx : α (ι x) ∈ Set.range ι
    · rw [comp_apply, h₁ x hx, hz₁α, comp_apply]
    · have h₃ := hz₁K _ hx
      rw [hz₁α, neg_eq_zero] at h₃
      rw [comp_apply, h₂ x hx, hz₁α, hz₁K _ (hγ _ hx).1, comp_apply, h₃],
    sum_mul_comp_eq_zero hι hσι fun u hv => by
      simp only [hz₁, mul_sub (u _) (z _), Finset.sum_sub_distrib, hu u hv,
        sum_mul_sub_eq_zero hα hv hfσ, sub_self]⟩
  set G : X → ℚ := extend ι g fun x => extend ι g 0 (σ (α (γ (σ.symm x)))) with hG
  have hGι : ∀ x, G (ι x) = g x := hι.extend_apply _ _
  have hGK : ∀ x ∉ Set.range ι, G (σ x) = G (σ (α (γ x))) := fun x hx => by
    obtain ⟨y, hy⟩ := (hσK _).2 (hK _ (hγ x hx).1)
    rw [← hy, hGι, hG, extend_apply' _ _ _ (by rwa [← Set.mem_range, hσK]), σ.symm_apply_apply,
      ← hy, hι.extend_apply]
  have hGr : ∀ x, G (σ (α (ι x))) = G (ι x) := fun x => by
    by_cases hx : α (ι x) ∈ Set.range ι
    · rw [← h₁ x hx, ← hσι, hGι, hGι, hg₁]
    · rw [hGK _ hx, ← h₂ x hx, ← hσι, hGι, hGι, hg₁]
  have hGσ : ∀ x, G (σ (α x)) = G x := fun x => by
    by_cases hx : x ∈ Set.range ι
    · obtain ⟨x, rfl⟩ := hx
      exact hGr x
    · refine apply_eq_of_forall_ne (σ * α) fun y hxy hyx => ?_
      obtain ⟨y, rfl⟩ : y ∈ Set.range ι := by
        by_contra hy
        exact hyx (hf x hx y hy hxy)
      exact hGr y
  -- the potential takes one value at the two ends of a new edge
  have hGα : ∀ x ∉ Set.range ι, G (α x) = G x := fun x hx => by
    obtain ⟨y, hy⟩ := hK x hx
    have hy' : α (ι y) = x := by rw [hy, hα]
    have h₃ := hg₂ y
    have h₄ := hz₁K x hx
    rw [comp_apply, hy, hz₁α, h₄, neg_zero, eq_comm, sub_eq_zero, ← hGι, ← hGι,
      h₂ y (by rwa [hy']), hy', hy] at h₃
    have h₅ := hGσ (α (γ x))
    rw [hα] at h₅
    rw [h₃, ← h₅, hGK _ (hγ x hx).1, (hγ x hx).2, hGσ]
  refine ⟨fun x => G x + f x, fun x => congrArg₂ _ (hGσ x) (hfσ x), fun x => ?_⟩
  have h₃ : z₁ x = G x - G (α x) := by
    by_cases hx : x ∈ Set.range ι
    · by_cases hx' : α x ∈ Set.range ι
      · obtain ⟨x, rfl⟩ := hx
        rw [← h₁ x hx', hGι, hGι, ← hg₂, comp_apply]
      · have h₄ := hGα _ hx'
        have h₅ := hz₁K _ hx'
        rw [hz₁α, neg_eq_zero] at h₅
        rw [hα] at h₄
        rw [h₄, h₅, sub_self]
    · rw [hz₁K x hx, hGα x hx, sub_self]
  simp only [hz₁] at h₃
  linarith

/-- **Adding pieces** with faces of at most two sides keeps genus zero. -/
theorem IsGenusZero.of_bigons (h : IsGenusZero σ' α') (hσι : ∀ x, ι (σ' x) = σ (ι x))
    (hαι : ∀ x, ι (α' x) = α (ι x)) (hK : ∀ x ∉ Set.range ι, σ (α (σ (α x))) = x) :
    IsGenusZero σ α := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite X'
  rw [isGenusZero_iff_hasFacePotentials hα hα₀]
  rw [isGenusZero_iff_hasFacePotentials (fun x => hι (by rw [hαι, hαι, hα]))
    fun x hx => hα₀ (ι x) (by rw [← hαι, hx])] at h
  have hσK : ∀ x, σ x ∈ Set.range ι ↔ x ∈ Set.range ι := apply_mem_range_iff hσι
  have hαK : ∀ x, α x ∈ Set.range ι ↔ x ∈ Set.range ι := apply_mem_range_iff hαι
  rintro z ⟨hz, hu⟩
  obtain ⟨g, hg₁, hg₂⟩ := h (z ∘ ι) ⟨fun x => by rw [comp_apply, hαι, hz, comp_apply],
    sum_mul_comp_eq_zero hι hσι hu⟩
  obtain ⟨G, hG⟩ := exists_sub_apply_eq σ hu
  refine ⟨extend ι g fun x => (G x + G (σ (α x))) / 2, fun x => ?_, fun x => ?_⟩
  · by_cases hx : x ∈ Set.range ι
    · obtain ⟨x, rfl⟩ := hx
      rw [← hαι, ← hσι, hι.extend_apply, hι.extend_apply, hg₁]
    · rw [extend_apply' _ _ _ hx, extend_apply' _ _ _ (by rwa [← Set.mem_range, hσK, hαK]), hK x hx,
        add_comm]
  · by_cases hx : x ∈ Set.range ι
    · obtain ⟨x, rfl⟩ := hx
      rw [← hαι, hι.extend_apply, hι.extend_apply, ← hg₂, comp_apply]
    · rw [extend_apply' _ _ _ hx, extend_apply' _ _ _ (by rwa [← Set.mem_range, hαK]), hα]
      have h₁ := hG x
      have h₂ := hG (α x)
      rw [hz] at h₂
      linarith

end CombinatorialMapB
