/-
The deck transformation of an infinite cyclic covering near a compact set: the Mayer–Vietoris
induction.
-/
import Canon.Lemmas.SingularHomology.CyclicCoveringMayerVietoris

/-!
# The deck transformation near a compact set: Mayer–Vietoris induction

Let `p : E → Y` be a quotient covering map for an action of the integers on `E`, let `j : Y → M`
be a map to a Hausdorff space (in the applications the inclusion of the complement of a compact
set `Z` of `M`), and let `t` be the map induced on homology by the deck transformation
`y ↦ 1 +ᵥ y`.  For a set `K` of `M` and a number `a` we say that `t - 1` *is nilpotent of order
`a` near `K`* when every open neighbourhood `N` of `K` contains an open neighbourhood `N'` of
`K` such that `(t - 1) ^ a` kills the image of the homology of the part of `E` over `N'` in the
homology of the part of `E` over `N`, in every degree.

The main result is that this property passes to finite unions of compact sets, with the orders
adding up: if `t - 1` is nilpotent of order one near every compact subset of each of the compact
sets `K₁, …, K_m`, then it is nilpotent of order `m + 1` near their union
(`CyclicCovering.isShiftNilpotentNear_biUnion`).  The proof is the Mayer–Vietoris sequence of the
preimages, whose maps commute with the deck transformation and with inclusions.

## Main definitions

* `CyclicCovering.shiftSubOne hp U k`: the endomorphism `t - 1` of the homology of the preimage
  of `U`.
* `CyclicCovering.IsShiftNilpotentNear hp j K a`: `t - 1` is nilpotent of order `a` near `K`.

## Main results

* `CyclicCovering.mayerVietorisBoundary_preimageHomologyMap`: the connecting map of the
  Mayer–Vietoris sequence of the preimages commutes with inclusions.
* `CyclicCovering.IsShiftNilpotentNear.union`: the union of two compact sets.
* `CyclicCovering.isShiftNilpotentNear_biUnion`: finite unions of compact sets.
* `CyclicCovering.exists_isShiftNilpotentNear_of_forall_exists_isOpen`: a compact set each of
  whose points has a neighbourhood `P` such that `t - 1` is nilpotent of order one near every
  compact subset of `P`.
-/

open CategoryTheory AlgebraicTopology SingularHomology

namespace CyclicCovering

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y] [AddAction ℤ E] {p : E → Y}

omit [AddAction ℤ E] [TopologicalSpace Y] in
/-- The maps induced on the homology of the preimages by inclusions compose. -/
theorem preimageHomologyMap_comp {U V W : Set Y} (h₁ : U ⊆ V) (h₂ : V ⊆ W) (k : ℕ)
    (x : preimageHomology p U k) :
    preimageHomologyMap p h₂ k (preimageHomologyMap p h₁ k x) =
      preimageHomologyMap p (h₁.trans h₂) k x := by
  have e : subspaceInclusion (Set.preimage_mono (f := p) h₁) ≫
      subspaceInclusion (Set.preimage_mono (f := p) h₂) =
      subspaceInclusion (Set.preimage_mono (f := p) (h₁.trans h₂)) := rfl
  have h := congrArg (fun f => (((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
    (ModuleCat.of ℤ ℤ)).map f).hom x) e
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at h
  exact h

omit [AddAction ℤ E] in
/-- **The connecting map of the Mayer–Vietoris sequence of the preimages commutes with
inclusions**: for open sets `U₀ ⊆ V₀` and `U₁ ⊆ V₁` of the base, the connecting maps of the pairs
`(U₀, U₁)` and `(V₀, V₁)` commute with the maps induced by the inclusions of the unions and of
the intersections. -/
theorem mayerVietorisBoundary_preimageHomologyMap (hp : Continuous p) {U₀ U₁ V₀ V₁ : Set Y}
    (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁) (hV₀ : IsOpen V₀) (hV₁ : IsOpen V₁) (h₀ : U₀ ⊆ V₀)
    (h₁ : U₁ ⊆ V₁) (k : ℕ) (x : preimageHomology p (U₀ ∪ U₁) (k + 1)) :
    mayerVietorisBoundary hp hV₀ hV₁ k
        (preimageHomologyMap p (Set.union_subset_union h₀ h₁) (k + 1) x) =
      preimageHomologyMap p (Set.inter_subset_inter h₀ h₁) k
        (mayerVietorisBoundary hp hU₀ hU₁ k x) := by
  have sq := isMayerVietorisSquare_preimage hp hU₀ hU₁
  have sq' := isMayerVietorisSquare_preimage hp hV₀ hV₁
  have h3 := sq.δ_naturality (ModuleCat.of ℤ ℤ) sq'
    (subspaceInclusion (Set.preimage_mono (f := p) (Set.inter_subset_inter h₀ h₁)))
    (subspaceInclusion (Set.preimage_mono (f := p) h₀))
    (subspaceInclusion (Set.preimage_mono (f := p) h₁))
    (subspaceInclusion (Set.preimage_mono (f := p) (Set.union_subset_union h₀ h₁)))
    rfl rfl rfl rfl k
  have h4 := congrArg (fun φ => φ.hom x) h3
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h4
  exact h4.symm

/-- The endomorphism `t - 1` of the homology of the preimage of a set of the base, where `t` is
induced by the deck transformation `y ↦ 1 +ᵥ y`. -/
noncomputable def shiftSubOne (hp : IsAddQuotientCoveringMap p ℤ) (U : Set Y) (k : ℕ) :
    preimageHomology p U k →+ preimageHomology p U k :=
  homologyShift hp U k - AddMonoidHom.id _

/-- The value of `t - 1` on a class. -/
theorem shiftSubOne_apply (hp : IsAddQuotientCoveringMap p ℤ) (U : Set Y) (k : ℕ)
    (x : preimageHomology p U k) : shiftSubOne hp U k x = homologyShift hp U k x - x :=
  rfl

/-- The maps induced by inclusions commute with `t - 1`. -/
theorem preimageHomologyMap_shiftSubOne (hp : IsAddQuotientCoveringMap p ℤ) {U V : Set Y}
    (h : U ⊆ V) (k : ℕ) (x : preimageHomology p U k) :
    preimageHomologyMap p h k (shiftSubOne hp U k x) =
      shiftSubOne hp V k (preimageHomologyMap p h k x) := by
  rw [shiftSubOne_apply, shiftSubOne_apply, map_sub, preimageHomologyMap_homologyShift]

/-- The maps induced by inclusions commute with the powers of `t - 1`. -/
theorem preimageHomologyMap_iterate_shiftSubOne (hp : IsAddQuotientCoveringMap p ℤ)
    {U V : Set Y} (h : U ⊆ V) (k a : ℕ) (x : preimageHomology p U k) :
    preimageHomologyMap p h k ((shiftSubOne hp U k)^[a] x) =
      (shiftSubOne hp V k)^[a] (preimageHomologyMap p h k x) := by
  induction a generalizing x with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih,
      preimageHomologyMap_shiftSubOne]

/-- The connecting map of the Mayer–Vietoris sequence of the preimages commutes with
`t - 1`. -/
theorem mayerVietorisBoundary_shiftSubOne (hp : IsAddQuotientCoveringMap p ℤ) {U₀ U₁ : Set Y}
    (h₀ : IsOpen U₀) (h₁ : IsOpen U₁) (k : ℕ) (x : preimageHomology p (U₀ ∪ U₁) (k + 1)) :
    mayerVietorisBoundary hp.continuous h₀ h₁ k (shiftSubOne hp (U₀ ∪ U₁) (k + 1) x) =
      shiftSubOne hp (U₀ ∩ U₁) k (mayerVietorisBoundary hp.continuous h₀ h₁ k x) := by
  rw [shiftSubOne_apply, shiftSubOne_apply, map_sub, mayerVietorisBoundary_homologyShift]

/-- The connecting map of the Mayer–Vietoris sequence of the preimages commutes with the powers
of `t - 1`. -/
theorem mayerVietorisBoundary_iterate_shiftSubOne (hp : IsAddQuotientCoveringMap p ℤ)
    {U₀ U₁ : Set Y} (h₀ : IsOpen U₀) (h₁ : IsOpen U₁) (k a : ℕ)
    (x : preimageHomology p (U₀ ∪ U₁) (k + 1)) :
    mayerVietorisBoundary hp.continuous h₀ h₁ k ((shiftSubOne hp (U₀ ∪ U₁) (k + 1))^[a] x) =
      (shiftSubOne hp (U₀ ∩ U₁) k)^[a] (mayerVietorisBoundary hp.continuous h₀ h₁ k x) := by
  induction a generalizing x with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih,
      mayerVietorisBoundary_shiftSubOne]

/-- A power of `t - 1` sends zero to zero. -/
theorem iterate_shiftSubOne_zero (hp : IsAddQuotientCoveringMap p ℤ) (U : Set Y) (k a : ℕ) :
    (shiftSubOne hp U k)^[a] 0 = 0 := by
  induction a with
  | zero => rfl
  | succ a ih => rw [Function.iterate_succ_apply', ih, map_zero]

/-- A power of `t - 1` is additive. -/
theorem iterate_shiftSubOne_sub (hp : IsAddQuotientCoveringMap p ℤ) (U : Set Y) (k a : ℕ)
    (x y : preimageHomology p U k) :
    (shiftSubOne hp U k)^[a] (x - y) = (shiftSubOne hp U k)^[a] x - (shiftSubOne hp U k)^[a] y := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, map_sub]

/-- If a power of `t - 1` kills a class, so does every higher power. -/
theorem iterate_shiftSubOne_eq_zero_of_le (hp : IsAddQuotientCoveringMap p ℤ) (U : Set Y)
    (k : ℕ) {a b : ℕ} (hab : a ≤ b) {x : preimageHomology p U k}
    (hx : (shiftSubOne hp U k)^[a] x = 0) : (shiftSubOne hp U k)^[b] x = 0 := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hab
  rw [Function.iterate_add_apply, hx, iterate_shiftSubOne_zero]

variable {M : Type*} [TopologicalSpace M]

/-- **Nilpotency of `t - 1` near a set.**  For a quotient covering map `p : E → Y` by the
integers, a map `j : Y → M` and a set `K` of `M`: every open neighbourhood `N` of `K` contains an
open neighbourhood `N'` of `K` such that the `a`-th power of `t - 1` kills the image of the
homology of the part of `E` over `N'` in the homology of the part of `E` over `N`, in every
degree.  Here `t` is induced by the deck transformation `y ↦ 1 +ᵥ y`, and the part of `E` over
`N` is the preimage under `p` of `j ⁻¹' N`. -/
def IsShiftNilpotentNear (hp : IsAddQuotientCoveringMap p ℤ) (j : Y → M) (K : Set M) (a : ℕ) :
    Prop :=
  ∀ N : Set M, IsOpen N → K ⊆ N → ∃ N' : Set M, IsOpen N' ∧ K ⊆ N' ∧ ∃ h : N' ⊆ N,
    ∀ (k : ℕ) (x : preimageHomology p (j ⁻¹' N') k),
      (shiftSubOne hp (j ⁻¹' N) k)^[a] (preimageHomologyMap p (Set.preimage_mono h) k x) = 0

namespace IsShiftNilpotentNear

variable {hp : IsAddQuotientCoveringMap p ℤ} {j : Y → M} {K K₁ K₂ : Set M} {a b c : ℕ}

/-- Nilpotency of order `a` near a set implies nilpotency of every higher order. -/
theorem of_le (h : IsShiftNilpotentNear hp j K a) (hab : a ≤ b) :
    IsShiftNilpotentNear hp j K b := by
  intro N hN hKN
  obtain ⟨N', hN', hKN', hsub, hx⟩ := h N hN hKN
  exact ⟨N', hN', hKN', hsub, fun k x => iterate_shiftSubOne_eq_zero_of_le hp _ k hab (hx k x)⟩

end IsShiftNilpotentNear

/-- `t - 1` is nilpotent of order zero near the empty set: the empty set is an open
neighbourhood, and the homology of the empty space vanishes. -/
theorem isShiftNilpotentNear_empty (hp : IsAddQuotientCoveringMap p ℤ) (j : Y → M) :
    IsShiftNilpotentNear hp j (∅ : Set M) 0 := by
  intro N _ _
  refine ⟨∅, isOpen_empty, subset_rfl, Set.empty_subset N, fun k x => ?_⟩
  have : IsEmpty ↥(p ⁻¹' (j ⁻¹' (∅ : Set M))) := ⟨fun y => y.2⟩
  have := subsingleton_singularHomology_of_isEmpty ↥(p ⁻¹' (j ⁻¹' (∅ : Set M))) k
  rw [Subsingleton.elim x 0, map_zero]
  rfl

/-- Two compact sets of a Hausdorff space with open neighbourhoods `V₁`, `V₂`, whose
intersection lies in an open set `O`, have smaller open neighbourhoods whose intersection lies
in `O`: the parts of the two compact sets outside `O` are disjoint compact sets, which have
disjoint neighbourhoods. -/
theorem exists_isOpen_inter_subset [T2Space M] {K₁ K₂ V₁ V₂ O : Set M} (hK₁ : IsCompact K₁)
    (hK₂ : IsCompact K₂) (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂) (hO : IsOpen O) (h₁ : K₁ ⊆ V₁)
    (h₂ : K₂ ⊆ V₂) (hKO : K₁ ∩ K₂ ⊆ O) :
    ∃ N₁ N₂ : Set M, IsOpen N₁ ∧ IsOpen N₂ ∧ K₁ ⊆ N₁ ∧ K₂ ⊆ N₂ ∧ N₁ ⊆ V₁ ∧ N₂ ⊆ V₂ ∧
      N₁ ∩ N₂ ⊆ O := by
  have hd : Disjoint (K₁ \ O) (K₂ \ O) :=
    Set.disjoint_left.2 fun x hx₁ hx₂ => hx₁.2 (hKO ⟨hx₁.1, hx₂.1⟩)
  obtain ⟨W₁, W₂, hW₁, hW₂, hsub₁, hsub₂, hW⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hK₁.diff hO) (hK₂.diff hO) hd
  refine ⟨V₁ ∩ (W₁ ∪ O), V₂ ∩ (W₂ ∪ O), hV₁.inter (hW₁.union hO), hV₂.inter (hW₂.union hO),
    fun x hx => ⟨h₁ hx, ?_⟩, fun x hx => ⟨h₂ hx, ?_⟩, Set.inter_subset_left,
    Set.inter_subset_left, ?_⟩
  · exact (em (x ∈ O)).elim Or.inr fun hxO => Or.inl (hsub₁ ⟨hx, hxO⟩)
  · exact (em (x ∈ O)).elim Or.inr fun hxO => Or.inl (hsub₂ ⟨hx, hxO⟩)
  · rintro x ⟨⟨-, hx₁ | hx₁⟩, -, hx₂ | hx₂⟩
    · exact absurd hx₂ (Set.disjoint_left.1 hW hx₁)
    · exact hx₂
    · exact hx₁
    · exact hx₁

/-- **Nilpotency of `t - 1` near the union of two compact sets.**  If `t - 1` is nilpotent of
order `a` near `K₁`, of order `b` near `K₂` and of order `c` near `K₁ ∩ K₂`, then it is
nilpotent of order `max a b + c` near `K₁ ∪ K₂`.  Given a neighbourhood `N` of the union, take
neighbourhoods `N₁`, `N₂` of `K₁`, `K₂` in `N` on which the powers `a`, `b` vanish, a
neighbourhood `W` of `K₁ ∩ K₂` in `N₁ ∩ N₂` on which the power `c` vanishes, and smaller
neighbourhoods `N₁'`, `N₂'` with `N₁' ∩ N₂' ⊆ W`.  By the Mayer–Vietoris sequences of
`(N₁', N₂')` and `(N₁, N₂)`, the power `c` sends a class over `N₁' ∪ N₂'` to a difference of
classes over `N₁` and `N₂`, which the power `max a b` kills in `N`. -/
theorem IsShiftNilpotentNear.union [T2Space M] {hp : IsAddQuotientCoveringMap p ℤ} {j : Y → M}
    (hj : Continuous j) {K₁ K₂ : Set M} {a b c : ℕ} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (h₁ : IsShiftNilpotentNear hp j K₁ a) (h₂ : IsShiftNilpotentNear hp j K₂ b)
    (h₃ : IsShiftNilpotentNear hp j (K₁ ∩ K₂) c) :
    IsShiftNilpotentNear hp j (K₁ ∪ K₂) (max a b + c) := by
  intro N hN hKN
  obtain ⟨N₁, hN₁, hK₁N₁, hN₁N, hx₁⟩ := h₁ N hN (Set.subset_union_left.trans hKN)
  obtain ⟨N₂, hN₂, hK₂N₂, hN₂N, hx₂⟩ := h₂ N hN (Set.subset_union_right.trans hKN)
  obtain ⟨W, hW, hKW, hWN, hxW⟩ :=
    h₃ (N₁ ∩ N₂) (hN₁.inter hN₂) (Set.inter_subset_inter hK₁N₁ hK₂N₂)
  obtain ⟨N₁', N₂', hN₁', hN₂', hK₁', hK₂', hs₁, hs₂, hsW⟩ :=
    exists_isOpen_inter_subset hK₁ hK₂ hN₁ hN₂ hW hK₁N₁ hK₂N₂ hKW
  refine ⟨N₁' ∪ N₂', hN₁'.union hN₂', Set.union_subset_union hK₁' hK₂',
    Set.union_subset (hs₁.trans hN₁N) (hs₂.trans hN₂N), fun k x => ?_⟩
  have oN₁ : IsOpen (j ⁻¹' N₁) := hN₁.preimage hj
  have oN₂ : IsOpen (j ⁻¹' N₂) := hN₂.preimage hj
  have oN₁' : IsOpen (j ⁻¹' N₁') := hN₁'.preimage hj
  have oN₂' : IsOpen (j ⁻¹' N₂') := hN₂'.preimage hj
  have s₁ : j ⁻¹' N₁' ⊆ j ⁻¹' N₁ := Set.preimage_mono hs₁
  have s₂ : j ⁻¹' N₂' ⊆ j ⁻¹' N₂ := Set.preimage_mono hs₂
  have sU : j ⁻¹' N₁ ∪ j ⁻¹' N₂ ⊆ j ⁻¹' N :=
    Set.union_subset (Set.preimage_mono hN₁N) (Set.preimage_mono hN₂N)
  -- the class over `N₁' ∪ N₂'`, seen over `N₁ ∪ N₂`
  have eU : j ⁻¹' (N₁' ∪ N₂') ⊆ j ⁻¹' N₁' ∪ j ⁻¹' N₂' := fun _ h => h
  set x' : preimageHomology p (j ⁻¹' N₁' ∪ j ⁻¹' N₂') k := preimageHomologyMap p eU k x with hx'
  set y : preimageHomology p (j ⁻¹' N₁ ∪ j ⁻¹' N₂) k :=
    preimageHomologyMap p (Set.union_subset_union s₁ s₂) k x' with hy
  -- the power `c` sends it to a difference of classes over `N₁` and `N₂`
  have key : ∃ (u : preimageHomology p (j ⁻¹' N₁) k) (v : preimageHomology p (j ⁻¹' N₂) k),
      preimageHomologyMap p (Set.subset_union_left : j ⁻¹' N₁ ⊆ j ⁻¹' N₁ ∪ j ⁻¹' N₂) k u -
        preimageHomologyMap p (Set.subset_union_right : j ⁻¹' N₂ ⊆ j ⁻¹' N₁ ∪ j ⁻¹' N₂) k v =
          (shiftSubOne hp (j ⁻¹' N₁ ∪ j ⁻¹' N₂) k)^[c] y := by
    cases k with
    | zero => exact exists_preimageHomologyMap_sub_eq hp.continuous oN₁ oN₂ _
    | succ k =>
      refine (mayerVietorisBoundary_eq_zero_iff hp.continuous oN₁ oN₂ k _).mp ?_
      rw [mayerVietorisBoundary_iterate_shiftSubOne, hy,
        mayerVietorisBoundary_preimageHomologyMap hp.continuous oN₁' oN₂' oN₁ oN₂ s₁ s₂]
      have hsW' : j ⁻¹' N₁' ∩ j ⁻¹' N₂' ⊆ j ⁻¹' W := fun _ h => hsW h
      have h := hxW k (preimageHomologyMap p hsW' k
        (mayerVietorisBoundary hp.continuous oN₁' oN₂' k x'))
      rw [preimageHomologyMap_comp] at h
      exact h
  obtain ⟨u, v, huv⟩ := key
  have hcomp : preimageHomologyMap p
      (Set.preimage_mono (Set.union_subset (hs₁.trans hN₁N) (hs₂.trans hN₂N)) :
        j ⁻¹' (N₁' ∪ N₂') ⊆ j ⁻¹' N) k x = preimageHomologyMap p sU k y := by
    rw [hy, hx', preimageHomologyMap_comp, preimageHomologyMap_comp]
  rw [hcomp, Function.iterate_add_apply, ← preimageHomologyMap_iterate_shiftSubOne, ← huv, map_sub,
    preimageHomologyMap_comp, preimageHomologyMap_comp, iterate_shiftSubOne_sub]
  have e₁ := iterate_shiftSubOne_eq_zero_of_le hp _ k (le_max_left a b) (hx₁ k u)
  have e₂ := iterate_shiftSubOne_eq_zero_of_le hp _ k (le_max_right a b) (hx₂ k v)
  rw [e₁, e₂, sub_zero]

/-- **Nilpotency of `t - 1` near a finite union of compact sets.**  If `t - 1` is nilpotent of
order one near every compact subset of each of the compact sets `K i`, `i ∈ s`, then it is
nilpotent of order `s.card + 1` near their union. -/
theorem isShiftNilpotentNear_biUnion [T2Space M] (hp : IsAddQuotientCoveringMap p ℤ) {j : Y → M}
    (hj : Continuous j) {ι : Type*} (s : Finset ι) (K : ι → Set M)
    (hK : ∀ i ∈ s, IsCompact (K i))
    (h : ∀ i ∈ s, ∀ L : Set M, L ⊆ K i → IsCompact L → IsShiftNilpotentNear hp j L 1) :
    IsShiftNilpotentNear hp j (⋃ i ∈ s, K i) (s.card + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : (⋃ i ∈ (∅ : Finset ι), K i) = (∅ : Set M) := by simp
    rw [e]
    exact (isShiftNilpotentNear_empty hp j).of_le (Nat.zero_le _)
  | insert i s hi ih =>
    have hKs : ∀ i ∈ s, IsCompact (K i) := fun i' hi' => hK i' (Finset.mem_insert_of_mem hi')
    have hs := ih hKs fun i' hi' => h i' (Finset.mem_insert_of_mem hi')
    have hKi := hK i (Finset.mem_insert_self i s)
    have hU : IsCompact (⋃ i ∈ s, K i) := s.isCompact_biUnion hKs
    have h1 := h i (Finset.mem_insert_self i s)
    have hu := IsShiftNilpotentNear.union hj hKi hU (h1 (K i) subset_rfl hKi) hs
      (h1 (K i ∩ ⋃ i ∈ s, K i) Set.inter_subset_left (hKi.inter hU))
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hi]
    exact hu.of_le (by omega)

/-- **Nilpotency of `t - 1` near a compact set, from a local condition.**  Let `Z` be a compact
set of `M` each of whose points has an open neighbourhood `P` such that `t - 1` is nilpotent of
order one near every compact subset of `Z ∩ P`.  Then `t - 1` is nilpotent of some order near
`Z`: there is `m` such that every open neighbourhood `N` of `Z` contains an open neighbourhood
`N'` of `Z` for which `(t - 1) ^ m` kills the image of the homology of the part of the covering
space over `N'` in the homology of the part over `N`. -/
theorem exists_isShiftNilpotentNear_of_forall_exists_isOpen [T2Space M]
    (hp : IsAddQuotientCoveringMap p ℤ) {j : Y → M} (hj : Continuous j) {Z : Set M}
    (hZ : IsCompact Z)
    (h : ∀ x ∈ Z, ∃ P : Set M, IsOpen P ∧ x ∈ P ∧
      ∀ L : Set M, L ⊆ P → L ⊆ Z → IsCompact L → IsShiftNilpotentNear hp j L 1) :
    ∃ m : ℕ, IsShiftNilpotentNear hp j Z m := by
  choose! P hPo hxP hP using h
  obtain ⟨s, hs⟩ := hZ.elim_finite_subcover (fun x : ↥Z => P x) (fun x => hPo x x.2)
    (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxP x hx⟩)
  obtain ⟨K, hKc, hKP, hZK⟩ := hZ.finite_compact_cover s (fun x : ↥Z => P x)
    (fun x _ => hPo x x.2) hs
  refine ⟨s.card + 1, ?_⟩
  have hKZ : ∀ i ∈ s, K i ⊆ Z := fun i hi => by
    rw [hZK]
    exact Set.subset_biUnion_of_mem (u := K) hi
  have hmain := isShiftNilpotentNear_biUnion hp hj s K (fun i _ => hKc i) fun i hi L hL hLc =>
    hP i i.2 L (hL.trans (hKP i)) (hL.trans (hKZ i hi)) hLc
  rwa [← hZK] at hmain

end CyclicCovering
