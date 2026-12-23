/-
Chain maps of the cyclic closed third move with minimal entries on the retract are homotopic.
-/
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveHomotopy
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveTorsion
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveWitness

/-!
# The units of a map of the cyclic closed third move are forced

Over the Gaussian integers at `ω = i` the states of the retract include as a subcomplex only with
the coefficient `ω` at the inclusion onto the small circle, and a chain map that takes this
inclusion to multiples of the minimal surfaces, normalised at the first isotopy state, takes it to
those of `moveMap`: no scalar but zero kills the composites at which the units would differ.  So
such a map is homotopic to `moveMap`.

## Main results

* `ClarkMorrisonWalker.CyclicClosure.eq_gaussianI_of_subcomplex`: the unit of the inclusion.
* `ClarkMorrisonWalker.CyclicClosure.homotopic_moveMap`: the map is homotopic to `moveMap`.
-/

noncomputable section

namespace ClarkMorrisonWalker.CyclicClosure

open BarNatan CategoryTheory Sum Diagram Diagram.PD

set_option synthInstance.maxSize 32768

/-- The square of `i` is minus one. -/
theorem gaussianI_sq : (gaussianI : GaussianInt) ^ 2 = -1 := by decide +kernel

/-- **The unit of the inclusion is forced**: if the straight state with a multiple of the inclusion
has no differential to the state after the circle, the multiple is by `ω`. -/
theorem eq_gaussianI_of_subcomplex {a : GaussianInt}
    (G : ∀ k, stateObject GaussianInt gaussianI frame₀ (num₀ 3) ⟶
      stateObject GaussianInt gaussianI frame₀ (num₀ k))
    (h3 : G 3 = 𝟙 _) (h1 : G 1 = a • incl) (h0 : ∀ k, k ≠ 3 → k ≠ 1 → G k = 0)
    (h : ∑ k, G k ≫ diff₀ k 2 = 0) : a = (gaussianI : GaussianInt) := by
  rw [Fintype.sum_eq_add (3 : Fin 8) 1 (by decide) fun k hk => by
    rw [h0 k hk.1 hk.2, Limits.zero_comp], h3, h1] at h
  have key : ∀ (d₃ : stateObject GaussianInt gaussianI frame₀ straight₀ ⟶
        stateObject GaussianInt gaussianI frame₀ high₀)
      (d₁ : stateObject GaussianInt gaussianI frame₀ circ₀ ⟶
        stateObject GaussianInt gaussianI frame₀ high₀),
      d₃ = sad₀ straight₀ high₀ → d₁ = sad₀ circ₀ high₀ → 𝟙 _ ≫ d₃ + (a • incl) ≫ d₁ = 0 →
      (1 + a * (gaussianI : GaussianInt)) •
        (sad₀ straight₀ high₀ : stateObject GaussianInt gaussianI frame₀ straight₀ ⟶ _) = 0 := by
    intro d₃ d₁ e₃ e₁ e
    rw [e₃, e₁, Category.id_comp, Linear.smul_comp, inclusion_saddle, smul_smul] at e
    rw [add_smul, one_smul, e]
  have e : ∀ k : Fin 8, isEdge k 2 = true → negEdges.contains (k, 2) = false →
      (diff₀ k 2 : stateObject GaussianInt gaussianI frame₀ _ ⟶ _) = sad₀ (num₀ k) (num₀ 2) :=
    fun k hk hs => by
      rw [diff₀, if_pos hk, edgeSign, hs, if_neg Bool.false_ne_true]
      exact one_smul _ _
  have hz := eq_zero_of_smul_saddle_straight gaussianI_sq
    (key _ _ (e 3 rfl rfl) (e 1 rfl rfl) h)
  linear_combination -(gaussianI : GaussianInt) * hz + a * gaussianI_sq

/-- The entries of a difference are the differences. -/
theorem chainEntry_sub {R : Type} [CommRing R] {ω : Rˣ}
    (φ ψ : recordComplex R ω frame₀ ⟶ recordComplex R ω frame₁) (a : frame₀.toCode.1.State)
    (b : frame₁.toCode.1.State) :
    chainEntry (φ - ψ) a b = chainEntry φ a b - chainEntry ψ a b := by
  by_cases hr : frame₁.toCode.1.stateHeight frame₁.toCode.2 b =
      frame₀.toCode.1.stateHeight frame₀.toCode.2 a
  · have e : ∀ χ : recordComplex R ω frame₀ ⟶ recordComplex R ω frame₁, chainEntry χ a b =
        χ.f (frame₀.toCode.1.stateHeight frame₀.toCode.2 a) ⟨a, rfl⟩ ⟨b, hr⟩ := fun χ => dif_pos hr
    rw [e, e, e, HomologicalComplex.sub_f_apply]
    rfl
  · rw [chainEntry_eq_zero_of_height _ hr, chainEntry_eq_zero_of_height _ hr,
      chainEntry_eq_zero_of_height _ hr, sub_zero]

/-- An edge of the first cube with its sign. -/
theorem diff₀_eq {R : Type} [CommRing R] {ω : Rˣ} (i k : Fin 8) (p : Bool)
    (hk : isEdge i k = true) (hs : negEdges.contains (i, k) = p) :
    (diff₀ i k : stateObject R ω frame₀ _ ⟶ _) =
      (if p then -1 else 1 : R) • sad₀ (num₀ i) (num₀ k) := by
  rw [diff₀, if_pos hk, edgeSign, hs]

/-- An edge of the second cube with its sign. -/
theorem diff₁_eq {R : Type} [CommRing R] {ω : Rˣ} (i k : Fin 8) (p : Bool)
    (hk : isEdge i k = true) (hs : negEdges.contains (i, k) = p) :
    (diff₁ i k : stateObject R ω frame₁ _ ⟶ _) =
      (if p then -1 else 1 : R) • sad₁ (num₁ i) (num₁ k) := by
  rw [diff₁, if_pos hk, edgeSign, hs]

/-- Two multiples of paths with proportional composites that agree give a scalar killing one. -/
theorem smul_eq_zero_of_paths {R : Type} [CommRing R] {ω : Rˣ} {A B B' C : DisCob R ω}
    {f : A ⟶ B} {g : B ⟶ C} {p : A ⟶ B'} {q : B' ⟶ C} {a a' b c d d' w : R}
    (h : p ≫ q = w • (f ≫ g)) (e : (a • a' • f) ≫ (b • g) = (c • p) ≫ (d • d' • q)) :
    (a * a' * b - c * (d * d') * w) • (f ≫ g) = 0 := by
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, h] at e
  rw [sub_smul, sub_eq_zero]
  refine (congrArg (· • _) ?_).trans (e.trans (congrArg (· • _) ?_)) <;> ring

/-- Two multiples of paths with proportional composites that cancel give a scalar killing one. -/
theorem smul_eq_zero_of_sum {R : Type} [CommRing R] {ω : Rˣ} {A B B' C : DisCob R ω}
    {f : A ⟶ B} {g : B ⟶ C} {p : A ⟶ B'} {q : B' ⟶ C} {a a' b c c' d w : R}
    (h : p ≫ q = w • (f ≫ g)) (e : (a • a' • f) ≫ (b • g) + (c • c' • p) ≫ (d • q) = 0) :
    (a * a' * b + c * c' * d * w) • (f ≫ g) = 0 := by
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, h, ← add_smul] at e
  refine (congrArg (· • _) ?_).trans e
  ring

/-- The inclusion followed by a chain map commutes with the differentials. -/
theorem include_comp_comm {R : Type} [CommRing R] {ω : Rˣ} (hω : (ω : R) ^ 2 = -1)
    (φ : recordComplex R ω frame₀ ⟶ recordComplex R ω frame₁)
    (x : ∀ i j, stateObject R ω frame₀ (num₀ i) ⟶ stateObject R ω frame₁ (num₁ j))
    (hx : ∀ i j : Fin 8, 3 ≤ i.val →
      ∑ k, includeEntry i k ≫ chainEntry φ (num₀ k) (num₁ j) = x i j)
    (i l : Fin 8) (hi : 3 ≤ i.val) :
    ∑ v, x i v ≫ diff₁ v l =
      ∑ u : Fin 8, if 3 ≤ u.val then (∑ k, includeEntry i k ≫ diff₀ k u) ≫ x u l else 0 := by
  have hφ : ∀ k, ∑ v, chainEntry φ (num₀ k) (num₁ v) ≫ diff₁ v l =
      ∑ t, diff₀ k t ≫ chainEntry φ (num₀ t) (num₁ l) := fun k =>
    ((sum_numbered num₁_bijective _).trans (Finset.sum_congr rfl fun v _ =>
      congrArg (_ ≫ ·) (edgeMap₁ v l))).symm.trans
      ((chainEntry_comm φ (num₀ k) (num₁ l)).trans ((sum_numbered num₀_bijective _).trans
        (Finset.sum_congr rfl fun t _ => congrArg (· ≫ _) (edgeMap₀ k t))))
  calc ∑ v, x i v ≫ diff₁ v l
      = ∑ k, includeEntry i k ≫ ∑ v, chainEntry φ (num₀ k) (num₁ v) ≫ diff₁ v l := by
        simp only [← fun v => hx i v hi, Preadditive.sum_comp, Preadditive.comp_sum,
          Category.assoc]
        exact Finset.sum_comm
    _ = ∑ t, (∑ k, includeEntry i k ≫ diff₀ k t) ≫ chainEntry φ (num₀ t) (num₁ l) := by
        simp only [hφ, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
        exact Finset.sum_comm
    _ = ∑ t, (∑ u : Fin 8, if 3 ≤ u.val then
          (∑ k, includeEntry i k ≫ diff₀ k u) ≫ includeEntry u t else 0) ≫
            chainEntry φ (num₀ t) (num₁ l) :=
        Finset.sum_congr rfl fun t _ => congrArg (· ≫ _) (includeEntry_comm hω i t hi)
    _ = _ := by
        refine (Finset.sum_congr rfl fun t _ => Preadditive.sum_comp _ _ _).trans
          (Finset.sum_comm.trans (Finset.sum_congr rfl fun u _ => ?_))
        split_ifs with hu
        · exact ((Finset.sum_congr rfl fun t _ => Category.assoc _ _ _).trans
            (Preadditive.comp_sum _ _ _).symm).trans (congrArg (_ ≫ ·) (hx u l hu))
        · exact Finset.sum_eq_zero fun t _ => Limits.zero_comp

/-- **The map is homotopic to `moveMap`** if on the retract it has multiples of the entries of
`moveMap`, by one at the first isotopy state. -/
theorem homotopic_moveMap
    (φ : recordComplex GaussianInt gaussianI frame₀ ⟶ recordComplex GaussianInt gaussianI frame₁)
    (c : Fin 8 → Fin 8 → GaussianInt) (hc : c 4 4 = 1)
    (hslide : ∀ i j : Fin 8, 3 ≤ i.val →
      ∑ k, includeEntry i k ≫ chainEntry φ (num₀ k) (num₁ j) = c i j • moveEntry i j) :
    Nonempty (Homotopy φ (moveMap gaussianI_sq)) := by
  have hx := include_comp_comm gaussianI_sq φ (fun i j => c i j • moveEntry i j) hslide
  -- the two composites at a pair of states, restricted to the pairs at which none vanishes
  have left : ∀ (i l : Fin 8) (S : Finset (Fin 8)),
      (∀ v, v ∉ S → (support.contains (i, v) && isEdge v l) = false) →
      ∑ v, (c i v • moveEntry i v : stateObject GaussianInt gaussianI frame₀ _ ⟶ _) ≫ diff₁ v l =
        ∑ v ∈ S, (c i v • moveEntry i v) ≫ diff₁ v l := fun i l S h => by
    refine (Finset.sum_subset S.subset_univ fun v _ hv => ?_).symm
    rcases Bool.and_eq_false_iff.1 (h v hv) with h' | h'
    · rw [moveEntry_eq_zero h', smul_zero, Limits.zero_comp]
    · rw [diff₁, h', if_neg Bool.false_ne_true, Limits.comp_zero]
  have inner : ∀ i u : Fin 8, (i = 3 → isEdge 1 u = false) →
      ∑ k, includeEntry i k ≫ (diff₀ k u : stateObject GaussianInt gaussianI frame₀ _ ⟶ _) =
        diff₀ i u := fun i u h => by
    rw [Finset.sum_eq_single i (fun k _ hk => ?_) (by simp), includeEntry_self]
    · exact Category.id_comp _
    by_cases h' : i = 3 ∧ k = 1
    · obtain ⟨rfl, rfl⟩ := h'
      rw [diff₀, h rfl, if_neg Bool.false_ne_true, Limits.comp_zero]
    · rw [includeEntry_eq_zero (not_or.2 ⟨hk, h'⟩), Limits.zero_comp]
  have right : ∀ (i l : Fin 8) (S : Finset (Fin 8)), (∀ u ∈ S, 3 ≤ u.val) →
      (∀ u ∈ S, i = 3 → isEdge 1 u = false) →
      (∀ u, u ∉ S → (decide (3 ≤ u.val) && support.contains (u, l)) = false) →
      (∑ u : Fin 8, if 3 ≤ u.val then (∑ k, includeEntry i k ≫ diff₀ k u) ≫
          (c u l • moveEntry u l : stateObject GaussianInt gaussianI frame₀ _ ⟶ _) else 0) =
        ∑ u ∈ S, diff₀ i u ≫ (c u l • moveEntry u l) := fun i l S h₁ h₂ h₃ => by
    refine (Finset.sum_subset S.subset_univ fun u _ hu => ?_).symm.trans
      (Finset.sum_congr rfl fun u hu => by rw [if_pos (h₁ u hu), inner i u (h₂ u hu)])
    rcases Bool.and_eq_false_iff.1 (h₃ u hu) with h' | h'
    · exact if_neg (of_decide_eq_false h')
    · rw [moveEntry_eq_zero h', smul_zero, Limits.comp_zero, ite_self]
  have k65 : c 6 5 = 1 := by
    have e := (left 4 5 {4} (by decide +kernel)).symm.trans ((hx 4 5 (by decide)).trans
      (right 4 5 {6} (by decide) (by decide +kernel) (by decide +kernel)))
    rw [Finset.sum_singleton, Finset.sum_singleton, hc, diff₁_eq 4 5 true rfl rfl,
      diff₀_eq 4 6 false rfl rfl] at e
    have h := eq_zero_of_smul_homP_isoU (smul_eq_zero_of_paths (f := homP) (p := sad₀ iso₀ isoV₀)
      (q := homV) (a' := -1) (d' := 1) (w := 1) (square_PV.trans (one_smul _ _).symm) e)
    simp at h
    linear_combination -h
  have k56 : c 5 6 = 1 := by
    have e := (left 4 6 {4} (by decide +kernel)).symm.trans ((hx 4 6 (by decide)).trans
      (right 4 6 {5} (by decide) (by decide +kernel) (by decide +kernel)))
    rw [Finset.sum_singleton, Finset.sum_singleton, hc, diff₁_eq 4 6 false rfl rfl,
      diff₀_eq 4 5 true rfl rfl] at e
    have h := eq_zero_of_smul_homP_isoV (smul_eq_zero_of_paths (f := homP) (p := sad₀ iso₀ isoU₀)
      (q := homU) (a' := -1) (d' := -1) (w := -1)
      (by rw [square_PU gaussianI_sq, smul_neg, neg_one_smul, neg_neg]) e)
    simp at h
    linear_combination h
  have k77 : c 7 7 = 1 := by
    have e := (left 5 7 {6} (by decide +kernel)).symm.trans ((hx 5 7 (by decide)).trans
      (right 5 7 {7} (by decide) (by decide +kernel) (by decide +kernel)))
    rw [Finset.sum_singleton, Finset.sum_singleton, k56, diff₁_eq 6 7 true rfl rfl,
      diff₀_eq 5 7 true rfl rfl] at e
    have h := eq_zero_of_smul_homU gaussianI_sq (smul_eq_zero_of_paths (f := homU)
      (p := sad₀ isoU₀ isoT₀) (q := homT) (a' := -1) (d' := -1) (w := 1)
      (square_UT.trans (one_smul _ _).symm) e)
    simp at h
    linear_combination -h
  have k31 : c 3 1 = 1 := by
    have e := (left 3 5 {1} (by decide +kernel)).symm.trans ((hx 3 5 (by decide)).trans
      (right 3 5 {6} (by decide) (by decide +kernel) (by decide +kernel)))
    rw [Finset.sum_singleton, Finset.sum_singleton, k65, diff₁_eq 1 5 false rfl rfl,
      diff₀_eq 3 6 false rfl rfl] at e
    have h := eq_zero_of_smul_homC (smul_eq_zero_of_paths (f := homC)
      (p := sad₀ straight₀ isoV₀) (q := homV) (a' := 1) (d' := 1) (w := 1)
      (square_SV.trans (one_smul _ _).symm) e)
    simp at h
    linear_combination h
  have k33 : c 3 3 = 1 := by
    have e := (left 3 2 {1, 3} (by decide +kernel)).symm.trans ((hx 3 2 (by decide)).trans
      (right 3 2 ∅ (by decide) (by decide +kernel) (by decide +kernel)))
    rw [Finset.sum_pair (by decide), Finset.sum_empty, k31, diff₁_eq 1 2 false rfl rfl,
      diff₁_eq 3 2 false rfl rfl, add_comm] at e
    have h := eq_zero_of_smul_homS (smul_eq_zero_of_sum (f := homS) (p := homC)
      (a' := -1) (c' := 1) (w := 1) (square_SH.trans (one_smul _ _).symm) e)
    simp at h
    linear_combination -h
  have hval : ∀ i j : Fin 8, 3 ≤ i.val →
      ∑ k, includeEntry i k ≫ chainEntry φ (num₀ k) (num₁ j) = moveEntry i j := fun i j hi => by
    rw [hslide i j hi]
    by_cases hs : support.contains (i, j) = true
    · simp only [support, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hs
      rcases hs with h | h | h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;>
        first
          | exact absurd hi (by decide)
          | rw [k31, one_smul] | rw [k33, one_smul] | rw [hc, one_smul] | rw [k56, one_smul]
          | rw [k65, one_smul] | rw [k77, one_smul]
    · rw [moveEntry_eq_zero (Bool.eq_false_iff.2 hs), smul_zero]
  let M := moveMap (R := GaussianInt) (ω := gaussianI) gaussianI_sq
  have hM : ∀ i j : Fin 8, chainEntry M (num₀ i) (num₁ j) = moveEntry i j := fun i j =>
    (chainEntry_moveMap gaussianI_sq _ _).trans (entry_num i j)
  have hd : ∀ i j : Fin 8, 3 ≤ i.val →
      ∑ k, includeEntry i k ≫ chainEntry (φ - M) (num₀ k) (num₁ j) = 0 := fun i j hi => by
    simp only [chainEntry_sub, Preadditive.comp_sub, Finset.sum_sub_distrib, hM,
      include_comp_move, hval i j hi, sub_self]
  have h4 : ∀ i j : Fin 8, 4 ≤ i.val → chainEntry (φ - M) (num₀ i) (num₁ j) = 0 := fun i j hi => by
    have h := hd i j (by omega)
    rw [Finset.sum_eq_single i (fun k _ hk => by
      rw [includeEntry_eq_zero (not_or.2 ⟨hk, fun e => by
        rw [e.1] at hi; exact absurd hi (by decide)⟩), Limits.zero_comp]) (by simp),
      includeEntry_self, Category.id_comp] at h
    exact h
  obtain ⟨K⟩ := nullHomotopic_of_retract (φ - M) h4 fun j => by
    have h := hd 3 j le_rfl
    rw [Fintype.sum_eq_add (3 : Fin 8) 1 (by decide) (fun k hk => by
      rw [includeEntry_eq_zero (not_or.2 ⟨hk.1, fun e => hk.2 e.2⟩), Limits.zero_comp]),
      includeEntry_self, Category.id_comp] at h
    refine (eq_neg_of_add_eq_zero_left h).trans ?_
    have flip : ∀ {A B C : DisCob GaussianInt gaussianI} (f : A ⟶ B) (x : B ⟶ C),
        -(((gaussianI : GaussianInt) • f) ≫ x) =
          ((gaussianI⁻¹ : GaussianIntˣ) : GaussianInt) • (f ≫ x) := fun f x => by
      rw [Linear.smul_comp, ← neg_smul]
      exact congrArg (· • _) (by decide +kernel)
    exact flip incl _
  exact ⟨Homotopy.equivSubZero.symm K⟩

end ClarkMorrisonWalker.CyclicClosure

end
