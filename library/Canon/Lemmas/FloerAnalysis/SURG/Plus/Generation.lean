/-
Matrices that flip one band modulo a nilpotent element generate from a top.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.ProductZero

/-!
# Generation by flips

Modulo a nilpotent element let matrices raise a height of the generators of a sector and send,
for every generator but the top, one of lower height to exactly that generator.  Then the top
generates the sector.

## Main results

* `FloerAnalysis.Surgery.Plus.generates_of_flips`: the generation.
* `FloerAnalysis.Surgery.Plus.eq_top_of_flips_of_dvd`: from a vector that is one at the top.
-/

open Set Function Submodule
open scoped Matrix

noncomputable section

namespace FloerAnalysis.Surgery.Plus

variable {R : Type*} [CommRing R] {G : Type*} [Fintype G] [DecidableEq G] {ι : Type*}

/-- **Flips generate a sector.** -/
theorem generates_of_flips {E : ι → Matrix G G R} {U : R} (hU : IsNilpotent U) {X : Set G}
    (D : G → ℕ) {top : G} (htop : top ∈ X) (hclosed : ∀ i, ∀ x ∈ X, ∀ y ∉ X, E i x y = 0)
    (hraise : ∀ i, ∀ y ∈ X, ∀ x, D x ≤ D y → U ∣ E i y x)
    (hflip : ∀ x ∈ X, x ≠ top → ∃ i, ∃ y ∈ X, D x = D y + 1 ∧
      ∀ x', U ∣ E i y x' - if x' = x then 1 else 0) :
    Generates E {top} X := by
  classical
  intro p hp hinv z hz
  -- vectors on the sector and their extensions by zero
  set e : X → (X → R) := fun x => Pi.single x 1 with he
  set π : (X → R) →ₗ[R] G → R := ExtendByZero.linearMap R (Subtype.val : X → G) with hπ
  have hπ' : ∀ v x, π v x = if h : x ∈ X then v ⟨x, h⟩ else 0 := fun v x => by
    split_ifs with h
    · exact Subtype.val_injective.extend_apply _ _ ⟨x, h⟩
    · exact Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => h (ha ▸ a.2)
  have hsingle : ∀ x : X, π (e x) = Pi.single x.1 1 := fun x => funext fun g => by
    rw [hπ']
    by_cases hg : g = x.1
    · subst hg
      simp [e]
    · rw [Pi.single_eq_of_ne hg]
      split_ifs with h
      · exact Pi.single_eq_of_ne (fun h' => hg (congrArg Subtype.val h')) _
      · rfl
  set E' : ι → Module.End R (X → R) := fun i =>
    ((E i).submatrix Subtype.val Subtype.val : Matrix X X R).vecMulLinear
  have hE' : ∀ i v, π (E' i v) = π v ᵥ* E i := fun i v => funext fun g => by
    have hsum : (π v ᵥ* E i) g = ∑ y : X, v y * E i y.1 g := by
      rw [Matrix.vecMul, dotProduct]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun x => x ∈ X))
        fun x _ hx => by
          rw [hπ', dif_neg fun h => hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩), zero_mul],
        ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
      exact Finset.sum_congr rfl fun y _ => by rw [hπ', dif_pos y.2]
    rw [hsum, hπ']
    split_ifs with h
    · rfl
    · exact (Finset.sum_eq_zero fun y _ => by rw [hclosed i y.1 y.2 g h, mul_zero]).symm
  have hspan : span R (Set.range e) = ⊤ := by
    refine eq_top_iff'.2 fun v => ?_
    rw [show v = ∑ x, v x • e x by ext x; simp [e, Finset.sum_apply, Pi.single_apply]]
    exact sum_mem fun x _ => smul_mem _ _ (subset_span ⟨x, rfl⟩)
  have hE : ∀ i (y : X), E' i (e y) = ∑ x : X, E i y.1 x.1 • e x := fun i y => funext fun x => by
    simp [E', e, Finset.sum_apply, Pi.single_apply]
  have hp' : p.comap π = ⊤ := by
    refine eq_top_of_flips hU hspan (fun x : X => D x.1)
      (bound := Finset.univ.sup fun x : X => D x.1)
      (fun x => Finset.le_sup (f := fun x : X => D x.1) (Finset.mem_univ x)) ⟨top, htop⟩
      (E := E') (fun x hx => ?_) (fun i y => ?_) (v₀ := e ⟨top, htop⟩)
      (by rw [mem_comap, hsingle]; exact hp _ rfl) (by simp)
      fun i v hv => by rw [mem_comap, hE']; exact hinv i _ hv
    · obtain ⟨i, y, hy, hD, hdiv⟩ := hflip x.1 x.2 fun h => hx (Subtype.ext h)
      choose r hr using hdiv
      refine ⟨i, ⟨y, hy⟩, fun g => r g.1, hD, ?_⟩
      funext g
      simp only [hE, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e]
      rw [Finset.sum_eq_single g (fun b _ hb => by rw [Pi.single_eq_of_ne hb.symm, mul_zero])
        (fun h => absurd (Finset.mem_univ g) h), Pi.single_eq_same, mul_one, ← hr g.1]
      by_cases hg : g = x
      · subst hg
        simp
      · rw [Pi.single_eq_of_ne hg, if_neg fun h => hg (Subtype.ext h)]
        simp
    · rw [hE]
      refine sum_mem fun x _ => ?_
      by_cases hx : D x.1 ≤ D y.1
      · obtain ⟨r, hr⟩ := hraise i y.1 y.2 x.1 hx
        refine mem_sup_right ⟨r • e x, ?_⟩
        rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, hr]
      · exact mem_sup_left (smul_mem _ _ (subset_span ⟨x, not_le.1 hx, rfl⟩))
  have := hsingle ⟨z, hz⟩ ▸ (mem_comap.1 (hp' ▸ mem_top : e ⟨z, hz⟩ ∈ p.comap π))
  exact this

/-- **Flips generate from a vector that is one at the top.**  When all the generators but the top
are above it, a vector that is one there modulo the nilpotent element generates everything. -/
theorem eq_top_of_flips_of_dvd {E : ι → Matrix G G R} {U : R} (hU : IsNilpotent U) (D : G → ℕ)
    {top : G} (htop : D top = 0) (hmin : ∀ x, D x = 0 → x = top)
    (hraise : ∀ i y x, D x ≤ D y → U ∣ E i y x)
    (hflip : ∀ x, x ≠ top → ∃ i y, D x = D y + 1 ∧
      ∀ x', U ∣ E i y x' - if x' = x then 1 else 0)
    {p : Submodule R (G → R)} {v : G → R} (hv : v ∈ p) (hlead : U ∣ v top - 1)
    (hinv : ∀ i, ∀ z ∈ p, z ᵥ* E i ∈ p) : p = ⊤ := by
  classical
  set e : G → G → R := fun x => Pi.single x 1 with he
  have hsum : ∀ z : G → R, z = ∑ x, z x • e x := fun z => funext fun g => by
    simp [e, Finset.sum_apply, Pi.single_apply]
  have hrow : ∀ i y, e y ᵥ* E i = E i y := fun i y => Matrix.single_one_vecMul ..
  refine eq_top_of_flips hU (e := e) (E := fun i => (E i).vecMulLinear)
    (eq_top_iff'.2 fun z => hsum z ▸ sum_mem fun x _ => smul_mem _ _ (subset_span ⟨x, rfl⟩)) D
    (fun x => Finset.le_sup (Finset.mem_univ x)) top (fun x hx => ?_) (fun i y => ?_) hv ?_ hinv
  · obtain ⟨i, y, hD, hdiv⟩ := hflip x hx
    choose r hr using hdiv
    refine ⟨i, y, r, hD, funext fun g => ?_⟩
    rw [Matrix.vecMulLinear_apply, hrow, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hr]
    simp [e, Pi.single_apply]
  · rw [Matrix.vecMulLinear_apply, hrow, hsum (E i y)]
    refine sum_mem fun x _ => ?_
    by_cases hx : D x ≤ D y
    · obtain ⟨r, hr⟩ := hraise i y x hx
      refine mem_sup_right ⟨r • e x, ?_⟩
      rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, hr]
    · exact mem_sup_left (smul_mem _ _ (subset_span ⟨x, not_le.1 hx, rfl⟩))
  · rw [hsum (v - e top)]
    refine sum_mem fun x _ => ?_
    by_cases hx : x = top
    · subst hx
      obtain ⟨r, hr⟩ := hlead
      refine mem_sup_right ⟨r • e x, ?_⟩
      rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, ← hr]
      simp [e]
    · refine mem_sup_left (smul_mem _ _ (subset_span ⟨x, ?_, rfl⟩))
      rw [mem_ofPred_eq, htop]
      exact Nat.pos_of_ne_zero fun h => hx (hmin x h)

end FloerAnalysis.Surgery.Plus
