/-
The part of a surgery mapping cone outside a window of labels is acyclic.
-/
import Canon.Lemmas.FloerAnalysis.ALG.LabelledSum
import Canon.Lemmas.FloerAnalysis.ALG.RegionStable
import Canon.Lemmas.FloerAnalysis.ALG.Truncation
import Canon.Lemmas.FloerAnalysis.ALG.TwoPart
import Canon.Lemmas.KnotFloer.SurgeryFormula.ConeBasics

/-!
# The tails of the surgery mapping cone

Let the labels `s n` be at least every Alexander grading and positive for `n ≥ N`, and at most
every Alexander grading and negative for `n < M`.  Outside the window of the `A⁺` with labels in
`[M, N)` and the `B⁺` with labels in `[M + step, N)` the maps `v` (above) and `h` (below) are
quasi-isomorphisms, and the other map lowers a bound on the Maslov grading; so that part is
acyclic (`exists_tail_boundary`) and the homology of the cone is that of the window
(`nonempty_cone_homology_equiv_window`).
-/

namespace FloerAnalysis.ConeTails

open HeegaardFloer KnotFloer Finsupp CubeComplex
open KnotFloer.SurgeryFormula (coneDifferential_inclA coneDifferential_inclB
  coneDifferential_coneDifferential)

variable {G : Type*} {C : KnotComplex G} {hC : HasFlipEquivalence C} {s : ℤ → ℤ} {step M N : ℤ}

/-- The labels outside the window. -/
abbrev Tail (M N : ℤ) : Type := {n : ℤ // n < M ∨ N ≤ n}

/-- The label of the copy of `B⁺` matched with the tail label `n`: `n` above the window and
`n + step` below it. -/
def mate (step : ℤ) (n : Tail M N) : ℤ :=
  if n.1 < M then n.1 + step else n.1

/-- The label of the other copy of `B⁺` that the tail label `n` maps to. -/
def other (step : ℤ) (n : Tail M N) : ℤ :=
  if n.1 < M then n.1 else n.1 + step

/-- The generators of the copies of `A⁺` in the tails. -/
abbrev TailA (C : KnotComplex G) (s : ℤ → ℤ) (M N : ℤ) : Type _ :=
  Σ n : Tail M N, regionBasis C.alexander (aRegion (s n.1))

/-- The generators of the copies of `B⁺` matched with the tail labels. -/
abbrev TailB (C : KnotComplex G) (M N : ℤ) : Type _ :=
  Σ _ : Tail M N, regionBasis C.alexander bRegion

/-- The place of a tail generator of `A⁺` in the cone. -/
def placeA (p : TailA C s M N) : ConeBasis C s :=
  Sum.inl ⟨p.1.1, p.2⟩

/-- The place of a tail generator of `B⁺` in the cone. -/
def placeB (step : ℤ) (q : TailB C M N) : ConeBasis C s :=
  Sum.inr (mate step q.1, q.2)

/-- The tail part of the cone. -/
def tailSet (C : KnotComplex G) (s : ℤ → ℤ) (step M N : ℤ) : Set (ConeBasis C s) :=
  Set.range (placeA (M := M) (N := N)) ∪ Set.range (placeB (M := M) (N := N) step)

/-- The mates of distinct tail labels are distinct. -/
theorem mate_injective (h₁ : M + step ≤ N) :
    Function.Injective (mate (M := M) (N := N) step) := by
  intro a b hab
  apply Subtype.ext
  have ha := a.2
  have hb := b.2
  simp only [mate] at hab
  split_ifs at hab <;> omega

/-- Tail generators of `A⁺` have distinct places. -/
theorem placeA_injective : Function.Injective (placeA (C := C) (s := s) (M := M) (N := N)) := by
  rintro ⟨⟨n, hn⟩, x⟩ ⟨⟨m, hm⟩, y⟩ h
  obtain ⟨rfl, hxy⟩ := Sigma.mk.inj_iff.1 (Sum.inl_injective h)
  exact Sigma.ext rfl hxy

/-- Tail generators of `B⁺` have distinct places. -/
theorem placeB_injective (h₁ : M + step ≤ N) :
    Function.Injective (placeB (C := C) (s := s) (M := M) (N := N) step) := by
  rintro ⟨n, x⟩ ⟨m, y⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Sum.inr_injective h)
  obtain rfl := mate_injective h₁ h1
  exact Sigma.ext rfl (heq_of_eq h2)

/-- A linear map homogeneous of degree zero keeps a strict bound on the grading. -/
theorem mem_supported_lt_of_isHomogeneous {P Q : Type*} {d : P → ℤ} {d' : Q → ℤ}
    {f : (P →₀ ZMod 2) →ₗ[ZMod 2] (Q →₀ ZMod 2)} (hf : IsHomogeneous d d' 0 f) {r : ℤ}
    {v : P →₀ ZMod 2} (hv : v ∈ supported (ZMod 2) (ZMod 2) {p | d p < r}) :
    f v ∈ supported (ZMod 2) (ZMod 2) {q | d' q < r} := by
  have hle : supported (ZMod 2) (ZMod 2) {p | d p < r} ≤
      (supported (ZMod 2) (ZMod 2) {q | d' q < r}).comap f := by
    rw [supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨p, hp, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, mem_supported]
    intro q hq
    have := hf p q hq
    simp only [Set.mem_ofPred_eq] at hp ⊢
    omega
  exact hle hv

/-- Above the Alexander gradings `vₛ` is bijective on homology, with the bound of the grading. -/
theorem verticalMap_bounded {s : ℤ} (h : ∀ x, C.alexander x ≤ s) :
    (∀ u, (aComplex C s).differential u = 0 →
      (verticalMap C s).1 u ∈ LinearMap.range (bComplex C).differential →
        u ∈ LinearMap.range (aComplex C s).differential) ∧
    ∀ r, ∀ b ∈ supported (ZMod 2) (ZMod 2) {q | (bComplex C).grading q < r},
      (bComplex C).differential b = 0 →
        ∃ a ∈ supported (ZMod 2) (ZMod 2) {p | (aComplex C s).grading p < r},
          (aComplex C s).differential a = 0 ∧
            (verticalMap C s).1 a - b ∈ LinearMap.range (bComplex C).differential := by
  set L : (aComplex C s).Chain ≃ₗ[ZMod 2] (bComplex C).Chain :=
    Finsupp.domLCongr (Equiv.setCongr (RegionStable.regionBasis_aRegion_eq_of_le h)) with hL
  have hL' : (verticalMap C s).1 = L.toLinearMap := RegionStable.verticalMap_eq h
  have hc : ∀ u, L ((aComplex C s).differential u) = (bComplex C).differential (L u) := fun u => by
    have h1 := LinearMap.congr_fun (verticalMap C s).2.1 u
    rw [hL'] at h1
    exact h1
  refine ⟨fun u _ ⟨b, hb⟩ => ⟨L.symm b, L.injective ?_⟩, fun r b hb hdb => ?_⟩
  · rw [hc, L.apply_symm_apply, hb, hL']
    rfl
  refine ⟨L.symm b, ?_, L.injective ?_, ?_⟩
  · rw [mem_supported'] at hb ⊢
    intro p hp
    have hval : L.symm b p = b (Equiv.setCongr
        (RegionStable.regionBasis_aRegion_eq_of_le h) p) := by
      simp [hL]
    rw [hval]
    exact hb _ hp
  · rw [hc, L.apply_symm_apply, hdb, map_zero]
  · rw [hL', LinearEquiv.coe_coe, L.apply_symm_apply, sub_self]
    exact zero_mem _

/-- Below the Alexander gradings `hₛ` is bijective on homology, with the shifted bound. -/
theorem horizontalMap_bounded {s : ℤ} (h : ∀ x, s ≤ C.alexander x) :
    (∀ u, (aComplex C s).differential u = 0 →
      (horizontalMap C s hC).1 u ∈ LinearMap.range (bComplex C).differential →
        u ∈ LinearMap.range (aComplex C s).differential) ∧
    ∀ r, ∀ b ∈ supported (ZMod 2) (ZMod 2) {q | (bComplex C).grading q < r},
      (bComplex C).differential b = 0 →
        ∃ a ∈ supported (ZMod 2) (ZMod 2) {p | (aComplex C s).grading p - 2 * s < r},
          (aComplex C s).differential a = 0 ∧
            (horizontalMap C s hC).1 a - b ∈ LinearMap.range (bComplex C).differential := by
  set L : (aComplex C s).Chain ≃ₗ[ZMod 2] (bComplex' C).Chain :=
    Finsupp.domLCongr (RegionStable.shiftEquiv h) with hL
  have hL' : projection (infinityShift G s) _ _ = L.toLinearMap :=
    RegionStable.shift_projection_eq h
  have happ : ∀ u, (horizontalMap C s hC).1 u = (flipEquivalence C hC).1 (L u) := fun u => by
    change (flipEquivalence C hC).1 (projection (infinityShift G s) _ _ u) = _
    rw [hL']
    rfl
  have hc : ∀ u, L ((aComplex C s).differential u) = (bComplex' C).differential (L u) := fun u => by
    have h1 := LinearMap.congr_fun (isGradedChainMap_projection_shift C s).1 u
    rw [hL'] at h1
    exact h1
  obtain ⟨he, e', he', ⟨H, -, -, hH⟩, ⟨H', -, -, hH'⟩⟩ := (flipEquivalence C hC).2.1
  refine ⟨fun u hu ⟨b, hb⟩ => ?_, fun r b hb hdb => ?_⟩
  · have h1 := LinearMap.congr_fun hH' (L u)
    have h2 := LinearMap.congr_fun he'.1 b
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, ← hc, hu,
      map_zero, zero_add] at h1
    simp only [LinearMap.comp_apply] at h2
    rw [hb, happ] at h2
    refine ⟨L.symm (H' (L u) + e' b), L.injective ?_⟩
    rw [hc, L.apply_symm_apply, map_add]
    linear_combination (norm := module)
      -h1 - h2 + ZModModule.add_self (e' ((flipEquivalence C hC).1 (L u)))
  · have hb' := mem_supported_lt_of_isHomogeneous he'.2.2 hb
    refine ⟨L.symm (e' b), ?_, L.injective ?_, ⟨H b, ?_⟩⟩
    · rw [mem_supported'] at hb' ⊢
      intro p hp
      have hval : L.symm (e' b) p = e' b (RegionStable.shiftEquiv h p) := by simp [hL]
      rw [hval]
      refine hb' _ fun hlt => hp ?_
      have hcoe : ((RegionStable.shiftEquiv h p : regionBasis C.alexander bRegion') : G × ℤ) =
          (p.1.1, p.1.2 - s) := rfl
      simp only [Set.mem_ofPred_eq, infinityGrading, hcoe] at hlt ⊢
      omega
    · rw [hc, L.apply_symm_apply, map_zero]
      have h2 := LinearMap.congr_fun he'.1 b
      simp only [LinearMap.comp_apply, hdb, map_zero] at h2
      exact h2.symm
    · have h1 := LinearMap.congr_fun hH b
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hdb,
        map_zero, zero_add] at h1
      rw [happ, L.apply_symm_apply, ← h1, ZModModule.sub_eq_add]

variable (C hC s step M N) in
/-- The matched map of a tail label: `v` above the window, `h` below. -/
noncomputable def matched (n : Tail M N) :
    (aComplex C (s n.1)).Chain →ₗ[ZMod 2] (bComplex C).Chain :=
  if n.1 < M then (horizontalMap C (s n.1) hC).1 else (verticalMap C (s n.1)).1

variable (C hC s step M N) in
/-- The other map of a tail label. -/
noncomputable def unmatched (n : Tail M N) :
    (aComplex C (s n.1)).Chain →ₗ[ZMod 2] (bComplex C).Chain :=
  if n.1 < M then (verticalMap C (s n.1)).1 else (horizontalMap C (s n.1) hC).1

/-- Both maps of a label are chain maps. -/
theorem matched_comm (n : Tail M N) (u : (aComplex C (s n.1)).Chain) :
    matched C hC s M N n ((aComplex C (s n.1)).differential u) =
        (bComplex C).differential (matched C hC s M N n u) ∧
      unmatched C hC s M N n ((aComplex C (s n.1)).differential u) =
        (bComplex C).differential (unmatched C hC s M N n u) := by
  have hv := LinearMap.congr_fun (verticalMap C (s n.1)).2.1 u
  have hh := LinearMap.congr_fun (horizontalMap C (s n.1) hC).2.1 u
  unfold matched unmatched
  split_ifs
  · exact ⟨hh, hv⟩
  · exact ⟨hv, hh⟩

/-- The differential on a tail copy of `A⁺`, by the two maps of its label. -/
theorem coneDifferential_inclA_tail (n : Tail M N) (u : (aComplex C (s n.1)).Chain) :
    coneDifferential C hC s step (coneInclA C s n.1 u) =
      coneInclA C s n.1 ((aComplex C (s n.1)).differential u) +
        coneInclB C s (mate step n) (matched C hC s M N n u) +
        coneInclB C s (other step n) (unmatched C hC s M N n u) := by
  rw [coneDifferential_inclA]
  unfold matched unmatched mate other
  split_ifs
  · abel
  · rfl

/-- The sum of the differentials of the tail copies of `A⁺`. -/
noncomputable abbrev tailDA (C : KnotComplex G) (s : ℤ → ℤ) (M N : ℤ) :
    (TailA C s M N →₀ ZMod 2) →ₗ[ZMod 2] (TailA C s M N →₀ ZMod 2) :=
  LabelledSum.sum fun n : Tail M N => (aComplex C (s n.1)).differential

/-- The sum of the differentials of the matched copies of `B⁺`. -/
noncomputable abbrev tailDB (C : KnotComplex G) (M N : ℤ) :
    (TailB C M N →₀ ZMod 2) →ₗ[ZMod 2] (TailB C M N →₀ ZMod 2) :=
  LabelledSum.sum fun _ : Tail M N => (bComplex C).differential

/-- The part of a chain of the cone on the matched copies of `B⁺`. -/
noncomputable def readB (C : KnotComplex G) (s : ℤ → ℤ) (h₁ : M + step ≤ N) :
    (ConeBasis C s →₀ ZMod 2) →ₗ[ZMod 2] (TailB C M N →₀ ZMod 2) :=
  lcomapDomain (placeB (s := s) step) (placeB_injective h₁)

/-- The value of that part. -/
theorem readB_apply (h₁ : M + step ≤ N) (z : ConeBasis C s →₀ ZMod 2) (q : TailB C M N) :
    readB C s h₁ z q = z (placeB step q) :=
  rfl

/-- The tail part of a copy of `B⁺` in the cone. -/
theorem comapB_inclB (h₁ : M + step ≤ N) (m : ℤ) (w : (bComplex C).Chain) :
    (∃ j : Tail M N, mate step j = m ∧
        readB C s h₁ (coneInclB C s m w) =
          LabelledSum.incl (fun _ : Tail M N => regionBasis C.alexander bRegion) j w) ∨
      ((∀ j : Tail M N, mate step j ≠ m) ∧
        readB C s h₁
          (coneInclB C s m w) = 0) := by
  by_cases hm : ∃ j : Tail M N, mate step j = m
  · obtain ⟨j, hj⟩ := hm
    refine Or.inl ⟨j, hj, Finsupp.ext fun ⟨i, x⟩ => ?_⟩
    by_cases hij : i = j
    · subst hij
      rw [LabelledSum.incl_apply]
      change coneInclB C s m w (placeB step ⟨i, x⟩) = _
      rw [placeB, hj]
      exact Finsupp.mapDomain_apply (f := fun p => (Sum.inr (m, p) : ConeBasis C s))
        (fun a b h => (Prod.mk.inj (Sum.inr_injective h)).2) w x
    · rw [LabelledSum.incl_apply_of_ne hij]
      refine Finsupp.mapDomain_of_notMem_range (f := fun p => (Sum.inr (m, p) : ConeBasis C s))
        w _ ?_
      rintro ⟨y, hy⟩
      exact hij (mate_injective h₁ ((Prod.mk.inj (Sum.inr_injective hy)).1.symm.trans hj.symm))
  · refine Or.inr ⟨fun j hj => hm ⟨j, hj⟩, Finsupp.ext fun ⟨i, x⟩ => ?_⟩
    refine Finsupp.mapDomain_of_notMem_range (f := fun p => (Sum.inr (m, p) : ConeBasis C s))
      w _ ?_
    rintro ⟨y, hy⟩
    exact hm ⟨i, (Prod.mk.inj (Sum.inr_injective hy)).1.symm⟩

/-- Taking the tail part commutes with the differential of a copy of `B⁺`. -/
theorem tailDB_comapB (h₁ : M + step ≤ N) (m : ℤ) (w : (bComplex C).Chain) :
    tailDB C M N (readB C s h₁
        (coneInclB C s m w)) =
      readB C s h₁
        (coneInclB C s m ((bComplex C).differential w)) := by
  rcases comapB_inclB (s := s) (M := M) h₁ m w with ⟨j, hj, hw⟩ | ⟨hj, hw⟩
  · rcases comapB_inclB (s := s) (M := M) h₁ m ((bComplex C).differential w) with
      ⟨i, hi, hw'⟩ | ⟨hi, -⟩
    · obtain rfl := mate_injective h₁ (hi.trans hj.symm)
      rw [hw, hw', LabelledSum.sum_incl]
    · exact absurd hj (hi j)
  · rcases comapB_inclB (s := s) (M := M) h₁ m ((bComplex C).differential w) with
      ⟨i, hi, -⟩ | ⟨-, hw'⟩
    · exact absurd hi (hj i)
    · rw [hw, hw', map_zero]

/-- The tail part of a map from tail copies of `A⁺` into copies of `B⁺`. -/
noncomputable def push (h₁ : M + step ≤ N) (τ : Tail M N → ℤ)
    (ψ : ∀ n : Tail M N, (aComplex C (s n.1)).Chain →ₗ[ZMod 2] (bComplex C).Chain) :
    (TailA C s M N →₀ ZMod 2) →ₗ[ZMod 2] (TailB C M N →₀ ZMod 2) :=
  linearCombination (ZMod 2) fun p =>
    readB C s h₁
      (coneInclB C s (τ p.1) (ψ p.1 (single p.2 1)))

/-- The pushed map on an included copy. -/
theorem push_incl (h₁ : M + step ≤ N) (τ : Tail M N → ℤ)
    (ψ : ∀ n : Tail M N, (aComplex C (s n.1)).Chain →ₗ[ZMod 2] (bComplex C).Chain)
    (n : Tail M N) (u : (aComplex C (s n.1)).Chain) :
    push h₁ τ ψ (LabelledSum.incl (fun n : Tail M N => regionBasis C.alexander
        (aRegion (s n.1))) n u) =
      readB C s h₁
        (coneInclB C s (τ n) (ψ n u)) := by
  suffices h : push h₁ τ ψ ∘ₗ LabelledSum.incl (fun n : Tail M N => regionBasis C.alexander
        (aRegion (s n.1))) n =
      readB C s h₁ ∘ₗ coneInclB C s (τ n) ∘ₗ ψ n
    from LinearMap.congr_fun h u
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp [push, LabelledSum.incl]

/-- A pushed family of chain maps is a chain map. -/
theorem push_comm (h₁ : M + step ≤ N) (τ : Tail M N → ℤ)
    (ψ : ∀ n : Tail M N, (aComplex C (s n.1)).Chain →ₗ[ZMod 2] (bComplex C).Chain)
    (hψ : ∀ n u, ψ n ((aComplex C (s n.1)).differential u) = (bComplex C).differential (ψ n u))
    (v : TailA C s M N →₀ ZMod 2) :
    push h₁ τ ψ (tailDA C s M N v) = tailDB C M N (push h₁ τ ψ v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p c =>
    obtain ⟨n, x⟩ := p
    rw [show single (⟨n, x⟩ : TailA C s M N) c = LabelledSum.incl
      (fun n : Tail M N => regionBasis C.alexander (aRegion (s n.1))) n (single x c) from
        (Finsupp.mapDomain_single).symm, LabelledSum.sum_incl, push_incl, push_incl,
      tailDB_comapB, hψ]

/-- The pushed matched maps are their sum. -/
theorem push_mate (h₁ : M + step ≤ N) :
    push h₁ (mate step) (matched C hC s M N) = LabelledSum.sum (matched C hC s M N) := by
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  obtain ⟨n, x⟩ := p
  simp only [push, LabelledSum.sum, LinearMap.comp_apply, lsingle_apply,
    linearCombination_single, one_smul]
  rcases comapB_inclB (s := s) h₁ (mate step n) (matched C hC s M N n (single x 1)) with
    ⟨j, hj, hw⟩ | ⟨hj, -⟩
  · obtain rfl := mate_injective h₁ hj
    exact hw
  · exact absurd rfl (hj n)

/-- **The tails are acyclic.**  If `z` is supported in the tails and `d z` vanishes on them, then
`z` agrees on the tails with `d w` for some `w` supported in the tails. -/
theorem exists_tail_boundary (h₁ : M + step ≤ N)
    (hup : ∀ n, N ≤ n → (∀ x, C.alexander x ≤ s n) ∧ 1 ≤ s n)
    (hdown : ∀ n, n < M → (∀ x, s n ≤ C.alexander x) ∧ s n ≤ -1)
    {z : ConeBasis C s →₀ ZMod 2} (hz : ∀ b ∉ tailSet C s step M N, z b = 0)
    (hdz : ∀ b ∈ tailSet C s step M N, coneDifferential C hC s step z b = 0) :
    ∃ w : ConeBasis C s →₀ ZMod 2, (∀ b ∉ tailSet C s step M N, w b = 0) ∧
      ∀ b ∈ tailSet C s step M N, coneDifferential C hC s step w b = z b := by
  classical
  have : Finite G := C.finite_generator
  obtain ⟨g₀, hg₀⟩ := (Set.finite_range fun x =>
    min (C.maslov x) (C.maslov x - 2 * C.alexander x)).bddBelow
  let wA : TailA C s M N → ℤ := fun p =>
    infinityGrading C.maslov p.2.1 - if p.1.1 < M then 2 * s p.1.1 else 0
  let F : ℕ → Submodule (ZMod 2) (TailB C M N →₀ ZMod 2) := fun k =>
    supported (ZMod 2) (ZMod 2) {q | infinityGrading C.maslov q.2.1 < g₀ + k}
  let K : ℕ → Submodule (ZMod 2) (TailA C s M N →₀ ZMod 2) := fun k =>
    supported (ZMod 2) (ZMod 2) {p | wA p < g₀ + k}
  have floorB : ∀ q : TailB C M N, g₀ ≤ infinityGrading C.maslov q.2.1 := by
    rintro ⟨n, ⟨⟨x, i⟩, hx⟩⟩
    have h := hg₀ ⟨x, rfl⟩
    simp only [regionBasis, bRegion, Set.mem_ofPred_eq] at hx
    simp only [infinityGrading] at h ⊢
    omega
  have floorA : ∀ p : TailA C s M N, g₀ ≤ wA p := by
    rintro ⟨⟨n, hn⟩, ⟨⟨x, i⟩, hx⟩⟩
    have h := hg₀ ⟨x, rfl⟩
    simp only [regionBasis, aRegion, Set.mem_ofPred_eq, le_max_iff] at hx
    simp only [wA, infinityGrading] at h ⊢
    split_ifs with hl
    · have := (hdown n hl).1 x
      omega
    · have := (hup n (hn.resolve_left hl)).1 x
      omega
  have hD0 := fun v => push_mate (hC := hC) (s := s) h₁ ▸ push_comm (s := s) h₁ (mate step)
    (matched C hC s M N) (fun n u => (matched_comm n u).1) v
  have hD1 := push_comm (s := s) h₁ (other step) (unmatched C hC s M N)
    fun n u => (matched_comm n u).2
  set D0 := LabelledSum.sum (matched C hC s M N) with hD0def
  set D1 := push h₁ (other step) (unmatched C hC s M N) with hD1def
  have hlow : ∀ k, ∀ a ∈ K (k + 1), D1 a ∈ F k := by
    intro k
    suffices hle : K (k + 1) ≤ (F k).comap D1 from fun a ha => hle ha
    simp only [K]
    rw [supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨⟨n, x⟩, hx, rfl⟩
    simp only [Set.mem_ofPred_eq, wA, Nat.cast_add, Nat.cast_one] at hx
    simp only [SetLike.mem_coe, Submodule.mem_comap, F, hD1def, push, linearCombination_single,
      one_smul]
    rcases comapB_inclB (s := s) h₁ (other step n) (unmatched C hC s M N n (single x 1)) with
      ⟨j, -, hw⟩ | ⟨-, hw⟩
    swap
    · rw [hw]; exact zero_mem _
    rw [hw]
    refine LabelledSum.incl_mem_supported ?_
    rw [mem_supported]
    intro q hq
    simp only [Set.mem_ofPred_eq]
    unfold unmatched at hq
    split_ifs at hq hx with hl
    · have hd := (verticalMap C (s n.1)).2.2.2 x q hq
      have := (hdown n.1 hl).2
      change infinityGrading C.maslov q.1 = infinityGrading C.maslov x.1 + 0 at hd
      omega
    · have hd := (horizontalMap C (s n.1) hC).2.2.2 x q hq
      have := (hup n.1 (n.2.resolve_left hl)).2
      change infinityGrading C.maslov q.1 = infinityGrading C.maslov x.1 + -(2 * s n.1) at hd
      omega
  have hinj : ∀ a, tailDA C s M N a = 0 → D0 a ∈ LinearMap.range (tailDB C M N) →
      a ∈ LinearMap.range (tailDA C s M N) := fun a ha him =>
    LabelledSum.mem_range_of_sum (φ := matched C hC s M N) (fun n u hu h => by
      unfold matched at h
      split_ifs at h with hl
      · exact (horizontalMap_bounded (hdown n.1 hl).1).1 u hu h
      · exact (verticalMap_bounded (hup n.1 (n.2.resolve_left hl)).1).1 u hu h) ha him
  have hsurj : ∀ k, ∀ b ∈ F k, tailDB C M N b = 0 →
      ∃ a ∈ K k, tailDA C s M N a = 0 ∧ D0 a - b ∈ LinearMap.range (tailDB C M N) :=
    fun k b hb hdb =>
    LabelledSum.exists_cycle_of_sum (φ := matched C hC s M N) (fun n u hu hdu => by
      by_cases hl : n.1 < M
      · obtain ⟨a, ha, hda, hr⟩ := (horizontalMap_bounded (hC := hC) (hdown n.1 hl).1).2 _ u hu hdu
        refine ⟨a, ?_, hda, by rwa [matched, if_pos hl]⟩
        exact (mem_supported' _ _).2 fun p hp => (mem_supported' _ _).1 ha p fun h => hp (by
          simpa [wA, hl] using h)
      · obtain ⟨a, ha, hda, hr⟩ :=
          (verticalMap_bounded (hup n.1 (n.2.resolve_left hl)).1).2 _ u hu hdu
        refine ⟨a, ?_, hda, by rwa [matched, if_neg hl]⟩
        exact (mem_supported' _ _).2 fun p hp => (mem_supported' _ _).1 ha p fun h => hp (by
          simpa [wA, hl] using h)) hb hdb
  have hex : ∀ {P : Type _} (w : P → ℤ) (v : P →₀ ZMod 2),
      ∃ k : ℕ, v ∈ supported (ZMod 2) (ZMod 2) {p | w p < g₀ + k} := by
    intro P w v
    obtain ⟨r, hr⟩ := (v.support.image w).exists_le
    refine ⟨(r - g₀ + 1).toNat, (mem_supported _ _).2 fun p hp => ?_⟩
    have := hr _ (Finset.mem_image_of_mem w hp)
    simp only [Set.mem_ofPred_eq]
    omega
  have hK0 : K 0 = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    refine Finsupp.ext fun p => (mem_supported' _ _).1 hv p ?_
    simp only [Set.mem_ofPred_eq, Nat.cast_zero, add_zero, not_lt]
    exact floorA p
  have hF0 : F 0 = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    refine Finsupp.ext fun p => (mem_supported' _ _).1 hv p ?_
    simp only [Set.mem_ofPred_eq, Nat.cast_zero, add_zero, not_lt]
    exact floorB p
  -- the differential of a tail chain, read on the tails
  let cA : (ConeBasis C s →₀ ZMod 2) →ₗ[ZMod 2] (TailA C s M N →₀ ZMod 2) :=
    lcomapDomain (placeA (s := s)) placeA_injective
  let cB : (ConeBasis C s →₀ ZMod 2) →ₗ[ZMod 2] (TailB C M N →₀ ZMod 2) :=
    readB C s h₁
  let iA : (TailA C s M N →₀ ZMod 2) →ₗ[ZMod 2] (ConeBasis C s →₀ ZMod 2) :=
    lmapDomain (ZMod 2) (ZMod 2) (placeA (s := s))
  let iB : (TailB C M N →₀ ZMod 2) →ₗ[ZMod 2] (ConeBasis C s →₀ ZMod 2) :=
    lmapDomain (ZMod 2) (ZMod 2) (placeB (s := s) step)
  have cA_inclB : ∀ m w, cA (coneInclB C s m w) = 0 := fun m w => Finsupp.ext fun p =>
    Finsupp.mapDomain_of_notMem_range (f := fun q => (Sum.inr (m, q) : ConeBasis C s)) w _
      (by rintro ⟨y, hy⟩; exact Sum.inr_ne_inl hy)
  have cB_inclA : ∀ m w, cB (coneInclA C s m w) = 0 := fun m w => Finsupp.ext fun p =>
    Finsupp.mapDomain_of_notMem_range (f := fun q => (Sum.inl ⟨m, q⟩ : ConeBasis C s)) w _
      (by rintro ⟨y, hy⟩; exact Sum.inl_ne_inr hy)
  have cA_inclA : ∀ (n : Tail M N) u, cA (coneInclA C s n.1 u) = LabelledSum.incl
      (fun n : Tail M N => regionBasis C.alexander (aRegion (s n.1))) n u := by
    intro n u
    refine Finsupp.ext fun ⟨i, x⟩ => ?_
    by_cases hin : i = n
    · subst hin
      exact (Finsupp.mapDomain_apply (f := fun q => (Sum.inl ⟨i.1, q⟩ : ConeBasis C s))
        (fun a b h => eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inl_injective h)).2) u x).trans
        (LabelledSum.incl_apply (α := fun n : Tail M N => regionBasis C.alexander (aRegion (s n.1)))
          i u x).symm
    · rw [LabelledSum.incl_apply_of_ne hin]
      exact Finsupp.mapDomain_of_notMem_range
        (f := fun q => (Sum.inl ⟨n.1, q⟩ : ConeBasis C s)) u _ (by
          rintro ⟨y, hy⟩
          exact hin (Subtype.ext (Sigma.mk.inj_iff.1 (Sum.inl_injective hy)).1.symm))
  have key : ∀ a b, cA (coneDifferential C hC s step (iA a + iB b)) = tailDA C s M N a ∧
      cB (coneDifferential C hC s step (iA a + iB b)) = D0 a + D1 a + tailDB C M N b := by
    intro a b
    suffices h : cA ∘ₗ coneDifferential C hC s step ∘ₗ iA = tailDA C s M N ∧
        cB ∘ₗ coneDifferential C hC s step ∘ₗ iA = D0 + D1 ∧
        cA ∘ₗ coneDifferential C hC s step ∘ₗ iB = 0 ∧
        cB ∘ₗ coneDifferential C hC s step ∘ₗ iB = tailDB C M N by
      obtain ⟨x1, x2, x3, x4⟩ := h
      have e1 := LinearMap.congr_fun x1 a
      have e2 := LinearMap.congr_fun x2 a
      have e3 := LinearMap.congr_fun x3 b
      have e4 := LinearMap.congr_fun x4 b
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.zero_apply] at e1 e2 e3 e4
      exact ⟨by rw [map_add, map_add, e1, e3, add_zero], by rw [map_add, map_add, e2, e4]⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_ <;>
      obtain ⟨n, x⟩ := p
    · change cA (coneDifferential C hC s step (iA (single ⟨n, x⟩ 1))) = _
      rw [show iA (single ⟨n, x⟩ 1) = coneInclA C s n.1 (single x 1) by
        simp [iA, placeA, coneInclA], coneDifferential_inclA_tail, map_add, map_add, cA_inclA,
        cA_inclB, cA_inclB, add_zero, add_zero]
      simp [LabelledSum.sum]
    · change cB (coneDifferential C hC s step (iA (single ⟨n, x⟩ 1))) = _
      rw [show iA (single ⟨n, x⟩ 1) = coneInclA C s n.1 (single x 1) by
        simp [iA, placeA, coneInclA], coneDifferential_inclA_tail, map_add, map_add, cB_inclA,
        zero_add, hD1def, hD0def, ← push_mate h₁]
      simp [push, cB]
    · change cA (coneDifferential C hC s step (iB (single ⟨n, x⟩ 1))) = _
      rw [show iB (single ⟨n, x⟩ 1) = coneInclB C s (mate step n) (single x 1) by
        simp [iB, placeB, coneInclB], coneDifferential_inclB, cA_inclB]
      rfl
    · change cB (coneDifferential C hC s step (iB (single ⟨n, x⟩ 1))) = _
      rw [show iB (single ⟨n, x⟩ 1) = coneInclB C s (mate step n) (single x 1) by
        simp [iB, placeB, coneInclB], coneDifferential_inclB]
      rcases comapB_inclB (s := s) h₁ (mate step n) ((bComplex C).differential (single x 1)) with
        ⟨j, hj, hw⟩ | ⟨hj, -⟩
      · obtain rfl := mate_injective h₁ hj
        simp only [cB]
        rw [hw]
        simp [LabelledSum.sum]
      · exact absurd rfl (hj n)
  have hAoff : ∀ a q, iA a (placeB (s := s) (M := M) (N := N) step q) = 0 := fun a q =>
    Finsupp.mapDomain_of_notMem_range (f := placeA) a _ (by
      rintro ⟨y, hy⟩; exact Sum.inl_ne_inr hy)
  have hBoff : ∀ b p, iB b (placeA (s := s) (M := M) (N := N) p) = 0 := fun b p =>
    Finsupp.mapDomain_of_notMem_range (f := placeB step) b _ (by
      rintro ⟨y, hy⟩; exact Sum.inr_ne_inl hy)
  have hrec : z = iA (cA z) + iB (cB z) := by
    refine Finsupp.ext fun x => ?_
    rw [Finsupp.add_apply]
    by_cases hx : x ∈ tailSet C s step M N
    · rcases hx with ⟨p, rfl⟩ | ⟨q, rfl⟩
      · rw [hBoff, add_zero]
        exact (Finsupp.mapDomain_apply (f := placeA) placeA_injective (cA z) p).symm
      · rw [hAoff, zero_add]
        exact (Finsupp.mapDomain_apply (f := placeB step) (placeB_injective h₁) (cB z) q).symm
    · rw [hz x hx, show iA (cA z) x = 0 from Finsupp.mapDomain_of_notMem_range (f := placeA)
        _ _ fun h => hx (Or.inl h), show iB (cB z) x = 0 from
        Finsupp.mapDomain_of_notMem_range (f := placeB step) _ _ fun h => hx (Or.inr h), add_zero]
  obtain ⟨hza, hzb⟩ := key (cA z) (cB z)
  rw [← hrec, show cA (coneDifferential C hC s step z) = 0 from
    Finsupp.ext fun p => hdz _ (Or.inl ⟨p, rfl⟩)] at hza
  rw [← hrec, show cB (coneDifferential C hC s step z) = 0 from
    Finsupp.ext fun q => hdz _ (Or.inr ⟨q, rfl⟩)] at hzb
  obtain ⟨a₁, ha₁⟩ := Truncation.injective_of_dominant (D₀ := D0) (D₁ := D1) (F := F) (G := K)
    hD1 hD0 hK0 (fun a => hex _ a) hlow hinj hsurj hza.symm ⟨cB z, by
      linear_combination (norm := module) -hzb - ZModModule.add_self (D0 (cA z) + D1 (cA z))⟩
  have hb' : tailDB C M N (cB z - (D0 a₁ + D1 a₁)) = 0 := by
    rw [map_sub, map_add, ← hD0, ← hD1, ha₁]
    linear_combination (norm := module) -hzb - ZModModule.add_self (D0 (cA z) + D1 (cA z))
  obtain ⟨a₂, ha₂, e₂, he₂⟩ := Truncation.surjective_of_dominant (D₀ := D0) (D₁ := D1) (F := F)
    (G := K) hD1 hF0 (fun b => hex _ b) hlow hsurj hb'
  obtain ⟨hwa, hwb⟩ := key (a₁ + a₂) e₂
  refine ⟨iA (a₁ + a₂) + iB e₂, fun x hx => ?_, fun x hx => ?_⟩
  · rw [Finsupp.add_apply, show iA (a₁ + a₂) x = 0 from Finsupp.mapDomain_of_notMem_range
      (f := placeA) _ _ fun h => hx (Or.inl h), show iB e₂ x = 0 from
      Finsupp.mapDomain_of_notMem_range (f := placeB step) _ _ fun h => hx (Or.inr h), add_zero]
  · rcases hx with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · refine (DFunLike.congr_fun hwa p).trans ?_
      rw [map_add, ha₁, ha₂, add_zero]
      rfl
    · refine (DFunLike.congr_fun hwb q).trans ?_
      rw [he₂, map_add, map_add]
      rw [show D0 a₁ + D0 a₂ + (D1 a₁ + D1 a₂) + (cB z - (D0 a₁ + D1 a₁) - (D0 a₂ + D1 a₂)) =
        cB z by abel]
      rfl

/-- The window: the copies of `A⁺` with labels in `[M, N)` and of `B⁺` with labels in
`[M + step, N)`. -/
def window (C : KnotComplex G) (s : ℤ → ℤ) (step M N : ℤ) : Set (ConeBasis C s) :=
  {b | match b with
    | Sum.inl p => M ≤ p.1 ∧ p.1 < N
    | Sum.inr q => M + step ≤ q.1 ∧ q.1 < N}

/-- The tails are the complement of the window. -/
theorem mem_tailSet_iff (hMN : M ≤ N) (b : ConeBasis C s) :
    b ∈ tailSet C s step M N ↔ b ∉ window C s step M N := by
  rcases b with ⟨n, x⟩ | ⟨n, x⟩
  · constructor
    · rintro (⟨⟨⟨m, hm⟩, y⟩, h⟩ | ⟨q, h⟩)
      · obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 (Sum.inl_injective h)
        exact fun hw => by
          have hw' : M ≤ m ∧ m < N := hw
          omega
      · exact absurd h Sum.inr_ne_inl
    · intro hw
      have hw' : ¬ (M ≤ n ∧ n < N) := hw
      exact Or.inl ⟨⟨⟨n, by omega⟩, x⟩, rfl⟩
  · constructor
    · rintro (⟨p, h⟩ | ⟨⟨⟨m, hm⟩, y⟩, h⟩)
      · exact absurd h Sum.inl_ne_inr
      · obtain ⟨h', -⟩ := Prod.mk.inj (Sum.inr_injective h)
        intro hw
        have hw' : M + step ≤ n ∧ n < N := hw
        simp only [mate] at h'
        split_ifs at h' <;> omega
    · intro hw
      have hw' : ¬ (M + step ≤ n ∧ n < N) := hw
      by_cases hn : n < M + step
      · exact Or.inr ⟨⟨⟨n - step, by omega⟩, x⟩, by
          simp [placeB, mate, show n - step < M by omega]⟩
      · exact Or.inr ⟨⟨⟨n, by omega⟩, x⟩, by
          simp [placeB, mate, show ¬ n < M by omega]⟩

/-- An arrow of the cone from `A⁺` with label `n` ends in label `n`, or in `n + step` among the
copies of `B⁺`; one from `B⁺` stays in its copy. -/
theorem coneDifferential_support {x y : ConeBasis C s}
    (h : coneDifferential C hC s step (single x 1) y ≠ 0) :
    (∀ n p, x = Sum.inl ⟨n, p⟩ → (∃ q, y = Sum.inl ⟨n, q⟩) ∨ (∃ q, y = Sum.inr (n, q)) ∨
        ∃ q, y = Sum.inr (n + step, q)) ∧
      ∀ n p, x = Sum.inr (n, p) → ∃ q, y = Sum.inr (n, q) := by
  constructor <;> intro n p hx <;> subst hx
  · by_contra hne
    push Not at hne
    rw [show (single (Sum.inl ⟨n, p⟩) 1 : ConeBasis C s →₀ ZMod 2) =
      coneInclA C s n (single p 1) by simp [coneInclA], coneDifferential_inclA,
      Finsupp.add_apply, Finsupp.add_apply] at h
    refine h ?_
    rw [coneInclA, coneInclB, coneInclB, lmapDomain_apply, lmapDomain_apply, lmapDomain_apply,
      Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨q, hq⟩; exact hne.1 q hq.symm),
      Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨q, hq⟩; exact hne.2.1 q hq.symm),
      Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨q, hq⟩; exact hne.2.2 q hq.symm),
      add_zero, add_zero]
  · by_contra hne
    push Not at hne
    rw [show (single (Sum.inr (n, p)) 1 : ConeBasis C s →₀ ZMod 2) =
      coneInclB C s n (single p 1) by simp [coneInclB], coneDifferential_inclB] at h
    refine h ?_
    rw [coneInclB, lmapDomain_apply,
      Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨q, hq⟩; exact hne q hq.symm)]

/-- **Truncation of the surgery cone.**  The homology of the cone is that of the window. -/
theorem nonempty_cone_homology_equiv_window (h₁ : M + step ≤ N) (hMN : M ≤ N)
    (hup : ∀ n, N ≤ n → (∀ x, C.alexander x ≤ s n) ∧ 1 ≤ s n)
    (hdown : ∀ n, n < M → (∀ x, s n ≤ C.alexander x) ∧ s n ≤ -1) :
    Nonempty (differentialHomology (coneDifferential C hC s step) ≃ₗ[ZMod 2]
      differentialHomology (part id (coneDifferential C hC s step) (window C s step M N))) := by
  have hT := mem_tailSet_iff (C := C) (s := s) (step := step) hMN
  have closed : ∀ (S : Set (ConeBasis C s)),
      (∀ x ∈ S, ∀ y, coneDifferential C hC s step (single x 1) y ≠ 0 → y ∈ S) →
      ∀ z : ConeBasis C s →₀ ZMod 2, (∀ x ∉ S, z x = 0) →
        ∀ y ∉ S, coneDifferential C hC s step z y = 0 := by
    intro S hS z hz y hy
    have hle : supported (ZMod 2) (ZMod 2) S ≤
        (supported (ZMod 2) (ZMod 2) S).comap (coneDifferential C hC s step) := by
      conv_lhs => rw [supported_eq_span_single]
      rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, mem_supported']
      exact fun y hy => by_contra fun h => hy (hS x hx y h)
    exact (mem_supported' (ZMod 2) _).1 (hle ((mem_supported' (ZMod 2) _).2 hz)) y hy
  rcases le_total 0 step with hs | hs
  · -- the tails span a subcomplex
    have hcl : ∀ x ∈ (window C s step M N)ᶜ, ∀ y,
        coneDifferential C hC s step (single x 1) y ≠ 0 → y ∈ (window C s step M N)ᶜ := by
      intro x hx y hxy hy
      obtain ⟨hA, hB⟩ := coneDifferential_support hxy
      rcases x with ⟨n, p⟩ | ⟨n, p⟩
      · have hx' : ¬ (M ≤ n ∧ n < N) := hx
        rcases hA n p rfl with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩
        · exact hx' hy
        · have hy' : M + step ≤ n ∧ n < N := hy
          omega
        · have hy' : M + step ≤ n + step ∧ n + step < N := hy
          omega
      · obtain ⟨q, rfl⟩ := hB n p rfl
        exact hx hy
    have hinv : ∀ z : ConeBasis C s →₀ ZMod 2, (∀ x ∈ window C s step M N, z x = 0) →
        ∀ x ∈ window C s step M N, coneDifferential C hC s step z x = 0 := fun z hz x hx =>
      closed _ hcl z (fun y hy => hz y (not_not.1 hy)) x (not_not.2 hx)
    refine nonempty_homology_equiv_of_quotient
      (LinearMap.ext (coneDifferential_coneDifferential C hC s step)) hinv fun z hz hdz => ?_
    obtain ⟨w, hw0, hw⟩ := exists_tail_boundary (hC := hC) h₁ hup hdown (z := z)
      (fun b hb => hz b (not_not.1 fun h => hb ((hT b).2 h)))
      (fun b _ => by rw [hdz]; rfl)
    have hw0' : ∀ x ∈ window C s step M N, w x = 0 := fun x hx =>
      hw0 x fun h => (hT x).1 h hx
    refine ⟨w, hw0', Finsupp.ext fun b => ?_⟩
    by_cases hb : b ∈ window C s step M N
    · rw [hz b hb, hinv w hw0' b hb]
    · exact hw b ((hT b).2 hb)
  · -- the window spans a subcomplex
    have hcl : ∀ x ∈ window C s step M N, ∀ y,
        coneDifferential C hC s step (single x 1) y ≠ 0 → y ∈ window C s step M N := by
      intro x hx y hxy
      obtain ⟨hA, hB⟩ := coneDifferential_support hxy
      rcases x with ⟨n, p⟩ | ⟨n, p⟩
      · have hx' : M ≤ n ∧ n < N := hx
        rcases hA n p rfl with ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨q, rfl⟩
        · exact hx
        · exact (show M + step ≤ n ∧ n < N by omega)
        · exact (show M + step ≤ n + step ∧ n + step < N by omega)
      · obtain ⟨q, rfl⟩ := hB n p rfl
        exact hx
    refine nonempty_homology_equiv_of_subcomplex
      (LinearMap.ext (coneDifferential_coneDifferential C hC s step)) (closed _ hcl)
      fun z hz hdz => ?_
    obtain ⟨w, -, hw⟩ := exists_tail_boundary (hC := hC) h₁ hup hdown (z := z)
      (fun b hb => hz b (not_not.1 fun h => hb ((hT b).2 h)))
      (fun b hb => hdz b ((hT b).1 hb))
    exact ⟨w, fun x hx => hw x ((hT x).2 hx)⟩

end FloerAnalysis.ConeTails
