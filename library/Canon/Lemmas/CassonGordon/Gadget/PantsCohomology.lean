/-
The cohomology of degree one of the pants centre at its ends.
-/
import Canon.Lemmas.CassonGordon.Gadget.PantsArm
import Canon.Lemmas.CassonGordon.Gadget.PantsRotation
import Canon.Lemmas.Duality.MayerVietorisDuality
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The classes of the centre at its ends

Classes given on the parts round two ends extend over the centre: the cocycle is zero on the slit
plane of the third end and jumps by locally constant functions on the other two segments.  Round an
end of monodromy prime to `n` the part is connected, so it carries at most one class.  Hence the
classes at the three ends are, up to the restrictions of classes of the centre, at most one line,
which the roots of unity fix.

## Main results

* `CassonGordon.PantsCentre.exists_closed_extension`: extension from two ends.
* `CassonGordon.PantsCentre.exists_combination_near`: at most one class round such an end.
* `CassonGordon.PantsCentre.exists_extension`: at most one class at the ends is left.
* `CassonGordon.PantsArm.iUnion_smul_map_region`: the ends are the translates of the arms.
-/

open Set Function Topology AlgebraicTopology Module

noncomputable section

namespace CassonGordon

namespace PantsCentre

variable {n : ℕ} {a b : ℤ}

/-- The three parts round the ends. -/
def ends : Set (PantsCentre n a b) := ⋃ e, near e

theorem isOpen_ends : IsOpen (ends (n := n) (a := a) (b := b)) := isOpen_iUnion isOpen_near

theorem mapsTo_smul_ends (g : rootsOfUnity n ℂ) :
    MapsTo (g • ·) (ends (n := n) (a := a) (b := b)) ends := fun p hp => by
  obtain ⟨e, he⟩ := mem_iUnion.1 hp
  exact mem_iUnion.2 ⟨e, smul_mem_near he⟩

/-- Exactness round each end is exactness at the ends. -/
theorem mem_coboundariesOn_ends {φ : singularCochain (PantsCentre n a b) ℚ 1}
    (hφ : φ ∈ cocyclesOn ends 1) (h : ∀ e, φ ∈ coboundariesOn (near e) 1) :
    φ ∈ coboundariesOn ends 1 :=
  mem_coboundariesOn_succ.2 (exists_primitive_iUnion isOpen_near disjoint_near hφ fun e =>
    mem_coboundariesOn_succ.1 (h e))

variable [NeZero n]

/-- Primitives round an end on the slit plane of a second and on the strip of the third. -/
theorem exists_primitives_near {e e' f : PantsEnd} (h : e' ≠ e) (hf : f ≠ e)
    {φ : singularCochain (PantsCentre n a b) ℚ 1} (hφ : φ ∈ cocyclesOn (near e) 1) :
    ∃ u v : singularCochain (PantsCentre n a b) ℚ 0,
      IsVanishingOn (φ - singularCoboundary ℚ _ ℚ 0 u) (x ⁻¹' (e'.slit ∩ e.disc)) ∧
      IsVanishingOn (φ - singularCoboundary ℚ _ ℚ 0 v) (x ⁻¹' (f.strip ∩ e.disc)) ∧
      IsVanishingOn (singularCoboundary ℚ _ ℚ 0 (v - u))
        (x ⁻¹' (e'.slit ∩ e.disc) ∩ x ⁻¹' (f.strip ∩ e.disc)) := by
  have := PantsEnd.contractibleSpace_slit_inter_disc h
  have := PantsEnd.contractibleSpace_strip_inter_disc hf
  obtain ⟨u, hu⟩ := exists_primitive_over (e'.isOpen_slit.inter e.isOpen_disc)
    (fun z hz => ⟨hz.2.1, hz.2.2.1⟩) ((mem_cocyclesOn.1 hφ).mono fun p hp => hp.2)
  obtain ⟨v, hv⟩ := exists_primitive_over (f.isOpen_strip.inter e.isOpen_disc)
    (fun z hz => ⟨hz.2.1, hz.2.2.1⟩) ((mem_cocyclesOn.1 hφ).mono fun p hp => hp.2)
  refine ⟨u, v, hu, hv, fun σ hσ => ?_⟩
  have h1 := hu σ fun t => (hσ t).1
  have h2 := hv σ fun t => (hσ t).2
  rw [map_sub]
  simp only [Pi.sub_apply] at h1 h2 ⊢
  linarith

/-- A locally constant function on the middle of the strip with given values round the end. -/
theorem exists_jump {e e' f : PantsEnd} (hf : f ≠ e) (hf' : f ≠ e')
    {w : singularCochain (PantsCentre n a b) ℚ 0}
    (hw : IsVanishingOn (singularCoboundary ℚ _ ℚ 0 w)
      (x ⁻¹' (e'.slit ∩ e.disc) ∩ x ⁻¹' (f.strip ∩ e.disc))) :
    ∃ h : singularCochain (PantsCentre n a b) ℚ 0,
      IsVanishingOn (singularCoboundary ℚ _ ℚ 0 h) (x ⁻¹' (e'.slit ∩ f.strip)) ∧
      IsVanishingOn (h - w) (x ⁻¹' (e'.slit ∩ e.disc) ∩ x ⁻¹' (f.strip ∩ e.disc)) := by
  have hho : ∀ i, IsOpen (half i ∩ f.strip) := fun i => (isOpen_half i).inter f.isOpen_strip
  have hex : ∀ i : Fin 2, ∃ h : singularCochain (PantsCentre n a b) ℚ 0,
      IsVanishingOn (singularCoboundary ℚ _ ℚ 0 h) (x ⁻¹' (half i ∩ f.strip)) ∧
      IsVanishingOn (h - w) (x ⁻¹' ((half i ∩ f.strip) ∩ e.disc)) := fun i => by
    have : ContractibleSpace ↥(half i ∩ f.strip) := contractibleSpace_half_inter_strip i _
    have := PantsEnd.contractibleSpace_half_inter_strip_inter_disc hf i
    refine exists_extension_zero (hho i) ((hho i).inter e.isOpen_disc) (fun z hz => half_ne hz.1)
      inter_subset_left (hw.mono ?_)
    rintro p ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨by fin_cases i; exacts [Or.inl (Or.inl h1), Or.inl (Or.inr h1)], h3⟩, h2, h3⟩
  choose H hH hHw using hex
  have hd : Disjoint (x (n := n) (a := a) (b := b) ⁻¹' (half 0 ∩ f.strip))
      (x ⁻¹' (half 1 ∩ f.strip)) :=
    ((disjoint_half (by decide : (0 : Fin 2) ≠ 1)).mono inter_subset_left
      inter_subset_left).preimage x
  obtain ⟨h, hh, h0, h1⟩ := exists_closed_union (R := ℚ) ((hho 0).preimage continuous_x)
    ((hho 1).preimage continuous_x) (hH 0) (hH 1)
    (fun σ hσ => absurd (hσ (stdSimplex.vertex 0)).2
      (Set.disjoint_left.1 hd (hσ (stdSimplex.vertex 0)).1))
  refine ⟨h, hh.mono ?_, isVanishingOn_zero_iff.2 fun p hp => ?_⟩
  · rw [PantsEnd.slit_inter_strip hf', preimage_union]
  · obtain ⟨⟨hps, hpd⟩, hpf, -⟩ := hp
    have hp' : p.x ∈ (half 0 ∩ f.strip) ∪ (half 1 ∩ f.strip) :=
      PantsEnd.slit_inter_strip hf' ▸ ⟨hps, hpf⟩
    rcases hp' with hp' | hp'
    · have e1 := isVanishingOn_zero_iff.1 h0 p hp'
      have e2 := isVanishingOn_zero_iff.1 (hHw 0) p ⟨hp', hpd⟩
      simp only [Pi.sub_apply] at e1 e2 ⊢
      linarith
    · have e1 := isVanishingOn_zero_iff.1 h1 p hp'
      have e2 := isVanishingOn_zero_iff.1 (hHw 1) p ⟨hp', hpd⟩
      simp only [Pi.sub_apply] at e1 e2 ⊢
      linarith

omit [NeZero n] in
/-- Primitives round an end of a cocycle which is zero on the slit plane and jumps on the strip. -/
theorem sub_mem_coboundariesOn_of_jump {e e' f : PantsEnd} (h : e' ≠ e) (hf : f ≠ e) (hf' : f ≠ e')
    {δ η : singularCochain (PantsCentre n a b) ℚ 1} (hδ : δ ∈ cocyclesOn (near e) 1)
    (hη : η ∈ cocyclesOn univ 1) (hη0 : IsVanishingOn η (x ⁻¹' e'.slit))
    {u v j : singularCochain (PantsCentre n a b) ℚ 0}
    (hu : IsVanishingOn (δ - singularCoboundary ℚ _ ℚ 0 u) (x ⁻¹' (e'.slit ∩ e.disc)))
    (hv : IsVanishingOn (δ - singularCoboundary ℚ _ ℚ 0 v) (x ⁻¹' (f.strip ∩ e.disc)))
    (hj : IsVanishingOn (η - singularCoboundary ℚ _ ℚ 0 j) (x ⁻¹' f.strip))
    (hjw : IsVanishingOn (j - (v - u))
      (x ⁻¹' (e'.slit ∩ e.disc) ∩ x ⁻¹' (f.strip ∩ e.disc))) :
    δ - η ∈ coboundariesOn (near e) 1 := by
  have hcover : x (n := n) (a := a) (b := b) ⁻¹' (e'.slit ∩ e.disc) ∪
      x ⁻¹' (f.strip ∩ e.disc) = near e := by
    rw [← preimage_union, ← union_inter_distrib_right,
      inter_eq_right.2 (PantsEnd.disc_subset h hf hf'), near]
  obtain ⟨c, hc, -, -⟩ := exists_primitive_union (R := ℚ)
    ((e'.isOpen_slit.inter e.isOpen_disc).preimage continuous_x)
    ((f.isOpen_strip.inter e.isOpen_disc).preimage continuous_x)
    (φ := δ - η) (a := u) (b := v - j)
    (by
      rw [hcover, map_sub]
      exact (mem_cocyclesOn.1 hδ).sub ((mem_cocyclesOn.1 hη).mono (subset_univ _)))
    (by rw [sub_right_comm]; exact hu.sub (hη0.mono fun p hp => hp.1))
    (by
      have h2 := hv.sub (hj.mono fun p hp => hp.1)
      rw [map_sub]
      convert h2 using 1
      abel)
    (by convert hjw using 1; abel)
  exact mem_coboundariesOn_succ.2 ⟨c, hcover ▸ hc⟩

/-- **Classes round two ends extend over the centre.** -/
theorem exists_closed_extension (e' : PantsEnd) {δ : singularCochain (PantsCentre n a b) ℚ 1}
    (hδ : δ ∈ cocyclesOn ends 1) :
    ∃ η ∈ cocyclesOn (univ : Set (PantsCentre n a b)) 1,
      ∀ e, e ≠ e' → δ - η ∈ coboundariesOn (near e) 1 := by
  obtain ⟨e₁, e₂, h₁, h₂, h₁₂, hall⟩ : ∃ e₁ e₂ : PantsEnd, e' ≠ e₁ ∧ e' ≠ e₂ ∧ e₁ ≠ e₂ ∧
      ∀ e, e ≠ e' → e = e₁ ∨ e = e₂ := by
    cases e'
    exacts [⟨.one, .infty, by decide, by decide, by decide, by decide⟩,
      ⟨.zero, .infty, by decide, by decide, by decide, by decide⟩,
      ⟨.zero, .one, by decide, by decide, by decide, by decide⟩]
  have hmem : ∀ e, δ ∈ cocyclesOn (near e) 1 := fun e =>
    cocyclesOn_anti (subset_iUnion (near (n := n) (a := a) (b := b)) e) 1 hδ
  obtain ⟨u₁, v₁, hu₁, hv₁, hw₁⟩ := exists_primitives_near h₁ h₁₂.symm (hmem e₁)
  obtain ⟨u₂, v₂, hu₂, hv₂, hw₂⟩ := exists_primitives_near h₂ h₁₂ (hmem e₂)
  obtain ⟨j₁, hj₁, hjw₁⟩ := exists_jump h₁₂.symm h₂.symm hw₁
  obtain ⟨j₂, hj₂, hjw₂⟩ := exists_jump h₁₂ h₁.symm hw₂
  have hP : IsOpen (x (n := n) (a := a) (b := b) ⁻¹' e'.slit) :=
    e'.isOpen_slit.preimage continuous_x
  have hQ : ∀ e : PantsEnd, IsOpen (x (n := n) (a := a) (b := b) ⁻¹' e.strip) := fun e =>
    e.isOpen_strip.preimage continuous_x
  have hsq : ∀ (j : singularCochain (PantsCentre n a b) ℚ 0) (S : Set (PantsCentre n a b)),
      IsVanishingOn (singularCoboundary ℚ _ ℚ 1 (singularCoboundary ℚ _ ℚ 0 j)) S := fun j S => by
    rw [singularCoboundary_sq_apply]
    exact isVanishingOn_zero _ _
  obtain ⟨η₁, hη₁, hη₁P, hη₁Q⟩ := exists_closed_union (R := ℚ) hP (hQ e₂) (a := 0)
    (b := singularCoboundary ℚ _ ℚ 0 j₁) (by rw [map_zero]; exact isVanishingOn_zero _ _)
    (hsq j₁ _) (by simpa using (isVanishingOn_zero _ _).sub (hj₁.mono (by rw [preimage_inter])))
  obtain ⟨η, hη, hηA, hηB⟩ := exists_closed_union (R := ℚ) (hP.union (hQ e₂)) (hQ e₁)
    (a := η₁) (b := singularCoboundary ℚ _ ℚ 0 j₂) hη₁ (hsq j₂ _) (by
      have hsub : (x (n := n) (a := a) (b := b) ⁻¹' e'.slit ∪ x ⁻¹' e₂.strip) ∩
          x ⁻¹' e₁.strip ⊆ x ⁻¹' (e'.slit ∩ e₁.strip) := fun p hp =>
        ⟨hp.1.resolve_right fun hp' =>
          Set.disjoint_left.1 (PantsEnd.disjoint_strip h₁₂) hp.2 hp', hp.2⟩
      have h0 : IsVanishingOn η₁ (x ⁻¹' e'.slit) := by simpa using hη₁P
      exact ((h0.mono fun p hp => hp.1).sub hj₂).mono hsub)
  have hcover : x (n := n) (a := a) (b := b) ⁻¹' e'.slit ∪ x ⁻¹' e₂.strip ∪ x ⁻¹' e₁.strip =
      univ := eq_univ_of_forall fun p => by
    rcases eq_or_ne p.x.im 0 with him | him
    · obtain ⟨i, hi⟩ := PantsEnd.exists_mem_strip p.x_ne_zero p.x_ne_one him
      rcases eq_or_ne i e' with rfl | hie
      · exact Or.inl (Or.inl (PantsEnd.mem_slit_iff.2 (Or.inr hi)))
      · rcases hall i hie with rfl | rfl
        exacts [Or.inr hi, Or.inl (Or.inr hi)]
    · exact Or.inl (Or.inl (PantsEnd.mem_slit_iff.2 (Or.inl him)))
  rw [hcover] at hη
  have hη' : η ∈ cocyclesOn univ 1 := mem_cocyclesOn.2 hη
  have hη0 : IsVanishingOn η (x ⁻¹' e'.slit) := by
    simpa using (hηA.mono subset_union_left).add hη₁P
  refine ⟨η, hη', fun e he => ?_⟩
  rcases hall e he with rfl | rfl
  · refine sub_mem_coboundariesOn_of_jump h₁ h₁₂.symm h₂.symm (hmem _) hη' hη0 hu₁ hv₁ ?_ hjw₁
    simpa using (hηA.mono subset_union_right).add hη₁Q
  · exact sub_mem_coboundariesOn_of_jump h₂ h₁₂ h₁.symm (hmem _) hη' hη0 hu₂ hv₂ hηB hjw₂

/-- **Round an end of monodromy prime to `n` there is at most one class.** -/
theorem exists_combination_near {e : PantsEnd} (he : IsUnit (e.order a b : ZMod n))
    {φ₁ φ₂ : singularCochain (PantsCentre n a b) ℚ 1} (h₁ : φ₁ ∈ cocyclesOn (near e) 1)
    (h₂ : φ₂ ∈ cocyclesOn (near e) 1) :
    ∃ r₁ r₂ : ℚ, (r₁ ≠ 0 ∨ r₂ ≠ 0) ∧ r₁ • φ₁ + r₂ • φ₂ ∈ coboundariesOn (near e) 1 := by
  obtain ⟨e', f, h, hf, hf'⟩ : ∃ e' f : PantsEnd, e' ≠ e ∧ f ≠ e ∧ f ≠ e' := by
    cases e
    exacts [⟨.one, .infty, by decide, by decide, by decide⟩,
      ⟨.zero, .infty, by decide, by decide, by decide⟩,
      ⟨.zero, .one, by decide, by decide, by decide⟩]
  have := PantsEnd.contractibleSpace_slit_inter_disc h
  have := PantsEnd.contractibleSpace_strip_inter_disc hf
  have := PantsEnd.contractibleSpace_half_inter_strip_inter_disc hf
  set P : Set ℂ := e'.slit ∩ e.disc
  set Q : Set ℂ := f.strip ∩ e.disc
  let E : Fin 2 → Set ℂ := fun i => (half i ∩ f.strip) ∩ e.disc
  have hP0 : ∀ z ∈ P, z ≠ 0 ∧ z ≠ 1 := fun z hz => ⟨hz.2.1, hz.2.2.1⟩
  have hQ0 : ∀ z ∈ Q, z ≠ 0 ∧ z ≠ 1 := fun z hz => ⟨hz.2.1, hz.2.2.1⟩
  have hPo : IsOpen P := e'.isOpen_slit.inter e.isOpen_disc
  have hQo : IsOpen Q := f.isOpen_strip.inter e.isOpen_disc
  have hEo : ∀ i, IsOpen (E i) := fun i =>
    ((isOpen_half i).inter f.isOpen_strip).inter e.isOpen_disc
  have hEP : ∀ i, E i ⊆ P := fun i z hz =>
    ⟨by fin_cases i; exacts [Or.inl (Or.inl hz.1.1), Or.inl (Or.inr hz.1.1)], hz.2⟩
  have hEQ : ∀ i, E i ⊆ Q := fun i z hz => ⟨hz.1.2, hz.2⟩
  have hcover : x (n := n) (a := a) (b := b) ⁻¹' P ∪ x ⁻¹' Q = near e := by
    rw [← preimage_union, ← union_inter_distrib_right,
      inter_eq_right.2 (PantsEnd.disc_subset h hf hf'), near]
  obtain ⟨s, hsc, hs⟩ := exists_root (n := n) a b hPo hP0
  obtain ⟨t, htc, ht⟩ := exists_root (n := n) a b hQo hQ0
  have hne : ∀ i, ∃ z, z ∈ E i := fun i => nonempty_subtype.1 inferInstance
  choose z hz using hne
  let pt : Fin 2 × rootsOfUnity n ℂ → PantsCentre n a b := fun q =>
    sheetPoint hQ0 ht q.2 (hEQ q.1 (hz q.1))
  let ev : Fin 2 × rootsOfUnity n ℂ → singularCochain (PantsCentre n a b) ℚ 0 →ₗ[ℚ] ℚ := fun q =>
    LinearMap.proj (R := ℚ) (φ := fun _ => ℚ) (SingularSimplex.vertexAt (pt q))
  let Φ : ((rootsOfUnity n ℂ → ℚ) × (rootsOfUnity n ℂ → ℚ)) →ₗ[ℚ]
      (Fin 2 × rootsOfUnity n ℂ → ℚ) := LinearMap.pi fun q =>
    (ev q).comp ((level s).comp (LinearMap.fst ℚ _ _) - (level t).comp (LinearMap.snd ℚ _ _))
  -- a function without coboundary on the overlap is decided by the points
  have decide_ : ∀ W : singularCochain (PantsCentre n a b) ℚ 0,
      IsVanishingOn (singularCoboundary ℚ _ ℚ 0 W) (x ⁻¹' P ∩ x ⁻¹' Q) →
      (∀ q, W (SingularSimplex.vertexAt (pt q)) = 0) →
      IsVanishingOn W (x ⁻¹' P ∩ x ⁻¹' Q) := by
    intro W hW h0
    refine isVanishingOn_zero_iff.2 fun p hp => ?_
    have hp' : p.x ∈ (half 0 ∩ f.strip) ∪ (half 1 ∩ f.strip) :=
      PantsEnd.slit_inter_strip hf' ▸ ⟨hp.1.1, hp.2.1⟩
    obtain ⟨i, hi⟩ : ∃ i, p.x ∈ E i := by
      rcases hp' with hp' | hp'
      exacts [⟨0, hp', hp.1.2⟩, ⟨1, hp', hp.1.2⟩]
    refine isVanishingOn_zero_iff.1 (isVanishingOn_over_of_fibre (hEo i)
      (fun z hz => hQ0 z (hEQ i hz)) (hz i)
      (hW.mono fun q hq => ⟨hEP i hq, hEQ i hq⟩) fun q hq hq' => ?_) p hi
    have hq0 : q.x ∈ Q := hq ▸ hEQ i (hz i)
    rw [← h0 (i, index t q)]
    refine congrArg (fun q => W (SingularSimplex.vertexAt q)) (ext ?_ ?_ ?_)
    · simp [pt, sheetPoint, hq]
    · simp [pt, sheetPoint, hq']
    · simp [pt, sheetPoint, root_eq_index_mul hQ0 ht hq0, hq]
  have hlevel : ∀ q : (rootsOfUnity n ℂ → ℚ) × (rootsOfUnity n ℂ → ℚ),
      IsVanishingOn (singularCoboundary ℚ (PantsCentre n a b) ℚ 0 (level s q.1 - level t q.2))
        (x ⁻¹' P ∩ x ⁻¹' Q) := fun q => by
    rw [map_sub]
    exact ((isVanishingOn_coboundary_level hPo hP0 hsc hs q.1).mono inter_subset_left).sub
      ((isVanishingOn_coboundary_level hQo hQ0 htc ht q.2).mono inter_subset_right)
  -- its kernel consists of constants
  have hker : LinearMap.ker Φ ≤ Submodule.span ℚ
      {((fun _ => 1, fun _ => 1) : (rootsOfUnity n ℂ → ℚ) × (rootsOfUnity n ℂ → ℚ))} := by
    rintro ⟨α, β⟩ hαβ
    have h0 := decide_ _ (hlevel (α, β)) fun q => congrFun (LinearMap.mem_ker.1 hαβ) q
    obtain ⟨Ψ, hΨ, hΨP, hΨQ⟩ := exists_closed_union (R := ℚ) (hPo.preimage continuous_x)
      (hQo.preimage continuous_x) (isVanishingOn_coboundary_level hPo hP0 hsc hs α)
      (isVanishingOn_coboundary_level hQo hQ0 htc ht β) h0
    rw [hcover] at hΨ
    have : PathConnectedSpace ↥(near (n := n) (a := a) (b := b) e) :=
      isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_near he)
    obtain ⟨z₀, hz₀⟩ : ∃ z, z ∈ E 0 := ⟨z 0, hz 0⟩
    let p₀ := sheetPoint (n := n) (a := a) (b := b) hP0 hs 1 (hEP 0 hz₀)
    have hα : ∀ g, α g = Ψ (SingularSimplex.vertexAt p₀) := fun g => by
      let p := sheetPoint (n := n) (a := a) (b := b) hP0 hs g (hEP 0 hz₀)
      have hp := sheetPoint_mem (n := n) (a := a) (b := b) hP0 hs g (hEP 0 hz₀)
      have h1 := isVanishingOn_zero_iff.1 hΨP p hp.1
      rw [Pi.sub_apply, level_vertexAt, index_eq hP0 hs hp, sub_eq_zero] at h1
      rw [← h1]
      exact eq_of_isVanishingOn_pathConnected hΨ (hcover ▸ Or.inl hp.1)
        (hcover ▸ Or.inl (sheetPoint_mem hP0 hs 1 (hEP 0 hz₀)).1)
    have hβ : ∀ g, β g = Ψ (SingularSimplex.vertexAt p₀) := fun g => by
      let p := sheetPoint (n := n) (a := a) (b := b) hQ0 ht g (hEQ 0 hz₀)
      have hp := sheetPoint_mem (n := n) (a := a) (b := b) hQ0 ht g (hEQ 0 hz₀)
      have h1 := isVanishingOn_zero_iff.1 hΨQ p hp.1
      rw [Pi.sub_apply, level_vertexAt, index_eq hQ0 ht hp, sub_eq_zero] at h1
      rw [← h1]
      exact eq_of_isVanishingOn_pathConnected hΨ (hcover ▸ Or.inr hp.1)
        (hcover ▸ Or.inl (sheetPoint_mem hP0 hs 1 (hEP 0 hz₀)).1)
    refine Submodule.mem_span_singleton.2 ⟨Ψ (SingularSimplex.vertexAt p₀), Prod.ext ?_ ?_⟩
    · exact funext fun g => by simp [hα g]
    · exact funext fun g => by simp [hβ g]
  have : Fintype (rootsOfUnity n ℂ) := Fintype.ofFinite _
  have hquot : finrank ℚ ((Fin 2 × rootsOfUnity n ℂ → ℚ) ⧸ LinearMap.range Φ) ≤ 1 := by
    have h3 := LinearMap.finrank_range_add_finrank_ker Φ
    have h4 := Submodule.finrank_quotient_add_finrank (LinearMap.range Φ)
    have h5 : finrank ℚ (LinearMap.ker Φ) ≤ 1 :=
      (Submodule.finrank_mono hker).trans (le_of_le_of_eq (finrank_span_le_card _) (by simp))
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_fin] at h3 h4
    omega
  obtain ⟨u₁, v₁, hu₁, hv₁, hw₁⟩ := exists_primitives_near h hf h₁
  obtain ⟨u₂, v₂, hu₂, hv₂, hw₂⟩ := exists_primitives_near h hf h₂
  let J₁ : Fin 2 × rootsOfUnity n ℂ → ℚ := fun q => ev q (v₁ - u₁)
  let J₂ : Fin 2 × rootsOfUnity n ℂ → ℚ := fun q => ev q (v₂ - u₂)
  obtain ⟨r₁, r₂, hr, hmem⟩ :
      ∃ r₁ r₂ : ℚ, (r₁ ≠ 0 ∨ r₂ ≠ 0) ∧ r₁ • J₁ + r₂ • J₂ ∈ LinearMap.range Φ := by
    obtain ⟨w, hw⟩ := finrank_le_one_iff.1 hquot
    obtain ⟨c₁, hc₁⟩ := hw (Submodule.Quotient.mk J₁)
    obtain ⟨c₂, hc₂⟩ := hw (Submodule.Quotient.mk J₂)
    rcases eq_or_ne c₁ 0 with rfl | hc
    · refine ⟨1, 0, Or.inl one_ne_zero, ?_⟩
      rw [one_smul, zero_smul, add_zero, ← Submodule.Quotient.mk_eq_zero, ← hc₁, zero_smul]
    · refine ⟨c₂, -c₁, Or.inr (neg_ne_zero.2 hc), ?_⟩
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_smul, ← hc₁, ← hc₂, smul_smul, smul_smul, ← add_smul]
      simp [mul_comm]
  obtain ⟨⟨α, β⟩, hαβ⟩ := hmem
  refine ⟨r₁, r₂, hr, ?_⟩
  have hW : IsVanishingOn (singularCoboundary ℚ _ ℚ 0
      ((r₁ • (v₁ - u₁) + r₂ • (v₂ - u₂)) - (level s α - level t β))) (x ⁻¹' P ∩ x ⁻¹' Q) := by
    rw [map_sub, map_add, map_smul, map_smul]
    exact ((hw₁.smul r₁).add (hw₂.smul r₂)).sub (hlevel (α, β))
  have h0 := decide_ _ hW fun q => sub_eq_zero.2 (congrFun hαβ q).symm
  obtain ⟨c, hc, -, -⟩ := exists_primitive_union (R := ℚ) (hPo.preimage continuous_x)
    (hQo.preimage continuous_x) (φ := r₁ • φ₁ + r₂ • φ₂)
    (a := r₁ • u₁ + r₂ • u₂ + level s α) (b := r₁ • v₁ + r₂ • v₂ + level t β)
    (by
      rw [hcover, map_add, map_smul, map_smul]
      exact ((mem_cocyclesOn.1 h₁).smul r₁).add ((mem_cocyclesOn.1 h₂).smul r₂))
    (by
      have h6 := ((hu₁.smul r₁).add (hu₂.smul r₂)).sub
        (isVanishingOn_coboundary_level hPo hP0 hsc hs α)
      rw [map_add, map_add, map_smul, map_smul]
      convert h6 using 1
      module)
    (by
      have h6 := ((hv₁.smul r₁).add (hv₂.smul r₂)).sub
        (isVanishingOn_coboundary_level hQo hQ0 htc ht β)
      rw [map_add, map_add, map_smul, map_smul]
      convert h6 using 1
      module)
    (by
      convert (isVanishingOn_zero _ _).sub h0 using 1
      module)
  exact mem_coboundariesOn_succ.2 ⟨c, hcover ▸ hc⟩

/-- **At most one class at the ends is no restriction of a class of the centre**, and the roots of
unity fix it. -/
theorem exists_extension {e' : PantsEnd} (he : IsUnit (e'.order a b : ZMod n)) :
    ∃ Θ ∈ cocyclesOn (ends (n := n) (a := a) (b := b)) 1,
      (∀ g : rootsOfUnity n ℂ, singularCochainMap ℚ ℚ 1
        ((Homeomorph.smul g : PantsCentre n a b ≃ₜ PantsCentre n a b) :
          C(PantsCentre n a b, PantsCentre n a b)) Θ - Θ ∈ coboundariesOn ends 1) ∧
      ∀ δ ∈ cocyclesOn ends 1, ∃ η ∈ cocyclesOn (univ : Set (PantsCentre n a b)) 1, ∃ c : ℚ,
        δ - η - c • Θ ∈ coboundariesOn ends 1 := by
  classical
  let others : Set (PantsCentre n a b) := ⋃ e : {e : PantsEnd // e ≠ e'}, near e.1
  have ho : IsOpen others := isOpen_iUnion fun e => isOpen_near e.1
  have hnear : ∀ {e}, e ≠ e' → near e ⊆ others := fun {e} hne =>
    subset_iUnion (fun e : {e : PantsEnd // e ≠ e'} => near (n := n) (a := a) (b := b) e.1) ⟨e, hne⟩
  have hunion : near e' ∪ others = ends := by
    refine subset_antisymm (union_subset (subset_iUnion _ e') (iUnion_subset fun e =>
      subset_iUnion (near (n := n) (a := a) (b := b)) e.1)) (iUnion_subset fun e => ?_)
    rcases eq_or_ne e e' with rfl | hne
    exacts [subset_union_left, (hnear hne).trans subset_union_right]
  have hdis : Disjoint (near e') others :=
    disjoint_iUnion_right.2 fun e => disjoint_near e.2.symm
  -- a class round `e'`, a nonzero one if there is any
  obtain ⟨Θ₀, hΘ₀, hΘ₀max⟩ : ∃ Θ₀ ∈ cocyclesOn (near (n := n) (a := a) (b := b) e') 1,
      ∀ φ ∈ cocyclesOn (near e') 1, ∃ c : ℚ, φ - c • Θ₀ ∈ coboundariesOn (near e') 1 := by
    by_cases hall : cocyclesOn (near (n := n) (a := a) (b := b) e') 1 ≤ coboundariesOn (near e') 1
    · exact ⟨0, Submodule.zero_mem _, fun φ hφ => ⟨0, by simpa using hall hφ⟩⟩
    obtain ⟨Θ₀, hΘ₀, hΘ₀'⟩ := SetLike.not_le_iff_exists.1 hall
    refine ⟨Θ₀, hΘ₀, fun φ hφ => ?_⟩
    obtain ⟨r, r', hr, hrr⟩ := exists_combination_near he hφ hΘ₀
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [zero_smul, zero_add] at hrr
      have := Submodule.smul_mem _ r'⁻¹ hrr
      rw [smul_smul, inv_mul_cancel₀ (hr.resolve_left fun h => h rfl), one_smul] at this
      exact absurd this hΘ₀'
    · refine ⟨-r' / r, ?_⟩
      have := Submodule.smul_mem _ r⁻¹ hrr
      rwa [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hr0, one_smul,
        ← sub_neg_eq_add, ← neg_smul, show -(r⁻¹ * r') = -r' / r by ring] at this
  obtain ⟨Θ, hΘ, hΘe, hΘo⟩ := exists_closed_union (R := ℚ) (isOpen_near e') ho
    (mem_cocyclesOn.1 hΘ₀) (b := 0) (by rw [map_zero]; exact isVanishingOn_zero _ _)
    (fun σ hσ => absurd (hσ (stdSimplex.vertex 0)).2
      (Set.disjoint_left.1 hdis (hσ (stdSimplex.vertex 0)).1))
  rw [hunion] at hΘ
  have hΘ' : Θ ∈ cocyclesOn ends 1 := mem_cocyclesOn.2 hΘ
  have hΘo' : IsVanishingOn Θ others := by simpa using hΘo
  have hΘe' : Θ ∈ cocyclesOn (near e') 1 :=
    cocyclesOn_anti (subset_iUnion (near (n := n) (a := a) (b := b)) e') 1 hΘ'
  refine ⟨Θ, hΘ', fun g => ?_, fun δ hδ => ?_⟩
  · have hg : singularCochainMap ℚ ℚ 1
        ((Homeomorph.smul g : PantsCentre n a b ≃ₜ PantsCentre n a b) :
          C(PantsCentre n a b, PantsCentre n a b)) Θ ∈ cocyclesOn ends 1 := by
      refine mem_cocyclesOn.2 ?_
      rw [← singularCochainMap_singularCoboundary]
      exact ((mem_cocyclesOn.1 hΘ').singularCochainMap ℚ _).mono (mapsTo_smul_ends g)
    refine mem_coboundariesOn_ends (Submodule.sub_mem _ hg hΘ') fun e => ?_
    rcases eq_or_ne e e' with rfl | hne
    · exact sub_mem_coboundariesOn_near he g hΘe'
    · let γ : C(PantsCentre n a b, PantsCentre n a b) :=
        ((Homeomorph.smul g : PantsCentre n a b ≃ₜ PantsCentre n a b) :
          C(PantsCentre n a b, PantsCentre n a b))
      have h1 : IsVanishingOn Θ (near e) := hΘo'.mono (hnear hne)
      have h2 : IsVanishingOn (singularCochainMap ℚ ℚ 1 γ Θ) (γ ⁻¹' near e) :=
        h1.singularCochainMap ℚ γ
      have h3 : near e ⊆ γ ⁻¹' near e := fun p hp => smul_mem_near (g := g) hp
      exact mem_coboundariesOn_of_isVanishingOn ((h2.mono h3).sub h1)
  · obtain ⟨η, hη, hex⟩ := exists_closed_extension e' hδ
    have hη' : η ∈ cocyclesOn ends 1 := cocyclesOn_anti (subset_univ _) 1 hη
    have hδe : δ ∈ cocyclesOn (near e') 1 :=
      cocyclesOn_anti (subset_iUnion (near (n := n) (a := a) (b := b)) e') 1 hδ
    have hηe : η ∈ cocyclesOn (near e') 1 := cocyclesOn_anti (subset_univ _) 1 hη
    obtain ⟨c, hc⟩ := hΘ₀max (δ - η) (Submodule.sub_mem _ hδe hηe)
    refine ⟨η, hη, c, mem_coboundariesOn_ends
      (Submodule.sub_mem _ (Submodule.sub_mem _ hδ hη') (Submodule.smul_mem _ c hΘ')) fun e => ?_⟩
    rcases eq_or_ne e e' with rfl | hne
    · have := Submodule.sub_mem _ hc (mem_coboundariesOn_of_isVanishingOn (hΘe.smul c))
      convert this using 1
      module
    · exact Submodule.sub_mem _ (hex e hne)
        (mem_coboundariesOn_of_isVanishingOn ((hΘo'.mono (hnear hne)).smul c))

end PantsCentre

/-- **The translates of the image of an arm are the part round its end.** -/
theorem PantsArm.iUnion_smul_map_region {n : ℕ} [NeZero n] {a b : ℤ} {e : PantsEnd}
    (A : PantsArm n a b e) :
    ⋃ g : rootsOfUnity n ℂ, (fun v => g • A.map v) '' Leg.region = PantsCentre.near e := by
  ext p
  simp only [mem_iUnion, mem_image]
  constructor
  · rintro ⟨g, v, hv, rfl⟩
    show (g • A.map v).x ∈ e.disc
    rw [PantsCentre.x_smul, A.x_map hv]
    exact ⟨(e.point_ne (A.discCoord_ne_zero hv) (A.norm_discCoord_lt hv)).1,
      (e.point_ne (A.discCoord_ne_zero hv) (A.norm_discCoord_lt hv)).2,
      by rw [PantsEnd.coord_point]; exact A.norm_discCoord_lt hv⟩
  · intro hp
    have hr : ‖e.coord p.x‖ < 1 / 4 := hp.2.2
    set c := (1 - 4 * ‖e.coord p.x‖)⁻¹
    have h1 : 0 < ‖e.coord p.x‖ := norm_pos_iff.2 (PantsEnd.coord_ne_zero hp.1 hp.2.1)
    have hc : 1 < c := (one_lt_inv₀ (by linarith)).2 (by linarith)
    have hmem : p ∈ {q : PantsCentre n a b |
        1 < c ∧ ‖e.coord q.x‖ ≤ (1 - c⁻¹) / 4 ∧ ‖q.fibre‖ ≤ ‖p.fibre‖} :=
      ⟨hc, by simp [c], le_rfl⟩
    rw [← A.iUnion_smul_map_image c ‖p.fibre‖, mem_iUnion] at hmem
    obtain ⟨g, v, hv, hv'⟩ := hmem
    exact ⟨g, v, hv.1, hv'⟩

end CassonGordon
