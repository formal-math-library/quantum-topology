/-
The neighbourhood of a graph clasper covered by an atlas of star charts is squeezed towards the
spine.
-/
import Canon.Lemmas.Clasper.SpineRetract
import Canon.Lemmas.Clasper.GraphAtlas
import Canon.Lemmas.Clasper.ClaspSupport
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique

/-!
# Squeezing the neighbourhood of a graph clasper towards its spine

The spine maps of the chart domains agree on the boxes around the bands, so they define maps of
the neighbourhood `N` covered by an atlas of star charts into itself: for a positive parameter
they are embeddings, the identity for the parameter one, and at the parameter zero the values
lie on the images of the spines of the chart domains.

## Main results

* `Clasper.mem_chartDomain_iff`: the chart domains in terms of their projections to the plane.
* `Clasper.IsAtlas.exists_spineFamily`: the family of maps of the neighbourhood.
* `Clasper.IsAtlas.isLocalDiffeomorphAt_spineTrack`: along a smooth path of positive parameters
  the family is an isotopy of embeddings.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

variable {nl nd nn ne : ℕ}

/-- The slots of a constituent: slot `0` at a leaf and a disk-leaf, all three at a node. -/
def constituentSlots (c : Fin nl ⊕ Fin nd ⊕ Fin nn) : Finset (Fin 3) :=
  Sum.elim (fun _ => {0}) (Sum.elim (fun _ => {0}) fun _ => Finset.univ) c

/-- The radius of the core of a constituent: `1` for a leaf, `0` otherwise. -/
def coreRadius (c : Fin nl ⊕ Fin nd ⊕ Fin nn) : ℝ := Sum.elim (fun _ => 1) (fun _ => 0) c

/-- The radius of a core is zero or one. -/
theorem coreRadius_mem (c : Fin nl ⊕ Fin nd ⊕ Fin nn) : coreRadius c = 0 ∨ coreRadius c = 1 := by
  rcases c with _ | _ <;> simp [coreRadius]

/-- A constituent has a slot. -/
theorem constituentSlots_nonempty (c : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    (constituentSlots c).Nonempty := by
  rcases c with _ | _ | _ <;> simp [constituentSlots]

/-- The slot of a place is a slot of its constituent. -/
theorem endSlot_mem_constituentSlots (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    endSlot x ∈ constituentSlots (endConstituent x) := by
  rcases x with _ | _ | _ <;> simp [constituentSlots, endSlot, endConstituent]

/-- A chart domain is the product of the interval of heights with the plane of its constituent. -/
theorem mem_chartDomain_iff {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {p : ℝ × ℂ} :
    p ∈ chartDomain c ↔
      |p.1| < 1 ∧ p.2 ∈ spinePlane (constituentSlots c) (coreRadius c) := by
  have h0x : slotX 0 p.2 = p.2.re := by simp [slotX_apply, slotDir]
  have h0y : slotY 0 p.2 = p.2.im := by simp [slotY_apply, slotDir]
  have hd : p ∈ diskLeafDomain ↔ |p.1| < 1 ∧ (‖p.2‖ < 3 ∨
      0 < p.2.re ∧ p.2.re < 7 / 2 ∧ |p.2.im| < 11 / 5) := by
    simp only [diskLeafDomain, stdStrip, mem_union, mem_ofPred_eq]
    tauto
  rcases c with l | d | v
  · show p ∈ leafDomain ↔ _
    simp only [leafDomain, mem_ofPred_eq, hd, spinePlane, constituentSlots, coreRadius,
      Sum.elim_inl, Finset.mem_singleton, exists_eq_left, h0x, h0y, forall_const]
    tauto
  · show p ∈ diskLeafDomain ↔ _
    simp [hd, spinePlane, constituentSlots, coreRadius, h0x, h0y]
  · show p ∈ nodeDomain ↔ _
    have hk : ∀ k, p ∈ slotRot k '' stdStrip ↔ |p.1| < 1 ∧
        (0 < slotX k p.2 ∧ slotX k p.2 < 7 / 2 ∧ |slotY k p.2| < 11 / 5) := by
      intro k
      constructor
      · rintro ⟨q, ⟨h1, h2, h3, h4⟩, rfl⟩
        exact ⟨h1, by show 0 < slotX k (slotDir k * q.2); rw [slotX_slotDir_mul]; exact h2,
          by show slotX k (slotDir k * q.2) < _; rw [slotX_slotDir_mul]; exact h3,
          by show |slotY k (slotDir k * q.2)| < _; rw [slotY_slotDir_mul]; exact h4⟩
      · rintro ⟨h1, h2, h3, h4⟩
        refine ⟨(p.1, (starRingEnd ℂ) (slotDir k) * p.2), ⟨h1, h2, h3, h4⟩, ?_⟩
        exact Prod.ext rfl (slotDir_mul_conj_cancel k p.2)
    simp only [nodeDomain, mem_union, mem_iUnion, hk, mem_ofPred_eq, spinePlane, constituentSlots,
      coreRadius, Sum.elim_inr, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨k, h1, h2⟩)
      · exact ⟨h1, Or.inl h2, fun h => absurd h (by norm_num)⟩
      · exact ⟨h1, Or.inr ⟨k, h2⟩, fun h => absurd h (by norm_num)⟩
    · rintro ⟨h1, (h2 | ⟨k, h2⟩), -⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨k, h1, h2⟩

/-- The spine map of a constituent. -/
def constituentSpineMap (c : Fin nl ⊕ Fin nd ⊕ Fin nn) (lam : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  spineMap (constituentSlots c) (coreRadius c) lam p

/-- The spine map keeps the chart domain. -/
theorem constituentSpineMap_mem (c : Fin nl ⊕ Fin nd ⊕ Fin nn) {lam : ℝ}
    (hl : lam ∈ Icc (0 : ℝ) 1) {p : ℝ × ℂ} (hp : p ∈ chartDomain c) :
    constituentSpineMap c lam p ∈ chartDomain c := by
  rw [mem_chartDomain_iff] at hp ⊢
  exact spineMap_mem (coreRadius_mem c) hl hp.1 hp.2

/-- Scaling the height and the transversal coordinate keeps the box around a band. -/
theorem scale_mem_stdOverlap {lam : ℝ} (hl : lam ∈ Icc (0 : ℝ) 1) {q : ℝ × ℂ}
    (hq : q ∈ stdOverlap) :
    ((lam * q.1, (q.2.re : ℂ) + (lam * q.2.im : ℝ) * Complex.I) : ℝ × ℂ) ∈ stdOverlap := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  refine ⟨?_, by simpa using h2, by simpa using h3, ?_⟩
  · show |lam * q.1| < 1
    rw [abs_mul, abs_of_nonneg hl.1]
    nlinarith [hl.2, abs_nonneg q.1]
  · show |((q.2.re : ℂ) + (lam * q.2.im : ℝ) * Complex.I).im| < 11 / 5
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add, abs_mul, abs_of_nonneg hl.1]
    nlinarith [hl.2, abs_nonneg q.2.im]

/-- Scaling the height and the transversal coordinate commutes with the symmetries of the box
around a band. -/
theorem scale_stdFlip (lam : ℝ) (b : Bool) (q : ℝ × ℂ) :
    ((lam * (stdFlip b q).1,
        ((stdFlip b q).2.re : ℂ) + (lam * (stdFlip b q).2.im : ℝ) * Complex.I) : ℝ × ℂ) =
      stdFlip b (lam * q.1, (q.2.re : ℂ) + (lam * q.2.im : ℝ) * Complex.I) := by
  cases b <;> simp [stdFlip] <;> apply Complex.ext <;> simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M} {leaf : Fin nl → Set M}
  {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- The spine map on the box around the band of a place. -/
theorem constituentSpineMap_slotRot {lam : ℝ} (hl : lam ∈ Icc (0 : ℝ) 1)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) {q : ℝ × ℂ} (hq : q ∈ stdOverlap)
    (hmem : slotRot (endSlot x) q ∈ chartDomain (endConstituent x)) :
    constituentSpineMap (endConstituent x) lam (slotRot (endSlot x) q) =
      slotRot (endSlot x) (lam * q.1, (q.2.re : ℂ) + (lam * q.2.im : ℝ) * Complex.I) :=
  spineMap_slotRot (endSlot_mem_constituentSlots x) hq (mem_chartDomain_iff.1 hmem).2 hl

/-- The star charts of an atlas commute with the spine maps of their domains. -/
theorem IsAtlas.chart_constituentSpineMap_eq
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {lam : ℝ} (hl : lam ∈ Icc (0 : ℝ) 1)
    {c c' : Fin nl ⊕ Fin nd ⊕ Fin nn} {p p' : ℝ × ℂ} (hp : p ∈ chartDomain c)
    (hp' : p' ∈ chartDomain c') (he : χ c p = χ c' p') :
    χ c (constituentSpineMap c lam p) = χ c' (constituentSpineMap c' lam p') := by
  rcases (h.2.2.2.2.2.2.1 c c' p p' hp hp').1 he with
    ⟨rfl, rfl⟩ | ⟨x, y, hxy, hexy, hx, hy, q, hq, rfl, rfl⟩
  · rfl
  · subst hx
    subst hy
    have hq' := stdOverlap_stdFlip_mem (twist (ends x).1) hq
    have hm := constituentSpineMap_mem _ hl hp
    have hm' := constituentSpineMap_mem _ hl hp'
    rw [constituentSpineMap_slotRot hl x hq hp] at hm ⊢
    rw [constituentSpineMap_slotRot hl y hq' hp', scale_stdFlip] at hm' ⊢
    exact (h.2.2.2.2.2.2.1 _ _ _ _ hm hm').2
      (Or.inr ⟨x, y, hxy, hexy, rfl, rfl, _, scale_mem_stdOverlap hl hq, rfl, rfl⟩)

/-- For a positive parameter the spine maps are jointly injective. -/
theorem IsAtlas.eq_of_chart_constituentSpineMap_eq
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {lam : ℝ} (hl : lam ∈ Ioc (0 : ℝ) 1)
    {c c' : Fin nl ⊕ Fin nd ⊕ Fin nn} {p p' : ℝ × ℂ} (hp : p ∈ chartDomain c)
    (hp' : p' ∈ chartDomain c')
    (he : χ c (constituentSpineMap c lam p) = χ c' (constituentSpineMap c' lam p')) :
    χ c p = χ c' p' := by
  have hl' : lam ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hl
  have hp₂ := (mem_chartDomain_iff.1 hp).2
  have hp₂' := (mem_chartDomain_iff.1 hp').2
  rcases (h.2.2.2.2.2.2.1 c c' _ _ (constituentSpineMap_mem c hl' hp)
    (constituentSpineMap_mem c' hl' hp')).1 he with
    ⟨rfl, e⟩ | ⟨x, y, hxy, hexy, hx, hy, q, hq, e1, e2⟩
  · rw [injOn_spineMap (coreRadius_mem c) hl hp₂ hp₂' e]
  · subst hx
    subst hy
    set b := twist (ends x).1
    have hq' := stdOverlap_stdFlip_mem b hq
    -- the coordinates of the two points at their slots
    have hX : ∀ (z : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (p : ℝ × ℂ) (q : ℝ × ℂ),
        p.2 ∈ spinePlane (constituentSlots (endConstituent z)) (coreRadius (endConstituent z)) →
        q ∈ stdOverlap → constituentSpineMap (endConstituent z) lam p = slotRot (endSlot z) q →
        lam * p.1 = q.1 ∧ slotX (endSlot z) p.2 = q.2.re ∧
          lam * slotY (endSlot z) p.2 = q.2.im := by
      intro z p q hp hq he
      have e2 : (constituentSpineMap (endConstituent z) lam p).2 = slotDir (endSlot z) * q.2 :=
        congrArg Prod.snd he
      obtain ⟨u, v⟩ := spineMap_preimage (coreRadius_mem _) hl' hp
        (endSlot_mem_constituentSlots z) (show 17 / 10 < slotX _
          (constituentSpineMap (endConstituent z) lam p).2 by
            rw [e2, slotX_slotDir_mul]; exact hq.2.1)
      change slotX _ p.2 = slotX _ (constituentSpineMap (endConstituent z) lam p).2 at u
      change slotY _ (constituentSpineMap (endConstituent z) lam p).2 = _ at v
      rw [e2, slotX_slotDir_mul] at u
      rw [e2, slotY_slotDir_mul] at v
      exact ⟨congrArg Prod.fst he, u, v.symm⟩
    obtain ⟨u1, u2, u3⟩ := hX x p q hp₂ hq e1
    obtain ⟨v1, v2, v3⟩ := hX y p' _ hp₂' hq' e2
    -- the preimage of `q` in the box
    set a : ℝ × ℂ :=
      (p.1, (slotX (endSlot x) p.2 : ℂ) + slotY (endSlot x) p.2 * Complex.I) with ha
    have hpa : p = slotRot (endSlot x) a :=
      Prod.ext rfl (slotDir_mul_coord _ _).symm
    have hpa' : p' = slotRot (endSlot y) (stdFlip b a) := by
      refine Prod.ext (mul_left_cancel₀ hl.1.ne' ?_) (ext_slot (k := endSlot y) ?_ ?_)
      · show lam * p'.1 = lam * (stdFlip b a).1
        rw [v1]
        cases b <;> simp [stdFlip, ha, ← u1]
      · show _ = slotX _ (slotDir (endSlot y) * (stdFlip b a).2)
        rw [v2, slotX_slotDir_mul]
        cases b <;> simp [stdFlip, ha, u2]
      · show _ = slotY _ (slotDir (endSlot y) * (stdFlip b a).2)
        rw [slotY_slotDir_mul]
        refine mul_left_cancel₀ hl.1.ne' ?_
        rw [v3]
        cases b <;> simp [stdFlip, ha, ← u3]
    have hamem : a ∈ stdOverlap := by
      refine ⟨(mem_chartDomain_iff.1 hp).1, by simp [ha, u2, hq.2.1],
        by simp [ha, u2, hq.2.2.1], ?_⟩
      show |((slotX (endSlot x) p.2 : ℂ) + slotY (endSlot x) p.2 * Complex.I).im| < 11 / 5
      have him : ((slotX (endSlot x) p.2 : ℂ) + slotY (endSlot x) p.2 * Complex.I).im =
          slotY (endSlot x) p.2 := by simp
      rw [him]
      by_contra hy0
      -- otherwise both points lie in the discs of radius `3`, on the two sides of the band
      have key : ∀ (z : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (p : ℝ × ℂ),
          p.2 ∈ spinePlane (constituentSlots (endConstituent z)) (coreRadius (endConstituent z)) →
          17 / 10 < slotX (endSlot z) p.2 → 11 / 5 ≤ |slotY (endSlot z) p.2| →
          slotX (endSlot z) p.2 < 21 / 10 := by
        intro z p hp hgt hy
        by_contra hx
        by_cases h3 : ‖p.2‖ < 3
        · nlinarith [norm_sq_eq_slot (endSlot z) p.2, norm_nonneg p.2,
            sq_abs (slotY (endSlot z) p.2)]
        · obtain ⟨k, -, h2, -, h5⟩ := spinePlane_far hp h3
          obtain rfl := slot_eq_of_spinePlane hp (show 3 / 2 < slotX k p.2 by linarith)
            (show 3 / 2 < slotX (endSlot z) p.2 by linarith)
          linarith
      have habs : |slotY (endSlot y) p'.2| = |slotY (endSlot x) p.2| := by
        rw [show p'.2 = slotDir (endSlot y) * (stdFlip b a).2 from congrArg Prod.snd hpa',
          slotY_slotDir_mul]
        cases b <;> simp [stdFlip, ha]
      have hsum : slotX (endSlot y) p'.2 = 26 / 5 - slotX (endSlot x) p.2 := by
        rw [v2, u2]
        cases b <;> simp [stdFlip]
      have k1 := key x p hp₂ (by rw [u2]; exact hq.2.1) (not_lt.1 hy0)
      have k2 := key y p' hp₂' (by rw [v2]; exact hq'.2.1) (by rw [habs]; exact not_lt.1 hy0)
      linarith
    exact (h.2.2.2.2.2.2.1 _ _ _ _ hp hp').2
      (Or.inr ⟨x, y, hxy, hexy, rfl, rfl, a, hamem, hpa, hpa'⟩)

/-- A star chart is a local diffeomorphism at every point of its domain. -/
theorem IsAtlas.isLocalDiffeomorphAt [IsManifold I ∞ M]
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {c : Fin nl ⊕ Fin nd ⊕ Fin nn}
    {p : ℝ × ℂ} (hp : p ∈ chartDomain c) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) I ∞ (χ c) p := by
  have : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_pos (by rw [h.finrank_eq c]; norm_num)
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hd := (isOpen_chartDomain c).mem_nhds hp
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (by
      filter_upwards [(isOpen_chartDomain c).mem_nhds hp] with y hy using
        (h.1 c).contMDiffAt ((isOpen_chartDomain c).mem_nhds hy))
    (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (h.2.1 c p hp).2)

/-- **The spine family.**  A family of maps of the manifold which on the neighbourhood of the
surface are the spine maps of the chart domains. -/
theorem IsAtlas.exists_spineFamily (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) :
    ∃ S : ℝ → M → M, ∀ lam ∈ Icc (0 : ℝ) 1, ∀ c, ∀ p ∈ chartDomain c,
      S lam (χ c p) = χ c (constituentSpineMap c lam p) := by
  classical
  refine ⟨fun lam y => if hy : ∃ c p, p ∈ chartDomain c ∧ χ c p = y then
    χ hy.choose (constituentSpineMap hy.choose lam hy.choose_spec.choose) else y,
    fun lam hl c p hp => ?_⟩
  have hy : ∃ c' p', p' ∈ chartDomain c' ∧ χ c' p' = χ c p := ⟨c, p, hp, rfl⟩
  simp only [dif_pos hy]
  exact h.chart_constituentSpineMap_eq hl hy.choose_spec.choose_spec.1 hp
    hy.choose_spec.choose_spec.2

/-- The spine maps read in the product with a smooth path of positive parameters form a local
diffeomorphism. -/
theorem isLocalDiffeomorphAt_constituentSpineTrack (c : Fin nl ⊕ Fin nd ⊕ Fin nn) {lam : ℝ → ℝ}
    (hlam : ContDiff ℝ ∞ lam) (hl : ∀ t, lam t ∈ Ioc (0 : ℝ) 1) (t : ℝ) {p : ℝ × ℂ}
    (hp : p ∈ chartDomain c) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℂ)) ∞
      (fun q : ℝ × (ℝ × ℂ) => (q.1, constituentSpineMap c (lam q.1) q.2)) (t, p) := by
  have hsm : ∀ q : ℝ × (ℝ × ℂ), q.2 ∈ chartDomain c →
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℂ)) ∞
        (fun q : ℝ × (ℝ × ℂ) => (q.1, constituentSpineMap c (lam q.1) q.2)) q := by
    intro q hq
    refine contMDiffAt_fst.prodMk ?_
    have h1 : ContDiffAt ℝ ∞ (fun r : ℝ × (ℝ × ℂ) => (lam r.1, r.2)) q :=
      (hlam.comp contDiff_fst).contDiffAt.prodMk contDiffAt_snd
    have h2 := ContDiffAt.comp
      (g := fun r : ℝ × (ℝ × ℂ) => constituentSpineMap c r.1 r.2) q
      (contDiffAt_spineMap (coreRadius_mem c) (Ioc_subset_Icc_self (hl q.1))
        (mem_chartDomain_iff.1 hq).2) h1
    have h3 := h2.contMDiffAt
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h3
    exact h3
  have hopen : IsOpen {q : ℝ × (ℝ × ℂ) | q.2 ∈ chartDomain c} :=
    (isOpen_chartDomain c).preimage continuous_snd
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Filter.eventually_of_mem (hopen.mem_nhds hp) hsm) (Manifold.bijective_mfderiv_of_injective ?_)
  rw [Manifold.injective_mfderiv_iff_of_fst_eq ((hsm (t, p) hp).mdifferentiableAt (by simp))
    fun _ => rfl, mfderiv_eq_fderiv]
  exact injective_fderiv_spineMap (coreRadius_mem c) (hl t) (mem_chartDomain_iff.1 hp).2

/-- For a positive parameter the spine map of a constituent is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_constituentSpineMap (c : Fin nl ⊕ Fin nd ⊕ Fin nn) {lam : ℝ}
    (hl : lam ∈ Ioc (0 : ℝ) 1) {p : ℝ × ℂ} (hp : p ∈ chartDomain c) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (constituentSpineMap c lam) p := by
  have hsm : ∀ q ∈ chartDomain c,
      ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (constituentSpineMap c lam) q := fun q hq => by
    have h2 := ContDiffAt.comp
      (g := fun r : ℝ × (ℝ × ℂ) => constituentSpineMap c r.1 r.2) (f := fun r => (lam, r)) q
      (contDiffAt_spineMap (coreRadius_mem c) (Ioc_subset_Icc_self hl)
        (mem_chartDomain_iff.1 hq).2) (contDiffAt_const.prodMk contDiffAt_id)
    exact h2.contMDiffAt
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Filter.eventually_of_mem ((isOpen_chartDomain c).mem_nhds hp) hsm)
    (Manifold.bijective_mfderiv_of_injective ?_)
  rw [mfderiv_eq_fderiv]
  exact injective_fderiv_spineMap (coreRadius_mem c) hl (mem_chartDomain_iff.1 hp).2

/-- **Along a smooth path of positive parameters the spine family is an isotopy of embeddings.** -/
theorem IsAtlas.isLocalDiffeomorphAt_spineTrack [IsManifold I ∞ M]
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {S : ℝ → M → M}
    (hS : ∀ lam ∈ Icc (0 : ℝ) 1, ∀ c, ∀ p ∈ chartDomain c,
      S lam (χ c p) = χ c (constituentSpineMap c lam p))
    {lam : ℝ → ℝ} (hlam : ContDiff ℝ ∞ lam) (hl : ∀ t, lam t ∈ Ioc (0 : ℝ) 1) (t : ℝ) {z : M}
    (hz : z ∈ ⋃ c, χ c '' chartDomain c) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
        (fun q : ℝ × M => (q.1, S (lam q.1) q.2)) (t, z) ∧
      IsLocalDiffeomorphAt I I ∞ (S (lam t)) z := by
  obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hz
  have hm := constituentSpineMap_mem c (Ioc_subset_Icc_self (hl t)) hp
  have hid : ∀ s : ℝ, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (id : ℝ → ℝ) s := fun s =>
    (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph s
  refine ⟨Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
    (j := Prod.map id (χ c)) (w := (t, p)) ((hid t).prodMap (h.isLocalDiffeomorphAt hp))
    (IsLocalDiffeomorphAt.comp (𝓘(ℝ, ℝ).prod I) (ℝ × M)
      (isLocalDiffeomorphAt_constituentSpineTrack c hlam hl t hp) (g := Prod.map id (χ c))
      ((hid t).prodMap (h.isLocalDiffeomorphAt hm))) ?_, ?_⟩
  · have hopen : IsOpen {q : ℝ × (ℝ × ℂ) | q.2 ∈ chartDomain c} :=
      (isOpen_chartDomain c).preimage continuous_snd
    filter_upwards [hopen.mem_nhds (x := (t, p)) hp] with q hq
    exact Prod.ext rfl (hS _ (Ioc_subset_Icc_self (hl q.1)) c q.2 hq)
  · refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (h.isLocalDiffeomorphAt hp)
      (IsLocalDiffeomorphAt.comp I M (isLocalDiffeomorphAt_constituentSpineMap c (hl t) hp)
        (g := χ c) (h.isLocalDiffeomorphAt hm)) ?_
    filter_upwards [(isOpen_chartDomain c).mem_nhds hp] with q hq
    exact hS _ (Ioc_subset_Icc_self (hl t)) c q hq

/-- For a positive parameter the spine family is injective on the neighbourhood. -/
theorem IsAtlas.injOn_spineFamily (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {S : ℝ → M → M} (hS : ∀ lam ∈ Icc (0 : ℝ) 1, ∀ c, ∀ p ∈ chartDomain c,
      S lam (χ c p) = χ c (constituentSpineMap c lam p))
    {lam : ℝ} (hl : lam ∈ Ioc (0 : ℝ) 1) : InjOn (S lam) (⋃ c, χ c '' chartDomain c) := by
  intro y hy y' hy' he
  obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hy
  obtain ⟨c', p', hp', rfl⟩ := mem_iUnion.1 hy'
  rw [hS _ (Ioc_subset_Icc_self hl) c p hp, hS _ (Ioc_subset_Icc_self hl) c' p' hp'] at he
  exact h.eq_of_chart_constituentSpineMap_eq hl hp hp' he

/-- The spine family is continuous in the parameter and the point, up to the parameter zero. -/
theorem IsAtlas.continuousOn_spineFamily [IsManifold I ∞ M]
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {S : ℝ → M → M}
    (hS : ∀ lam ∈ Icc (0 : ℝ) 1, ∀ c, ∀ p ∈ chartDomain c,
      S lam (χ c p) = χ c (constituentSpineMap c lam p)) :
    ContinuousOn (fun q : ℝ × M => S q.1 q.2)
      (Icc (0 : ℝ) 1 ×ˢ ⋃ c, χ c '' chartDomain c) := by
  rintro ⟨lam, z⟩ ⟨hl, hz⟩
  obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hz
  have hd := h.isLocalDiffeomorphAt hp
  have hinv : ContinuousAt hd.localInverse (χ c p) := hd.localInverse_contMDiffAt.continuousAt
  have hval : hd.localInverse (χ c p) = p :=
    hd.localInverse_left_inv hd.localInverse_mem_target
  have hm := constituentSpineMap_mem c hl hp
  have h1 : ContinuousAt (fun q : ℝ × (ℝ × ℂ) => χ c (constituentSpineMap c q.1 q.2)) (lam, p) :=
    ContinuousAt.comp (g := χ c) (h.isLocalDiffeomorphAt hm).contMDiffAt.continuousAt
      (contDiffAt_spineMap (coreRadius_mem c) hl (mem_chartDomain_iff.1 hp).2).continuousAt
  have h2 : ContinuousAt (fun q : ℝ × M => (q.1, hd.localInverse q.2)) (lam, χ c p) :=
    continuousAt_fst.prodMk (ContinuousAt.comp (g := hd.localInverse) (f := Prod.snd)
      hinv continuousAt_snd)
  have h3 : ContinuousAt (fun q : ℝ × M =>
      χ c (constituentSpineMap c q.1 (hd.localInverse q.2))) (lam, χ c p) :=
    ContinuousAt.comp (g := fun q : ℝ × (ℝ × ℂ) => χ c (constituentSpineMap c q.1 q.2))
      (f := fun q : ℝ × M => (q.1, hd.localInverse q.2)) (by rw [hval]; exact h1) h2
  refine h3.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
  · have e1 : ∀ᶠ y in 𝓝 (χ c p),
        hd.localInverse y ∈ chartDomain c ∧ χ c (hd.localInverse y) = y :=
      Eventually.and
        (hinv.eventually_mem (by rw [hval]; exact (isOpen_chartDomain c).mem_nhds hp))
        hd.localInverse_eventuallyEq_right
    have e2 : ∀ᶠ q in 𝓝 (lam, χ c p),
        hd.localInverse q.2 ∈ chartDomain c ∧ χ c (hd.localInverse q.2) = q.2 :=
      (continuous_snd.continuousAt (x := (lam, χ c p))).eventually e1
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds e2, self_mem_nhdsWithin]
      with q hq hq'
    conv_lhs => rw [← hq.2]
    exact hS _ hq'.1 c _ hq.1
  · show S lam (χ c p) = χ c (constituentSpineMap c lam (hd.localInverse (χ c p)))
    rw [hval, hS lam hl c p hp]

end Clasper
