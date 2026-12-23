/-
The star charts of a graph clasper are open maps.
-/
import Canon.Clasper.Graph
import Canon.Lemmas.Clasper.StdTube
import Canon.Lemmas.Clasper.SurgeryTube
import Canon.Lemmas.Clasper.GraphAtlas
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.Clasper.ClaspSupport
import Canon.Lemmas.Brouwer.InvarianceOfDomain

/-!
# The star charts of a graph clasper are open maps

A star chart of a graph clasper is injective except along an edge which joins its constituent to
itself, where the boxes around the band at two slots are identified.  Away from the boxes at all
slots but one the chart is therefore injective, and by invariance of domain it maps open subsets
of its domain onto open sets.

## Main definitions and results

* `Clasper.bandZone k`: a closed region which contains the box around the band at the slot `k`;
  the regions of distinct slots are disjoint.
* `Clasper.IsAtlas.injOn_slotPart`: a star chart is injective away from the regions of all slots
  but one.
* `Clasper.IsAtlas.isOpen_image`: a star chart maps open subsets of its domain onto open sets.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

/-! ### The regions of the slots -/

/-- The closed region `17/10 ≤ Re ζ`, `|Im ζ| ≤ 11/5` of all heights, turned to the slot `k`.  It
contains the box around the band at the slot `k` on which charts overlap. -/
def bandZone (k : Fin 3) : Set (ℝ × ℂ) :=
  {p | 17 / 10 ≤ ((starRingEnd ℂ) (slotDir k) * p.2).re ∧
    |((starRingEnd ℂ) (slotDir k) * p.2).im| ≤ 11 / 5}

/-- The region of a slot is closed. -/
theorem isClosed_bandZone (k : Fin 3) : IsClosed (bandZone k) := by
  have hc : Continuous fun p : ℝ × ℂ => (starRingEnd ℂ) (slotDir k) * p.2 :=
    continuous_const.mul continuous_snd
  exact (isClosed_le continuous_const (Complex.continuous_re.comp hc)).inter
    (isClosed_le (continuous_abs.comp (Complex.continuous_im.comp hc)) continuous_const)

/-- The rotation back from a slot undoes the rotation to it. -/
theorem conj_slotDir_mul_cancel (k : Fin 3) (z : ℂ) :
    (starRingEnd ℂ) (slotDir k) * (slotDir k * z) = z := by
  rw [← mul_assoc, mul_comm ((starRingEnd ℂ) (slotDir k)), slotDir_mul_conj, one_mul]

/-- The rotation to a slot undoes the rotation back from it. -/
theorem slotDir_mul_conj_cancel (k : Fin 3) (z : ℂ) :
    slotDir k * ((starRingEnd ℂ) (slotDir k) * z) = z := by
  rw [← mul_assoc, slotDir_mul_conj, one_mul]

/-- The box around the band at a slot lies in the region of the slot. -/
theorem slotRot_mem_bandZone (k : Fin 3) {q : ℝ × ℂ} (hq : q ∈ stdOverlap) :
    slotRot k q ∈ bandZone k := by
  show 17 / 10 ≤ ((starRingEnd ℂ) (slotDir k) * (slotDir k * q.2)).re ∧
    |((starRingEnd ℂ) (slotDir k) * (slotDir k * q.2)).im| ≤ 11 / 5
  rw [conj_slotDir_mul_cancel]
  exact ⟨hq.2.1.le, hq.2.2.2.le⟩

/-- The regions of two distinct slots are disjoint. -/
theorem slot_eq_of_mem_bandZone {k k' : Fin 3} {p : ℝ × ℂ} (h : p ∈ bandZone k)
    (h' : p ∈ bandZone k') : k = k' := by
  by_contra hne
  obtain ⟨a1, -⟩ := h
  obtain ⟨b1, b2⟩ := h'
  have h2 : slotDir k * ((starRingEnd ℂ) (slotDir k) * p.2) =
      slotDir k' * ((starRingEnd ℂ) (slotDir k') * p.2) := by
    rw [slotDir_mul_conj_cancel, slotDir_mul_conj_cancel]
  generalize (starRingEnd ℂ) (slotDir k) * p.2 = u at a1 h2
  generalize (starRingEnd ℂ) (slotDir k') * p.2 = u' at b1 b2 h2
  have h3 : Real.sqrt 3 < 7 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  rw [abs_le] at b2
  rcases slotDir_eq_mul_of_ne hne with hd | hd
  · rw [hd, mul_assoc] at h2
    have h4 := mul_left_cancel₀ (Complex.exp_ne_zero _) h2
    have h5 : u.re = -1 / 2 * u'.re - Real.sqrt 3 / 2 * u'.im := by
      rw [h4, Complex.mul_re]
    nlinarith
  · rw [hd, mul_assoc] at h2
    have h4 := mul_left_cancel₀ (Complex.exp_ne_zero _) h2
    have h5 : u.re = -1 / 2 * u'.re - -(Real.sqrt 3 / 2) * u'.im := by
      rw [h4, Complex.mul_re]
    nlinarith

/-- The part of a set away from the regions of the slots other than `k`. -/
def slotPart (D : Set (ℝ × ℂ)) (k : Fin 3) : Set (ℝ × ℂ) :=
  {p | p ∈ D ∧ ∀ k', k' ≠ k → p ∉ bandZone k'}

/-- The part of an open set away from the regions of the other slots is open. -/
theorem isOpen_slotPart {D : Set (ℝ × ℂ)} (hD : IsOpen D) (k : Fin 3) :
    IsOpen (slotPart D k) := by
  have e : slotPart D k = D ∩ ⋂ k' : Fin 3, {p | k' ≠ k → p ∉ bandZone k'} := by
    ext p
    simp only [slotPart, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [e]
  refine hD.inter (isOpen_iInter_of_finite fun k' => ?_)
  by_cases hk : k' = k
  · have : {p : ℝ × ℂ | k' ≠ k → p ∉ bandZone k'} = univ :=
      eq_univ_of_forall fun p hne => absurd hk hne
    rw [this]
    exact isOpen_univ
  · have : {p : ℝ × ℂ | k' ≠ k → p ∉ bandZone k'} = (bandZone k')ᶜ := by
      ext p
      exact ⟨fun h => h hk, fun h _ => h⟩
    rw [this]
    exact (isClosed_bandZone k').isOpen_compl

/-- Every point of a set lies in its part away from the regions of all slots but one. -/
theorem exists_mem_slotPart {D : Set (ℝ × ℂ)} {p : ℝ × ℂ} (hp : p ∈ D) :
    ∃ k, p ∈ slotPart D k := by
  by_cases h : ∃ k, p ∈ bandZone k
  · obtain ⟨k, hk⟩ := h
    exact ⟨k, hp, fun k' hk' hpk' => hk' (slot_eq_of_mem_bandZone hpk' hk)⟩
  · exact ⟨0, hp, fun k' _ hpk' => h ⟨k', hpk'⟩⟩

/-! ### The charts are open maps -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Invariance of domain** for maps of open subsets of `ℝ × ℂ` into a manifold of dimension
three, with or without boundary: a continuous injective map of an open set has an open image. -/
theorem isOpen_image_of_injOn_of_finrank_eq_three (I : ModelWithCorners ℝ E H)
    (hdim : Module.finrank ℝ E = 3) {D : Set (ℝ × ℂ)} (hD : IsOpen D) {χ : ℝ × ℂ → M}
    (hχ : ContinuousOn χ D) (hinj : InjOn χ D) : IsOpen (χ '' D) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hdim]; norm_num)
  have hdim' : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ E := by
    rw [hdim, finrank_real_prod_complex]
  have hN : ∀ p : D, ∃ φ : OpenPartialHomeomorph D (ℝ × ℂ), p ∈ φ.source := by
    intro p
    have : Nonempty D := ⟨p⟩
    exact ⟨Topology.IsOpenEmbedding.toOpenPartialHomeomorph _ hD.isOpenEmbedding_subtypeVal,
      by simp⟩
  have hM : ∀ q : M, ∃ ψ : OpenPartialHomeomorph M H, q ∈ ψ.source :=
    fun q => ⟨chartAt _ q, mem_chart_source _ q⟩
  have hcont : Continuous (D.domRestrict χ) := hχ.domRestrict
  have hinj' : Function.Injective (D.domRestrict χ) := hinj.injective
  have h := (Brouwer.isOpenMap_of_continuous_of_injective hdim' I.continuous I.injective hN hM
    hcont hinj').isOpen_range
  have e : range (D.domRestrict χ) = χ '' D := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p, p.2, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩
  rwa [e] at h

variable [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}
  {nl nd nn ne : ℕ} {leaf : Fin nl → Set M}
  {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- A star chart is injective on the part of its domain away from the regions of all slots but
one: two points of the domain with the same image lie in the boxes at two distinct slots. -/
theorem IsAtlas.injOn_slotPart (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (c : Fin nl ⊕ Fin nd ⊕ Fin nn) (k : Fin 3) :
    InjOn (χ c) (slotPart (chartDomain c) k) := by
  intro p hp p' hp' hpp'
  rcases (h.2.2.2.2.2.2.1 c c p p' hp.1 hp'.1).1 hpp' with
    ⟨-, e⟩ | ⟨x, y, hxy, -, hx, hy, q, hq, rfl, rfl⟩
  · exact e
  · exfalso
    have hne : endSlot x ≠ endSlot y := fun hs =>
      hxy (eq_of_endConstituent_eq_of_endSlot_eq (hx.trans hy.symm) hs)
    have h1 := slotRot_mem_bandZone (endSlot x) hq
    have h2 := slotRot_mem_bandZone (endSlot y) (stdOverlap_stdFlip_mem (twist (ends x).1) hq)
    by_cases hk : endSlot x = k
    · exact hp'.2 (endSlot y) (fun e => hne (hk.trans e.symm)) h2
    · exact hp.2 (endSlot x) hk h1

/-- **The star charts are open maps.**  A star chart of an atlas maps every open subset of its
domain onto an open set of the manifold. -/
theorem IsAtlas.isOpen_image (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (c : Fin nl ⊕ Fin nd ⊕ Fin nn) {V : Set (ℝ × ℂ)} (hV : IsOpen V)
    (hVD : V ⊆ chartDomain c) : IsOpen (χ c '' V) := by
  have e : V = ⋃ k, slotPart V k := by
    ext p
    simp only [mem_iUnion]
    exact ⟨fun hp => exists_mem_slotPart hp, fun ⟨k, hk⟩ => hk.1⟩
  rw [e, image_iUnion]
  refine isOpen_iUnion fun k => ?_
  have hsub : slotPart V k ⊆ slotPart (chartDomain c) k := fun p hp => ⟨hVD hp.1, hp.2⟩
  exact isOpen_image_of_injOn_of_finrank_eq_three I (h.finrank_eq c) (isOpen_slotPart hV k)
    ((h.1 c).continuousOn.mono fun p hp => hVD hp.1) ((h.injOn_slotPart c k).mono hsub)

/-- The neighbourhood of a graph clasper covered by an atlas of star charts is open. -/
theorem IsAtlas.isOpen_iUnion_image (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) :
    IsOpen (⋃ c, χ c '' chartDomain c) :=
  isOpen_iUnion fun c => h.isOpen_image c (isOpen_chartDomain c) subset_rfl

end Clasper
