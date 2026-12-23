/-
A band with essential core as a region with collared rim.
-/
import Canon.Bridge.Proofs.AnnulusLemma.BandLevel
import Canon.Lemmas.Manifold3.Retract
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A band as a region

A band of the boundary with a core of infinite order is injective on fundamental groups, and its
closed middle part is a region whose rim has the two halves of the band as collars. This is the
region of the second run of the annulus lemma.

## Main definitions

* `AnnulusLemma.bandCollar`: the two collars.

## Main results

* `AnnulusLemma.injective_map_band`, `AnnulusLemma.injective_map_range`: a band with a core of
  infinite order is injective on fundamental groups.
* `AnnulusLemma.isCollared_closedBand`: the middle part of a band as a region.
-/

open Set Function Topology
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace AnnulusLemma

variable {X : Type} [TopologicalSpace X] (b : C(Circle × ℝ, X))

/-- The group of the cylinder is that of its core. -/
theorem exists_zpow_core (g : FundamentalGroup (Circle × ℝ) ((1 : Circle), (0 : ℝ))) :
    ∃ n : ℤ,
      g = Canon.curveClass ((ContinuousMap.id Circle).prodMk (.const Circle (0 : ℝ))) ^ n := by
  induction g using Path.Homotopic.Quotient.ind with | mk l =>
  obtain ⟨n, hn⟩ := fromPath_mem_zpowers_of_range (ContinuousMap.id (Circle × ℝ)) IsEmbedding.id 0 l
    fun u => ⟨l u, rfl⟩
  exact ⟨n, hn.symm⟩

/-- A band with a core of infinite order is injective on fundamental groups at its base point. -/
theorem injective_map_band_one (hord : ¬ IsOfFinOrder (coreClass b)) :
    Injective (FundamentalGroup.map b ((1 : Circle), (0 : ℝ))) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨n, rfl⟩ := exists_zpow_core g
  have hz : coreClass b ^ n = 1 :=
    (map_zpow (FundamentalGroup.map b ((1 : Circle), (0 : ℝ)))
      (Canon.curveClass ((ContinuousMap.id Circle).prodMk (.const Circle (0 : ℝ)))) n).symm.trans hg
  rw [show n = 0 from by_contra fun hn => hord (isOfFinOrder_iff_zpow_eq_one.2 ⟨n, hn, hz⟩)]
  exact zpow_zero _

/-- A band with a core of infinite order is injective on fundamental groups. -/
theorem injective_map_band (hord : ¬ IsOfFinOrder (coreClass b)) (w : Circle × ℝ) :
    Injective (FundamentalGroup.map b w) := by
  have : PathConnectedSpace Circle :=
    Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
  exact FundamentalGroup.map_injective_of_path b (PathConnectedSpace.somePath _ w)
    (injective_map_band_one b hord)

/-- The inclusion of the band is injective on fundamental groups. -/
theorem injective_map_range (hb : IsEmbedding b) (hord : ¬ IsOfFinOrder (coreClass b))
    (y : range b) : Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(range b, X)) y) := by
  obtain ⟨_, w, rfl⟩ := y
  rw [injective_iff_map_eq_one]
  intro g hg
  induction g using Path.Homotopic.Quotient.ind with | mk l =>
  let e := hb.toHomeomorph
  let y : range b := ⟨b w, mem_range_self w⟩
  let l' : Path w w := (l.map e.symm.continuous).cast (e.symm_apply_apply w).symm
    (e.symm_apply_apply w).symm
  have hl : l'.map e.continuous = l := Path.ext (funext fun u => e.apply_symm_apply (l u))
  have h1 : FundamentalGroup.fromPath (qmk l') = 1 := injective_map_band b hord w (by
    rw [map_one]
    show qmk (l'.map b.continuous) = _
    rw [show l'.map b.continuous = l.map continuous_subtype_val from Path.ext (funext fun u =>
      congrArg Subtype.val (e.apply_symm_apply (l u)))]
    exact hg)
  show qmk l = qmk (Path.refl y)
  rw [← hl]
  exact congrArg (FundamentalGroup.map (⟨e, e.continuous⟩ : C(Circle × ℝ, range b)) w) h1

/-- The collar of the middle part of a band on the side given by a sign. -/
def bandCollar (i : Bool) : Circle × ℝ → X := fun z =>
  b (z.1, bif i then Real.exp z.2 else -Real.exp z.2)

/-- **The middle part of a band is a region with collared rim.** -/
theorem isCollared_closedBand {B : Set X} (hb : IsEmbedding b) (hbB : range b ⊆ B)
    (hbo : IsOpen (Subtype.val ⁻¹' range b : Set B)) (hord : ¬ IsOfFinOrder (coreClass b)) :
    let R := b '' {z | |z.2| ≤ 1}
    IsCompact R ∧ R ⊆ range b ∧
      ∃ hc : ∀ i, IsEmbedding (bandCollar b i), (∀ i, range (bandCollar b i) ⊆ range b) ∧
        (∀ i, IsOpen (Subtype.val ⁻¹' range (bandCollar b i) : Set B)) ∧
        (∀ i, Injective (FundamentalGroup.map
          (⟨bandCollar b i, (hc i).continuous⟩ : C(Circle × ℝ, X)) (1, 0))) ∧
        (∀ i z, bandCollar b i z ∈ R ↔ z.2 ≤ 0) ∧
        (∀ x ∈ R, (∃ i, x ∈ range (bandCollar b i)) ∨ ∃ V, IsOpen V ∧ x ∈ V ∧ V ∩ B ⊆ R) ∧
        (∀ y ∈ range b, y ∈ R ∨ ∃ i, y ∈ range (bandCollar b i)) ∧
        ∀ y ∈ range b, ∃ i,
          (connectedComponentIn (range b) y ∩ range (bandCollar b i)).Nonempty := by
  intro R
  let j : Bool → ℝ → ℝ := fun i s => bif i then Real.exp s else -Real.exp s
  have hje : ∀ i, IsEmbedding fun z : Circle × ℝ => (z.1, j i z.2) := fun i => by
    refine .of_leftInverse (f := fun z : Circle × {s : ℝ // s ≠ 0} => (z.1, Real.log z.2))
      (g := fun z => (z.1, ⟨j i z.2, by cases i <;> simp [j]⟩)) ?_ ?_ ?_ |> fun h =>
        (IsEmbedding.id.prodMap IsEmbedding.subtypeVal).comp h
    · intro z
      cases i <;> simp [j]
    · exact continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).log fun z => z.2.2)
    · cases i <;> simp only [j, cond_true, cond_false] <;> fun_prop
  have hjr : ∀ i, range (fun z : Circle × ℝ => (z.1, j i z.2)) =
      {z | if i then 0 < z.2 else z.2 < 0} := fun i => by
    ext ⟨θ, r⟩
    constructor
    · rintro ⟨z, hz⟩
      rw [← hz]
      cases i <;> simp [j, Real.exp_pos]
    · intro hr
      cases i
      · have h : -Real.exp (Real.log (-r)) = r := by
          rw [Real.exp_log (neg_pos.2 (by simpa using hr)), neg_neg]
        exact ⟨(θ, Real.log (-r)), Prod.ext rfl h⟩
      · exact ⟨(θ, Real.log r), by simp [j, Real.exp_log (by simpa using hr)]⟩
  have hc : ∀ i, IsEmbedding (bandCollar b i) := fun i => hb.comp (hje i)
  have hRc : IsCompact R := by
    have e : {z : Circle × ℝ | |z.2| ≤ 1} = univ ×ˢ Icc (-1 : ℝ) 1 := by
      ext z; simp [abs_le]
    exact (e ▸ isCompact_univ.prod isCompact_Icc).image b.continuous
  have hrange : ∀ i, range (bandCollar b i) = b '' {z | if i then 0 < z.2 else z.2 < 0} :=
    fun i => by
    rw [← hjr i, ← range_comp]
    rfl
  have hside : ∀ z : Circle × ℝ, z.2 ≠ 0 → ∃ i, b z ∈ range (bandCollar b i) := fun z hz => by
    rcases hz.lt_or_gt with h | h
    exacts [⟨false, hrange false ▸ ⟨z, h, rfl⟩⟩, ⟨true, hrange true ▸ ⟨z, h, rfl⟩⟩]
  refine ⟨hRc, image_subset_range _ _, hc, fun i => hrange i ▸ image_subset_range _ _,
    fun i => ?_, fun i => ?_, fun i z => ?_, ?_, ?_, ?_⟩
  · obtain ⟨O, hO, hO'⟩ := isOpen_induced_iff.1 hbo
    have ho : IsOpen {z : Circle × ℝ | if i then 0 < z.2 else z.2 < 0} := by
      cases i
      exacts [isOpen_Iio.preimage continuous_snd, isOpen_Ioi.preimage continuous_snd]
    obtain ⟨O', hO'o, hO''⟩ := hb.isInducing.isOpen_iff.1 ho
    refine isOpen_induced_iff.2 ⟨O ∩ O', hO.inter hO'o, ?_⟩
    ext ⟨x, hx⟩
    rw [hrange]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨z, rfl⟩ := (Set.ext_iff.1 hO' ⟨x, hx⟩).1 h1
      exact ⟨z, (Set.ext_iff.1 hO'' z).1 h2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(Set.ext_iff.1 hO' ⟨b z, hx⟩).2 (mem_range_self z), (Set.ext_iff.1 hO'' z).2 hz⟩
  · let J : C(Circle × ℝ, Circle × ℝ) := ⟨fun z => (z.1, j i z.2), (hje i).continuous⟩
    show Injective (FundamentalGroup.map (b.comp J) (1, 0))
    have hJ : Injective (FundamentalGroup.map J ((1 : Circle), (0 : ℝ))) := by
      let q : C(Circle × ℝ, Circle) := ContinuousMap.fst
      refine Injective.of_comp (f := FundamentalGroup.map q (1, j i 0)) ?_
      intro g h e
      induction g using Path.Homotopic.Quotient.ind with | mk l =>
      induction h using Path.Homotopic.Quotient.ind with | mk l' =>
      rw [← Path.Homotopic.prod_projLeft_projRight (qmk l),
        ← Path.Homotopic.prod_projLeft_projRight (qmk l')]
      congr 1
      exact Subsingleton.elim _ _
    intro g h e
    refine hJ (injective_map_band b hord (J (1, 0)) ?_)
    induction g using Path.Homotopic.Quotient.ind with | mk l =>
    induction h using Path.Homotopic.Quotient.ind with | mk l' => exact e
  · show b (z.1, _) ∈ b '' _ ↔ _
    rw [hb.injective.mem_set_image]
    cases i <;> simp [abs_of_pos, Real.exp_pos]
  · rintro _ ⟨z, hz, rfl⟩
    by_cases h0 : z.2 = 0
    · obtain ⟨O, hO, hO'⟩ := isOpen_induced_iff.1 hbo
      obtain ⟨O', hO'o, hO''⟩ := hb.isInducing.isOpen_iff.1
        (isOpen_Ioo.preimage (continuous_snd : Continuous fun w : Circle × ℝ => w.2) :
          IsOpen {w : Circle × ℝ | w.2 ∈ Ioo (-1 : ℝ) 1})
      have hzO' : b z ∈ O' := (Set.ext_iff.1 hO'' z).2 (by simp [h0])
      refine Or.inr ⟨O ∩ O', hO.inter hO'o,
        ⟨(Set.ext_iff.1 hO' ⟨b z, hbB (mem_range_self z)⟩).2 (mem_range_self z), hzO'⟩, ?_⟩
      rintro x ⟨⟨h1, h2⟩, hx⟩
      obtain ⟨w, rfl⟩ := (Set.ext_iff.1 hO' ⟨x, hx⟩).1 h1
      exact ⟨w, abs_le.2 (Ioo_subset_Icc_self ((Set.ext_iff.1 hO'' w).1 h2)), rfl⟩
    · exact Or.inl (hside z h0)
  · rintro _ ⟨z, rfl⟩
    by_cases h0 : z.2 = 0
    · exact Or.inl ⟨z, by simp [h0], rfl⟩
    · exact Or.inr (hside z h0)
  · intro y hy
    have : PathConnectedSpace Circle :=
      Circle.exp_surjective.pathConnectedSpace Circle.exp.continuous
    refine ⟨true, bandCollar b true (1, 0), ?_, mem_range_self _⟩
    exact (isPreconnected_range b.continuous).subset_connectedComponentIn hy subset_rfl
      ⟨_, rfl⟩

end AnnulusLemma
