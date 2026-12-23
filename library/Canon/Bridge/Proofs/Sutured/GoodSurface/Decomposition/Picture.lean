/-
The boundary picture of a decomposition as a structure on a surface.
-/
import Canon.Bridge.Proofs.Sutured.GoodSurface.Decomposition.PlaneMotion
import Canon.Lemmas.Brouwer.InvarianceOfDimension

/-!
# Boundary pictures

The boundary of a cut manifold is a surface covered by what is left of the annuli and by the two
parts that are to become `R±`, which meet in the curves that need a band.  A picture is this
together with a band about those curves and a collar of the frontier of annuli and band.  Plane
motions which keep the three sets and fix the curves act on pictures.

## Main definitions

* `Sutured.GoodSurface.Picture`, `Sutured.GoodSurface.Picture.map`
* `Sutured.GoodSurface.Picture.Keeps`: the motions that act.
* `Sutured.GoodSurface.Picture.HasModels`: the annuli and either part are half planes where they
  meet off the curves.

## Main results

* `Sutured.GoodSurface.exists_model_in`: a model shrinks into a given neighbourhood.
* `Sutured.GoodSurface.Picture.exists_keeps_chart`: a motion in a chart that keeps the sets there.
-/

open Set Function Topology

noncomputable section

namespace Sutured.GoodSurface

/-- The plane squashed into a small square, each coordinate keeping its sign. -/
def squashPlane (δ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (δ * p.1 / (1 + |p.1|), δ * p.2 / (1 + |p.2|))

theorem continuous_squashPlane (δ : ℝ) : Continuous (squashPlane δ) := by
  have h : Continuous fun x : ℝ => δ * x / (1 + |x|) :=
    (continuous_const.mul continuous_id).div (continuous_const.add continuous_abs)
      fun x => by positivity
  exact (h.comp continuous_fst).prodMk (h.comp continuous_snd)

theorem squashPlane_zero (δ : ℝ) : squashPlane δ 0 = 0 := by
  simp [squashPlane]

theorem squashPlane_snd_nonneg_iff {δ : ℝ} (hδ : 0 < δ) (p : ℝ × ℝ) :
    0 ≤ (squashPlane δ p).2 ↔ 0 ≤ p.2 := by
  have h : 0 < 1 + |p.2| := by positivity
  simp [squashPlane, le_div_iff₀ h, mul_nonneg_iff_of_pos_left hδ]

theorem squashPlane_snd_nonpos_iff {δ : ℝ} (hδ : 0 < δ) (p : ℝ × ℝ) :
    (squashPlane δ p).2 ≤ 0 ↔ p.2 ≤ 0 := by
  have h : 0 < 1 + |p.2| := by positivity
  simp [squashPlane, div_le_iff₀ h, mul_nonpos_iff_pos_imp_nonpos, hδ, hδ.le]

theorem isOpenEmbedding_squashPlane {δ : ℝ} (hδ : 0 < δ) : IsOpenEmbedding (squashPlane δ) := by
  have hs : StrictMono fun x : ℝ => δ * x / (1 + |x|) := by
    intro x y hxy
    show δ * x / (1 + |x|) < δ * y / (1 + |y|)
    rw [div_lt_div_iff₀ (by positivity) (by positivity), mul_assoc, mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ hδ
    rcases abs_cases x with ⟨ex, hx⟩ | ⟨ex, hx⟩ <;> rcases abs_cases y with ⟨ey, hy⟩ | ⟨ey, hy⟩ <;>
      rw [ex, ey] <;> nlinarith [mul_nonneg (sub_nonneg.2 hxy.le) (abs_nonneg x)]
  refine Brouwer.isOpenEmbedding_of_injective_of_finrank_eq rfl (continuous_squashPlane δ) ?_
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  exact Prod.ext (hs.injective (congrArg Prod.fst h)) (hs.injective (congrArg Prod.snd h))

theorem abs_squashPlane_lt {δ : ℝ} (hδ : 0 < δ) (p : ℝ × ℝ) :
    |(squashPlane δ p).1| < δ ∧ |(squashPlane δ p).2| < δ := by
  have h : ∀ x : ℝ, |δ * x / (1 + |x|)| < δ := fun x => by
    rw [abs_div, abs_mul, abs_of_pos hδ, abs_of_pos (by positivity : 0 < 1 + |x|),
      div_lt_iff₀ (by positivity)]
    linarith [mul_pos hδ (by norm_num : (0 : ℝ) < 1)]
  exact ⟨h _, h _⟩

variable {X : Type*} [TopologicalSpace X]

/-- A model of a point on a frontier shrinks into a given neighbourhood of the point. -/
theorem exists_model_in {f : ℝ × ℝ → X} (hf : IsOpenEmbedding f) {N : Set X} (hN : N ∈ 𝓝 (f 0)) :
    ∃ δ > 0, IsOpenEmbedding (f ∘ squashPlane δ) ∧ range (f ∘ squashPlane δ) ⊆ N := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hf.continuous.continuousAt.preimage_mem_nhds hN)
  refine ⟨δ, hδ, hf.comp (isOpenEmbedding_squashPlane hδ), ?_⟩
  rintro _ ⟨p, rfl⟩
  refine hball ?_
  rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_lt (abs_squashPlane_lt hδ p).1 (abs_squashPlane_lt hδ p).2

/-- A covering of a space by the annuli and two parts with a band about the curves in which the
parts meet and a collar of the frontier of annuli and band, its ends indexed by `E`. -/
structure Picture (X E : Type*) [TopologicalSpace X] [TopologicalSpace E] where
  /-- The annuli. -/
  annuli : Set X
  /-- The parts `R₊` and `R₋`. -/
  part : ℤˣ → Set X
  isClosed_annuli : IsClosed annuli
  isClosed_part : ∀ σ, IsClosed (part σ)
  cover : ∀ x, x ∈ annuli ∨ ∃ σ, x ∈ part σ
  /-- The band. -/
  band : ↥(part 1 ∩ part (-1)) × Icc (-1 : ℝ) 1 → X
  isEmbedding_band : IsEmbedding band
  band_zero : ∀ z, band (z, ⟨0, by norm_num⟩) = z
  mem_annuli : ∀ a, band a ∈ annuli → (a.1 : X) ∈ annuli
  /-- The collar of the frontier of annuli and band. -/
  collar : E × ℝ → X
  isOpenEmbedding_collar : IsOpenEmbedding collar
  collar_mem_iff : ∀ q, collar q ∈ annuli ∪ range band ↔ q.2 ≤ 0
  frontier_subset : ∀ x ∈ annuli ∪ range band,
    annuli ∪ range band ∈ 𝓝 x ∨ ∃ e, collar (e, 0) = x

namespace Picture

variable {E : Type*} [TopologicalSpace E] (p : Picture X E)

/-- The curves in which the parts meet. -/
def curves : Set X :=
  p.part 1 ∩ p.part (-1)

theorem isClosed_curves : IsClosed p.curves :=
  (p.isClosed_part 1).inter (p.isClosed_part (-1))

theorem mem_curves {σ : ℤˣ} {x : X} (h : x ∈ p.part σ) (h' : x ∈ p.part (-σ)) : x ∈ p.curves := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  exacts [⟨h, h'⟩, ⟨by simpa using h', h⟩]

theorem mem_part {x : X} (h : x ∈ p.curves) (σ : ℤˣ) : x ∈ p.part σ := by
  rcases Int.units_eq_one_or σ with rfl | rfl
  exacts [h.1, h.2]

theorem curves_subset_range_band : p.curves ⊆ range p.band :=
  fun x hx => ⟨_, p.band_zero ⟨x, hx⟩⟩

theorem band_mem_curves {a} (h : p.band a ∈ p.curves) : (a.2 : ℝ) = 0 := by
  have e : p.band (⟨p.band a, h⟩, ⟨0, by norm_num⟩) = p.band a := p.band_zero _
  exact (congrArg (fun b => (b.2 : ℝ)) (p.isEmbedding_band.injective e)).symm

/-- A plane motion keeps a picture if it keeps the three sets and fixes the curves. -/
structure Keeps (ψ : X ≃ₜ X) : Prop where
  isPlaneMotion : IsPlaneMotion ψ
  mem_annuli_iff : ∀ x, ψ x ∈ p.annuli ↔ x ∈ p.annuli
  mem_part_iff : ∀ σ x, ψ x ∈ p.part σ ↔ x ∈ p.part σ
  apply_eq : ∀ x ∈ p.curves, ψ x = x

theorem keeps_refl : p.Keeps (Homeomorph.refl X) :=
  ⟨.refl, fun _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => rfl⟩

variable {p}

theorem Keeps.trans {φ ψ : X ≃ₜ X} (hφ : p.Keeps φ) (hψ : p.Keeps ψ) : p.Keeps (φ.trans ψ) where
  isPlaneMotion := .trans hφ.isPlaneMotion hψ.isPlaneMotion
  mem_annuli_iff x := (hψ.mem_annuli_iff _).trans (hφ.mem_annuli_iff x)
  mem_part_iff σ x := (hψ.mem_part_iff σ _).trans (hφ.mem_part_iff σ x)
  apply_eq x hx := by
    show ψ (φ x) = x
    rw [hφ.apply_eq x hx, hψ.apply_eq x hx]

theorem Keeps.mem_core_iff {ψ : X ≃ₜ X} (hψ : p.Keeps ψ) (x : X) :
    x ∈ p.annuli ∪ range (ψ ∘ p.band) ↔ ψ.symm x ∈ p.annuli ∪ range p.band := by
  refine or_congr ?_ ?_
  · conv_lhs => rw [← ψ.apply_symm_apply x, hψ.mem_annuli_iff]
  · constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, (ψ.symm_apply_apply _).symm⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, by rw [comp_apply, ha, ψ.apply_symm_apply]⟩

/-- A motion moves the band and the collar. -/
def map (p : Picture X E) {ψ : X ≃ₜ X} (hψ : p.Keeps ψ) : Picture X E where
  annuli := p.annuli
  part := p.part
  isClosed_annuli := p.isClosed_annuli
  isClosed_part := p.isClosed_part
  cover := p.cover
  band := ψ ∘ p.band
  isEmbedding_band := ψ.isEmbedding.comp p.isEmbedding_band
  band_zero z := by rw [comp_apply, p.band_zero, hψ.apply_eq _ z.2]
  mem_annuli a h := p.mem_annuli a ((hψ.mem_annuli_iff _).1 h)
  collar := ψ ∘ p.collar
  isOpenEmbedding_collar := ψ.isOpenEmbedding.comp p.isOpenEmbedding_collar
  collar_mem_iff q := by
    rw [hψ.mem_core_iff, comp_apply, ψ.symm_apply_apply, p.collar_mem_iff]
  frontier_subset x hx := by
    rw [hψ.mem_core_iff] at hx
    rcases p.frontier_subset _ hx with h | ⟨e, he⟩
    · refine Or.inl (Filter.mem_of_superset (ψ.symm.continuous.continuousAt.preimage_mem_nhds h) ?_)
      exact fun y hy => (hψ.mem_core_iff y).2 hy
    · exact Or.inr ⟨e, by rw [comp_apply, he, ψ.apply_symm_apply]⟩

variable (p)

/-- A motion in a chart that keeps the sets there keeps the picture. -/
theorem exists_keeps_chart [T2Space X] {f : ℝ × ℝ → X} (hf : IsOpenEmbedding f)
    (r : ℝ × ℝ ≃ₜ ℝ × ℝ) {C : Set (ℝ × ℝ)} (hC : IsCompact C) (hout : ∀ x ∉ C, r x = x)
    (hann : ∀ x, f (r x) ∈ p.annuli ↔ f x ∈ p.annuli)
    (hpart : ∀ σ x, f (r x) ∈ p.part σ ↔ f x ∈ p.part σ)
    (hcur : ∀ x, f x ∈ p.curves → r x = x) :
    ∃ ψ : X ≃ₜ X, p.Keeps ψ ∧ (∀ x, ψ (f x) = f (r x)) ∧ ∀ y ∉ f '' C, ψ y = y := by
  obtain ⟨ψ, hψ, hin, hfix⟩ := exists_planeMotion hf r hC hout
  have hfix' : ∀ y ∉ range f, ψ y = y := fun y hy =>
    hfix y fun h => hy (image_subset_range f C h)
  refine ⟨ψ, ⟨hψ, apply_mem_iff_of_chart hin hfix' hann,
    fun σ => apply_mem_iff_of_chart hin hfix' (hpart σ), fun y hy => ?_⟩, hin, hfix⟩
  by_cases hy' : y ∈ range f
  · obtain ⟨x, rfl⟩ := hy'
    rw [hin, hcur x hy]
  · exact hfix' y hy'

/-- Where the annuli meet a part off the curves, they are two half planes. -/
def HasModels : Prop :=
  ∀ σ, ∀ x ∈ p.annuli, x ∈ p.part σ → x ∉ p.curves →
    ∃ f : ℝ × ℝ → X, IsOpenEmbedding f ∧ f 0 = x ∧ (∀ q, f q ∈ p.annuli ↔ q.2 ≤ 0) ∧
      ∀ q, f q ∈ p.part σ ↔ 0 ≤ q.2

end Picture

end Sutured.GoodSurface
