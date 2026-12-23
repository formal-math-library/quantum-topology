import Canon.Lemmas.Bordism.Higher.ColouredBoxImage
import Canon.Lemmas.Bordism.Higher.SubmersiveImage

/-!
# The part of a family of bordisms in the half-space

The part in the half-space of a family of embedded bordisms that crosses the wall transversally is,
like the family itself, open and closed over the box directions from `i` on, if its points lie over
intervals of the direction `i` and avoid the outer intervals in the directions before `i`.  So it is
empty as soon as one of its members is.

## Main definitions and results

* `HigherBord.IsSubmersiveOnAt.prod_functional`: a submersion with a function added that changes
  along its fibres.
* `HigherBord.firstCoord`: the coordinate that defines the half-space.
* `HigherBord.PBordSimplex.image_upperCoords_halfSpace_mem_nhds`: the part is open over the box.
* `HigherBord.PBordSimplex.inter_halfSpace_eq_empty`: it is empty if one of its members is.
-/

open Filter Topology

namespace HigherBord

/-- A linear map on a submanifold that is submersive stays so with a function added that changes
along its fibres. -/
theorem IsSubmersiveOnAt.prod_functional {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup G] [Module ℝ G] {m : ℕ} {S : Set E} {p : E →ₗ[ℝ] G} {D : Submodule ℝ G} {x : E}
    (h : IsSubmersiveOnAt m S p D x) (φ : E →ₗ[ℝ] ℝ) {e₀ : E} (he₀ : e₀ ∈ tangentSpace S x)
    (hp : p e₀ = 0) (hφ : φ e₀ ≠ 0) : IsSubmersiveOnAt m S (p.prod φ) (D.prod ⊤) x := by
  obtain ⟨hx, c, F, hc, hF, hmaps, honto⟩ := h
  refine ⟨hx, c, F, hc, hF, fun e he => ⟨hmaps e he, trivial⟩, fun w hw => ?_⟩
  obtain ⟨e₁, he₁, hpe₁⟩ := honto w.1 hw.1
  have h₀ : fderiv ℝ F x e₀ = 0 := tangentSpace_le_ker hF he₀
  refine ⟨e₁ + ((w.2 - φ e₁) / φ e₀) • e₀, by simp [he₁, h₀], Prod.ext ?_ ?_⟩
  · simp [hpe₁, hp]
  · simp [hφ]

variable {r n d l m : ℕ} {k : Fin d → ℕ}

/-- The first coordinate in `ℝ^∞` of a vector of `ℝ^r`. -/
noncomputable def firstCoord (r : ℕ) : (Fin r → ℝ) →ₗ[ℝ] ℝ :=
  if h : 0 < r then LinearMap.proj ⟨0, h⟩ else 0

theorem isClosed_setOf_firstCoord_nonneg (r d l : ℕ) :
    IsClosed {x : Total r d l | 0 ≤ firstCoord r x.1} :=
  isClosed_le continuous_const ((firstCoord r).continuous_of_finiteDimensional.comp continuous_fst)

/-- **The part in the half-space is open over the box.**  Over an interval of the direction `i` the
part in the half-space of a family of bordisms that crosses the wall transversally projects onto a
neighbourhood in the box coordinates `i, …, d` and the simplex. -/
theorem PBordSimplex.image_upperCoords_halfSpace_mem_nhds (σ : PBordSimplex r n d k l) (i : Fin d)
    (j : Fin (k i + 1)) {x : Total r d l} (hx : x ∈ σ.M) (h1 : (σ.I i).a j x.2.2 ≤ x.2.1 i)
    (h2 : x.2.1 i ≤ (σ.I i).b j x.2.2) (h0 : 0 ≤ firstCoord r x.1)
    (htr : firstCoord r x.1 = 0 → ∃ v ∈ verticalSpace σ.M x, firstCoord r v.1 ≠ 0 ∧
      ∀ i' : Fin d, i ≤ i' → v.2 i' = 0) :
    (fun x : Total r d l => upperCoords i x.2) '' (σ.M ∩ {x | 0 ≤ firstCoord r x.1}) ∈
      𝓝 (upperCoords i x.2) := by
  have hsub := σ.cut_submersive i j x hx h1 h2
  let φ : Ambient r d l →ₗ[ℝ] ℝ := (firstCoord r).comp (LinearMap.fst ℝ _ _)
  -- the values of the projection
  let ψ : ({j : Fin d // i ≤ j} → ℝ) × ExtSimplex l →
      ({j : Fin d // i ≤ j} → ℝ) × (Fin (l + 1) → ℝ) := fun q => (q.1, q.2.1)
  have hψ : Continuous ψ := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hD (q q' : ({j : Fin d // i ≤ j} → ℝ) × ExtSimplex l) :
      ψ q - ψ q' ∈ Submodule.prod ⊤ (simplexDirection l) := by
    refine ⟨trivial, (mem_simplexDirection _).2 ?_⟩
    change ∑ j, (q.2.1 j - q'.2.1 j) = 0
    rw [Finset.sum_sub_distrib, q.2.2, q'.2.2, sub_self]
  have hψi {q q' : ({j : Fin d // i ≤ j} → ℝ) × ExtSimplex l} (h : ψ q = ψ q') : q = q' :=
    Prod.ext (congrArg (fun e => e.1) h) (Subtype.ext (congrArg (fun e => e.2) h))
  obtain h0 | h0 := h0.lt_or_eq
  · have hW : {e : Ambient r d l | 0 < φ e} ∈ 𝓝 x.toAmbient :=
      (isOpen_lt continuous_const φ.continuous_of_finiteDimensional).mem_nhds h0
    filter_upwards [(hψ.tendsto (upperCoords i x.2)).eventually (hsub.eventually_exists_eq
      (by rintro _ ⟨y, -, rfl⟩; exact hD (upperCoords i y.2) (upperCoords i x.2)) hW)] with q hq
    obtain ⟨_, ⟨⟨y, hy, rfl⟩, hy0⟩, hyq⟩ := hq (hD q (upperCoords i x.2))
    have hy0 : 0 < firstCoord r y.1 := hy0
    exact ⟨y, ⟨hy, hy0.le⟩, hψi hyq⟩
  · obtain ⟨v, hv, hv0, hvi⟩ := htr h0.symm
    have hsub' := hsub.prod_functional φ hv (Prod.ext (funext fun i' => hvi i'.1 i'.2) rfl) hv0
    have hc : Continuous fun q => (ψ q, (0 : ℝ)) := hψ.prodMk continuous_const
    have hx' : (ψ (upperCoords i x.2), (0 : ℝ)) = (cutProj r d l i).prod φ x.toAmbient :=
      Prod.ext rfl h0
    filter_upwards [(hc.tendsto (upperCoords i x.2)).eventually (hx' ▸ hsub'.eventually_exists_eq
      (by rintro _ ⟨y, -, rfl⟩; exact ⟨hD (upperCoords i y.2) (upperCoords i x.2), trivial⟩)
      Filter.univ_mem)] with q hq
    obtain ⟨_, ⟨⟨y, hy, rfl⟩, -⟩, hyq⟩ := hq (hx' ▸ ⟨hD q (upperCoords i x.2), trivial⟩)
    exact ⟨y, ⟨hy, (congrArg (fun e => e.2) hyq).ge⟩, hψi (congrArg (fun e => e.1) hyq)⟩

/-- **When the part in the half-space is empty.**  The part in the half-space of a family of
bordisms that crosses the wall transversally is empty as soon as it has no point over some
parameter, if it lies over intervals of the direction `i` and avoids the first and the last interval
in the directions before `i`. -/
theorem PBordSimplex.inter_halfSpace_eq_empty (σ : PBordSimplex r n d k l) (i : Fin d)
    (hmem : ∀ x ∈ σ.M ∩ {x | 0 ≤ firstCoord r x.1},
      ∃ j, (σ.I i).a j x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (σ.I i).b j x.2.2)
    (hout : ∀ x ∈ σ.M ∩ {x | 0 ≤ firstCoord r x.1}, ∀ i' < i,
      (σ.I i').b 0 x.2.2 ≤ x.2.1 i' ∧ x.2.1 i' ≤ (σ.I i').a (Fin.last (k i')) x.2.2)
    (htr : ∀ x ∈ σ.M, firstCoord r x.1 = 0 → ∃ v ∈ verticalSpace σ.M x, firstCoord r v.1 ≠ 0 ∧
      ∀ i' : Fin d, i ≤ i' → v.2 i' = 0)
    {s : ExtSimplex l} (hs : ∀ x ∈ σ.M ∩ {x | 0 ≤ firstCoord r x.1}, x.2.2 ≠ s) :
    σ.M ∩ {x | 0 ≤ firstCoord r x.1} = ∅ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hne
  have hsub : upperCoords i '' boxFamily σ.I ⊆
      (fun x : Total r d l => upperCoords i x.2) '' (σ.M ∩ {x | 0 ≤ firstCoord r x.1}) := by
    refine ((isPreconnected_boxFamily σ.I).image _
      (continuous_upperCoords i).continuousOn).subset_of_closure_inter_subset ?_
      ⟨upperCoords i x.2, ⟨x.2, σ.subset_box x hx.1, rfl⟩, x, hx, rfl⟩ ?_
    · rw [isOpen_iff_mem_nhds]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨j, h1, h2⟩ := hmem x hx
      exact σ.image_upperCoords_halfSpace_mem_nhds i j hx.1 h1 h2 hx.2 (htr x hx.1)
    · rintro q ⟨hq, hbox⟩
      exact σ.mem_image_upperCoords_inter_of_mem_closure i
        (isClosed_setOf_firstCoord_nonneg r d l) hout hq hbox
  have hbox : ((fun i => ((σ.I i).a 0 s + (σ.I i).b (Fin.last (k i)) s) / 2, s) :
      (Fin d → ℝ) × ExtSimplex l) ∈ boxFamily σ.I := fun i => by
    have hab : (σ.I i).a 0 s < (σ.I i).b (Fin.last (k i)) s :=
      ((σ.I i).lt 0 s).trans_le ((σ.I i).b_mono 0 _ (Fin.zero_le _) s)
    change (σ.I i).a 0 s < ((σ.I i).a 0 s + (σ.I i).b (Fin.last (k i)) s) / 2 ∧
      ((σ.I i).a 0 s + (σ.I i).b (Fin.last (k i)) s) / 2 < (σ.I i).b (Fin.last (k i)) s
    constructor <;> linarith
  obtain ⟨y, hy, hys⟩ := hsub ⟨_, hbox, rfl⟩
  exact hs y hy (congrArg Prod.snd hys)

end HigherBord
