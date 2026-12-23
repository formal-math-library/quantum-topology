/-
Vector fields on an oriented three-manifold which complete given frames of two vectors to positive
frames.
-/
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.Twist.CrossField

/-!
# Fields completing frames along compact curves to positive frames

Along finitely many compact pieces of curves let two continuous fields be given, and on a closed
set a field which completes them there to positive frames.  If at every other point some vector
completes all the pairs given there, a smooth field of the manifold completes all of them and is
the given one on the closed set, since positivity is a convex and open condition.

## Main results

* `GilmerMasbaum.exists_nhds_forall_isPositiveFrame`: positivity is open along a compact curve.
* `GilmerMasbaum.exists_positiveSection`: the field.
-/

noncomputable section

open Set Module Bundle Filter
open scoped Manifold ContDiff Topology

namespace GilmerMasbaum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Positivity of a triple is the positivity of a continuous function. -/
theorem exists_continuous_isPositiveFrame_iff (h3 : finrank ℝ E = 3)
    (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    ∃ F : E × E × E → ℝ, Continuous F ∧ ∀ a b c,
      Canon.IsPositiveFrame o (Canon.frameTriple h3 a b c) ↔ 0 < F (a, b, c) := by
  induction o using Module.Ray.ind with | h f hf =>
  let e := finBasisOfFinrankEq ℝ E h3
  let g : E [⋀^Fin 3]→ₗ[ℝ] ℝ := f.domDomCongr (finCongr h3)
  refine ⟨fun p => g e * e.det ![p.1, p.2.1, p.2.2], continuous_const.mul ?_, fun a b c => ?_⟩
  · simp only [Basis.det_apply]
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    have hcoord : Continuous fun v : E => e.repr v i :=
      ((e.coord i).continuous_of_finiteDimensional :)
    fin_cases j
    exacts [hcoord.comp continuous_fst, hcoord.comp (continuous_fst.comp continuous_snd),
      hcoord.comp (continuous_snd.comp continuous_snd)]
  · rw [Canon.isPositiveFrame_rayOfNeZero]
    show 0 < g ![a, b, c] ↔ _
    conv_lhs => rw [g.eq_smul_basis_det e]
    rfl

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **Positivity is open along a compact curve.** -/
theorem exists_nhds_forall_isPositiveFrame (h3 : finrank ℝ E = 3)
    (o : Canon.ManifoldOrientation I M) {K : Set ℝ} (hK : IsCompact K) {γ : ℝ → M}
    {A B : ℝ → E} (hA : ContinuousOn (fun s => (⟨γ s, A s⟩ : TangentBundle I M)) K)
    (hB : ContinuousOn (fun s => (⟨γ s, B s⟩ : TangentBundle I M)) K) {x₀ : M} {U : Set M}
    (hU : U ∈ 𝓝 x₀) {v : M → E}
    (hv : ContinuousOn (fun y => (⟨y, v y⟩ : TangentBundle I M)) U)
    (hpos : ∀ s ∈ K, γ s = x₀ →
      Canon.IsPositiveFrame (o.orient x₀) (Canon.frameTriple h3 (A s) (B s) (v x₀))) :
    ∀ᶠ y in 𝓝 x₀, ∀ s ∈ K, γ s = y →
      Canon.IsPositiveFrame (o.orient y) (Canon.frameTriple h3 (A s) (B s) (v y)) := by
  have := I.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace H M
  obtain ⟨F, hF, hFiff⟩ := exists_continuous_isPositiveFrame_iff h3 (o.orient x₀)
  let e := trivializationAt E (TangentSpace I (M := M)) x₀
  obtain ⟨V, hV, hVU, hVc⟩ := local_compact_nhds (inter_mem (inter_mem hU
    (o.eventually_preserves x₀)) ((chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)))
  let D : M → E →L[ℝ] E := fun y => tangentCoordChange I y x₀ y
  have hD : ∀ y ∈ V, ∀ w : E, (e (⟨y, w⟩ : TangentBundle I M)).2 = D y w := fun y hy w => by
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) e
      (show y ∈ e.baseSet from (hVU hy).2) w,
      TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (hVU hy).2]
    rfl
  have hkey : ∀ y ∈ V, ∀ a b c : E,
      Canon.IsPositiveFrame (o.orient y) (Canon.frameTriple h3 a b c) ↔
        0 < F (D y a, D y b, D y c) := fun y hy a b c =>
    ((hVU hy).1.2.isPositiveFrame_frameTriple (h' := h3) (h := h3) a b c).symm.trans
      (hFiff _ _ _)
  have hγ : ContinuousOn γ K :=
    (FiberBundle.continuous_proj E (TangentSpace I (M := M))).comp_continuousOn hA
  have hc : IsCompact (K ∩ γ ⁻¹' V) :=
    hK.of_isClosed_subset (hγ.preimage_isClosed_of_isClosed hK.isClosed hVc.isClosed)
      inter_subset_left
  have hread : ∀ {w : ℝ → E}, ContinuousOn (fun s => (⟨γ s, w s⟩ : TangentBundle I M))
      (K ∩ γ ⁻¹' V) → ContinuousOn (fun s => D (γ s) (w s)) (K ∩ γ ⁻¹' V) := by
    intro w hw
    refine (continuous_snd.comp_continuousOn (e.continuousOn.comp hw fun s hs => ?_)).congr
      fun s hs => (hD _ hs.2 _).symm
    exact e.mem_source.2 (hVU hs.2).2
  have hG : ContinuousOn (fun s => F (D (γ s) (A s), D (γ s) (B s), D (γ s) (v (γ s))))
      (K ∩ γ ⁻¹' V) :=
    hF.comp_continuousOn ((hread (hA.mono inter_subset_left)).prodMk
      ((hread (hB.mono inter_subset_left)).prodMk (hread (hv.comp (hγ.mono inter_subset_left)
        fun s hs => (hVU hs.2).1.1))))
  obtain ⟨S, hS⟩ : ∃ S, S = (K ∩ γ ⁻¹' V) ∩
      (fun s => F (D (γ s) (A s), D (γ s) (B s), D (γ s) (v (γ s)))) ⁻¹' Iic 0 := ⟨_, rfl⟩
  have hSc : IsCompact S := hc.of_isClosed_subset
    (hS ▸ hG.preimage_isClosed_of_isClosed hc.isClosed isClosed_Iic) (hS ▸ inter_subset_left)
  have hSi : IsClosed (γ '' S) :=
    (hSc.image_of_continuousOn (hγ.mono (hS ▸ inter_subset_left.trans inter_subset_left))).isClosed
  have hx : x₀ ∉ γ '' S := by
    rintro ⟨s, hs, hsx⟩
    rw [hS] at hs
    have hp := (hkey _ hs.1.2 _ _ _).1 (show Canon.IsPositiveFrame (o.orient (γ s))
      (Canon.frameTriple h3 (A s) (B s) (v (γ s))) by rw [hsx]; exact hpos s hs.1.1 hsx)
    exact absurd hs.2 (not_le.2 hp)
  filter_upwards [hV, hSi.isOpen_compl.mem_nhds hx] with y hy hy' s hs hsy
  subst hsy
  refine (hkey _ hy _ _ _).2 (not_le.1 fun hle => hy' (mem_image_of_mem γ ?_))
  rw [hS]
  exact ⟨⟨hs, hy⟩, hle⟩

/-- **A field completing frames to positive ones.**  Pairs of continuous fields along finitely
many compact pieces of curves are completed to positive frames by one smooth field, equal to a
given one on a closed set, if the given one completes them there and at every other point some
vector completes those given at the point. -/
theorem exists_positiveSection [SigmaCompactSpace M] (h3 : finrank ℝ E = 3)
    (o : Canon.ManifoldOrientation I M) {ι : Type*} [Finite ι] {K : ι → Set ℝ}
    (hK : ∀ q, IsCompact (K q)) {γ : ι → ℝ → M} {A B : ι → ℝ → E}
    (hA : ∀ q, ContinuousOn (fun s => (⟨γ q s, A q s⟩ : TangentBundle I M)) (K q))
    (hB : ∀ q, ContinuousOn (fun s => (⟨γ q s, B q s⟩ : TangentBundle I M)) (K q))
    {K₀ U₀ : Set M} (hK₀ : IsClosed K₀) (hU₀ : IsOpen U₀) (hKU : K₀ ⊆ U₀) {Z : M → E}
    (hZ : ContMDiffOn I I.tangent ∞ (fun y => (⟨y, Z y⟩ : TangentBundle I M)) U₀)
    (hZpos : ∀ q, ∀ s ∈ K q, γ q s ∈ K₀ → Canon.IsPositiveFrame (o.orient (γ q s))
      (Canon.frameTriple h3 (A q s) (B q s) (Z (γ q s))))
    (hne : ∀ x ∉ K₀, ∃ v : E, ∀ q, ∀ s ∈ K q, γ q s = x →
      Canon.IsPositiveFrame (o.orient x) (Canon.frameTriple h3 (A q s) (B q s) v)) :
    ∃ W : M → E, ContMDiff I I.tangent ∞ (fun y => (⟨y, W y⟩ : TangentBundle I M)) ∧
      (∀ x ∈ K₀, W x = Z x) ∧ ∀ q, ∀ s ∈ K q, Canon.IsPositiveFrame (o.orient (γ q s))
        (Canon.frameTriple h3 (A q s) (B q s) (W (γ q s))) := by
  let t : ∀ x : M, Set (TangentSpace I x) := fun x => {v : E | (x ∈ K₀ → v = Z x) ∧ ∀ q,
    ∀ s ∈ K q, γ q s = x →
      Canon.IsPositiveFrame (o.orient x) (Canon.frameTriple h3 (A q s) (B q s) v)}
  have hconv : ∀ x, Convex ℝ (t x) := fun x v hv w hw r s hr hs hrs => by
    refine ⟨fun hx => ?_, fun q σ hσ he => Canon.convex_setOf_isPositiveFrame h3 (o.orient x)
      (A q σ) (B q σ) (hv.2 q σ hσ he) (hw.2 q σ hσ he) hr hs hrs⟩
    show r • (v : E) + s • (w : E) = Z x
    rw [hv.1 hx, hw.1 hx]
    exact Convex.combo_self hrs (Z x : E)
  obtain ⟨W, hW⟩ := exists_contMDiffSection_forall_mem_convex_of_local (n := ⊤) I
    (fun x : M => TangentSpace I x) t hconv fun x₀ => by
    by_cases hx₀ : x₀ ∈ K₀
    · have hev : ∀ᶠ y in 𝓝 x₀, ∀ q, ∀ s ∈ K q, γ q s = y → Canon.IsPositiveFrame (o.orient y)
          (Canon.frameTriple h3 (A q s) (B q s) (Z y)) := eventually_all.2 fun q =>
        exists_nhds_forall_isPositiveFrame h3 o (hK q) (hA q) (hB q)
          (hU₀.mem_nhds (hKU hx₀)) hZ.continuousOn fun s hs he => he ▸ hZpos q s hs (he ▸ hx₀)
      exact ⟨_, inter_mem (hU₀.mem_nhds (hKU hx₀)) hev, Z, hZ.mono inter_subset_left,
        fun y hy => ⟨fun _ => rfl, hy.2⟩⟩
    · obtain ⟨w, hw⟩ := hne x₀ hx₀
      let e := trivializationAt E (TangentSpace I (M := M)) x₀
      let s : ∀ y : M, TangentSpace I y := fun y => e.symm y (e (⟨x₀, w⟩ : TangentBundle I M)).2
      have hb : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt _ _ x₀
      have hs : ContMDiffOn I I.tangent ∞ (fun y => (⟨y, s y⟩ : TangentBundle I M)) e.baseSet :=
        (e.contMDiffOn_section_baseSet_iff (n := ∞) (IB := I) (F := E) (s := s)).2
          ((contMDiffOn_const (c := (e (⟨x₀, w⟩ : TangentBundle I M)).2)).congr fun y hy =>
            (congrArg Prod.snd (e.apply_mk_symm hy (e (⟨x₀, w⟩ : TangentBundle I M)).2) :))
      have hs₀ : s x₀ = w := e.symm_apply_apply_mk hb w
      have hev : ∀ᶠ y in 𝓝 x₀, ∀ q, ∀ σ ∈ K q, γ q σ = y → Canon.IsPositiveFrame (o.orient y)
          (Canon.frameTriple h3 (A q σ) (B q σ) (s y)) := eventually_all.2 fun q =>
        exists_nhds_forall_isPositiveFrame h3 o (hK q) (hA q) (hB q)
          (e.open_baseSet.mem_nhds hb) hs.continuousOn fun σ hσ he => hs₀.symm ▸ hw q σ hσ he
      exact ⟨_, inter_mem (inter_mem (e.open_baseSet.mem_nhds hb)
        (hK₀.isOpen_compl.mem_nhds hx₀)) hev, s, hs.mono fun y hy => hy.1.1,
        fun y hy => ⟨fun h => absurd h hy.1.2, hy.2⟩⟩
  exact ⟨fun x => W x, W.contMDiff, fun x hx => (hW x).1 hx, fun q s hs => (hW _).2 q s hs rfl⟩

end GilmerMasbaum

end
