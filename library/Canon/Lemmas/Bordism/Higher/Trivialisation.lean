/-
Triviality of a family of embedded bordisms over an extended simplex.
-/
import Canon.Lemmas.Analysis.LineTransport
import Canon.Lemmas.Bordism.Higher.PBordSimplex
import Canon.Lemmas.Bordism.Higher.TangentField

/-!
# Simplices of embedded bordisms are trivial families

An `l`-simplex of the spaces of embedded bordisms is a family of submanifolds over the extended
simplex, proper over the family of boxes and submersive over the extended simplex, but not
proper over the extended simplex itself.  The cut conditions at the two outer intervals of each
direction make up for this: near the walls of the boxes a connection can be chosen that keeps
the relative position in the box, so that parallel transport along straight lines of the extended
simplex never runs into a wall.  Hence the family is trivial.

## Main results

* `HigherBord.PBordSimplex.exists_connection`: a connection whose transport curves exist along
  every straight line of the extended simplex and stay in the family.
* `HigherBord.PBordSimplex.exists_trivialization`: the family is diffeomorphic, over the
  extended simplex, to the product of any of its fibres with the extended simplex.
-/

open Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace HigherBord

section Convex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {O : Set E} {t : E → Set F}

/-- Local smooth choices in convex sets on an open set patch to a smooth choice on all of it. -/
theorem exists_contDiffOn_forall_mem_convex (hO : IsOpen O) (ht : ∀ x, Convex ℝ (t x))
    (hloc : ∀ x ∈ O, ∃ (g : E → F) (U : Set E), IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ g U ∧
      ∀ y ∈ U, y ∈ O → g y ∈ t y) :
    ∃ L : E → F, ContDiffOn ℝ ∞ L O ∧ ∀ x ∈ O, L x ∈ t x := by
  classical
  let O' : TopologicalSpace.Opens E := ⟨O, hO⟩
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : LocallyCompactSpace O' := hO.locallyCompactSpace
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) 𝓘(ℝ, E)
    (M := O') (t := fun x ↦ t x.1) (fun x ↦ ht x.1) fun x ↦ by
      obtain ⟨g, U, hU, hxU, hg, hgt⟩ := hloc x.1 x.2
      refine ⟨Subtype.val ⁻¹' U, (hU.preimage continuous_subtype_val).mem_nhds hxU,
        fun y ↦ g y.1, fun y hy ↦ ?_, fun y hy ↦ hgt y.1 hy y.2⟩
      exact (contMDiffAt_subtype_iff.2 ((hg.contDiffAt (hU.mem_nhds hy)).contMDiffAt)
        ).contMDiffWithinAt
  refine ⟨fun x ↦ if h : x ∈ O then g ⟨x, h⟩ else 0, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · refine ContDiffAt.contDiffWithinAt ?_
    rw [← contMDiffAt_iff_contDiffAt]
    refine (contMDiffAt_subtype_iff (U := O') (x := ⟨x, hx⟩)).1 ?_
    refine (g.contMDiff.contMDiffAt).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    exact dif_pos y.2
  · simpa [hx] using hg ⟨x, hx⟩

end Convex

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- The point `e` lies in one of the two collars of the box direction with outer end points `lo`,
`hi` and inner end points `lo₁`, `hi₁`: the halves of the outer intervals next to the walls. -/
def InCollar (lo hi lo₁ hi₁ : (Fin (l + 1) → ℝ) → ℝ) (i : Fin d) (e : Ambient r d l) : Prop :=
  e.2.1 i - lo e.2.2 ≤ (lo₁ e.2.2 - lo e.2.2) / 2 ∨
    hi e.2.2 - e.2.1 i ≤ (hi e.2.2 - hi₁ e.2.2) / 2

/-- The relative position of `e` between the walls `lo` and `hi` in the box direction `i`. -/
def boxFrac (lo hi : (Fin (l + 1) → ℝ) → ℝ) (i : Fin d) (e : Ambient r d l) : ℝ :=
  (e.2.1 i - lo e.2.2) / (hi e.2.2 - lo e.2.2)

/-- The velocity in direction `i` that keeps the relative position between the walls. -/
def wallRate (lo hi : (Fin (l + 1) → ℝ) → ℝ) (i : Fin d) (e : Ambient r d l) :
    (Fin (l + 1) → ℝ) →L[ℝ] ℝ :=
  fderiv ℝ lo e.2.2 + boxFrac lo hi i e • (fderiv ℝ hi e.2.2 - fderiv ℝ lo e.2.2)

/-- The open set of points between the walls in every direction. -/
def betweenWalls (lo hi : Fin d → (Fin (l + 1) → ℝ) → ℝ) : Set (Ambient r d l) :=
  {e | ∀ i, lo i e.2.2 < e.2.1 i ∧ e.2.1 i < hi i e.2.2}

/-- A point lies in the image of a subset of `Total r d l` in the vector space exactly when its
simplex coordinates sum to one and the corresponding point lies in the subset. -/
theorem mem_toAmbient_image {M : Set (Total r d l)} {e : Ambient r d l} :
    e ∈ Total.toAmbient '' M ↔
      ∃ h : ∑ i, e.2.2 i = 1, ((e.1, e.2.1, ⟨e.2.2, h⟩) : Total r d l) ∈ M := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.2.2.2, hx⟩
  · rintro ⟨h, hx⟩
    exact ⟨_, hx, rfl⟩

namespace PBordSimplex

/-- A connection of a simplex with prescribed rates: smooth lifts of the directions of the extended
simplex that are tangent to the family and change the heights `b ≥ i` at the given rates over a
closed part of the intervals of the direction `i`; where the rates vanish and the family does not
depend on the parameter to first order, the lifts are horizontal. -/
theorem exists_lift_of_rate (σ : PBordSimplex r n d k l) {O : Set (Ambient r d l)} (hO : IsOpen O)
    (hMO : ∀ e ∈ O, e ∈ closure (Total.toAmbient '' σ.M) → e ∈ Total.toAmbient '' σ.M)
    {Z : Fin d → Set (Ambient r d l)} (hZ : ∀ i, IsClosed (Z i))
    (hZσ : ∀ i, ∀ x ∈ σ.M, x.toAmbient ∈ Z i →
      ∃ j, (σ.I i).a j x.2.2 ≤ x.2.1 i ∧ x.2.1 i ≤ (σ.I i).b j x.2.2)
    {R : Ambient r d l → (Fin (l + 1) → ℝ) →L[ℝ] (Fin d → ℝ)} (hR : ContDiffOn ℝ ∞ R O) :
    ∃ L : Ambient r d l → (Fin (l + 1) → ℝ) →L[ℝ] Ambient r d l,
      ContDiffOn ℝ ∞ L O ∧ ∀ e ∈ O, e ∈ Total.toAmbient '' σ.M →
        ∀ v ∈ simplexDirection l, IsTangent (Total.toAmbient '' σ.M) e (L e v) ∧
          (L e v).2.2 = v ∧ (∀ i, e ∈ Z i → ∀ b, i ≤ b → (L e v).2.1 b = R e v b) ∧
          (R e v = 0 → IsTangent (Total.toAmbient '' σ.M) e (0, 0, v) → L e v = (0, 0, v)) := by
  classical
  set M' : Set (Ambient r d l) := Total.toAmbient '' σ.M
  let t : Ambient r d l → Set ((Fin (l + 1) → ℝ) →L[ℝ] Ambient r d l) := fun e ↦
    {L | e ∈ M' → ∀ v ∈ simplexDirection l, IsTangent M' e (L v) ∧ (L v).2.2 = v ∧
      (∀ i, e ∈ Z i → ∀ b, i ≤ b → (L v).2.1 b = R e v b) ∧
      (R e v = 0 → IsTangent M' e (0, 0, v) → L v = (0, 0, v))}
  have ht : ∀ e, Convex ℝ (t e) := by
    intro e L₁ h₁ L₂ h₂ a b _ _ hab he v hv
    obtain ⟨t₁, p₁, c₁, z₁⟩ := h₁ he v hv
    obtain ⟨t₂, p₂, c₂, z₂⟩ := h₂ he v hv
    refine ⟨fun c F hF ↦ ?_, ?_, fun i hi b' hb' ↦ ?_, fun h0 hh ↦ ?_⟩
    · simp [t₁ c F hF, t₂ c F hF]
    · simp [p₁, p₂, ← add_smul, hab]
    · simp [c₁ i hi b' hb', c₂ i hi b' hb', ← add_mul, hab]
    · simp only [add_apply, smul_apply, z₁ h0 hh, z₂ h0 hh, ← add_smul, hab, one_smul]
  let π : (Fin (l + 1) → ℝ) →L[ℝ] (Fin (l + 1) → ℝ) :=
    ContinuousLinearMap.id ℝ _ -
      (∑ j, (ContinuousLinearMap.proj j : (Fin (l + 1) → ℝ) →L[ℝ] ℝ)).smulRight
        (Pi.single 0 1)
  have hπ : ∀ v, π v ∈ simplexDirection l := fun v ↦ by
    simp [π, mem_simplexDirection, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hπv : ∀ v ∈ simplexDirection l, π v = v := fun v hv ↦ by
    simp [π, (mem_simplexDirection _).1 hv]
  let h : (Fin (l + 1) → ℝ) →L[ℝ] Ambient r d l :=
    (ContinuousLinearMap.inr ℝ (Fin r → ℝ) _).comp (ContinuousLinearMap.inr ℝ (Fin d → ℝ) _)
  have hh : ∀ v, h v = (0, 0, v) := fun v ↦ rfl
  have hsimp : ∀ y ∈ M', ∀ w, IsTangent M' y w → w.2.2 ∈ simplexDirection l := by
    rintro _ ⟨y, hy, rfl⟩ w hw
    obtain ⟨-, c, F, -, hF, hle, -⟩ := σ.submersion y hy
    exact hle w (hw c F hF)
  obtain ⟨L, hL, hLt⟩ := exists_contDiffOn_forall_mem_convex hO ht fun e he ↦ by
    by_cases heM : e ∈ M'
    case neg =>
      -- away from the family there is no condition
      exact ⟨0, (closure M')ᶜ, isClosed_closure.isOpen_compl, fun hc ↦ heM (hMO e he hc),
        contDiffOn_const, fun y hy _ hyM ↦ absurd (subset_closure hyM) hy⟩
    obtain ⟨x, hx, rfl⟩ := heM
    -- the sets are closed, so near the point there are only those that contain it
    have hev : ∀ᶠ y in 𝓝 x.toAmbient, ∀ i, y ∈ Z i → x.toAmbient ∈ Z i := by
      refine eventually_all.2 fun i ↦ ?_
      by_cases h : x.toAmbient ∈ Z i
      · exact Eventually.of_forall fun y _ ↦ h
      · filter_upwards [(hZ i).isOpen_compl.mem_nhds h] with y hy hy'
        exact absurd hy' hy
    obtain ⟨U', hU's, hU', hxU'⟩ := _root_.eventually_nhds_iff.1 hev
    by_cases hJ : ∃ i, x.toAmbient ∈ Z i
    case neg =>
      obtain ⟨L, U, hU, hxU, hLs, hL⟩ := IsSubmersiveOnAt.exists_tangent_lift_eq
        (P := LinearMap.toContinuousLinearMap (simplexProj r d l)) (W := fun _ ↦ π)
        (σ.submersion x hx) (fun y hy w hw ↦ hsimp y hy w hw)
        (Eventually.of_forall fun _ ↦ contDiffAt_const) (fun _ v ↦ hπ v) h
      refine ⟨L, U ∩ U', hU.inter hU', ⟨hxU, hxU'⟩, hLs.mono inter_subset_left,
        fun y hy _ hyM v hv ↦ ?_⟩
      obtain ⟨htan, hP, hhor⟩ := hL y hy.1 hyM v
      exact ⟨htan, hP.trans (hπv v hv), fun i hi' ↦ absurd ⟨i, hU's y hy.2 i hi'⟩ hJ,
        fun _ hv' ↦ hhor hv' (hπv v hv).symm⟩
    obtain ⟨i₀, hi₀, hmin⟩ : ∃ i₀, x.toAmbient ∈ Z i₀ ∧ ∀ i, x.toAmbient ∈ Z i → i₀ ≤ i := by
      let J : Finset (Fin d) := Finset.univ.filter fun i ↦ x.toAmbient ∈ Z i
      have hJne : J.Nonempty := by
        obtain ⟨i, hi'⟩ := hJ
        exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi'⟩⟩
      exact ⟨J.min' hJne, (Finset.mem_filter.1 (J.min'_mem hJne)).2,
        fun i hi' ↦ J.min'_le i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi'⟩)⟩
    obtain ⟨j, hj₁, hj₂⟩ := hZσ i₀ x hx hi₀
    let ρ : (Fin d → ℝ) →L[ℝ] ({j : Fin d // i₀ ≤ j} → ℝ) × (Fin (l + 1) → ℝ) :=
      (ContinuousLinearMap.inl ℝ _ _).comp
        (ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj j.1)
    let W : Ambient r d l → (Fin (l + 1) → ℝ) →L[ℝ]
        ({j : Fin d // i₀ ≤ j} → ℝ) × (Fin (l + 1) → ℝ) := fun y ↦
      (ρ.comp (R y) + ContinuousLinearMap.inr ℝ _ _).comp π
    have hW : ∀ᶠ y in 𝓝 x.toAmbient, ContDiffAt ℝ ∞ W y := by
      filter_upwards [hO.mem_nhds he] with y hy
      exact ((contDiffAt_const.clm_comp (hR.contDiffAt (hO.mem_nhds hy))).add
        contDiffAt_const).clm_comp contDiffAt_const
    obtain ⟨L, U, hU, hxU, hLs, hL⟩ := IsSubmersiveOnAt.exists_tangent_lift_eq
      (P := LinearMap.toContinuousLinearMap (cutProj r d l i₀)) (W := W)
      (σ.cut_submersive i₀ j x hx hj₁ hj₂)
      (fun y hy w hw ↦ ⟨trivial, hsimp y hy w hw⟩) hW
      (fun y v ↦ ⟨trivial, by simpa [W, ρ] using hπ v⟩) h
    refine ⟨L, U ∩ U', hU.inter hU', ⟨hxU, hxU'⟩, hLs.mono inter_subset_left,
      fun y hy _ hyM v hv ↦ ?_⟩
    obtain ⟨htan, hP, hhor⟩ := hL y hy.1 hyM v
    refine ⟨htan, ?_, fun i hi' b hb ↦ ?_, fun h0 hv' ↦ hhor hv' ?_⟩
    · simpa [cutProj, W, ρ, hπv v hv] using congrArg Prod.snd hP
    · have hle := (hmin i (hU's y hy.2 i hi')).trans hb
      simpa [cutProj, W, ρ, hπv v hv] using congrFun (congrArg Prod.fst hP) ⟨b, hle⟩
    · refine Prod.ext (funext fun b ↦ ?_) ?_
      · simp [cutProj, W, ρ, hπv v hv, h0, hh]
      · simp [cutProj, W, ρ, hπv v hv, hh]
  exact ⟨L, hL, fun e he heM ↦ hLt e he heM⟩

/-- A connection of a simplex: an open set containing the family and smooth lifts of the
directions of the extended simplex that are tangent to the family and keep the relative position
in the collars of the walls. -/
theorem exists_lift (σ : PBordSimplex r n d k l) {lo hi lo₁ hi₁ : Fin d → (Fin (l + 1) → ℝ) → ℝ}
    (hlo : ∀ i, ContDiff ℝ ∞ (lo i)) (hhi : ∀ i, ContDiff ℝ ∞ (hi i))
    (hlo₁ : ∀ i, ContDiff ℝ ∞ (lo₁ i)) (hhi₁ : ∀ i, ContDiff ℝ ∞ (hi₁ i))
    (elo : ∀ i s, lo i s.1 = (σ.I i).a 0 s) (ehi : ∀ i s, hi i s.1 = (σ.I i).b (Fin.last _) s)
    (elo₁ : ∀ i s, lo₁ i s.1 = (σ.I i).b 0 s)
    (ehi₁ : ∀ i s, hi₁ i s.1 = (σ.I i).a (Fin.last _) s) :
    ∃ L : Ambient r d l → (Fin (l + 1) → ℝ) →L[ℝ] Ambient r d l,
      ContDiffOn ℝ ∞ L (betweenWalls lo hi) ∧ ∀ e ∈ Total.toAmbient '' σ.M,
        ∀ v ∈ simplexDirection l, IsTangent (Total.toAmbient '' σ.M) e (L e v) ∧
          (L e v).2.2 = v ∧
          ∀ i, InCollar (lo i) (hi i) (lo₁ i) (hi₁ i) i e →
            (L e v).2.1 i = wallRate (lo i) (hi i) i e v := by
  let O : Set (Ambient r d l) := betweenWalls lo hi
  have hO : IsOpen O := by
    simp only [O, betweenWalls, ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦
      (isOpen_lt ((hlo i).continuous.comp (by fun_prop)) (by fun_prop)).inter
        (isOpen_lt (by fun_prop) ((hhi i).continuous.comp (by fun_prop)))
  let R : Ambient r d l → (Fin (l + 1) → ℝ) →L[ℝ] (Fin d → ℝ) := fun y ↦
    ∑ i, (ContinuousLinearMap.single ℝ (fun _ : Fin d ↦ ℝ) i).comp
      (wallRate (lo i) (hi i) i y)
  have hR : ContDiffOn ℝ ∞ R O := fun y hy ↦ by
    refine ContDiffAt.contDiffWithinAt (ContDiffAt.sum fun i _ ↦ contDiffAt_const.clm_comp ?_)
    have hs : ContDiffAt ℝ ∞ (fun z : Ambient r d l ↦ z.2.2) y := contDiffAt_snd.snd
    have h1 : ContDiffAt ℝ ∞ (fun z : Ambient r d l ↦ z.2.1 i) y :=
      contDiffAt_pi.1 contDiffAt_snd.fst i
    have hl := (hlo i).contDiffAt.comp y hs
    have hh := (hhi i).contDiffAt.comp y hs
    have dl := ((hlo i).fderiv_right (m := ∞) le_rfl).contDiffAt.comp y hs
    have dh := ((hhi i).fderiv_right (m := ∞) le_rfl).contDiffAt.comp y hs
    have hne : hi i y.2.2 - lo i y.2.2 ≠ 0 := by linarith [(hy i).1, (hy i).2]
    exact dl.add (((h1.sub hl).div (hh.sub hl) hne).smul (dh.sub dl))
  obtain ⟨L, hL, hLM⟩ := σ.exists_lift_of_rate hO
    (Z := fun i ↦ {e | InCollar (lo i) (hi i) (lo₁ i) (hi₁ i) i e})
    (fun e he hc ↦ by
      have hsum : ∑ i, e.2.2 i = 1 := by
        have hs : IsClosed {y : Ambient r d l | ∑ i, y.2.2 i = 1} :=
          isClosed_eq (by fun_prop) continuous_const
        exact closure_minimal (by rintro _ ⟨x, -, rfl⟩; exact x.2.2.2) hs hc
      refine mem_toAmbient_image.2 ⟨hsum, σ.isClosed _ ?_ fun i ↦ ?_⟩
      · rw [Total.isInducing_toAmbient.closure_eq_preimage_closure_image]
        exact hc
      · rw [← elo, ← ehi]
        exact he i)
    (fun i ↦ by
      have h1 := (hlo i).continuous
      have h2 := (hhi i).continuous
      have h3 := (hlo₁ i).continuous
      have h4 := (hhi₁ i).continuous
      exact (isClosed_le (f := fun e : Ambient r d l ↦ e.2.1 i - lo i e.2.2)
        (g := fun e ↦ (lo₁ i e.2.2 - lo i e.2.2) / 2) (by fun_prop) (by fun_prop)).union
        (isClosed_le (f := fun e : Ambient r d l ↦ hi i e.2.2 - e.2.1 i)
          (g := fun e ↦ (hi i e.2.2 - hi₁ i e.2.2) / 2) (by fun_prop) (by fun_prop)))
    (fun i x hx h ↦ by
      obtain ⟨hb₁, hb₂⟩ := σ.subset_box x hx i
      have l₁ := (σ.I i).lt 0 x.2.2
      have l₂ := (σ.I i).lt (Fin.last _) x.2.2
      simp only [InCollar, mem_ofPred_eq, Total.toAmbient, elo, ehi, elo₁, ehi₁] at h
      rcases h with h | h
      · exact ⟨0, hb₁.le, by linarith⟩
      · exact ⟨Fin.last _, by linarith, hb₂.le⟩)
    hR
  refine ⟨L, hL, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ v hv
  obtain ⟨h₁, h₂, h₃, -⟩ := hLM x.toAmbient (fun i ↦ by
    obtain ⟨hb₁, hb₂⟩ := σ.subset_box x hx i
    exact ⟨(elo i x.2.2).trans_lt hb₁, hb₂.trans_eq (ehi i x.2.2).symm⟩) ⟨x, hx, rfl⟩ v hv
  exact ⟨h₁, h₂, fun i hi' ↦ (h₃ i hi' i le_rfl).trans
    (by simp [R, Finset.sum_apply, Pi.single_apply])⟩

/-- A connection whose transport curves exist along every straight line of the extended simplex
and stay in the family. -/
theorem exists_connection (σ : PBordSimplex r n d k l) :
    ∃ (O : Set (Ambient r d l)) (L : Ambient r d l → (Fin (l + 1) → ℝ) →L[ℝ] Ambient r d l),
      IsOpen O ∧ ContDiffOn ℝ ∞ L O ∧ ∀ x ∈ σ.M, ∀ v ∈ simplexDirection l,
        ∃ γ, γ 0 = x.toAmbient ∧ LineTransport.IsCurve O L v γ ∧
          ∀ τ ∈ Icc (0 : ℝ) 1, γ τ ∈ Total.toAmbient '' σ.M ∧ (γ τ).2.2 = x.2.2.1 + τ • v := by
  classical
  choose lo hlo elo using fun i ↦ (σ.I i).smooth_a 0
  choose lo₁ hlo₁ elo₁ using fun i ↦ (σ.I i).smooth_b 0
  choose hi hhi ehi using fun i ↦ (σ.I i).smooth_b (Fin.last _)
  choose hi₁ hhi₁ ehi₁ using fun i ↦ (σ.I i).smooth_a (Fin.last _)
  obtain ⟨L, hL, hLM⟩ := σ.exists_lift hlo hhi hlo₁ hhi₁ elo ehi elo₁ ehi₁
  let O : Set (Ambient r d l) := betweenWalls lo hi
  have hO : IsOpen O := by
    simp only [O, betweenWalls, ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦
      (isOpen_lt ((hlo i).continuous.comp (by fun_prop)) (by fun_prop)).inter
        (isOpen_lt (by fun_prop) ((hhi i).continuous.comp (by fun_prop)))
  refine ⟨O, L, hO, hL, fun x hx v hv ↦ ?_⟩
  -- the parameter line
  have hsum : ∀ τ : ℝ, ∑ j, (x.2.2.1 + τ • v) j = 1 := fun τ ↦ by
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, (mem_simplexDirection _).1 hv, x.2.2.2]
  let line : ℝ → ExtSimplex l := fun τ ↦ ⟨x.2.2.1 + τ • v, hsum τ⟩
  have hline : Continuous line := Continuous.subtype_mk (by fun_prop) _
  have hw : ∀ i (s : ExtSimplex l), lo i s.1 < lo₁ i s.1 ∧ hi₁ i s.1 < hi i s.1 ∧
      lo i s.1 < hi i s.1 := fun i s ↦ by
    rw [elo, elo₁, ehi, ehi₁]
    exact ⟨(σ.I i).lt 0 s, (σ.I i).lt _ s,
      ((σ.I i).lt 0 s).trans_le ((σ.I i).b_mono 0 _ (Fin.zero_le _) s)⟩
  -- a relative distance from the walls that stays inside the collars
  have hc : ∀ i, ∀ᶠ c in 𝓝 (0 : ℝ), c < boxFrac (lo i) (hi i) i x.toAmbient ∧
      c < 1 - boxFrac (lo i) (hi i) i x.toAmbient ∧
      ∀ τ ∈ Icc (0 : ℝ) 1,
        c * (hi i (line τ).1 - lo i (line τ).1) < (lo₁ i (line τ).1 - lo i (line τ).1) / 2 ∧
        c * (hi i (line τ).1 - lo i (line τ).1) < (hi i (line τ).1 - hi₁ i (line τ).1) / 2 := by
    intro i
    obtain ⟨hb₁, hb₂⟩ := σ.subset_box x hx i
    rw [← elo] at hb₁
    rw [← ehi] at hb₂
    have hpos := sub_pos.2 (hw i x.2.2).2.2
    refine (gt_mem_nhds (div_pos (sub_pos.2 hb₁) hpos)).and ((gt_mem_nhds ?_).and ?_)
    · rw [sub_pos]
      exact (div_lt_one hpos).2 (sub_lt_sub_right hb₂ _)
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun τ _ ↦ ?_
    have h1 := (hlo i).continuous
    have h2 := (hhi i).continuous
    have h3 := (hlo₁ i).continuous
    have h4 := (hhi₁ i).continuous
    have h5 : Continuous fun p : ℝ × ℝ ↦ (line p.2).1 :=
      continuous_subtype_val.comp (hline.comp continuous_snd)
    refine ((isOpen_lt (f := fun p : ℝ × ℝ ↦ p.1 * (hi i (line p.2).1 - lo i (line p.2).1))
        (g := fun p ↦ (lo₁ i (line p.2).1 - lo i (line p.2).1) / 2)
        (by fun_prop) (by fun_prop)).inter
      (isOpen_lt (f := fun p : ℝ × ℝ ↦ p.1 * (hi i (line p.2).1 - lo i (line p.2).1))
        (g := fun p ↦ (hi i (line p.2).1 - hi₁ i (line p.2).1) / 2)
        (by fun_prop) (by fun_prop))).mem_nhds ?_
    simp only [mem_inter_iff, mem_ofPred_eq, zero_mul]
    exact ⟨by linarith [(hw i (line τ)).1], by linarith [(hw i (line τ)).2.1]⟩
  obtain ⟨c, hc₀, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ i, c < boxFrac (lo i) (hi i) i x.toAmbient ∧
      c < 1 - boxFrac (lo i) (hi i) i x.toAmbient ∧
      ∀ τ ∈ Icc (0 : ℝ) 1,
        c * (hi i (line τ).1 - lo i (line τ).1) < (lo₁ i (line τ).1 - lo i (line τ).1) / 2 ∧
        c * (hi i (line τ).1 - lo i (line τ).1) < (hi i (line τ).1 - hi₁ i (line τ).1) / 2 :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      ((eventually_all.2 hc).filter_mono nhdsWithin_le_nhds)).exists
  -- the compact part of the family over the line away from the walls
  let Q : Set ((Fin d → ℝ) × ExtSimplex l) := (fun q : (Fin d → ℝ) × ℝ ↦
    ((fun i ↦ lo i (line q.2).1 + q.1 i * (hi i (line q.2).1 - lo i (line q.2).1)), line q.2)) ''
      ((univ.pi fun _ ↦ Icc c (1 - c)) ×ˢ Icc 0 1)
  have hQ : IsCompact Q := by
    refine ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod isCompact_Icc).image ?_
    refine (continuous_pi fun i ↦ ?_).prodMk (hline.comp continuous_snd)
    have h1 := (hlo i).continuous
    have h2 := (hhi i).continuous
    have h5 : Continuous fun p : (Fin d → ℝ) × ℝ ↦ (line p.2).1 :=
      continuous_subtype_val.comp (hline.comp continuous_snd)
    fun_prop
  have hQbox : Q ⊆ boxFamily σ.I := by
    rintro _ ⟨⟨u, τ⟩, ⟨hu, -⟩, rfl⟩ i
    have h := (hw i (line τ)).2.2
    have hu' := hu i (mem_univ i)
    constructor
    · rw [← elo]
      show lo i _ < lo i _ + u i * (hi i _ - lo i _)
      nlinarith [hu'.1, mul_pos hc₀ (sub_pos.2 h)]
    · rw [← ehi]
      show lo i _ + u i * (hi i _ - lo i _) < hi i _
      nlinarith [hu'.2, mul_pos hc₀ (sub_pos.2 h)]
  let C : Set (Ambient r d l) := Total.toAmbient '' (σ.M ∩ Prod.snd ⁻¹' Q)
  have hC : IsCompact C := (σ.proper Q hQbox hQ).image Total.continuous_toAmbient
  have hCO : C ⊆ O := by
    rintro _ ⟨y, ⟨hy, -⟩, rfl⟩ i
    obtain ⟨h₁, h₂⟩ := σ.subset_box y hy i
    exact ⟨(elo i y.2.2).trans_lt h₁, h₂.trans_eq (ehi i y.2.2).symm⟩
  -- membership of the compact part
  have hCmem : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ e ∈ Total.toAmbient '' σ.M, e.2.2 = (line τ).1 →
      (∀ i, boxFrac (lo i) (hi i) i e ∈ Icc c (1 - c)) → e ∈ C := by
    rintro τ hτ _ ⟨y, hy, rfl⟩ hs hfr
    refine ⟨y, ⟨hy, ⟨(fun i ↦ boxFrac (lo i) (hi i) i y.toAmbient, τ),
      ⟨fun i _ ↦ hfr i, hτ⟩, ?_⟩⟩, rfl⟩
    have hy' : y.2.2 = line τ := Subtype.ext hs
    refine Prod.ext (funext fun i ↦ ?_) hy'.symm
    have h := (hw i (line τ)).2.2
    simp only [boxFrac, Total.toAmbient, hy']
    field_simp [(sub_pos.2 h).ne']
    ring
  -- the flow of the cut-off field
  obtain ⟨X, hXs, hXc, hX0, N, hN, hKN, hNO, hX⟩ := LineTransport.exists_field hO hL hC hCO v
  obtain ⟨Θ, hΘs, h0, hΘ, -⟩ := SmoothFlow.exists_contDiff_flow hXs hXc
  let p₀ : Ambient r d l × (Fin (l + 1) → ℝ) := (x.toAmbient, v)
  have hsnd : ∀ τ, (Θ τ p₀).2 = v := fun τ ↦ by
    have hd : ∀ t, HasDerivAt (fun t ↦ (Θ t p₀).2) 0 t := fun t ↦ by
      simpa [hX0, Function.comp_def] using
        (ContinuousLinearMap.snd ℝ (Ambient r d l)
          (Fin (l + 1) → ℝ)).hasFDerivAt.comp_hasDerivAt t (hΘ t p₀)
    simpa [h0, p₀] using is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt)
      (fun t ↦ (hd t).deriv) τ 0
  let γ : ℝ → Ambient r d l := fun τ ↦ (Θ τ p₀).1
  have hγc : Continuous γ :=
    continuous_fst.comp (hΘs.continuous.comp (continuous_id.prodMk continuous_const))
  have hγd : ∀ τ, (γ τ, v) ∈ N → HasDerivAt γ (L (γ τ) v) τ := fun τ hτ ↦ by
    have h := (ContinuousLinearMap.fst ℝ (Ambient r d l)
      (Fin (l + 1) → ℝ)).hasFDerivAt.comp_hasDerivAt τ (hΘ τ p₀)
    have e : Θ τ p₀ = (γ τ, v) := Prod.ext rfl (hsnd τ)
    rw [e, hX _ hτ] at h
    exact h
  -- the curve stays in the compact part
  let u : Fin d → ℝ → ℝ := fun i τ ↦ boxFrac (lo i) (hi i) i (γ τ)
  let A : Set ℝ := {τ | γ τ ∈ C ∧ (γ τ).2.2 = x.2.2.1 + τ • v ∧
    ∀ i, c * (hi i (γ τ).2.2 - lo i (γ τ).2.2) ≤ (γ τ).2.1 i - lo i (γ τ).2.2 ∧
      c * (hi i (γ τ).2.2 - lo i (γ τ).2.2) ≤ hi i (γ τ).2.2 - (γ τ).2.1 i}
  have hfrac : ∀ τ i, (γ τ).2.2 = x.2.2.1 + τ • v →
      ((c * (hi i (γ τ).2.2 - lo i (γ τ).2.2) ≤ (γ τ).2.1 i - lo i (γ τ).2.2 ↔ c ≤ u i τ) ∧
        (c * (hi i (γ τ).2.2 - lo i (γ τ).2.2) ≤ hi i (γ τ).2.2 - (γ τ).2.1 i ↔
          u i τ ≤ 1 - c)) := by
    intro τ i hs
    have h : 0 < hi i (γ τ).2.2 - lo i (γ τ).2.2 := hs ▸ sub_pos.2 (hw i (line τ)).2.2
    simp only [u, boxFrac, le_div_iff₀ h, div_le_iff₀ h]
    constructor <;> constructor <;> intro h' <;> nlinarith
  have hγ0 : γ 0 = x.toAmbient := by simp [γ, h0, p₀]
  have hA0 : (0 : ℝ) ∈ A := by
    have hs : (γ 0).2.2 = x.2.2.1 + (0 : ℝ) • v := by simp [hγ0, Total.toAmbient]
    refine ⟨hCmem 0 (left_mem_Icc.2 zero_le_one) _ (hγ0 ▸ mem_image_of_mem _ hx) hs
      fun i ↦ ?_, hs, fun i ↦ ?_⟩
    · exact hγ0 ▸ ⟨(hc i).1.le, by linarith [(hc i).2.1]⟩
    · refine ⟨(hfrac 0 i hs).1.2 ?_, (hfrac 0 i hs).2.2 ?_⟩ <;>
        simp only [u, hγ0] <;> linarith [(hc i).1, (hc i).2.1]
  have hAc : IsClosed A := by
    have e : A = γ ⁻¹' C ∩ ({τ | (γ τ).2.2 = x.2.2.1 + τ • v} ∩ ⋂ i,
        ({τ | c * (hi i (γ τ).2.2 - lo i (γ τ).2.2) ≤ (γ τ).2.1 i - lo i (γ τ).2.2} ∩
          {τ | c * (hi i (γ τ).2.2 - lo i (γ τ).2.2) ≤ hi i (γ τ).2.2 - (γ τ).2.1 i})) := by
      ext τ
      simp [A]
    rw [e]
    refine (hC.isClosed.preimage hγc).inter ((isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_iInter fun i ↦ ?_))
    have h1 := (hlo i).continuous
    have h2 := (hhi i).continuous
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_le (by fun_prop) (by fun_prop))
  have hall : Icc (0 : ℝ) 1 ⊆ A := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (hAc.inter isClosed_Icc) hA0 ?_
    rintro τ ⟨⟨hτC, hτs, hτu⟩, hτ⟩
    have hτN : (γ τ, v) ∈ N := hKN ⟨hτC, rfl⟩
    have hτM : γ τ ∈ Total.toAmbient '' σ.M := image_mono inter_subset_left hτC
    have hevN : ∀ᶠ t in 𝓝 τ, (γ t, v) ∈ N :=
      (hγc.prodMk continuous_const).continuousAt.preimage_mem_nhds (hN.mem_nhds hτN)
    -- the curve stays in the family for a short time
    have hmem : ∀ᶠ t in 𝓝[≥] τ, γ t ∈ Total.toAmbient '' σ.M := by
      obtain ⟨y, hy, hyγ⟩ := hτM
      obtain ⟨-, c', F, -, hF, -, -⟩ := σ.submersion y hy
      rw [hyγ] at hF
      refine hF.eventually_mem_of_hasDerivAt (X := fun e ↦ L e v) ⟨y, hy, hyγ⟩ ?_ ?_
        (hevN.mono hγd)
      · exact ((hL.contDiffAt (hO.mem_nhds (hCO hτC))).clm_apply contDiffAt_const).of_le
          (by simp)
      · exact Eventually.of_forall fun e he ↦ (hLM e he v hv).1
    obtain ⟨b, hb, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1
      (hmem.and (hevN.filter_mono nhdsWithin_le_nhds))
    have hderiv : ∀ t ∈ Icc τ b, HasDerivAt γ (L (γ t) v) t ∧ (L (γ t) v).2.2 = v :=
      fun t ht ↦ ⟨hγd t (hsub ht).2, (hLM _ (hsub ht).1 v hv).2.1⟩
    have hd22 : ∀ t ∈ Icc τ b, HasDerivAt (fun t ↦ (γ t).2.2) v t := fun t ht ↦ by
      have h := ((ContinuousLinearMap.snd ℝ _ _).comp
        (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ)))
        ).hasFDerivAt.comp_hasDerivAt t (hderiv t ht).1
      simpa [Function.comp_def, (hderiv t ht).2] using h
    have hs : ∀ t ∈ Icc τ b, (γ t).2.2 = x.2.2.1 + t • v := fun t ht ↦ by
      have h := constant_of_has_deriv_right_zero
        (f := fun t ↦ (γ t).2.2 - (x.2.2.1 + t • v)) (a := τ) (b := b)
        (Continuous.continuousOn (by fun_prop))
        (fun t ht ↦ by
          exact (((hd22 t (Ico_subset_Icc_self ht)).sub
            (((hasDerivAt_id t).smul_const v).const_add x.2.2.1)).congr_deriv
              (by simp)).hasDerivWithinAt) t ht
      rwa [hτs, sub_self, sub_eq_zero] at h
    have hIcc : ∀ᶠ t in 𝓝[≥] τ, t ∈ Icc τ b := Icc_mem_nhdsGE hb
    have hb1 : ∀ᶠ t in 𝓝[≥] τ, t ∈ Icc τ b ∧ t ∈ Icc (0 : ℝ) 1 :=
      hIcc.and (by
        filter_upwards [Icc_mem_nhdsGE hτ.2] with t ht using ⟨hτ.1.trans ht.1, ht.2⟩)
    -- where the curve is in a collar its relative position is constant
    have hufix : ∀ i, (u i τ = c ∨ u i τ = 1 - c) → ∀ᶠ t in 𝓝[≥] τ, u i t = u i τ := by
      intro i hi'
      have h1 := (hlo i).continuous
      have h2 := (hhi i).continuous
      have h3 := (hlo₁ i).continuous
      have h4 := (hhi₁ i).continuous
      have hcoll : ∀ᶠ t in 𝓝 τ, InCollar (lo i) (hi i) (lo₁ i) (hi₁ i) i (γ t) := by
        obtain ⟨-, -, hlt⟩ := hc i
        obtain ⟨hlt₁, hlt₂⟩ := hlt τ (Ico_subset_Icc_self hτ)
        have hs' : (line τ).1 = (γ τ).2.2 := hτs.symm
        rw [hs'] at hlt₁ hlt₂
        have hne : 0 < hi i (γ τ).2.2 - lo i (γ τ).2.2 :=
          hs' ▸ sub_pos.2 (hw i (line τ)).2.2
        simp only [u, boxFrac, div_eq_iff hne.ne'] at hi'
        rcases hi' with hu | hu
        · have : ∀ᶠ t in 𝓝 τ, (γ t).2.1 i - lo i (γ t).2.2 <
              (lo₁ i (γ t).2.2 - lo i (γ t).2.2) / 2 :=
            (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (x := τ)
              (by rw [mem_ofPred_eq]; linarith)
          exact this.mono fun t ht ↦ Or.inl ht.le
        · have : ∀ᶠ t in 𝓝 τ, hi i (γ t).2.2 - (γ t).2.1 i <
              (hi i (γ t).2.2 - hi₁ i (γ t).2.2) / 2 :=
            (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (x := τ)
              (by rw [mem_ofPred_eq]; linarith)
          exact this.mono fun t ht ↦ Or.inr ht.le
      obtain ⟨b', hb', hsub'⟩ := mem_nhdsGE_iff_exists_Icc_subset.1
        (hIcc.and (hcoll.filter_mono nhdsWithin_le_nhds))
      have hd : ∀ t ∈ Icc τ b', HasDerivAt (u i) 0 t := fun t ht ↦ by
        obtain ⟨htb, hcol⟩ := hsub' ht
        have hR := (hLM _ (hsub htb).1 v hv).2.2 i hcol
        have hp : HasDerivAt (fun t ↦ (γ t).2.1 i) ((L (γ t) v).2.1 i) t :=
          ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ _ _).comp
            (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ))))
            ).hasFDerivAt.comp_hasDerivAt t (hderiv t htb).1
        have hl := ((hlo i).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hd22 t htb)
        have hh := ((hhi i).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hd22 t htb)
        have hne : hi i (γ t).2.2 - lo i (γ t).2.2 ≠ 0 :=
          (sub_pos.2 (by rw [hs t htb]; exact (hw i (line t)).2.2)).ne'
        refine ((hp.sub hl).div (hh.sub hl) hne).congr_deriv ?_
        simp only [hR, wallRate, boxFrac, add_apply, Pi.sub_apply, smul_apply, sub_apply,
          smul_eq_mul, Function.comp_apply]
        field_simp
        ring
      filter_upwards [Icc_mem_nhdsGE hb'] with t ht
      exact constant_of_has_deriv_right_zero
        (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) t ht
    have hu : ∀ i, ∀ᶠ t in 𝓝[≥] τ, u i t ∈ Icc c (1 - c) := by
      intro i
      have hin : u i τ ∈ Icc c (1 - c) := ⟨(hfrac τ i hτs).1.1 (hτu i).1,
        (hfrac τ i hτs).2.1 (hτu i).2⟩
      by_cases hi' : u i τ = c ∨ u i τ = 1 - c
      · exact (hufix i hi').mono fun t ht ↦ ht ▸ hin
      · rw [not_or] at hi'
        have hct : ContinuousAt (u i) τ := by
          have h1 := (hlo i).continuous
          have h2 := (hhi i).continuous
          refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
          exact (sub_pos.2 (by rw [hτs]; exact (hw i (line τ)).2.2)).ne'
        exact (hct.eventually (Icc_mem_nhds (lt_of_le_of_ne' hin.1 hi'.1)
          (lt_of_le_of_ne hin.2 hi'.2))).filter_mono nhdsWithin_le_nhds
    have hgt : ∀ᶠ t in 𝓝[≥] τ, t ∈ A ∩ Icc 0 1 := by
      filter_upwards [hb1, eventually_all.2 hu] with t ⟨htb, ht⟩ htu
      have hts := hs t htb
      exact ⟨⟨hCmem t ht _ (hsub htb).1 hts htu, hts, fun i ↦
        ⟨(hfrac t i hts).1.2 (htu i).1, (hfrac t i hts).2.2 (htu i).2⟩⟩, ht⟩
    exact nhdsWithin_mono _ Ioi_subset_Ici_self (hgt.mono fun t ht ↦ ht.1)
  refine ⟨γ, hγ0, fun τ hτ ↦ ?_, fun τ hτ ↦ ⟨image_mono inter_subset_left (hall hτ).1,
    (hall hτ).2.1⟩⟩
  exact ⟨hCO (hall hτ).1, hγd τ (hKN ⟨(hall hτ).1, rfl⟩)⟩

/-- **Every simplex is a trivial family.**  For every point `s₀` of the extended simplex there
are maps `Θ` and `Ψ` of the ambient space, smooth at the points concerned, over the extended
simplex and mutually inverse between the family and the product of its fibre at `s₀` with the
extended simplex. -/
theorem exists_trivialization (σ : PBordSimplex r n d k l) (s₀ : ExtSimplex l) :
    ∃ Θ Ψ : Ambient r d l → Ambient r d l,
      MapsTo Θ (Total.toAmbient '' σ.M)
          (Total.toAmbient '' {y | ((y.1, y.2.1, s₀) : Total r d l) ∈ σ.M}) ∧
        MapsTo Ψ (Total.toAmbient '' {y | ((y.1, y.2.1, s₀) : Total r d l) ∈ σ.M})
          (Total.toAmbient '' σ.M) ∧
        InvOn Ψ Θ (Total.toAmbient '' σ.M)
          (Total.toAmbient '' {y | ((y.1, y.2.1, s₀) : Total r d l) ∈ σ.M}) ∧
        (∀ e ∈ Total.toAmbient '' σ.M, ContDiffAt ℝ ∞ Θ e ∧ (Θ e).2.2 = e.2.2) ∧
        ∀ e ∈ Total.toAmbient '' {y | ((y.1, y.2.1, s₀) : Total r d l) ∈ σ.M},
          ContDiffAt ℝ ∞ Ψ e ∧ (Ψ e).2.2 = e.2.2 := by
  obtain ⟨O, L, hO, hL, hcurve⟩ := σ.exists_connection
  let e₁ := fun e : Ambient r d l ↦ LineTransport.endPoint O L e (s₀.1 - e.2.2)
  let e₂ := fun e : Ambient r d l ↦
    LineTransport.endPoint O L (e.1, e.2.1, s₀.1) (e.2.2 - s₀.1)
  let Θ : Ambient r d l → Ambient r d l := fun e ↦ ((e₁ e).1, (e₁ e).2.1, e.2.2)
  have hv : ∀ s : ExtSimplex l, s₀.1 - s.1 ∈ simplexDirection l ∧
      s.1 - s₀.1 ∈ simplexDirection l := fun s ↦ by
    simp [mem_simplexDirection, Finset.sum_sub_distrib, s.2, s₀.2]
  -- what the transports do at a point
  have hfwd : ∀ x ∈ σ.M, ∃ y ∈ σ.M, y.2.2 = s₀ ∧ e₁ x.toAmbient = y.toAmbient ∧
      e₂ (Θ x.toAmbient) = x.toAmbient ∧ ContDiffAt ℝ ∞ Θ x.toAmbient := by
    intro x hx
    obtain ⟨γ, hγ0, hγ, hγM⟩ := hcurve x hx _ (hv x.2.2).1
    obtain ⟨⟨y, hy, hy1⟩, hy2⟩ := hγM 1 (right_mem_Icc.2 zero_le_one)
    have hys : y.2.2 = s₀ := Subtype.ext (by simpa [← hy1, Total.toAmbient] using hy2)
    have he : e₁ x.toAmbient = y.toAmbient :=
      (LineTransport.endPoint_eq hO hL hγ hγ0).trans hy1.symm
    refine ⟨y, hy, hys, he, ?_, ?_⟩
    · have h := LineTransport.endPoint_endPoint_neg hO hL hγ
      rw [hγ0, show LineTransport.endPoint O L x.toAmbient (s₀.1 - x.2.2.1) = y.toAmbient from he,
        neg_sub] at h
      show LineTransport.endPoint O L
        ((e₁ x.toAmbient).1, (e₁ x.toAmbient).2.1, s₀.1) (x.2.2.1 - s₀.1) = x.toAmbient
      rw [he]
      subst hys
      exact h
    · have hs : ContDiffAt ℝ ∞ (fun e : Ambient r d l ↦ (e, s₀.1 - e.2.2)) x.toAmbient :=
        contDiffAt_id.prodMk (contDiffAt_const.sub contDiffAt_snd.snd)
      have h := (hγ0 ▸ LineTransport.contDiffAt_endPoint hO hL hγ : ContDiffAt ℝ ∞
        (fun p : _ × (Fin (l + 1) → ℝ) ↦ LineTransport.endPoint O L p.1 p.2)
        (x.toAmbient, s₀.1 - x.2.2.1)).comp x.toAmbient hs
      exact h.fst.prodMk (h.snd.fst.prodMk contDiffAt_snd.snd)
  have hbwd : ∀ z : Total r d l, ((z.1, z.2.1, s₀) : Total r d l) ∈ σ.M →
      ∃ y ∈ σ.M, y.2.2 = z.2.2 ∧ e₂ z.toAmbient = y.toAmbient ∧
        e₁ y.toAmbient = (z.1, z.2.1, s₀.1) ∧ ContDiffAt ℝ ∞ e₂ z.toAmbient := by
    intro z hz
    obtain ⟨γ, hγ0, hγ, hγM⟩ := hcurve _ hz _ (hv z.2.2).2
    obtain ⟨⟨y, hy, hy1⟩, hy2⟩ := hγM 1 (right_mem_Icc.2 zero_le_one)
    have hys : y.2.2 = z.2.2 := Subtype.ext (by simpa [← hy1, Total.toAmbient] using hy2)
    have he : e₂ z.toAmbient = y.toAmbient :=
      (LineTransport.endPoint_eq hO hL hγ hγ0).trans hy1.symm
    refine ⟨y, hy, hys, he, ?_, ?_⟩
    · have h := LineTransport.endPoint_endPoint_neg hO hL hγ
      rw [LineTransport.endPoint_eq hO hL hγ rfl, ← hy1, hγ0, neg_sub] at h
      simpa [e₁, Total.toAmbient, hys] using h
    · have hs : ContDiffAt ℝ ∞ (fun e : Ambient r d l ↦
          (((e.1, e.2.1, s₀.1) : Ambient r d l), e.2.2 - s₀.1)) z.toAmbient :=
        (contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk contDiffAt_const)).prodMk
          (contDiffAt_snd.snd.sub contDiffAt_const)
      have hγ0' : γ 0 = ((z.1, z.2.1, s₀.1) : Ambient r d l) := hγ0
      exact (hγ0' ▸ LineTransport.contDiffAt_endPoint hO hL hγ : ContDiffAt ℝ ∞
        (fun p : _ × (Fin (l + 1) → ℝ) ↦ LineTransport.endPoint O L p.1 p.2)
        ((z.1, z.2.1, s₀.1), z.2.2.1 - s₀.1)).comp z.toAmbient hs
  refine ⟨Θ, e₂, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hys, he, -, -⟩ := hfwd x hx
    refine ⟨(y.1, y.2.1, x.2.2), hys ▸ hy, ?_⟩
    show _ = ((e₁ x.toAmbient).1, (e₁ x.toAmbient).2.1, x.2.2.1)
    rw [he]
    rfl
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, -, he, -, -⟩ := hbwd z hz
    exact ⟨y, hy, he.symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨-, -, -, -, h, -⟩ := hfwd x hx
    exact h
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, -, hys, he, h, -⟩ := hbwd z hz
    show ((e₁ (e₂ z.toAmbient)).1, (e₁ (e₂ z.toAmbient)).2.1, (e₂ z.toAmbient).2.2) = z.toAmbient
    rw [he, h]
    exact congrArg (fun s : ExtSimplex l ↦ ((z.1, z.2.1, s.1) : Ambient r d l)) hys
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨-, -, -, -, -, h⟩ := hfwd x hx
    exact ⟨h, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, -, hys, he, -, h⟩ := hbwd z hz
    exact ⟨h, by rw [he]; exact congrArg Subtype.val hys⟩

end PBordSimplex

end HigherBord
