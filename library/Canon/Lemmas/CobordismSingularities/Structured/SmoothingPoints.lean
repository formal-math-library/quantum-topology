import Canon.Lemmas.Bordism.Higher.StrStabilize
import Canon.Lemmas.CobordismSingularities.Structured.Cone.Tuple
import Canon.Lemmas.CobordismSingularities.Structured.LinkValues
import Canon.Lemmas.Tangle.Higher.Moving

/-!
# The smoothings of a datum of length one form one component over every frame

The fibres of a datum of length one are manifolds of dimension zero.  A fibre is therefore
finitely many points at rest, each with a label and a linear identification of the directions of
the box with the fibre of the bundle there, and a smoothing over a frame is as many distinct places
in finitely many coordinates off the slots of bordisms.  Two smoothings are the ends of an edge:
the points move in straight lines with a bump in fresh coordinates, which keeps them apart.

This is about vertices and edges in length one; it says nothing on higher simplices or on longer
data.

## Main results

* `isStratum_movingPoints`: points moving apart form a stratum.
* `StructuredSingularityDatum.exists_linkPoints`: a fibre in length one is finitely many points.
* `StructuredSingularityDatum.isSmoothing_pointsMove`: moving them apart is a smoothing.
* `StructuredSingularityDatum.exists_edge_of_forget_eq`: two smoothings of one frame are the ends
  of an edge.
* `StructuredSingularityDatum.mk_cone_eq_of_forget_eq`: their cones are in one component.
-/

open CategoryTheory Simplicial Opposite Bundle HigherBord HigherCat
open scoped ContDiff Topology

namespace CobordismSingularities

/-- Points that move smoothly and apart over a simplex, each with a constant label and frame,
form a stratum. -/
theorem isStratum_movingPoints {n l m r : ℕ} {L : Type} {K : Fin n → ℕ}
    (I : ∀ d : Fin n, IntSimplex (K d) l) (γ : Fin m → (Fin (l + 1) → ℝ) → Fin r → ℝ)
    (hγ : ∀ β, ContDiff ℝ ∞ (γ β)) (hb : ∀ β, ∃ C, ∀ s : ExtSimplex l, ‖γ β s.1‖ ≤ C)
    (hne : ∀ s : ExtSimplex l, Function.Injective fun β => γ β s.1)
    (a : Fin m → L) (g : Fin m → (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsStratum (j := 0) 0 I fun β => {z : StratumGraph n 0 L l |
      z.1.1.1 = extendZero r (γ β z.1.1.2.2.1) ∧ z.1.1.2 ∈ boxFamily I ∧ z.1.2.1 = 0 ∧
        z.2 = ⟨WithTopology.toTopology ⊥ (a β), g β z.1.2.2⟩} := by
  obtain ⟨τ, hI, hG⟩ := (StrSimplex.box (F := EuclideanSpace ℝ (Fin n))
    (E := Trivial PUnit (EuclideanSpace ℝ (Fin n))) I PUnit.unit
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm).exists_graphInf_eq (Nat.zero_le r)
  have hτ : ∀ x, x ∈ τ.M ↔ x.1 = 0 ∧ x.2 ∈ boxFamily I := by
    intro x
    constructor
    · intro hx
      have h : (((x.toInf, (extendZero r 0, (0 : Fin n → ℝ))),
          τ.total ⟨(x, 0), hx, Submodule.zero_mem _⟩) :
            GraphInf (EuclideanSpace ℝ (Fin n)) (Trivial PUnit (EuclideanSpace ℝ (Fin n))) n l) ∈
          τ.graphInf := ⟨⟨(x, 0), hx, Submodule.zero_mem _⟩, rfl⟩
      rw [hG, StrSimplex.mem_graphInf_box] at h
      exact ⟨extendZero_injective r (h.1.trans (funext fun i => by simp [extendZero])), h.2.1⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨y, hy⟩ : (((((0 : ℕ → ℝ), x.2), ((0 : ℕ → ℝ), (0 : Fin n → ℝ))),
          (⟨PUnit.unit, (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm 0⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin n)) (Trivial PUnit (EuclideanSpace ℝ (Fin n))))) :
            GraphInf (EuclideanSpace ℝ (Fin n)) (Trivial PUnit (EuclideanSpace ℝ (Fin n))) n l) ∈
          τ.graphInf := by
        rw [hG, StrSimplex.mem_graphInf_box]
        exact ⟨rfl, h2, rfl, rfl⟩
      have : y.1.1 = x := by
        refine Prod.ext (extendZero_injective r ?_) (congrArg (fun z => z.1.1.2) hy :)
        refine (congrArg (fun z => z.1.1.1) hy :).trans ?_
        rw [h1]
        exact funext fun i => by simp [extendZero]
      exact this ▸ y.2.1
  let σ : Fin m → PBordSimplex r n n K l := fun β =>
    τ.toPBordSimplex.translateAlong (γ β) (hγ β) (hb β)
  have hσ : ∀ β x, x ∈ (σ β).M ↔ x.1 = γ β x.2.2.1 ∧ x.2 ∈ boxFamily I := fun β x =>
    (hτ (x.1 - γ β x.2.2.1, x.2)).trans (and_congr sub_eq_zero Iff.rfl)
  have hv : ∀ β, ∀ x ∈ (σ β).M, verticalSpace (σ β).M x =
      LinearMap.range (LinearMap.inr ℝ (Fin r → ℝ) (Fin n → ℝ)) := by
    intro β x hx
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rintro _ ⟨w, rfl⟩
      obtain ⟨W, hW, hWI⟩ := exists_isOpen_ambient_box r I
      have hd : HasDerivAt (fun t : ℝ =>
          ((x.1, x.2.1 + t • w, x.2.2.1) : Ambient r n l)) (0, w, 0) 0 :=
        (hasDerivAt_const (0 : ℝ) x.1).prodMk (((((hasDerivAt_id (0 : ℝ)).smul_const w).const_add
          x.2.1).congr_deriv (one_smul ℝ w)).prodMk (hasDerivAt_const (0 : ℝ) x.2.2.1))
      refine mem_tangentSpace_of_hasDerivAt hd (by simp [Total.toAmbient]) ?_
      filter_upwards [hd.continuousAt.preimage_mem_nhds (hW.mem_nhds (x := _) (by
        simpa [Total.toAmbient] using (hWI x).2 ((hσ β x).1 hx).2))] with t ht
      let y : Total r n l := (x.1, x.2.1 + t • w, x.2.2)
      exact ⟨y, (hσ β y).2 ⟨((hσ β x).1 hx).1, (hWI y).1 ht⟩, rfl⟩
    · rw [LinearMap.finrank_range_of_inj LinearMap.inr_injective, Module.finrank_fin_fun,
        (σ β).finrank_verticalSpace hx]
  refine ⟨r, σ, fun β β' h => Set.disjoint_left.2 fun x hx hx' => h (hne x.2.2
    (((hσ β x).1 hx).1.symm.trans ((hσ β' x).1 hx').1)), fun β => ⟨hI, fun x _ p hp =>
      absurd hp (Nat.not_lt_zero _), fun q => ⟨WithTopology.toTopology ⊥ (a β), g β q.1.2.2⟩,
      ?_, fun x hx _ => ?_, ?_⟩⟩
  · refine (Bundle.Trivial.isInducing_toProd _ _).continuous_iff.2 (continuous_const.prodMk ?_)
    exact (g β).toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  · refine ⟨_, LinearEquiv.ofBijective ((g β).toLinearMap.comp
      ((LinearMap.snd ℝ _ _).comp (verticalSpace (σ β).M x).subtype)) ⟨fun u u' h => ?_,
        fun v => ?_⟩, fun q hq => rfl⟩
    · obtain ⟨w, hw⟩ := (hv β x hx).le u.2
      obtain ⟨w', hw'⟩ := (hv β x hx).le u'.2
      refine Subtype.ext ?_
      have : u.1.2 = u'.1.2 := (g β).injective h
      rw [← hw, ← hw'] at this ⊢
      exact congrArg _ this
    · exact ⟨⟨(0, (g β).symm v), hv β x hx ▸ ⟨_, rfl⟩⟩, (g β).apply_symm_apply v⟩
  · ext z
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      let x : Total r n l := (γ β z.1.1.2.2.1, z.1.1.2)
      have hx : x ∈ (σ β).M := (hσ β x).2 ⟨rfl, h2⟩
      refine ⟨⟨(x, (0, z.1.2.2)), ⟨hx, hv β x hx ▸ ⟨_, rfl⟩⟩, fun p hp =>
        absurd hp (Nat.not_lt_zero _)⟩, Prod.ext (Prod.ext (Prod.ext h1.symm rfl)
          (Prod.ext ?_ rfl)) h4.symm⟩
      exact Eq.trans (funext fun i => by simp [extendZero]) h3.symm
    · rintro ⟨q, rfl⟩
      refine ⟨congrArg (extendZero r) ((hσ β _).1 q.2.1.1).1, ((hσ β _).1 q.2.1.1).2, ?_, rfl⟩
      obtain ⟨w, hw⟩ := (hv β _ q.2.1.1).le q.2.1.2
      show extendZero r q.1.2.1 = 0
      rw [← hw]
      exact funext fun i => by simp [extendZero]

/-- A stratum followed by a continuous map of bundles that is a linear isomorphism on every fibre
is a stratum. -/
theorem IsBundleStratum.mapBundle {n j c l m : ℕ} {K : Fin n → ℕ} {B B' : Type} {E : B → Type}
    {E' : B' → Type} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [∀ b, AddCommGroup (E' b)] [∀ b, Module ℝ (E' b)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E')]
    {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)}
    (h : IsBundleStratum c I G)
    (Φ : TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E →
      TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E')
    (hΦ : Continuous Φ)
    (hlin : ∀ b, ∃ (a : B') (e : E b ≃ₗ[ℝ] E' a), ∀ v, Φ ⟨b, v⟩ = ⟨a, e v⟩) :
    IsBundleStratum c I fun β => (fun z => (z.1, Φ z.2)) '' G β := by
  obtain ⟨r, σ, hdisj, hσ⟩ := h
  refine ⟨r, σ, hdisj, fun β => ⟨(hσ β).1, (hσ β).2.1, ?_⟩⟩
  obtain ⟨F, hF, hFl, hG⟩ := (hσ β).2.2
  refine ⟨Φ ∘ F, hΦ.comp hF, fun x hx hp => ?_, ?_⟩
  · obtain ⟨b, e, he⟩ := hFl x hx hp
    obtain ⟨a, e', he'⟩ := hlin b
    exact ⟨a, e.trans e', fun q hq => (congrArg Φ (he q hq)).trans (he' _)⟩
  · show (fun z => (z.1, Φ z.2)) '' G β = _
    rw [hG, ← Set.range_comp]
    rfl

/-- A continuous family of linear maps after one smooth map is a smooth family. -/
theorem isSmoothFamily_comp {A : Type} [TopologicalSpace A] {r m r' : ℕ} {U : Set A}
    {L : A → (Fin m → ℝ) →L[ℝ] (Fin r' → ℝ)} (hL : Continuous L)
    {Φ : (Fin r → ℝ) → Fin m → ℝ} (hΦ : ContDiff ℝ ∞ Φ) :
    IsSmoothFamily U fun a e => L a (Φ e) := by
  refine ⟨fun a _ => (L a).contDiff.comp hΦ, fun q => Continuous.continuousOn ?_⟩
  have h : ∀ p : A × (Fin r → ℝ), iteratedFDeriv ℝ q (fun e => L p.1 (Φ e)) p.2 =
      (L p.1).compContinuousMultilinearMap (iteratedFDeriv ℝ q Φ p.2) := fun p =>
    (L p.1).iteratedFDeriv_comp_left hΦ.contDiffAt (mod_cast le_top)
  simp only [h]
  exact (ContinuousLinearMap.compContinuousMultilinearMapL ℝ _ _ _).continuous₂.comp
    ((hL.comp continuous_fst).prodMk
      ((hΦ.continuous_iteratedFDeriv (mod_cast le_top)).comp continuous_snd))

/-- Finitely many distinct points have smooth functions that tell them apart. -/
theorem exists_contDiff_apply_eq_ite {r m : ℕ} {P : Fin m → Fin r → ℝ}
    (hP : Function.Injective P) :
    ∃ Φ : (Fin r → ℝ) → Fin m → ℝ, ContDiff ℝ ∞ Φ ∧
      ∀ β β', Φ (P β) β' = if β = β' then 1 else 0 := by
  classical
  let D : (Fin r → ℝ) → (Fin r → ℝ) → ℝ := fun u v => ∑ i, (u i - v i) ^ 2
  have hD : ∀ u v, D u v = 0 ↔ u = v := fun u v => by
    refine (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).trans ⟨fun h => funext
      fun i => sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h i (Finset.mem_univ i))), ?_⟩
    rintro rfl i -
    simp
  refine ⟨fun e β => ∏ β' ∈ Finset.univ.erase β, D e (P β') / D (P β) (P β'),
    contDiff_pi.2 fun β => contDiff_prod fun β' _ => ContDiff.div_const
      (ContDiff.sum fun i _ => ((contDiff_apply ℝ ℝ i).sub contDiff_const).pow 2) _, ?_⟩
  intro β β'
  split_ifs with h
  · subst h
    refine Finset.prod_eq_one fun γ hγ => div_self fun h0 => ?_
    exact (Finset.ne_of_mem_erase hγ) (hP ((hD _ _).1 h0)).symm
  · exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h, Finset.mem_univ β⟩)
      (by rw [(hD _ _).2 rfl, zero_div])

namespace StructuredSingularityDatum

variable {n l r N m : ℕ} (X : StructuredSingularityDatum n 1)

/-- The fibre of a datum of length one at a frame is finitely many points at rest, each with a
linear identification of the box directions with a fibre of the bundle of codimension `0`. -/
theorem exists_linkPoints (α : X.TopFrame) :
    ∃ (m r : ℕ) (P : Fin m → Fin r → ℝ) (a : Fin m → (X.bundle 0).Base)
      (g : ∀ β, (Fin n → ℝ) ≃ₗ[ℝ] (X.bundle 0).Fiber (a β)), Function.Injective P ∧
      ∀ (e : PointVector) (b : ℝ) (v : EuclideanSpace ℝ (Fin (n - 1)))
        (y : (X.bundle 0).Total),
        (((e, (b, (⟨α.proj, α.basis.repr.symm v⟩ : X.topBundle.Total))), y) ∈ X.link 0 0 ↔
          ∃ β, e = (extendZero r (P β), 0) ∧ y = ⟨a β, g β (linkDirection n 0 b v)⟩) := by
  classical
  obtain ⟨r, σ, -, hσ⟩ := (X.isLink 0 α).1 0
  obtain ⟨hI, -, F, -, hlin, hG⟩ := hσ 0
  change X.toStructuredShape.frameCylinder 0 α 0 = _ at hG
  obtain ⟨t₀, hh₀, ht₀⟩ := exists_mem_boxFamily_linkIntervals n (0 : ℕ)
  let s₀ : ExtSimplex 0 := ExtSimplex.vertex 0
  have hpos : ∀ (x : Total r n 0), ∀ p : Fin r, (p : ℕ) < 0 → 0 ≤ x.1 p := fun _ p hp =>
    absurd hp (Nat.not_lt_zero _)
  have hz : extendZero r (0 : Fin r → ℝ) = 0 := funext fun i => by simp [extendZero]
  -- the cylinder does not depend on the time
  have hmove : ∀ x ∈ (σ 0).M, ∀ y ∈ boxFamily (linkIntervals n 0), (x.1, y) ∈ (σ 0).M := by
    intro x hx y hy
    let q : cornerBundle (σ 0).M 0 := ⟨(x, 0), ⟨hx, Submodule.zero_mem _⟩, hpos x⟩
    have h1 : ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), F q) ∈
        X.toStructuredShape.frameCylinder 0 α 0 := by
      refine Eq.mpr (congrArg (_ ∈ ·) hG) ⟨q, rfl⟩
    obtain ⟨-, -, b, v, -, hl⟩ := h1
    have h2 : ((((extendZero r x.1, y), (extendZero r (0 : Fin r → ℝ), linkDirection n 0 b v)),
        F q) : (X.toStructuredShape.truncate 0 (Nat.zero_le _)).Graph 0 0) ∈
        X.toStructuredShape.frameCylinder 0 α 0 :=
      ⟨hy, fun d hd => absurd hd (Nat.not_lt_zero _), b, v, rfl, hl⟩
    rw [hG] at h2
    obtain ⟨q', hq'⟩ := h2
    have : q'.1.1 = (x.1, y) :=
      Prod.ext (extendZero_injective r (congrArg (fun z => z.1.1.1) hq' :))
        (congrArg (fun z => z.1.1.2) hq' :)
    exact this ▸ q'.2.1.1
  have hbox : ∀ x ∈ (σ 0).M, x.2 ∈ boxFamily (linkIntervals n 0) := fun x hx => by
    have := (σ 0).subset_box x hx
    rwa [hI] at this
  have hv : ∀ x ∈ (σ 0).M, verticalSpace (σ 0).M x =
      LinearMap.range (LinearMap.inr ℝ (Fin r → ℝ) (Fin n → ℝ)) := by
    intro x hx
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rintro _ ⟨w, rfl⟩
      obtain ⟨W, hW, hWI⟩ := exists_isOpen_ambient_box r (linkIntervals n 0)
      have hd : HasDerivAt (fun t : ℝ =>
          ((x.1, x.2.1 + t • w, x.2.2.1) : Ambient r n 0)) (0, w, 0) 0 :=
        (hasDerivAt_const (0 : ℝ) x.1).prodMk (((((hasDerivAt_id (0 : ℝ)).smul_const w).const_add
          x.2.1).congr_deriv (one_smul ℝ w)).prodMk (hasDerivAt_const (0 : ℝ) x.2.2.1))
      refine mem_tangentSpace_of_hasDerivAt hd (by simp [Total.toAmbient]) ?_
      filter_upwards [hd.continuousAt.preimage_mem_nhds (hW.mem_nhds (x := _) (by
        simpa [Total.toAmbient] using (hWI x).2 (hbox x hx)))] with t ht
      let y : Total r n 0 := (x.1, x.2.1 + t • w, x.2.2)
      exact ⟨y, hmove x hx y.2 ((hWI y).1 ht), rfl⟩
    · rw [LinearMap.finrank_range_of_inj LinearMap.inr_injective, Module.finrank_fin_fun,
        (σ 0).finrank_verticalSpace hx]
      rfl
  let Q : Set (Fin r → ℝ) := {u | ((u, (t₀, s₀)) : Total r n 0) ∈ (σ 0).M}
  have hQc : IsCompact Q := by
    have h := ((σ 0).proper {(t₀, s₀)} (Set.singleton_subset_iff.2 (hI.symm ▸ ht₀ s₀))
      isCompact_singleton).image continuous_fst
    refine (Eq.subst (motive := IsCompact) ?_ h)
    ext u
    constructor
    · rintro ⟨x, ⟨hx, hx2⟩, rfl⟩
      show (x.1, (t₀, s₀)) ∈ (σ 0).M
      rw [← (hx2 : x.2 = (t₀, s₀))]
      exact hx
    · exact fun hu => ⟨(u, (t₀, s₀)), ⟨hu, rfl⟩, rfl⟩
  have hiso : ∀ u ∈ Q, ∃ U : Set (Fin r → ℝ), IsOpen U ∧ u ∈ U ∧ Q ∩ U ⊆ {u} := by
    intro u hu
    obtain ⟨-, c, G', -, hloc, -, -⟩ := (σ 0).submersion _ hu
    have hker := tangentSpace_eq_ker hloc
    obtain ⟨hsm, -, U, hU, hxU, hMU⟩ := hloc
    let ι : (Fin r → ℝ) →L[ℝ] Ambient r n 0 :=
      ContinuousLinearMap.inl ℝ (Fin r → ℝ) ((Fin n → ℝ) × (Fin 1 → ℝ))
    let f : (Fin r → ℝ) → Fin c → ℝ := fun w => G' (w, t₀, s₀.1)
    let x₀ : Ambient r n 0 := (u, t₀, s₀.1)
    have hf : HasFDerivAt f ((fderiv ℝ G' x₀).comp ι) u := by
      refine ((hsm.differentiable (by simp)) x₀).hasFDerivAt.comp u ?_
      exact (hasFDerivAt_id u).prodMk ((hasFDerivAt_const t₀ u).prodMk (hasFDerivAt_const s₀.1 u))
    have hinj : Function.Injective ((fderiv ℝ G' x₀).comp ι) := by
      refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun w hw => ?_)
      have h1 : ((w, 0) : (Fin r → ℝ) × (Fin n → ℝ)) ∈
          verticalSpace (σ 0).M (u, (t₀, s₀)) := by
        show ((w, ((0 : Fin n → ℝ), (0 : Fin 1 → ℝ))) : Ambient r n 0) ∈ tangentSpace _ _
        rw [hker ⟨_, hu, rfl⟩]
        exact hw
      rw [hv _ hu] at h1
      obtain ⟨w', hw'⟩ := h1
      exact (congrArg Prod.fst hw').symm
    obtain ⟨C, hC⟩ : ∃ C, AntilipschitzWith C ((fderiv ℝ G' x₀).comp ι) := by
      obtain ⟨C, -, hC⟩ := LinearMap.exists_antilipschitzWith
        ((fderiv ℝ G' x₀).comp ι).toLinearMap (LinearMap.ker_eq_bot.2 hinj)
      exact ⟨C, hC⟩
    have hne := hf.eventually_ne (c := f u) ⟨C, hC⟩
    rw [eventually_nhdsWithin_iff] at hne
    have hemb : Continuous fun w : Fin r → ℝ => ((w, t₀, s₀.1) : Ambient r n 0) :=
      continuous_id.prodMk continuous_const
    obtain ⟨V, hV, hVo, huV⟩ :=
      mem_nhds_iff.1 (Filter.inter_mem hne (hemb.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU)))
    refine ⟨V, hVo, huV, fun w hw => ?_⟩
    by_contra hwu
    obtain ⟨h1, h2⟩ := hV hw.2
    refine h1 hwu ?_
    have hz' : ∀ w ∈ Q, ((w, t₀, s₀.1) : Ambient r n 0) ∈ U → f w = 0 := fun w hwQ hwU =>
      (hMU.le ⟨⟨_, hwQ, rfl⟩, hwU⟩).1
    exact (hz' w hw.1 h2).trans (hz' u hu hxU).symm
  choose! U hUo hUmem hUsub using hiso
  obtain ⟨T, hT⟩ := hQc.elim_nhds_subcover' (fun u hu => U u) fun u hu =>
    (hUo u hu).mem_nhds (hUmem u hu)
  have hQ : Q.Finite := (T.finite_toSet.image Subtype.val).subset fun u hu => by
    obtain ⟨w, hw, huw⟩ := Set.mem_iUnion₂.1 (hT hu)
    exact ⟨w, hw, (hUsub w w.2 ⟨hu, huw⟩).symm⟩
  have := hQ.fintype
  let e₀ := (Fintype.equivFin Q).symm
  have hx : ∀ β, (((e₀ β).1, (t₀, s₀)) : Total r n 0) ∈ (σ 0).M := fun β => (e₀ β).2
  have hlin' : ∀ β, ∃ (a : (X.bundle 0).Base)
      (ev : verticalSpace (σ 0).M ((e₀ β).1, (t₀, s₀)) ≃ₗ[ℝ] (X.bundle 0).Fiber a),
      ∀ (q : cornerBundle (σ 0).M 0) (hq : q.1.1 = ((e₀ β).1, (t₀, s₀))),
        F q = (⟨a, ev ⟨q.1.2, hq ▸ q.2.1.2⟩⟩ : (X.bundle 0).Total) :=
    fun β => hlin _ (hx β) (hpos _)
  choose a ev hev using hlin'
  let g : ∀ β, (Fin n → ℝ) ≃ₗ[ℝ] (X.bundle 0).Fiber (a β) := fun β =>
    ((LinearEquiv.ofInjective (LinearMap.inr ℝ (Fin r → ℝ) (Fin n → ℝ))
      LinearMap.inr_injective).trans (LinearEquiv.ofEq _ _ (hv _ (hx β)).symm)).trans (ev β)
  refine ⟨Fintype.card Q, r, fun β => (e₀ β).1, a, g,
    fun β β' h => e₀.injective (Subtype.ext h), fun e b v y => ?_⟩
  have hmem : ∀ (e : PointVector) (y : (X.bundle 0).Total),
      ((e, (b, (⟨α.proj, α.basis.repr.symm v⟩ : X.topBundle.Total))), y) ∈ X.link 0 0 ↔
        ((((e.1, (t₀, s₀)), (e.2, linkDirection n 0 b v)), y) :
          (X.toStructuredShape.truncate 0 (Nat.zero_le _)).Graph 0 0) ∈
            X.toStructuredShape.frameCylinder 0 α 0 := fun e y =>
    (X.mem_frameCylinder_iff 0 0 α (ht₀ s₀) hh₀ e b v y).symm
  rw [hmem, hG]
  constructor
  · rintro ⟨q, hq⟩
    have h2 : q.1.1.2 = (t₀, s₀) := (congrArg (fun z => z.1.1.2) hq :)
    have hu : q.1.1.1 ∈ Q := by
      show (q.1.1.1, (t₀, s₀)) ∈ (σ 0).M
      rw [← h2]
      exact q.2.1.1
    obtain ⟨β, hβ⟩ : ∃ β, (e₀ β).1 = q.1.1.1 := ⟨e₀.symm ⟨_, hu⟩, by simp⟩
    have hq1 : q.1.1 = ((e₀ β).1, (t₀, s₀)) := Prod.ext hβ.symm h2
    obtain ⟨w, hw⟩ := (hv _ (hx β)).le (hq1 ▸ q.2.1.2)
    have hw1 : q.1.2.1 = 0 := (congrArg Prod.fst hw).symm
    have hw2 : q.1.2.2 = linkDirection n 0 b v := (congrArg (fun z => z.1.2.2) hq :)
    refine ⟨β, Prod.ext ?_ ?_, ?_⟩
    · exact (congrArg (fun z => z.1.1.1) hq :).symm.trans (congrArg (extendZero r) hβ.symm)
    · refine (congrArg (fun z => z.1.2.1) hq :).symm.trans ?_
      show extendZero r q.1.2.1 = 0
      rw [hw1, hz]
    · refine (congrArg Prod.snd hq :).symm.trans ((hev β q hq1).trans ?_)
      refine congrArg (TotalSpace.mk (a β)) (congrArg (ev β) (Subtype.ext ?_))
      exact Prod.ext hw1 hw2
  · rintro ⟨β, rfl, rfl⟩
    let q : cornerBundle (σ 0).M 0 :=
      ⟨((((e₀ β).1, (t₀, s₀)) : Total r n 0), (0, linkDirection n 0 b v)),
        ⟨hx β, (hv _ (hx β)).ge ⟨linkDirection n 0 b v, rfl⟩⟩, hpos _⟩
    refine ⟨q, Prod.ext (Prod.ext rfl (Prod.ext hz rfl)) ((hev β q rfl).trans ?_)⟩
    rfl

/-- The graph of a motion of finitely many points at the places `P`. -/
def pointsMove (P : Fin m → Fin r → ℝ) (γ : Fin m → (Fin (l + 1) → ℝ) → Fin N → ℝ) :
    SmoothingGraph 0 l := fun _ =>
  {w | ∃ β, w.1.2 = (extendZero r (P β), 0) ∧ w.2 = (extendZero N (γ β w.1.1.1), 0)}

/-- The points and vectors of a fibre given by finitely many points are these points at rest. -/
theorem mem_linkVectors_points_iff (α : X.TopFrame) {P : Fin m → Fin r → ℝ}
    {a : Fin m → (X.bundle 0).Base} {g : ∀ β, (Fin n → ℝ) ≃ₗ[ℝ] (X.bundle 0).Fiber (a β)}
    (hlink : ∀ (e : PointVector) (b : ℝ) (v : EuclideanSpace ℝ (Fin (n - 1)))
      (y : (X.bundle 0).Total),
      (((e, (b, (⟨α.proj, α.basis.repr.symm v⟩ : X.topBundle.Total))), y) ∈ X.link 0 0 ↔
        ∃ β, e = (extendZero r (P β), 0) ∧ y = ⟨a β, g β (linkDirection n 0 b v)⟩))
    (e : PointVector) :
    (α.proj, e) ∈ X.toStructuredShape.linkVectors 0 0 ↔ ∃ β, e = (extendZero r (P β), 0) := by
  constructor
  · rintro ⟨⟨⟨e', b, ⟨x, w⟩⟩, y⟩, hq, he⟩
    obtain rfl : x = α.proj := (congrArg Prod.fst he :)
    obtain rfl : e' = e := (congrArg Prod.snd he :)
    rw [← LinearIsometryEquiv.symm_apply_apply α.basis.repr w] at hq
    obtain ⟨β, hβ, -⟩ := (hlink _ _ _ _).1 hq
    exact ⟨β, hβ⟩
  · rintro ⟨β, rfl⟩
    exact ⟨_, (hlink _ 0 0 ⟨a β, g β (linkDirection n 0 0 0)⟩).2 ⟨β, rfl, rfl⟩, rfl⟩

/-- A motion of the points of a fibre apart and off the slots of bordisms is a smoothing along the
constant frame. -/
theorem isSmoothing_pointsMove (α : X.TopFrame) {P : Fin m → Fin r → ℝ}
    (hP : Function.Injective P) {a : Fin m → (X.bundle 0).Base}
    {g : ∀ β, (Fin n → ℝ) ≃ₗ[ℝ] (X.bundle 0).Fiber (a β)}
    (hlink : ∀ (e : PointVector) (b : ℝ) (v : EuclideanSpace ℝ (Fin (n - 1)))
      (y : (X.bundle 0).Total),
      (((e, (b, (⟨α.proj, α.basis.repr.symm v⟩ : X.topBundle.Total))), y) ∈ X.link 0 0 ↔
        ∃ β, e = (extendZero r (P β), 0) ∧ y = ⟨a β, g β (linkDirection n 0 b v)⟩))
    (γ : Fin m → (Fin (l + 1) → ℝ) → Fin N → ℝ) (hγ : ∀ β, ContDiff ℝ ∞ (γ β))
    (hb : ∀ β, ∃ C, ∀ s : ExtSimplex l, ‖γ β s.1‖ ≤ C)
    (hne : ∀ s : ExtSimplex l, Function.Injective fun β => γ β s.1)
    (hfree : ∀ β (s : ExtSimplex l) q, extendZero N (γ β s.1) (bodySlot 0 q) = 0) :
    X.IsSmoothing (ContinuousMap.const _ α) (pointsMove P γ) := by
  classical
  obtain ⟨Φ, hΦ, hΦP⟩ := exists_contDiff_apply_eq_ite hP
  let L : ExtSimplex l → (Fin m → ℝ) →L[ℝ] (Fin N → ℝ) := fun s =>
    ∑ β, ContinuousLinearMap.smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) β) (γ β s.1)
  have hL : Continuous L := continuous_finsetSum _ fun β _ =>
    (ContinuousLinearMap.smulRightL ℝ _ _ _).continuous.comp
      ((hγ β).continuous.comp continuous_subtype_val)
  have hLP : ∀ s β, L s (Φ (P β)) = γ β s.1 := fun s β => by simp [L, hΦP]
  have hz : ∀ K, extendZero K (0 : Fin K → ℝ) = 0 := fun K => funext fun i => by simp [extendZero]
  have hres : ∀ β, (fun i : Fin r => extendZero r (P β) i) = P β := fun β => funext fun i => by
    simp [extendZero]
  have hD : ∀ p, p ∈ X.smoothingDomain (ContinuousMap.const (ExtSimplex l) α) 0 ↔
      ∃ β, p.2 = (extendZero r (P β), 0) := fun p =>
    X.mem_linkVectors_points_iff α hlink p.2
  let σ : ExtSimplex l × PointVector → PointVector := fun p =>
    (extendZero N (L p.1 (Φ fun i => p.2.1 i)), 0)
  have hσ : ∀ s β, σ (s, (extendZero r (P β), 0)) = (extendZero N (γ β s.1), 0) := fun s β => by
    simp only [σ, hres, hLP]
  refine ⟨fun j => ?_, ?_⟩
  · obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    refine ⟨σ, ?_, ?_, ?_, ?_, fun s₀ => ⟨Set.univ, isOpen_univ, trivial, r, N,
      fun s e => L s (Φ e), isSmoothFamily_comp hL hΦ, fun p hp _ => ?_⟩⟩
    · ext ⟨⟨s, e⟩, o⟩
      constructor
      · rintro ⟨β, h1, h2⟩
        dsimp only at h1 h2
        subst h1
        exact ⟨(s, (extendZero r (P β), 0)), (hD _).2 ⟨β, rfl⟩,
          Prod.ext rfl ((hσ s β).trans h2.symm)⟩
      · rintro ⟨⟨s', e'⟩, hp, he⟩
        obtain ⟨β, hβ⟩ := (hD _).1 hp
        dsimp only at hβ
        subst hβ
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (congrArg Prod.fst he :)
        exact ⟨β, rfl, (congrArg Prod.snd he :).symm.trans (hσ _ β)⟩
    · have he : Continuous fun v : Fin N → ℝ => extendZero N v := continuous_pi fun i => by
        by_cases h : i < N
        · simpa [extendZero, h] using continuous_apply (A := fun _ : Fin N => ℝ) ⟨i, h⟩
        · simpa [extendZero, h] using continuous_const
      exact ((he.comp ((hL.comp continuous_fst).clm_apply (hΦ.continuous.comp
        (continuous_pi fun i => (continuous_apply _).comp
          (continuous_fst.comp continuous_snd))))).prodMk continuous_const).continuousOn
    · rintro ⟨s, e⟩ hp ⟨s', e'⟩ hp' h
      obtain ⟨β, hβ⟩ := (hD _).1 hp
      obtain ⟨β', hβ'⟩ := (hD _).1 hp'
      dsimp only at hβ hβ'
      subst hβ hβ'
      obtain rfl : s = s' := (congrArg Prod.fst h :)
      have h2 : σ (s, (extendZero r (P β), 0)) = σ (s, (extendZero r (P β'), 0)) :=
        (congrArg Prod.snd h :)
      rw [hσ, hσ] at h2
      rw [hne s (extendZero_injective N (congrArg Prod.fst h2 :))]
    · rintro ⟨s, e⟩ hp q
      obtain ⟨β, hβ⟩ := (hD _).1 hp
      dsimp only at hβ
      subst hβ
      rw [hσ]
      exact ⟨hfree β s q, rfl⟩
    · obtain ⟨β, hβ⟩ := (hD _).1 hp
      refine ⟨P β, 0, hβ.trans (Prod.ext rfl (hz r).symm), ?_⟩
      have : σ p = σ (p.1, (extendZero r (P β), 0)) := by rw [← hβ]
      rw [this, hσ]
      simp only [hLP, map_zero, hz]
  · refine (StructuredShape.isTuple_zero_iff _ _ _ _).2 ?_
    let I := linkIntervalsOver n 0 l
    have h := isStratum_movingPoints I γ hγ hb hne (fun β => β)
      (fun _ => (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm)
    let Ψ : TotalSpace (EuclideanSpace ℝ (Fin n))
        (Trivial (WithDiscreteTopology (Fin m)) (EuclideanSpace ℝ (Fin n))) →
          (X.bundle 0).Total := fun q =>
      ⟨a q.proj.ofTopology, g q.proj.ofTopology (WithLp.linearEquiv 2 ℝ (Fin n → ℝ) q.snd)⟩
    have hΨ : Continuous Ψ := by
      refine continuous_iff_continuousAt.2 fun q => ?_
      have hc : Continuous fun p : WithDiscreteTopology (Fin m) × EuclideanSpace ℝ (Fin n) =>
          Ψ ⟨p.1, p.2⟩ := by
        refine continuous_prod_of_discrete_left.2 fun β => ?_
        exact (FiberBundle.continuous_totalSpaceMk (EuclideanSpace ℝ (Fin (n - 0)))
          (X.bundle 0).Fiber _).comp (((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).trans
            (g β.ofTopology)).toLinearMap.continuous_of_finiteDimensional)
      exact (hc.comp (Bundle.Trivial.homeomorphProd (WithDiscreteTopology (Fin m))
        (EuclideanSpace ℝ (Fin n))).continuous).continuousAt
    have h' := ((isBundleStratum_iff.2 h).mapBundle (j := 0) Ψ hΨ fun b =>
      ⟨a b.ofTopology, (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).trans (g b.ofTopology), fun _ => rfl⟩
      ).gamma (m' := 1) fun _ => 1
    refine (congrArg (IsBundleStratum 0 _) (funext fun b => ?_)).mpr h'
    obtain rfl : b = 0 := Fin.eq_zero b
    ext z
    constructor
    · rintro ⟨hbox, -, e, ⟨β, he, hp⟩, b, v, hv, hl⟩
      obtain ⟨β', he', hy⟩ := (hlink _ _ _ _).1 hl
      obtain rfl : β = β' := hP (extendZero_injective r
        (congrArg Prod.fst (he.symm.trans he') :))
      refine Set.mem_iUnion₂.2 ⟨β, rfl, (z.1, ⟨WithTopology.toTopology ⊥ β,
        (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm z.1.2.2⟩),
        ⟨(congrArg Prod.fst hp :), hbox, (congrArg Prod.snd hp :), rfl⟩, Prod.ext rfl ?_⟩
      refine Eq.trans ?_ hy.symm
      simp only [Ψ, LinearEquiv.apply_symm_apply]
      exact congrArg (fun w => (⟨a β, g β w⟩ : (X.bundle 0).Total)) hv
    · intro hm
      obtain ⟨β, -, z', ⟨h1, hbox, h3, h4⟩, rfl⟩ := Set.mem_iUnion₂.1 hm
      obtain ⟨b, v, hv⟩ := exists_eq_linkDirection (n := n) (i := 0) (w := z'.1.2.2)
        fun q hq => absurd hq (Nat.not_lt_zero _)
      refine ⟨hbox, fun q hq => absurd hq (Nat.not_lt_zero _), (extendZero r (P β), 0),
        ⟨β, rfl, Prod.ext h1 h3⟩, b, v, hv, (hlink _ _ _ _).2 ⟨β, rfl, ?_⟩⟩
      show Ψ z'.2 = _
      rw [h4]
      simp only [Ψ, LinearEquiv.apply_symm_apply]
      exact congrArg (fun w => (⟨a β, g β w⟩ : (X.bundle 0).Total)) hv

/-- A smoothed frame over a point is a frame with distinct places for the points of its fibre, in
finitely many coordinates off the slots of bordisms. -/
theorem exists_eq_pointsMove (p : X.smoothFrames _⦋0⦌) {P : Fin m → Fin r → ℝ}
    (hP : Function.Injective P)
    (hD : ∀ e : PointVector, ((p.1.1 (ExtSimplex.vertex 0)).proj, e) ∈
      X.toStructuredShape.linkVectors 0 0 ↔ ∃ β, e = (extendZero r (P β), 0)) :
    ∃ (N : ℕ) (Q : Fin m → Fin N → ℝ), Function.Injective Q ∧
      (∀ β q, extendZero N (Q β) (bodySlot 0 q) = 0) ∧ p.1.2 = pointsMove P fun β _ => Q β := by
  obtain ⟨σ, hS, -, hinj, hfree, hsm⟩ := p.2.1 0
  obtain ⟨U, -, hvU, r₁, r', Ψ, -, hΨ⟩ := hsm (ExtSimplex.vertex 0)
  have hD' : ∀ β, ((ExtSimplex.vertex 0, (extendZero r (P β), 0)) :
      ExtSimplex 0 × PointVector) ∈ X.smoothingDomain p.1.1 0 := fun β => (hD _).2 ⟨β, rfl⟩
  have hz : ∀ K, extendZero K (0 : Fin K → ℝ) = 0 := fun K => funext fun i => by
    simp [extendZero]
  have hσ : ∀ β, ∃ v : Fin r' → ℝ,
      σ (ExtSimplex.vertex 0, (extendZero r (P β), 0)) = (extendZero r' v, 0) := fun β => by
    obtain ⟨e, u, h1, h2⟩ := hΨ _ (hD' β) hvU
    have hu : u = 0 := extendZero_injective r₁ ((congrArg Prod.snd h1 :).symm.trans (hz r₁).symm)
    refine ⟨Ψ (ExtSimplex.vertex 0) e, h2.trans (Prod.ext rfl ?_)⟩
    rw [hu, map_zero, hz]
  choose Q hQ using hσ
  refine ⟨r', Q, fun β β' h => hP (extendZero_injective r (congrArg (fun x => x.2.1)
    (hinj (hD' β) (hD' β') (Prod.ext rfl ((hQ β).trans (h ▸ (hQ β').symm)))) :)),
    fun β q => ?_, ?_⟩
  · have := (hfree _ (hD' β) q).1
    rwa [hQ] at this
  · funext j
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    rw [hS]
    ext ⟨⟨s, e⟩, o⟩
    obtain rfl : s = ExtSimplex.vertex 0 := Subsingleton.elim _ _
    constructor
    · rintro ⟨⟨s', e'⟩, hp, he⟩
      obtain rfl : s' = ExtSimplex.vertex 0 := Subsingleton.elim _ _
      obtain ⟨β, hβ⟩ := (hD _).1 hp
      subst hβ
      exact ⟨β, (congrArg (fun x => x.1.2) he :).symm,
        (congrArg Prod.snd he :).symm.trans (hQ β)⟩
    · rintro ⟨β, h1, h2⟩
      dsimp only at h1 h2
      subst h1
      exact ⟨_, hD' β, Prod.ext rfl ((hQ β).trans h2.symm)⟩

/-- Two smoothed frames of a datum of length one at one frame are the ends of one edge. -/
theorem exists_edge_of_forget_eq {p q : X.smoothFrames _⦋0⦌}
    (h : X.forgetSmoothing.app (op ⦋0⦌) p = X.forgetSmoothing.app (op ⦋0⦌) q) :
    ∃ e : X.smoothFrames _⦋1⦌, X.smoothFrames.δ 1 e = p ∧ X.smoothFrames.δ 0 e = q := by
  replace h : p.1.1 = q.1.1 := h
  let α : X.TopFrame := p.1.1 (ExtSimplex.vertex 0)
  obtain ⟨m, r, P₀, a, g, hP₀, hlink⟩ := X.exists_linkPoints α
  obtain ⟨rp, P, hP, hPf, hp⟩ := X.exists_eq_pointsMove p hP₀
    (X.mem_linkVectors_points_iff α hlink)
  have hpq : q.1.1 (ExtSimplex.vertex 0) = α := (DFunLike.congr_fun h _).symm
  obtain ⟨rq, Q, hQ, hQf, hq⟩ := X.exists_eq_pointsMove q hP₀
    (by rw [hpq]; exact X.mem_linkVectors_points_iff α hlink)
  let M := max rp rq
  let N := 2 * M + 2 * m + 1
  let P' : Fin m → Fin N → ℝ := fun β i => extendZero rp (P β) i
  let Q' : Fin m → Fin N → ℝ := fun β i => extendZero rq (Q β) i
  have hext : ∀ {K : ℕ}, K ≤ N → ∀ v : Fin K → ℝ,
      extendZero N (fun i => extendZero K v i) = extendZero K v := fun hK v => funext fun i => by
    by_cases hi : i < N
    · simp [extendZero, hi]
    · simp [extendZero, hi, show ¬ i < _ from fun h' => hi (h'.trans_le hK)]
  have hP' : ∀ β, extendZero N (P' β) = extendZero rp (P β) := fun β => hext (by omega) _
  have hQ' : ∀ β, extendZero N (Q' β) = extendZero rq (Q β) := fun β => hext (by omega) _
  let fresh : Fin m → Fin N := fun β => ⟨2 * M + 2 * β, by omega⟩
  let u : (Fin 2 → ℝ) → ℝ := fun x => Real.smoothTransition (x 1)
  let γ : Fin m → (Fin 2 → ℝ) → Fin N → ℝ := fun β x =>
    (1 - u x) • P' β + u x • Q' β + (u x * (1 - u x)) • Pi.single (fresh β) 1
  have hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1 := fun x =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hγ : ∀ β, ContDiff ℝ ∞ (γ β) := fun β => by
    have hu' : ContDiff ℝ ∞ u := Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ 1)
    exact (((contDiff_const.sub hu').smul contDiff_const).add (hu'.smul contDiff_const)).add
      ((hu'.mul (contDiff_const.sub hu')).smul contDiff_const)
  have hb : ∀ β, ∃ C, ∀ s : ExtSimplex 1, ‖γ β s.1‖ ≤ C := fun β => by
    refine ⟨‖P' β‖ + ‖Q' β‖ + ‖(Pi.single (fresh β) 1 : Fin N → ℝ)‖, fun s => ?_⟩
    obtain ⟨h0, h1⟩ := hu s.1
    refine (norm_add₃_le).trans ?_
    gcongr
    all_goals
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> nlinarith)
  have hne : ∀ s : ExtSimplex 1, Function.Injective fun β => γ β s.1 := by
    intro s β β' hγγ
    by_contra hne
    have hfr : fresh β ≠ fresh β' := fun h' => hne (Fin.ext (by
      have := congrArg Fin.val h'
      simp only [fresh] at this
      omega))
    have hzP : ∀ b b', P' b (fresh b') = 0 ∧ Q' b (fresh b') = 0 := fun b b' =>
      ⟨by simp [P', extendZero, show ¬ (fresh b' : ℕ) < rp by simp only [fresh]; omega],
        by simp [Q', extendZero, show ¬ (fresh b' : ℕ) < rq by simp only [fresh]; omega]⟩
    have h1 := congrFun hγγ (fresh β)
    simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hzP, Pi.single_eq_same,
      Pi.single_eq_of_ne hfr, mul_zero, zero_add, mul_one] at h1
    rcases mul_eq_zero.1 h1 with hu0 | hu1
    · refine hne (hP (extendZero_injective rp ?_))
      have : P' β = P' β' := by simpa [γ, hu0] using hγγ
      rw [← hP', ← hP', this]
    · refine hne (hQ (extendZero_injective rq ?_))
      have hu1' : u s.1 = 1 := by linarith
      have : Q' β = Q' β' := by simpa [γ, hu1'] using hγγ
      rw [← hQ', ← hQ', this]
  have hfree : ∀ β (s : ExtSimplex 1) k, extendZero N (γ β s.1) (bodySlot 0 k) = 0 := by
    intro β s k
    have h1 := hPf β k
    have h2 := hQf β k
    rw [← hP'] at h1
    rw [← hQ'] at h2
    by_cases hk : bodySlot 0 k < N
    · simp only [extendZero, hk, ↓reduceDIte] at h1 h2 ⊢
      have hf : (⟨bodySlot 0 k, hk⟩ : Fin N) ≠ fresh β := fun h' => by
        have := congrArg Fin.val h'
        simp only [fresh, bodySlot] at this
        omega
      simp [γ, h1, h2, Pi.single_eq_of_ne hf]
    · simp [extendZero, hk]
  refine ⟨⟨(ContinuousMap.const _ α, pointsMove P₀ γ),
    X.isSmoothing_pointsMove α hP₀ hlink γ hγ hb hne hfree⟩, ?_⟩
  have key : ∀ (i : Fin 2) (s : ExtSimplex 0),
      (ExtSimplex.map (SimplexCategory.δ i).toOrderHom s).1 1 = if i = 0 then 1 else 0 := by
    intro i s
    obtain rfl : s = ExtSimplex.vertex 0 := Subsingleton.elim _ _
    fin_cases i <;>
      simp [ExtSimplex.map, ExtSimplex.vertex, SimplexCategory.δ, Fin.succAboveOrderEmb,
        ExtSimplex.pushforward_single]
  constructor
  · refine Subtype.ext (Prod.ext (ContinuousMap.ext fun s => ?_) ?_)
    · exact congrArg (fun t => p.1.1 t) (Subsingleton.elim _ _)
    · show (pointsMove P₀ γ).spatial (SimplexCategory.δ 1).toOrderHom = p.1.2
      rw [hp]
      funext j
      ext ⟨⟨s, e⟩, o⟩
      have hk : (fun β => γ β (ExtSimplex.map (SimplexCategory.δ 1).toOrderHom s).1) = P' :=
        funext fun β => by
        have hu0 : u (ExtSimplex.map (SimplexCategory.δ 1).toOrderHom s).1 = 0 := by
          simp [u, key]
        simp [γ, hu0]
      exact exists_congr fun β => and_congr Iff.rfl (by rw [congrFun hk β, hP'])
  · refine Subtype.ext (Prod.ext (ContinuousMap.ext fun s => ?_) ?_)
    · exact (congrArg (fun t => p.1.1 t) (Subsingleton.elim _ _)).trans (DFunLike.congr_fun h s)
    · show (pointsMove P₀ γ).spatial (SimplexCategory.δ 0).toOrderHom = q.1.2
      rw [hq]
      funext j
      ext ⟨⟨s, e⟩, o⟩
      have hk : (fun β => γ β (ExtSimplex.map (SimplexCategory.δ 0).toOrderHom s).1) = Q' :=
        funext fun β => by
        have hu1 : u (ExtSimplex.map (SimplexCategory.δ 0).toOrderHom s).1 = 1 := by
          simp [u, key]
        simp [γ, hu1]
      exact exists_congr fun β => and_congr Iff.rfl (by rw [congrFun hk β, hQ'])

/-- In length one the component of the cone depends only on the frame. -/
theorem mk_cone_eq_of_forget_eq {p q : X.smoothFrames _⦋0⦌}
    (h : X.forgetSmoothing.app (op ⦋0⦌) p = X.forgetSmoothing.app (op ⦋0⦌) q) :
    SSet.π₀.mk (X.cone p) = SSet.π₀.mk (X.cone q) := by
  obtain ⟨e, h1, h0⟩ := X.exists_edge_of_forget_eq h
  rw [← X.coneMap_app p, ← X.coneMap_app q]
  exact SSet.π₀.sound ((SSet.Edge.mk e h1 h0).map X.coneMap)

end StructuredSingularityDatum

end CobordismSingularities
