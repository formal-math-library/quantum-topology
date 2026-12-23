/-
Link diagrams of systems of simple closed curves at different heights.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.LoopAnnulus
import Canon.Lemmas.Skein.MulticurveBasis

/-!
# The diagram of curves at different heights

Let finitely many simple closed curves of an oriented surface `F` meet transversally and without
triple points, and give each of them a height, different heights to curves that meet.  The vertical
bands over the curves at these heights form a framed link of the thickened surface `F × ℝ`.  This
file shows that the diagram of this link, for the framing by the surface, is the union of the
curves: the value of the link in the module of diagrams of `F` is the class of a diagram whose
crossings are the points where two of the curves meet, and no power of `-A³` appears.

The vertical bands are turned about their cores into horizontal bands, which are annuli of the
surface round the curves.

## Main statements

* `Checks.crossings_eq_crossingSet`: the crossings of a shadow diagram.
* `Checks.exists_diagram`: the diagram of curves at different heights.
-/

open Set Function Skein Skein.SurfaceDiagram Skein.Fibred
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]

/-- The crossings of a shadow diagram of regular cores are the double points of the shadows. -/
theorem crossings_eq_crossingSet {o : Manifold.Orientation I M} {p : M → F}
    (hp : IsSmoothlyFibred o p) {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c)
    (hreg : IsRegularOver o p c Set.univ) {D : SurfaceDiagram (∅ : Set F)}
    (hD : IsShadowDiagram o p c D) : D.crossings = crossingSet p c := by
  refine Subset.antisymm (fun y hy => ?_) fun y hy => ?_
  · by_contra hn
    have hcr : IsCrossingAt D.carrier y (D.mark y) := hy
    have hmem : y ∈ D.carrier := hcr.mem
    rw [hD.1] at hmem hcr
    obtain ⟨i, s, rfl⟩ := hmem
    exact not_isCrossingAt_of_isArcAt (hreg.isArcAt_shadow hp hc hn) _ hcr
  · obtain ⟨m, hm, hmark⟩ := hreg.exists_mark hp hc hy
    obtain ⟨i, j, s, s', hi, hj, hne⟩ := hy
    have key : ∀ i j s s', p (c i s) = y → p (c j s') = y → ¬ (i = j ∧ ∃ k : ℤ, s' = s + k) →
        ∀ e ψ, IsFibreChart o p e ψ → y ∈ e.source →
          chartHeight ψ (c j s') < chartHeight ψ (c i s) → D.mark y = m := by
      rintro i j s s' rfl hj hne e ψ hψ hsrc hlt
      obtain ⟨η₀, hη₀, h1⟩ := hD.2 e ψ hψ i j s s' hj.symm hsrc hne hlt
      obtain ⟨η₁, hη₁, h2⟩ := hmark e ψ hψ i j s s' rfl hj hsrc hne hlt
      have hpos : 0 < min η₀ η₁ / 2 := half_pos (lt_min hη₀ hη₁)
      have hlt' : min η₀ η₁ / 2 < min η₀ η₁ := half_lt_self (lt_min hη₀ hη₁)
      rw [h1 _ ⟨hpos, hlt'.trans_le (min_le_left _ _)⟩,
        h2 _ ⟨hpos, hlt'.trans_le (min_le_right _ _)⟩]
    have hDm : D.mark y = m := by
      obtain ⟨e, ψ, hψ, hsrc⟩ := hp.1 (c i s) (hc.2.2.2.2 i s)
      have hsrc' : p (c j s') ∈ e.source := (hj.trans hi.symm) ▸ hsrc
      have hx : c i s ∈ range ψ := hψ.mem_range _ (hc.2.2.2.2 i s) hsrc
      have hx' : c j s' ∈ range ψ := hψ.mem_range _ (hc.2.2.2.2 j s') hsrc'
      rcases lt_or_gt_of_ne (hψ.chartHeight_ne hx hx' (hi.trans hj.symm)
        fun h => hne (hc.2.2.2.1 i j s s' h)) with hlt | hgt
      · refine key j i s' s hj hi ?_ e ψ hψ (hi ▸ hsrc) hlt
        rintro ⟨rfl, k, rfl⟩
        exact hne ⟨rfl, -k, by push_cast; ring⟩
      · exact key i j s s' hi hj hne e ψ hψ (hi ▸ hsrc) hgt
    change IsCrossingAt D.carrier y (D.mark y)
    rw [hDm, hD.1]
    exact hm
end General

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The simple closed curves `c i` of the surface, each with a height `m i` and a half-width
`r i > 0`, form a **stacked system**: where two of them meet they are transverse and their intervals
of heights `[m i - r i, m i + r i]` are disjoint, and no three of them have a common point. -/
structure IsStackedSystem {n : ℕ} (c : Fin n → ℝ → F) (m r : Fin n → ℝ) : Prop where
  /-- The curves are smooth simple closed curves. -/
  isLoop : ∀ i, KCF.IsLoop (𝓡∂ 2) (c i)
  /-- The half-widths are positive. -/
  pos : ∀ i, 0 < r i
  /-- The intervals of heights of two curves that meet are disjoint. -/
  lt_abs_sub : ∀ i j, i ≠ j → (∃ t t', c i t = c j t') → r i + r j < |m i - m j|
  /-- Two curves are transverse where they meet. -/
  isTransverseAt : ∀ i j, i ≠ j → ∀ t t', c i t = c j t' →
    KCF.IsTransverseAt (𝓡∂ 2) (c i) (c j) t t'
  /-- Three curves have no common point. -/
  ne : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → ∀ t t' t'', c i t = c j t' → c j t' ≠ c k t''

/-- Pairwise disjoint simple closed curves form a stacked system at all heights. -/
theorem isStackedSystem_of_disjoint {n : ℕ} {c : Fin n → ℝ → F}
    (hc : ∀ i, KCF.IsLoop (𝓡∂ 2) (c i)) (hd : Pairwise (onFun Disjoint fun i => range (c i)))
    (m : Fin n → ℝ) {r : Fin n → ℝ} (hr : ∀ i, 0 < r i) : IsStackedSystem c m r := by
  have hne : ∀ i j, i ≠ j → ∀ t t', c i t ≠ c j t' := fun i j hij t t' h =>
    Set.disjoint_left.1 (hd hij) (mem_range_self t) (h ▸ mem_range_self t')
  exact ⟨hc, hr, fun i j hij ⟨t, t', h⟩ => absurd h (hne i j hij t t'),
    fun i j hij t t' h => absurd h (hne i j hij t t'),
    fun i j _ hij _ _ t t' _ h => absurd h (hne i j hij t t')⟩

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- The differential of a map to the surface, through the chart of the base of a fibre chart. -/
theorem mfderiv_eq_comp_symm {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {o : Manifold.Orientation (𝓡∂ 2) F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → F × ℝ}
    (h : IsFibreChart (thickenedOrientation o) Prod.fst e ψ) (he : IsSmoothChart (𝓡 2) e)
    {f : E' → F} (hf : ContMDiff 𝓘(ℝ, E') (𝓡∂ 2) ∞ f) {x : E'} (hx : f x ∈ e.source) :
    DifferentiableAt ℝ (fun y => e (f y)) x ∧ ∀ v : E', mfderiv 𝓘(ℝ, E') (𝓡∂ 2) f x v =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) e.symm (e (f x))
        (fderiv ℝ (fun y => e (f y)) x v) := by
  have h1 : ContMDiffAt 𝓘(ℝ, E') (𝓡 2) ∞ (fun y => e (f y)) x :=
    (he.1.contMDiffAt (e.open_source.mem_nhds hx)).comp x (hf x)
  have h2 : DifferentiableAt ℝ (fun y => e (f y)) x :=
    (contMDiffAt_iff_contDiffAt.1 h1).differentiableAt (by simp)
  have hs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ e.symm :=
    h.contMDiff_symm isSectioned_fst.contMDiff_proj
  have hev : f =ᶠ[𝓝 x] e.symm ∘ fun y => e (f y) := by
    filter_upwards [hf.continuous.continuousAt.eventually (e.open_source.mem_nhds hx)] with y hy
    exact (e.left_inv hy).symm
  refine ⟨h2, fun v => ?_⟩
  rw [hev.mfderiv_eq, mfderiv_comp x (hs.mdifferentiable (by simp) _) h2.mdifferentiableAt,
    mfderiv_eq_fderiv]
  rfl
/-- The map `(s, t) ↦ (τ (s, u t), h + (1 - u) r t)`: for `u = 0` the vertical band over the core
of the band `τ`, for `u = 1` the band itself, at the height `h`. -/
def tilt (τ : ℝ × ℝ → F) (h r u : ℝ) (q : ℝ × ℝ) : F × ℝ :=
  (τ (q.1, u * q.2), h + (1 - u) * (r * q.2))

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- For a smooth band `τ`, the tilted bands depend smoothly on the parameter `u` and the point of
the plane together. -/
theorem contMDiff_tilt {τ : ℝ × ℝ → F} (hτ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ τ) (h r : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × ℝ × ℝ => tilt τ h r q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => ((q.2.1, q.1 * q.2.2) : ℝ × ℝ) := by fun_prop
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => h + (1 - q.1) * (r * q.2.2) := by fun_prop
  exact (hτ.comp h1.contMDiff).prodMk h2.contMDiff

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The tilted band is immersed along its core. -/
theorem injective_mfderiv_tilt {τ : ℝ × ℝ → F} (hτ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ τ) {h r : ℝ}
    (hr : r ≠ 0) (u s : ℝ) (hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) τ (s, 0))) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (tilt τ h r u) (s, 0)) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => ((q.1, u * q.2) : ℝ × ℝ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (u • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, 0) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul u)
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => h + (1 - u) * (r * q.2))
      ((1 - u) • r • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, 0) :=
    ((hasFDerivAt_snd.const_mul r).const_mul (1 - u)).const_add h
  have hτ0 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) τ (s, u * 0) := hτ.mdifferentiable (by simp) _
  have h3 : mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (tilt τ h r u) (s, 0) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q : ℝ × ℝ => τ (q.1, u * q.2)) (s, 0)).prod
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun q : ℝ × ℝ => h + (1 - u) * (r * q.2)) (s, 0)) :=
    mfderiv_prodMk (hτ0.comp (s, 0) h1.differentiableAt.mdifferentiableAt)
      h2.differentiableAt.mdifferentiableAt
  have h4 : ∀ x : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q : ℝ × ℝ => τ (q.1, u * q.2)) (s, 0) x =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) τ (s, u * 0) (x.1, u * x.2) := fun x => by
    have h5 := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := 𝓡∂ 2) (g := τ)
      (f := fun q : ℝ × ℝ => ((q.1, u * q.2) : ℝ × ℝ)) (s, 0) hτ0
      h1.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, h1.fderiv] at h5
    exact congrArg (fun L => L x) h5
  have h6 : ∀ x : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun q : ℝ × ℝ => h + (1 - u) * (r * q.2))
      (s, 0) x = (1 - u) * (r * x.2) := fun x => by
    rw [mfderiv_eq_fderiv, h2.fderiv]
    rfl
  rw [h3]
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have h7 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) τ (s, u * 0) (x.1, u * x.2) = 0 :=
    (h4 x).symm.trans (congrArg Prod.fst hx)
  have h8 : (1 - u) * (r * x.2) = 0 := (h6 x).symm.trans (congrArg Prod.snd hx)
  rw [mul_zero] at h7
  have h9 : ((x.1, u * x.2) : ℝ × ℝ) = 0 := hinj (h7.trans (map_zero _).symm)
  have h10 : x.1 = 0 := congrArg Prod.fst h9
  have h11 : u * x.2 = 0 := congrArg Prod.snd h9
  have h12 : x.2 = 0 := by
    rcases mul_eq_zero.1 h11 with h | h
    · rw [h, sub_zero, one_mul] at h8
      exact (mul_eq_zero.1 h8).resolve_left hr
    · exact h
  exact Prod.ext h10 h12
omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The core of a tilted band does not depend on the tilt. -/
theorem tilt_core (τ : ℝ × ℝ → F) (h r u s : ℝ) : tilt τ h r u (s, 0) = (τ (s, 0), h) := by
  simp [tilt]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The tilted bands over a system of closed curves, with disjoint intervals of heights where two
curves meet, are a smooth family of band germs. -/
theorem isGermFamily_tilt {n : ℕ} {c : Fin n → ℝ → F} {m r : Fin n → ℝ}
    (h : IsStackedSystem c m r) {τ : Fin n → ℝ × ℝ → F}
    (hτ : ∀ i, IsBandFamily (𝓡∂ 2) fun _ : Fin 1 => τ i) (hτc : ∀ i t, τ i (t, 0) = c i t) :
    IsGermFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) fun u i => tilt (τ i) (m i) (r i) u := by
  have hcore : ∀ u i s, tilt (τ i) (m i) (r i) u (s, 0) = (c i s, m i) := fun u i s => by
    rw [tilt_core, hτc]
  refine ⟨fun i => contMDiff_tilt ((hτ i).1 0) _ _, fun u _ => ⟨fun i => ?_, fun i s t => ?_,
    fun i s => ?_, fun i j s s' he => ?_, fun i s => ?_⟩⟩
  · exact (contMDiff_tilt ((hτ i).1 0) _ _).comp
      (contDiff_const.prodMk contDiff_id).contMDiff
  · simp only [tilt, (hτ i).2.1 0 s (u * t)]
  · exact injective_mfderiv_tilt ((hτ i).1 0) (h.pos i).ne' u s ((hτ i).2.2.1 0 s 0 (by simp))
  · have h' : (c i s, m i) = (c j s', m j) := (hcore u i s).symm.trans (he.trans (hcore u j s'))
    rw [Prod.mk.injEq] at h'
    by_cases hij : i = j
    · subst hij
      exact ⟨rfl, (h.isLoop i).eq_add_int _ _ h'.1⟩
    · have h1 := h.lt_abs_sub i j hij ⟨s, s', h'.1⟩
      rw [h'.2, sub_self, abs_zero] at h1
      exact absurd h1 (not_lt.2 (add_pos (h.pos i) (h.pos j)).le)
  · change ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).IsInteriorPoint (tilt (τ i) (m i) (r i) u (s, 0))
    rw [hcore]
    exact isInteriorPoint_prod_real_iff.2 ((h.isLoop i).isInteriorPoint s)

/-- The cores of a stacked system have regular shadows. -/
theorem isRegularOver_fst [T2Space F] (o : Manifold.Orientation (𝓡∂ 2) F) {n : ℕ}
    {c : Fin n → ℝ → F} {m r : Fin n → ℝ} (h : IsStackedSystem c m r) :
    IsRegularOver (thickenedOrientation o) Prod.fst (fun i s => (c i s, m i)) Set.univ := by
  have hp : IsSmoothlyFibred (thickenedOrientation o) (Prod.fst : F × ℝ → F) :=
    isSmoothlyFibred_of_isSectioned (isFibred_fst (by simp) o) isSectioned_fst
  have hd : ∀ e ψ, IsFibreChart (thickenedOrientation o) (Prod.fst : F × ℝ → F) e ψ →
      ∀ y ∈ e.source, ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2), ∀ i s,
        c i s = y → KCF.velocity (𝓡∂ 2) (c i) s = L (deriv (fun s => e (c i s)) s) :=
    fun e ψ hψ y hy => ⟨mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) e.symm (e y),
      fun i s hs => by
        subst hs
        exact (mfderiv_eq_comp_symm hψ (hp.2 e ψ hψ) (h.isLoop i).contMDiff hy).2 1⟩
  refine ⟨fun e ψ hψ i s _ hs h0 => ?_, fun e ψ hψ i j s s' _ hs hij hne => ?_,
    fun i j k s s' s'' _ hij hjk => ?_⟩
  · obtain ⟨L, hL⟩ := hd e ψ hψ (c i s) hs
    have h1 : KCF.velocity (𝓡∂ 2) (c i) s = 0 := by
      rw [hL i s rfl, show deriv (fun s => e (c i s)) s = 0 from h0, map_zero]
    have h2 : ∀ x : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (c i) s x = (0 : EuclideanSpace ℝ (Fin 2)) :=
      fun x => by
        have h3 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (c i) s x = x • KCF.velocity (𝓡∂ 2) (c i) s := by
          conv_lhs => rw [show x = x • (1 : ℝ) from (mul_one x).symm]
          exact map_smul _ _ _
        rw [h3, h1, smul_zero]
    exact (h.isLoop i).mfderiv_ne_zero s (ContinuousLinearMap.ext h2)
  · have hij' : c i s = c j s' := hij
    have hne' : i ≠ j := fun he => hne ⟨he, (h.isLoop i).eq_add_int _ _ (he ▸ hij')⟩
    obtain ⟨L, hL⟩ := hd e ψ hψ (c i s) hs
    refine LinearIndependent.pair_iff.2 fun x y hxy => h.isTransverseAt i j hne' s s' hij' x y ?_
    rw [hL i s rfl, hL j s' hij'.symm, ← map_smul, ← map_smul, ← map_add]
    exact (congrArg L hxy).trans (map_zero L)
  · by_cases h1 : i = j
    · subst h1
      exact Or.inl ⟨rfl, (h.isLoop i).eq_add_int _ _ hij⟩
    · by_cases h2 : j = k
      · subst h2
        exact Or.inr (Or.inl ⟨rfl, (h.isLoop j).eq_add_int _ _ hjk⟩)
      · by_cases h3 : i = k
        · subst h3
          exact Or.inr (Or.inr ⟨rfl, (h.isLoop i).eq_add_int _ _ (hij.trans hjk)⟩)
        · exact absurd hjk (h.ne i j k h1 h2 h3 s s' s'' hij)

/-- A band of the surface, taken at a constant height, is nowhere vertical. -/
theorem twistDet_tilt_one_ne_zero {o : Manifold.Orientation (𝓡∂ 2) F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → F × ℝ}
    (h : IsFibreChart (thickenedOrientation o) Prod.fst e ψ) (he : IsSmoothChart (𝓡 2) e)
    {n : ℕ} {τ : Fin n → ℝ × ℝ → F} (hτ : ∀ i, IsBandFamily (𝓡∂ 2) fun _ : Fin 1 => τ i)
    (m r : Fin n → ℝ) {i : Fin n} {s : ℝ} (hs : τ i (s, 0) ∈ e.source) :
    twistDet Prod.fst e (fun i => tilt (τ i) (m i) (r i) 1) i s ≠ 0 := by
  obtain ⟨h1, h2⟩ := mfderiv_eq_comp_symm h he ((hτ i).1 0) hs
  have hinj := (hτ i).2.2.1 0 s 0 (by simp)
  set L := fderiv ℝ (fun y => e (τ i y)) (s, 0) with hL
  have hL0 : ∀ v : ℝ × ℝ, L v = 0 → v = 0 := fun v hv => by
    exact hinj (((h2 v).trans ((congrArg _ hv).trans (map_zero _))).trans (map_zero _).symm)
  have hd : HasFDerivAt (fun y => e (τ i y)) L (s, 0) := h1.hasFDerivAt
  have hd1 : deriv (fun s => e (tilt (τ i) (m i) (r i) 1 (s, 0)).1) s = L (1, 0) := by
    have h3 : HasDerivAt (fun s : ℝ => ((s, 0) : ℝ × ℝ)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))
    simpa [tilt, comp_def] using (hd.comp_hasDerivAt s h3).deriv
  have hd2 : deriv (fun t => e (tilt (τ i) (m i) (r i) 1 (s, t)).1) 0 = L (0, 1) := by
    have h3 : HasDerivAt (fun t : ℝ => ((s, t) : ℝ × ℝ)) (0, 1) 0 :=
      (hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id 0)
    simpa [tilt, comp_def] using (hd.comp_hasDerivAt 0 h3).deriv
  change Diagram.planeDet (deriv (fun s => e (tilt (τ i) (m i) (r i) 1 (s, 0)).1) s)
    (deriv (fun t => e (tilt (τ i) (m i) (r i) 1 (s, t)).1) 0) ≠ 0
  rw [hd1, hd2]
  refine Diagram.planeDet_ne_zero_of_linearIndependent (LinearIndependent.pair_iff.2
    fun x y hxy => ?_)
  have h3 := hL0 (x, y) (by
    rw [show ((x, y) : ℝ × ℝ) = x • (1, 0) + y • (0, 1) by simp, map_add, map_smul, map_smul]
    exact hxy)
  exact ⟨congrArg Prod.fst h3, congrArg Prod.snd h3⟩

/-- **The diagram of curves at different heights.**  A stacked system of simple closed curves of an
oriented surface is drawn by a diagram whose crossings are the points where two of the curves meet:
for every parameter, the value of the framed link of the vertical bands over the curves is the class
of this diagram. -/
theorem exists_diagram [T2Space F] (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R]
    {T : Set F → Prop} (hT : ∀ C, Surface.BoundsSmoothDisk C → T C) {n : ℕ} {c : Fin n → ℝ → F}
    {m r : Fin n → ℝ} (h : IsStackedSystem c m r) :
    ∃ D : SurfaceDiagram (∅ : Set F), D.carrier = ⋃ i, range (c i) ∧
      D.crossings = {y | ∃ i j, i ≠ j ∧ y ∈ range (c i) ∩ range (c j)} ∧
      ∀ (A : Rˣ) (L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)),
        (L : Set (F × ℝ)) = ⋃ i, range (c i) ×ˢ Icc (m i - r i) (m i + r i) →
        IsLinkValue R A T (thickenedOrientation o) Prod.fst L (LoopSkein.mk T R A D) := by
  have hp : IsSmoothlyFibred (thickenedOrientation o) (Prod.fst : F × ℝ → F) :=
    isSmoothlyFibred_of_isSectioned (isFibred_fst (by simp) o) isSectioned_fst
  choose τ hτ hτc using fun i => KCF.exists_isBandFamily_of_isLoop (by simp) o (h.isLoop i)
  have hG := isGermFamily_tilt h hτ hτc
  set G : ℝ → Fin n → ℝ × ℝ → F × ℝ := fun u i => tilt (τ i) (m i) (r i) u with hGdef
  have hcore : (fun i s => G 1 i (s, 0)) = fun i s => (c i s, m i) := by
    funext i s
    exact (tilt_core _ _ _ _ _).trans (by rw [hτc])
  have hG1 : IsBandGerm ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (G 1) := hG.2 1 (right_mem_Icc.2 zero_le_one)
  have hreg : IsRegularOver (thickenedOrientation o) Prod.fst (fun i s => G 1 i (s, 0))
      Set.univ := by
    rw [hcore]
    exact isRegularOver_fst o h
  obtain ⟨D, hD⟩ := exists_isShadowDiagram hp hG1.isCoreSystem hreg
  have htw : ∀ e ψ, IsFibreChart (thickenedOrientation o) (Prod.fst : F × ℝ → F) e ψ → ∀ i s,
      (G 1 i (s, 0)).1 ∈ e.source → twistDet Prod.fst e (G 1) i s ≠ 0 := fun e ψ hψ i s hs =>
    twistDet_tilt_one_ne_zero hψ (hp.2 e ψ hψ) hτ m r (by simpa [hGdef, tilt] using hs)
  refine ⟨D, ?_, ?_, fun A L hL => ?_⟩
  · rw [hD.1]
    ext y
    simp only [mem_ofPred_eq, mem_iUnion, mem_range]
    exact exists_congr fun i => exists_congr fun s => by
      rw [show (G 1 i (s, 0)).1 = c i s from congrArg Prod.fst (congrFun (congrFun hcore i) s)]
  · rw [crossings_eq_crossingSet hp hG1.isCoreSystem hreg hD, hcore]
    ext y
    constructor
    · rintro ⟨i, j, s, s', hi, hj, hne⟩
      refine ⟨i, j, fun he => hne ⟨he, ?_⟩, ⟨s, hi⟩, ⟨s', hj⟩⟩
      subst he
      exact (h.isLoop i).eq_add_int _ _ (hi.trans hj.symm)
    · rintro ⟨i, j, hne, ⟨s, hi⟩, ⟨s', hj⟩⟩
      exact ⟨i, j, s, s', hi, hj, fun he => hne he.1⟩
  · have hG0 : G 0 = fun i => verticalBand (c i) (fun _ => m i) (r i) := by
      funext i q
      simp [hGdef, tilt, verticalBand, hτc]
    refine Reaches.isLinkValue hp hT (g := G 1) ⟨G, hG, ?_, ?_, rfl⟩
      ⟨hG1, hreg, fun e ψ hψ i s hs h0 => absurd h0 (htw e ψ hψ i s hs)⟩
      ⟨D, 0, hD, ⟨∅, fun _ => 0,
        fun x => ⟨fun hx => absurd hx (Finset.notMem_empty x), ?_⟩, ?_, ?_⟩, ?_⟩
    · rw [hG0]
      exact isBandFamily_verticalBand_const h.pos (fun i => (h.isLoop i).contMDiff)
        (fun i => (h.isLoop i).periodic) (fun i => (h.isLoop i).mfderiv_ne_zero)
        (fun i => (h.isLoop i).eq_add_int) h.lt_abs_sub fun i => (h.isLoop i).isInteriorPoint
    · rw [hG0, hL, bandSet_verticalBand_const c m h.pos]
    · rintro ⟨-, e, ψ, hψ, hs, h0⟩
      exact absurd h0 (htw e ψ hψ _ _ hs)
    · exact fun x hx => absurd hx (Finset.notMem_empty x)
    · rw [Finset.sum_empty]
    · simp
end Checks
