/-
Smooth convergence on manifolds, read in coordinates.
-/
import Canon.Lemmas.Analysis.SmoothJetsConvergence
import Canon.Lemmas.FieldTheory.BV.Convenient.Limit
import Canon.Lemmas.FieldTheory.BV.DiffOp.Calculus
import Canon.Lemmas.FieldTheory.BV.DiffOp.Family

/-!
# Smooth convergence in coordinates

A sequence of maps on a manifold converges smoothly when its images under every differential
operator converge uniformly on compact sets.  Through any smooth map from a coordinate space it
then converges with all derivatives, since the derivatives in coordinates of a map are values of
differential operators, and conversely.  Functionals with supports in one compact set are sums of
forms on functions of coordinates.

## Main definitions and results

* `BVTheory.TendstoSmoothly`: uniform convergence on compact sets with all derivatives.
* `BVTheory.TendstoSmoothly.tendstoJets_comp`, `BVTheory.tendstoSmoothly_of_tendstoJets`.
* `BVTheory.exists_localisation`: functionals as sums of forms in coordinates.
-/

open scoped Manifold ContDiff Topology
open Set Filter SmoothFamily

noncomputable section

universe u

namespace BVTheory

/-- Smooth maps converge smoothly when their images under every differential operator converge
uniformly on compact sets. -/
def TendstoSmoothly {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*}
    [TopologicalSpace HX] (IX : ModelWithCorners ℝ EX HX) {X : Type*} [TopologicalSpace X]
    [ChartedSpace HX X] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u : ℕ → X → V) (v : X → V) : Prop :=
  (∀ j, ContMDiff IX 𝓘(ℝ, V) ∞ (u j)) ∧ ContMDiff IX 𝓘(ℝ, V) ∞ v ∧
    ∀ (r : ℕ) (L : (X → V) → X → ℝ), IsDiffOpOfOrder IX r L →
      ∀ C : Set X, IsCompact C → TendstoUniformlyOn (fun j => L (u j)) (L v) atTop C

section DirectionalDerivative

/-- A directional derivative has order one. -/
theorem isDiffOpOfOrder_fderiv_apply {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (v : A) : IsDiffOpOfOrder 𝓘(ℝ, A) 1 fun (u : A → ℝ) x => fderiv ℝ u x v := by
  have hd : ∀ {u : A → ℝ}, ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, ℝ) ∞ u → Differentiable ℝ u :=
    fun hu => (contMDiff_iff_contDiff.1 hu).differentiable (by simp)
  have hc : ∀ {f u : A → ℝ}, ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, ℝ) ∞ f → ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, ℝ) ∞ u →
      ∀ x, fderiv ℝ (f • u) x v = f x • fderiv ℝ u x v + fderiv ℝ f x v * u x := by
    intro f u hf hu x
    rw [fderiv_smul (hd hf x) (hd hu x)]
    simp
  refine ⟨fun u hu => (((contMDiff_iff_contDiff.1 hu).fderiv_right (m := ∞)
    (by simp)).clm_apply contDiff_const).contMDiff, fun u w hu hw => funext fun x => ?_,
    fun c u hu => funext fun x => ?_, fun fs hlen hf u hu => funext fun x => ?_⟩
  · rw [fderiv_add (hd hu x) (hd hw x)]
    rfl
  · rw [fderiv_const_smul (hd hu x)]
    rfl
  obtain ⟨f, g, rfl⟩ := List.length_eq_two.1 hlen
  have hff := hf f (by simp)
  have hgg := hf g (by simp)
  show fderiv ℝ (g • f • u) x v - g x • fderiv ℝ (f • u) x v -
    f x • (fderiv ℝ (g • u) x v - g x • fderiv ℝ u x v) = 0
  have hfu : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, ℝ) ∞ (f • u) := hff.smul hu
  rw [hc hgg hfu, hc hff hu, hc hgg hu]
  simp only [Pi.smul_apply', smul_eq_mul]
  ring

end DirectionalDerivative

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*}
  [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X]
  [ChartedSpace HX X] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The value of an iterated derivative on fixed vectors is a differential operator. -/
theorem isDiffOpOfOrder_iteratedFDeriv_apply :
    ∀ (l : ℕ) (m : Fin l → A),
      IsDiffOpOfOrder 𝓘(ℝ, A) l fun (h : A → ℝ) z => iteratedFDeriv ℝ l h z m
  | 0, m => by
    have e : (fun (h : A → ℝ) z => iteratedFDeriv ℝ 0 h z m) = id := by
      funext h z; simp [iteratedFDeriv_zero_apply]
    rw [e]
    refine ⟨fun u hu => hu, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun fs hlen _ u _ => ?_⟩
    obtain ⟨f, rfl⟩ := List.length_eq_one_iff.1 hlen
    exact sub_self (f • u)
  | l + 1, m => by
    have h := ((isDiffOpOfOrder_fderiv_apply (m 0)).comp
      (isDiffOpOfOrder_iteratedFDeriv_apply l (Fin.tail m))).mono (Nat.add_comm 1 l).le
    have e : ∀ u, ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, ℝ) ∞ u →
        (fun z => fderiv ℝ (fun y => iteratedFDeriv ℝ l u y (Fin.tail m)) z (m 0)) =
          fun z => iteratedFDeriv ℝ (l + 1) u z m := fun u hu => funext fun z => by
      have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ l u) z :=
        (((contMDiff_iff_contDiff.1 hu).iteratedFDeriv_right (m := ∞)
          (by exact_mod_cast le_top)).differentiable (by simp)) z
      rw [iteratedFDeriv_succ_apply_left, fderiv_continuousMultilinear_apply_const_apply hd]
    refine ⟨fun u hu => e u hu ▸ h.contMDiff_apply u hu,
      fun u w hu hw => ?_, fun c u hu => ?_, fun fs hlen hf u hu => ?_⟩
    · rw [← e _ (hu.add hw), ← e u hu, ← e w hw]; exact h.map_add u w hu hw
    · have hcu : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, ℝ) ∞ (c • u) :=
        (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := c)).smul hu
      rw [← e _ hcu, ← e u hu]; exact h.map_smul c u hu
    · exact (iteratedCommutator_congr (fun w hw => (e w hw).symm) fs hf u hu).trans
        (h.iteratedCommutator_eq_zero fs hlen hf u hu)

/-- An operator of coordinates of a cut-off piece is an operator on the manifold. -/
theorem isDiffOpOfOrder_pullback {l : ℕ} {B : (A → ℝ) → A → ℝ}
    (hB : IsDiffOpOfOrder 𝓘(ℝ, A) l B) {e : X → A} {g : A → X} {χ : X → ℝ}
    (he : ContMDiff IX 𝓘(ℝ, A) ∞ e) (hg : ContMDiff 𝓘(ℝ, A) IX ∞ g)
    (hχ : ContMDiff IX 𝓘(ℝ, ℝ) ∞ χ) (hinv : ∀ x, χ x ≠ 0 → g (e x) = x) (φ : V →L[ℝ] ℝ) :
    IsDiffOpOfOrder IX l fun (u : X → V) x => χ x * B (fun a => φ (u (g a))) (e x) := by
  have hT : ∀ {u : X → V}, ContMDiff IX 𝓘(ℝ, V) ∞ u →
      ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, ℝ) ∞ fun a => φ (u (g a)) :=
    fun hu => φ.contDiff.contMDiff.comp (hu.comp hg)
  have key : ∀ (fs : List (X → ℝ)), (∀ f ∈ fs, ContMDiff IX 𝓘(ℝ, ℝ) ∞ f) → ∀ u,
      ContMDiff IX 𝓘(ℝ, V) ∞ u → ∀ x, iteratedCommutator fs
        (fun (u : X → V) x => χ x * B (fun a => φ (u (g a))) (e x)) u x =
          χ x * iteratedCommutator (fs.map fun f a => f (g a)) B (fun a => φ (u (g a))) (e x) := by
    intro fs hf
    induction fs with
    | nil => exact fun u _ x => rfl
    | cons f fs ih =>
      intro u hu x
      show iteratedCommutator fs _ (f • u) x - f x • iteratedCommutator fs _ u x =
        χ x * (iteratedCommutator _ B ((fun a => f (g a)) • fun a => φ (u (g a))) (e x) -
          f (g (e x)) • iteratedCommutator _ B (fun a => φ (u (g a))) (e x))
      rw [ih (fun h hh => hf h (by simp [hh])) _ ((hf f (by simp)).smul hu) x,
        ih (fun h hh => hf h (by simp [hh])) u hu x]
      have e1 : (fun a => φ ((f • u) (g a))) = (fun a => f (g a)) • fun a => φ (u (g a)) := by
        funext a; simp
      by_cases hx : χ x = 0
      · simp [hx]
      · rw [e1, hinv x hx, smul_eq_mul, smul_eq_mul]; ring
  refine ⟨fun u hu => hχ.mul ((hB.contMDiff_apply _ (hT hu)).comp he),
    fun u w hu hw => funext fun x => ?_, fun c u hu => funext fun x => ?_,
    fun fs hlen hf u hu => funext fun x => ?_⟩
  · have e1 : (fun a => φ ((u + w) (g a))) = (fun a => φ (u (g a))) + fun a => φ (w (g a)) := by
      funext a; simp
    show χ x * B _ (e x) = χ x * B _ (e x) + χ x * B _ (e x)
    rw [e1, hB.map_add _ _ (hT hu) (hT hw), Pi.add_apply, mul_add]
  · have e1 : (fun a => φ ((c • u) (g a))) = c • fun a => φ (u (g a)) := by
      funext a; simp
    show χ x * B _ (e x) = c • (χ x * B _ (e x))
    rw [e1, hB.map_smul c _ (hT hu), Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
  · rw [key fs hf u hu x, hB.iteratedCommutator_eq_zero _ (by simpa using hlen) (fun h hh => by
      obtain ⟨f, hf', rfl⟩ := List.mem_map.1 hh
      exact (hf f hf').comp hg) _ (hT hu)]
    simp

/-- **Through a smooth map from a coordinate space** smooth convergence is convergence with all
derivatives. -/
theorem TendstoSmoothly.tendstoJets_comp [FiniteDimensional ℝ A]
    (hcoord : ∀ x₀ : X, ∃ (e : X → A) (g : A → X) (χ : X → ℝ), ContMDiff IX 𝓘(ℝ, A) ∞ e ∧
      ContMDiff 𝓘(ℝ, A) IX ∞ g ∧ ContMDiff IX 𝓘(ℝ, ℝ) ∞ χ ∧ χ =ᶠ[𝓝 x₀] 1 ∧
      ∀ x, χ x ≠ 0 → g (e x) = x)
    {u : ℕ → X → V} {v : X → V} (hu : TendstoSmoothly IX u v) (φ : V →L[ℝ] ℝ)
    {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T] {G : T → X}
    (hG : ContMDiff 𝓘(ℝ, T) IX ∞ G) :
    TendstoJets (fun j t => φ (u j (G t))) fun t => φ (v (G t)) := by
  refine tendstoJets_iff.2 fun i t₀ ε hε => ?_
  obtain ⟨e, g, χ, he, hg, hχ, hχ1, hinv⟩ := hcoord (G t₀)
  obtain ⟨O, hO1, hO, htO⟩ :=
    mem_nhds_iff.1 ((hG.continuous.tendsto t₀).eventually hχ1 : ∀ᶠ t in 𝓝 t₀, χ (G t) = 1)
  obtain ⟨Z, hZ, hZO, hZc⟩ := local_compact_nhds (hO.mem_nhds htO)
  have hsm : ∀ {w : X → V}, ContMDiff IX 𝓘(ℝ, V) ∞ w → ContDiff ℝ ∞ fun a => φ (w (g a)) :=
    fun hw => contMDiff_iff_contDiff.1 (φ.contDiff.contMDiff.comp (hw.comp hg))
  have heG : ContDiff ℝ ∞ fun t => e (G t) := contMDiff_iff_contDiff.1 (he.comp hG)
  -- convergence in coordinates along the map
  have hal : ∀ l : ℕ, ∀ δ > 0, ∃ U ∈ 𝓝 t₀, ∀ᶠ j in atTop, ∀ t ∈ U,
      ‖iteratedFDeriv ℝ l (fun a => φ (u j (g a))) (e (G t)) -
        iteratedFDeriv ℝ l (fun a => φ (v (g a))) (e (G t))‖ < δ := fun l δ hδ => by
    obtain ⟨K, hK, hb⟩ := exists_norm_sub_le_basis (T := A) l
    refine ⟨Z, hZ, ?_⟩
    filter_upwards [eventually_all.2 fun w : Fin l → Fin (Module.finrank ℝ A) =>
      Metric.tendstoUniformlyOn_iff.1 (hu.2.2 l _ (isDiffOpOfOrder_pullback
        (isDiffOpOfOrder_iteratedFDeriv_apply l fun q => Module.finBasis ℝ A (w q))
        he hg hχ hinv φ) (G '' Z) (hZc.image hG.continuous)) (δ / K) (div_pos hδ hK)]
      with j hj t ht
    refine (hb _ _).trans_lt ?_
    rw [← lt_div_iff₀' hK, pi_norm_lt_iff (div_pos hδ hK)]
    intro w
    have h1 : χ (G t) = 1 := hO1 (hZO ht)
    have := hj w (G t) (mem_image_of_mem G ht)
    simpa [h1, ← dist_eq_norm, dist_comm] using this
  obtain ⟨U, hU, hev⟩ := eventually_norm_iteratedFDeriv_comp_sub_lt (fun j => hsm (hu.1 j))
    (hsm hu.2.1) heG hal i hε
  refine ⟨U ∩ O, inter_mem hU (hO.mem_nhds htO), hev.mono fun j hj t ht => ?_⟩
  have heq : ∀ w : X → V, iteratedFDeriv ℝ i (fun t => φ (w (G t))) t =
      iteratedFDeriv ℝ i (fun t => φ (w (g (e (G t))))) t := fun w =>
    (Filter.EventuallyEq.iteratedFDeriv ℝ (by
      filter_upwards [hO.mem_nhds ht.2] with y hy
      rw [hinv (G y) (by rw [show χ (G y) = 1 from hO1 hy]; exact one_ne_zero)]) i).self_of_nhds
  rw [heq (u j), heq v]
  exact hj t ht.1

/-- Coordinates on a product. -/
theorem exists_coordinates_prod {B : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] {EY : Type*} [NormedAddCommGroup EY]
    [NormedSpace ℝ EY] {HY : Type*} [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
    (hX : ∀ x₀ : X, ∃ (e : X → A) (g : A → X) (χ : X → ℝ), ContMDiff IX 𝓘(ℝ, A) ∞ e ∧
      ContMDiff 𝓘(ℝ, A) IX ∞ g ∧ ContMDiff IX 𝓘(ℝ, ℝ) ∞ χ ∧ χ =ᶠ[𝓝 x₀] 1 ∧
      ∀ x, χ x ≠ 0 → g (e x) = x)
    (hY : ∀ y₀ : Y, ∃ (e : Y → B) (g : B → Y) (χ : Y → ℝ), ContMDiff IY 𝓘(ℝ, B) ∞ e ∧
      ContMDiff 𝓘(ℝ, B) IY ∞ g ∧ ContMDiff IY 𝓘(ℝ, ℝ) ∞ χ ∧ χ =ᶠ[𝓝 y₀] 1 ∧
      ∀ y, χ y ≠ 0 → g (e y) = y) (p₀ : X × Y) :
    ∃ (e : X × Y → A × B) (g : A × B → X × Y) (χ : X × Y → ℝ),
      ContMDiff (IX.prod IY) 𝓘(ℝ, A × B) ∞ e ∧ ContMDiff 𝓘(ℝ, A × B) (IX.prod IY) ∞ g ∧
      ContMDiff (IX.prod IY) 𝓘(ℝ, ℝ) ∞ χ ∧ χ =ᶠ[𝓝 p₀] 1 ∧ ∀ p, χ p ≠ 0 → g (e p) = p := by
  obtain ⟨e₁, g₁, χ₁, he₁, hg₁, hχ₁, h₁, hinv₁⟩ := hX p₀.1
  obtain ⟨e₂, g₂, χ₂, he₂, hg₂, hχ₂, h₂, hinv₂⟩ := hY p₀.2
  refine ⟨fun p => (e₁ p.1, e₂ p.2), fun a => (g₁ a.1, g₂ a.2), fun p => χ₁ p.1 * χ₂ p.2,
    (he₁.comp contMDiff_fst).prodMk_space (he₂.comp contMDiff_snd),
    (hg₁.comp contDiff_fst.contMDiff).prodMk (hg₂.comp contDiff_snd.contMDiff),
    (hχ₁.comp contMDiff_fst).mul (hχ₂.comp contMDiff_snd), ?_, fun p hp => ?_⟩
  · filter_upwards [(continuous_fst.tendsto p₀).eventually h₁,
      (continuous_snd.tendsto p₀).eventually h₂] with p a b
    simp [a, b]
  · exact Prod.ext (hinv₁ _ (left_ne_zero_of_mul hp)) (hinv₂ _ (right_ne_zero_of_mul hp))

variable [FiniteDimensional ℝ EX] [T2Space X] [IsManifold IX ∞ X] [IX.Boundaryless]

/-- Functions converge smoothly when they do so with all derivatives through smooth maps from
coordinate spaces. -/
theorem tendstoSmoothly_of_tendstoJets {f : ℕ → X → ℝ} {f₀ : X → ℝ}
    (hf : ∀ j, ContMDiff IX 𝓘(ℝ, ℝ) ∞ (f j)) (hf₀ : ContMDiff IX 𝓘(ℝ, ℝ) ∞ f₀)
    (h : ∀ (d : ℕ) (ρ : (Fin d → ℝ) → X), ContMDiff 𝓘(ℝ, Fin d → ℝ) IX ∞ ρ →
      TendstoJets (fun j z => f j (ρ z)) fun z => f₀ (ρ z)) :
    TendstoSmoothly IX f f₀ := by
  refine ⟨hf, hf₀, fun r L hL C hC => ?_⟩
  refine (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hC).1
    (Metric.tendstoLocallyUniformlyOn_iff.2 fun ε hε x₀ _ => ?_)
  obtain ⟨d, κ, ρ, a, O, hO, hx₀, hρ, hκ, ha, hform⟩ := hL.exists_local_form x₀
  have hsm : ∀ {w : X → ℝ}, ContMDiff IX 𝓘(ℝ, ℝ) ∞ w → ContDiff ℝ ∞ fun z => w (ρ z) :=
    fun hw => contMDiff_iff_contDiff.1 (hw.comp hρ)
  have hl : ∀ l : List (Fin d), TendstoJets
      (fun j => EllipticTorus.partialList l fun z => f j (ρ z))
      (EllipticTorus.partialList l fun z => f₀ (ρ z)) := fun l => by
    induction l with
    | nil => exact h d ρ hρ
    | cons q l ih =>
      exact ih.fderiv_apply
        (fun j => contDiffOn_univ.1
          (EllipticTorus.contDiffOn_partialList isOpen_univ (hsm (hf j)).contDiffOn l))
        (contDiffOn_univ.1
          (EllipticTorus.contDiffOn_partialList isOpen_univ (hsm hf₀).contDiffOn l)) _
  let s := DifferentialOperator.multiIndices (Fin d) r
  let c : ℝ := ∑ α ∈ s, ‖a α (κ x₀)‖ + 1
  have hc : 0 < c := by positivity
  have hev : ∀ α ∈ s, ∃ U ∈ 𝓝 x₀, ∀ᶠ j in atTop, ∀ x ∈ U,
      |EllipticTorus.multiPartial α (fun z => f j (ρ z)) (κ x) -
        EllipticTorus.multiPartial α (fun z => f₀ (ρ z)) (κ x)| < ε / ((s.card + 1) * (c + 1)) :=
    fun α _ => by
      obtain ⟨U, hU, hev⟩ := tendstoJets_iff.1 (hl (EllipticTorus.indexList α)) 0 (κ x₀)
        (ε / ((s.card + 1) * (c + 1))) (by positivity)
      refine ⟨κ ⁻¹' U, ((hκ.continuousOn.continuousAt (hO.mem_nhds hx₀)).preimage_mem_nhds hU),
        hev.mono fun j hj x hx => ?_⟩
      have := hj (κ x) hx
      rwa [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
        Function.comp_apply, ← dist_eq_norm, LinearIsometryEquiv.dist_map, Real.dist_eq] at this
  choose! U hU hev using hev
  have hca : ∀ᶠ x in 𝓝 x₀, ∀ α ∈ s, ‖a α (κ x)‖ ≤ c := (Finset.eventually_all s).2 fun α hα =>
    ((ha α hα x₀ hx₀).continuousAt.norm).eventually (eventually_le_nhds
      ((Finset.single_le_sum (f := fun α => ‖a α (κ x₀)‖) (fun _ _ => norm_nonneg _) hα).trans_lt
        (lt_add_one _)))
  refine ⟨_, mem_nhdsWithin_of_mem_nhds
    ((hca.and (hO.eventually_mem hx₀)).and ((Finset.eventually_all s).2 hU)), ?_⟩
  filter_upwards [(Finset.eventually_all s).2 hev] with j hj x hx
  obtain ⟨⟨hxa, hxO⟩, hxU⟩ := hx
  rw [dist_comm, Real.dist_eq, hform _ (hf j) x hxO, hform _ hf₀ x hxO, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ((Finset.sum_le_sum fun α hα => ?_).trans_lt
    (b := ∑ _α ∈ s, c * (ε / ((s.card + 1) * (c + 1)))) ?_)
  · rw [← map_sub, ← Real.norm_eq_abs]
    refine ((a α (κ x)).le_opNorm _).trans (mul_le_mul (hxa α hα) ?_ (norm_nonneg _) hc.le)
    exact (hj α hα x (hxU α hα)).le
  · rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) s.card, mul_pos hε hc]

section Manifold

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {E : FieldBundle n M} {k : ℕ}

variable (n) in
/-- Near every point of `M` there are a cut-off function and smooth maps to and from the model
space that are inverse to each other where it is not zero. -/
theorem exists_coordinates (x₀ : M) :
    ∃ (e : M → EuclideanSpace ℝ (Fin n)) (g : EuclideanSpace ℝ (Fin n) → M) (χ : M → ℝ),
      ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e ∧
        ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞ g ∧
        ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ ∧ χ =ᶠ[𝓝 x₀] 1 ∧ ∀ x, χ x ≠ 0 → g (e x) = x := by
  obtain ⟨e, g, χ, he, hg, hχ, hχ1, hinv⟩ := exists_pow_coordinates n (k := 1) fun _ => x₀
  have hc : ContMDiff (𝓡 n) (powModel n 1) ∞ fun (x : M) (_ : Fin 1) => x :=
    contMDiff_pow_iff.2 fun _ => contMDiff_id
  refine ⟨fun x => e (fun _ => x) 0, fun a => g (fun _ => a) 0, fun x => χ fun _ => x,
    contMDiff_pi_space.1 (he.comp hc) 0,
    (contMDiff_pow_apply 0).comp (hg.comp
      (contDiff_pi.2 fun _ => contDiff_id).contMDiff), hχ.comp hc,
    (hc.continuous.tendsto x₀).eventually hχ1, fun x hx => ?_⟩
  have h := congrFun (hinv _ (subset_tsupport _ hx)) 0
  show g (fun _ => e (fun _ => x) 0) 0 = x
  rwa [show (fun _ : Fin 1 => e (fun _ => x) 0) = e (fun _ => x) from
    funext fun i => by rw [Subsingleton.elim i 0]]

variable (n) in
/-- Coordinates near every point of a product of two powers. -/
theorem exists_prod_coordinates {l : ℕ} (x₀ : (Fin l → M) × (Fin k → M)) :
    ∃ (e : (Fin l → M) × (Fin k → M) →
        (Fin l → EuclideanSpace ℝ (Fin n)) × (Fin k → EuclideanSpace ℝ (Fin n)))
      (g : (Fin l → EuclideanSpace ℝ (Fin n)) × (Fin k → EuclideanSpace ℝ (Fin n)) →
        (Fin l → M) × (Fin k → M)) (χ : (Fin l → M) × (Fin k → M) → ℝ),
      ContMDiff ((powModel n l).prod (powModel n k))
          𝓘(ℝ, (Fin l → EuclideanSpace ℝ (Fin n)) × (Fin k → EuclideanSpace ℝ (Fin n))) ∞ e ∧
        ContMDiff 𝓘(ℝ, (Fin l → EuclideanSpace ℝ (Fin n)) × (Fin k → EuclideanSpace ℝ (Fin n)))
          ((powModel n l).prod (powModel n k)) ∞ g ∧
        ContMDiff ((powModel n l).prod (powModel n k)) 𝓘(ℝ, ℝ) ∞ χ ∧ χ =ᶠ[𝓝 x₀] 1 ∧
        ∀ x, χ x ≠ 0 → g (e x) = x := by
  exact exists_coordinates_prod
    (fun x => by
      obtain ⟨e, g, χ, he, hg, hχ, h1, hinv⟩ := exists_pow_coordinates n x
      exact ⟨e, g, χ, he, hg, hχ, h1, fun y hy => hinv y (subset_tsupport _ hy)⟩)
    (fun x => by
      obtain ⟨e, g, χ, he, hg, hχ, h1, hinv⟩ := exists_pow_coordinates n x
      exact ⟨e, g, χ, he, hg, hχ, h1, fun y hy => hinv y (subset_tsupport _ hy)⟩) x₀

/-- **Functionals with supports in a compact set** are sums of forms on functions of
coordinates, blind to a cut-off function of the coordinates. -/
theorem exists_localisation {K : Set (Fin k → M)} (hK : IsCompact K) :
    ∃ (P : Finset (Fin k → M)) (g : (Fin k → M) → (Fin k → EuclideanSpace ℝ (Fin n)) → Fin k → M)
      (Γ : (Fin k → M) → (Fin k → Fin E.size) → ((Fin k → EuclideanSpace ℝ (Fin n)) → ℝ) →
        Kernel E k)
      (ρ : (Fin k → M) → (Fin k → EuclideanSpace ℝ (Fin n)) → ℝ),
      (∀ p, ContMDiff 𝓘(ℝ, Fin k → EuclideanSpace ℝ (Fin n)) (powModel n k) ∞ (g p)) ∧
        (∀ p ∈ P, ContDiff ℝ ∞ (ρ p) ∧ HasCompactSupport (ρ p) ∧
          ∀ α h, Γ p α (fun a => ρ p a • h a) = Γ p α h) ∧
        (∀ p ∈ P, ∀ α h, ContDiff ℝ ∞ h → IsSmoothKernel (Γ p α h)) ∧
        ∀ F, IsDistribution F → distSupport F ⊆ K →
          (∀ p ∈ P, ∀ α, IsSmoothDual fun h => F (Γ p α h)) ∧
            ∀ w, IsSmoothKernel w → F w = ∑ p ∈ P, ∑ α, F (Γ p α fun a => w (g p a) α) := by
  obtain ⟨κ, hκ, hκc, -, hκ1⟩ := exists_pow_cutoff (n := n) hK isOpen_univ (subset_univ K)
  choose e g χ he hg hχ hχ1 hinv using fun x => exists_pow_coordinates n (M := M) (k := k) x
  obtain ⟨P, ψ, -, hψ, O, hO, hKO, hsum⟩ :=
    exists_cutoffs hK χ (fun p _ => hχ p) fun p _ => hχ1 p
  let φ : (Fin k → M) → (Fin k → M) → ℝ := fun p x => κ x * ψ p x
  have hφ : ∀ p ∈ P, ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ (φ p) := fun p hp => hκ.mul (hψ p hp).1
  have hφinv : ∀ p ∈ P, ∀ x, φ p x ≠ 0 → g p (e p x) = x := fun p hp x hx =>
    hinv p x ((hψ p hp).2.1 (subset_tsupport _ (right_ne_zero_of_mul hx)))
  choose ρ hρ hρc _ hρ1 using fun p => exists_pow_cutoff (n := n) (M := EuclideanSpace ℝ (Fin n))
    ((hκc.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_mul_subset_left (f := κ) (g := ψ p))).image (he p).continuous)
    isOpen_univ (subset_univ _)
  refine ⟨P, g, fun p α h x α' => if α' = α then φ p x * h (e p x) else 0, ρ, hg,
    fun p _ => ⟨contMDiff_pow_iff_contDiff.1 (hρ p), hρc p, fun α h => ?_⟩,
    fun p hp α h hh => isSmoothKernel_component (hφ p hp) (he p) hh α, fun F hF hFK => ?_⟩
  · funext x α'
    by_cases hx : φ p x = 0
    · simp [hx]
    · have h1 : ρ p (e p x) = 1 := (hρ1 p _ ⟨x, subset_tsupport _ hx, rfl⟩).self_of_nhds
      simp [h1]
  have hFc : IsCompact (distSupport F) := hK.of_isClosed_subset (isClosed_distSupport _) hFK
  refine ⟨fun p hp α => isSmoothDual_localDual hF hFc (hφ p hp) (he p) α, fun w hw => ?_⟩
  have hwp : ∀ p α, ContDiff ℝ ∞ fun a => w (g p a) α := fun p α =>
    contMDiff_iff_contDiff.1 ((contMDiff_pi_space.1 hw α).comp (hg p))
  rw [show F w = F (∑ p ∈ P, φ p • w) from ?_]
  · rw [hF.map_sum hFc P fun p hp => hw.mul_fun (hφ p hp)]
    refine Finset.sum_congr rfl fun p hp => ?_
    refine Eq.trans (congrArg F ?_) (sum_localDual hF hFc (hφ p hp) (he p) (hwp p)).symm
    funext x α
    by_cases hx : φ p x = 0
    · simp [hx]
    · simp [hφinv p hp x hx]
  refine hF.apply_congr hFc hw
    (isSmoothKernel_sum P fun p hp => hw.mul_fun (hφ p hp)) fun x hx => ?_
  filter_upwards [hκ1 x (hFK hx), hO.mem_nhds (hKO (hFK hx))] with y hy hyO
  funext α
  simp [φ, Finset.sum_apply, ← Finset.sum_mul, hy, hsum y hyO]

end Manifold

end BVTheory
