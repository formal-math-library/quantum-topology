/-
Full points in the fibres over generic values of the commutators.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.CommutatorCover
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.BoxFibres
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.ConullTuples
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.CriticalNull
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.CrossTuples
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.FibreIdentity
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.FullFibres
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.FullSpanPair
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.GoodIrreducible
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.PairTwists
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.RegularSlice
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.RotatedTwist
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.SewingFunctional

/-!
# Full points over almost all values

In a box the second coordinate is a function of an analytic map `Cm` that an invariant
determines.  So a functional that kills the rates at which the flows move this coordinate over
one slice kills, by the identity theorem, the rates at all points of the fibre, read through
`Cm`, and with them the velocity of the coordinate along every curve with the invariant of a flow
line through the fibre.  Near a value over which all `a b a⁻¹` fix exactly one torus these curves
include the sewing twists of turned handles, so the rates span and good points are full.  Good
handles, regular values and regular sewing values being almost everywhere in the box, full points
lie over the tuples of commutators arbitrarily near that of the base point.

## Main definitions

* `Goldman.CompactErgodicity.Orbit.matrixCommutators`: the commutators of a tuple of matrices.

## Main results

* `Goldman.CompactErgodicity.Orbit.apply_snd_velocity_eq_zero_of_fibre`: rates along a fibre.
* `Goldman.CompactErgodicity.Orbit.eq_zero_of_fderiv_matrixCommutators_eq_zero`: the commutators
  separate the second coordinate.
* `Goldman.CompactErgodicity.Orbit.eventually_isFullAt_of_good`: the full points.
* `Goldman.CompactErgodicity.Orbit.measure_setOf_singular_sewingValue_eq_zero`: null parameters.
* `Goldman.CompactErgodicity.Orbit.exists_isFullAt_near`: full points over tuples near the base.
-/

open Filter Function MeasureTheory Metric Module Set LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator commutatorElement

noncomputable section

namespace Goldman.CompactErgodicity.Orbit

section Fibre

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} {φ : ι → ℝ → V → V}
  (hφ : ∀ i, AnalyticOnNhd ℝ (fun q : ℝ × V => φ i q.1 q.2) univ)
  (h0 : ∀ i x, φ i 0 x = x) {H : Set V} (hH : ∀ i t, ∀ x ∈ H, φ i t x ∈ H)
  {α : Type*} {F : V → α} {U M : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [FiniteDimensional ℝ U] [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  {τ : U × M → V} {χ : V → U × M} {W : Set V} {I : Set U} {J : Set M}
  (hb : IsBox H F τ χ W I J)
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {Cm : V → Y}
  (hCm : AnalyticOnNhd ℝ Cm univ) (hCF : ∀ x ∈ H, ∀ y ∈ H, F x = F y → Cm x = Cm y)
  {z : U × M} (hz : z ∈ I ×ˢ J)
  (hinj : ∀ ξ, fderiv ℝ (Cm ∘ τ) z (0, ξ) = 0 → ξ = 0)
  (hconn : IsPreconnected {x | x ∈ H ∧ F x = F (τ z)})
  (hboxes : ∀ x ∈ H, F x = F (τ z) → ∃ (τ' : U × M → V) (χ' : V → U × M) (W' : Set V)
    (I' : Set U) (J' : Set M), x ∈ W' ∧ IsBox H F τ' χ' W' I' J')
  {f : M →L[ℝ] ℝ}
  (hf : ∀ i, ∀ u ∈ I,
    f (fderiv ℝ χ (τ (u, z.2)) (deriv (fun t => φ i t (τ (u, z.2))) 0)).2 = 0)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ U] [FiniteDimensional ℝ M]
  [FiniteDimensional ℝ Y] in
include hb hCm hCF hz in
/-- Along a curve in the set the velocity of `Cm` is the derivative of `Cm` on the slice of values
at the velocity of the second coordinate. -/
theorem deriv_comp_eq_fderiv_snd {u : U} (hu : u ∈ I) {c : ℝ → V} (hc0 : c 0 = τ (u, z.2))
    (hc : DifferentiableAt ℝ c 0) (hcH : ∀ᶠ t in 𝓝 0, c t ∈ H) :
    deriv (fun t => Cm (c t)) 0 =
      fderiv ℝ (Cm ∘ τ) z (0, (fderiv ℝ χ (τ (u, z.2)) (deriv c 0)).2) := by
  have hx := hb.mapsTo (show (u, z.2) ∈ I ×ˢ J from ⟨hu, hz.2⟩)
  have h₁ : HasDerivAt (fun t => (χ (c t)).2) (fderiv ℝ χ (τ (u, z.2)) (deriv c 0)).2 0 :=
    HasFDerivAt.comp_hasDerivAt (l := fun v => (χ v).2)
      (l' := (ContinuousLinearMap.snd ℝ U M).comp (fderiv ℝ χ (τ (u, z.2)))) 0
      (by rw [hc0]; exact (hb.analyticOn_symm _ hx.2).differentiableAt.hasFDerivAt.snd)
      hc.hasDerivAt
  have h₂ : HasDerivAt (fun t => Cm (τ (z.1, (χ (c t)).2)))
      (fderiv ℝ (Cm ∘ τ) z (0, (fderiv ℝ χ (τ (u, z.2)) (deriv c 0)).2)) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (l := Cm ∘ τ) 0 ?_ ((hasDerivAt_const (0 : ℝ) z.1).prodMk h₁)
    rw [hc0, hb.left_inv (u, z.2) ⟨hu, hz.2⟩]
    exact ((hCm _ (mem_univ _)).comp (hb.analyticOn z hz)).differentiableAt.hasFDerivAt
  refine (h₂.congr_of_eventuallyEq ?_).deriv
  filter_upwards [hb.eventually_curve hx hc.continuousAt hc0 hcH] with t ⟨htH, hτt⟩
  obtain ⟨hbox, -⟩ := hb.right_inv _ htH
  have hm : (z.1, (χ (c t)).2) ∈ I ×ˢ J := ⟨hz.1, hbox.2⟩
  exact hCF _ htH.1 _ (hb.mapsTo hm).1
    ((congrArg F hτt).symm.trans (hb.eq_of_snd_eq _ hbox _ hm rfl))

omit [FiniteDimensional ℝ U] [FiniteDimensional ℝ M] in
include hφ h0 hH hb hCm hCF hz hinj hconn hboxes hf in
/-- **Rates along a fibre.**  If a functional kills the rates of the second coordinate over a
slice, it kills its velocity along every curve through the slice that has the invariant of the
flow line of a point of the fibre. -/
theorem apply_snd_velocity_eq_zero_of_fibre {u : U} (hu : u ∈ I) {x : V} (hx : x ∈ H)
    (hxF : F x = F (τ z)) (i : ι) {c : ℝ → V} (hc0 : c 0 = τ (u, z.2))
    (hc : DifferentiableAt ℝ c 0) (hcH : ∀ᶠ t in 𝓝 0, c t ∈ H)
    (hcF : ∀ᶠ t in 𝓝 0, F (c t) = F (φ i t x)) :
    f (fderiv ℝ χ (τ (u, z.2)) (deriv c 0)).2 = 0 := by
  obtain ⟨S, hS⟩ := ((fderiv ℝ (Cm ∘ τ) z).toLinearMap ∘ₗ
    LinearMap.inr ℝ U M).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 hinj)
  have hST : ∀ ξ, S (fderiv ℝ (Cm ∘ τ) z (0, ξ)) = ξ := fun ξ => LinearMap.congr_fun hS ξ
  let L' : Y →L[ℝ] ℝ := f.comp (LinearMap.toContinuousLinearMap S)
  have hL : ∀ ξ, L' (fderiv ℝ (Cm ∘ τ) z (0, ξ)) = f ξ := fun ξ => congrArg f (hST ξ)
  have hflow : ∀ y, DifferentiableAt ℝ (fun t => φ i t y) 0 := fun y =>
    ((hφ i _ (mem_univ _)).comp₂ analyticAt_id analyticAt_const).differentiableAt
  have hderiv : ∀ y, deriv (fun t => Cm (φ i t y)) 0 =
      fderiv ℝ Cm y (deriv (fun t => φ i t y) 0) := fun y => by
    have h := hflow y
    rw [← comp_def Cm, fderiv_comp_deriv 0 (hCm _ (mem_univ _)).differentiableAt h, h0]
  have hG : AnalyticOnNhd ℝ (fun y => L' (fderiv ℝ Cm y (deriv (fun t => φ i t y) 0))) univ :=
    fun y _ => by
      have hg := analyticOnNhd_gen hφ ([], i) y (mem_univ _)
      unfold carriedVelocity at hg
      simp only [List.reverse_nil, List.map_nil, List.foldr_nil, fderiv_fun_id,
        ContinuousLinearMap.id_apply] at hg
      exact (L'.analyticAt _).comp
        (((ContinuousLinearMap.id ℝ (V →L[ℝ] Y)).analyticAt_bilinear _).comp₂
          (hCm.fderiv y (mem_univ _)) hg)
  have hzero := eq_zero_on_fibre hboxes hconn hG hb.isOpen_source
    ⟨_, (hb.mapsTo hz).2, (hb.mapsTo hz).1, rfl⟩ (fun y hyW hy hyF => by
      obtain ⟨hyb, hτy⟩ := hb.right_inv y ⟨hy, hyW⟩
      have h2 : (χ y).2 = z.2 := by
        rw [hb.snd_eq y ⟨hy, hyW⟩ _ (hb.mapsTo hz) hyF, hb.left_inv z hz]
      have hy' : τ ((χ y).1, z.2) = y := by rw [← h2, Prod.mk.eta, hτy]
      have h := hf i _ hyb.1
      rw [hy'] at h
      rw [← hderiv, deriv_comp_eq_fderiv_snd hb hCm hCF hz hyb.1 (by rw [hy', h0]) (hflow y)
        (.of_forall fun t => hH i t y hy), hL, hy']
      exact h) hx hxF
  rw [← hL, ← deriv_comp_eq_fderiv_snd hb hCm hCF hz hu hc0 hc hcH]
  rw [← hderiv] at hzero
  refine (congrArg L' (EventuallyEq.deriv_eq ?_)).trans hzero
  filter_upwards [hcH, hcF] with t ht htF
  exact hCF _ ht _ (hH i t x hx) htF

end Fibre

section Surface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] {N : ℕ} {ι : G →* Matrix (Fin N) (Fin N) ℂ}
  (hι : Continuous ι) (hinj : Injective ι) (hunit : ∀ k, ι k ∈ Matrix.unitaryGroup (Fin N) ℂ)
  {π : Type} [Group π] {g : ℕ} (e : π ≃* SurfaceGroup g)

/-- The commutators of the handles of a tuple of matrices, inverses read as adjoints. -/
def matrixCommutators (x : Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ) (i : Fin g) :
    Matrix (Fin N) (Fin N) ℂ :=
  x (.inl i) * x (.inr i) * star (x (.inl i)) * star (x (.inr i))

/-- The commutators of the handles are analytic in the tuple. -/
theorem analyticOnNhd_matrixCommutators :
    AnalyticOnNhd ℝ (matrixCommutators (g := g) (N := N)) univ := fun x _ => by
  let σ : Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    LinearMap.toContinuousLinearMap (starLinearEquiv ℝ (A := Matrix (Fin N) (Fin N) ℂ)).toLinearMap
  have hp : ∀ s, AnalyticAt ℝ (fun y : Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ => y s) x :=
    fun s => (ContinuousLinearMap.proj (R := ℝ) s).analyticAt x
  refine AnalyticAt.pi fun i => ?_
  exact (((hp (.inl i)).mul (hp (.inr i))).mul ((σ.analyticAt _).comp (hp (.inl i)))).mul
    ((σ.analyticAt _).comp (hp (.inr i)))

include hunit in
omit [T2Space G] [CompactSpace G] [LieGroup 𝓘(ℝ, E) ∞ G] [FiniteDimensional ℝ E]
  [ChartedSpace E G] [TopologicalSpace G] in
/-- The commutators of values are the values of the commutators. -/
theorem matrixCommutators_comp (y : Fin g ⊕ Fin g → G) :
    matrixCommutators (ι ∘ y) = fun i => ι ⁅y (.inl i), y (.inr i)⁆ :=
  funext fun i => by
    simp [matrixCommutators, star_rep hunit, commutatorElement_def]

variable {k l : ℕ} {δ : ℝ}
  {τ : (Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l) → (π →* G)}
  {M : Fin g → EuclideanSpace ℝ (Fin l) → G}
  {W : Set (Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ)}
  {χ : (Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ) →
    (Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l)}
  (hτs : ∀ γ, ∀ z ∈ ball 0 δ, ContMDiffAt
    𝓘(ℝ, (Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l)) 𝓘(ℝ, E) ∞
    (fun q => τ q γ) z)
  (hM : ∀ z ∈ ball 0 δ, ∀ i,
    ⁅genValues e (τ z) (.inl i), genValues e (τ z) (.inr i)⁆ = M i z.2)
  (hdet : ∀ z ∈ ball 0 δ, ∀ z' ∈ ball 0 δ, z.2 = z'.2 → ∀ i, z.1 i = z'.1 i →
    genValues e (τ z) (.inl i) = genValues e (τ z') (.inl i) ∧
      genValues e (τ z) (.inr i) = genValues e (τ z') (.inr i))
  (hker : ∀ z ∈ ball 0 δ, ∀ i, ∀ p : E × E,
    handleMap (chartAdRep 𝓘(ℝ, E)) (genValues e (τ z) (.inl i)) (genValues e (τ z) (.inr i))
        p = 0 →
      ∃! w : EuclideanSpace ℝ (Fin k),
        (rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inl i)) z (Pi.single i w, 0),
          rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inr i)) z (Pi.single i w, 0)) = p)
  {α : Type*} {F : (Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ) → α}
  (hb : IsBox (range fun ψ : π →* G => ι ∘ genValues e ψ) F
    (fun z => ι ∘ genValues e (τ z)) χ W (ball 0 δ) (ball 0 δ))

include hι hinj hunit hτs hdet hker hb in
/-- **The commutators separate the second coordinate infinitesimally.** -/
theorem eq_zero_of_fderiv_matrixCommutators_eq_zero
    {z : (Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l)} (hz : z ∈ ball 0 δ)
    {ξ : EuclideanSpace ℝ (Fin l)}
    (h : fderiv ℝ (matrixCommutators ∘ fun q => ι ∘ genValues e (τ q)) z (0, ξ) = 0) : ξ = 0 := by
  classical
  set emb := fun q => ι ∘ genValues e (τ q) with hemb
  have hgen : ∀ s, ContMDiffAt 𝓘(ℝ, (Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l))
      𝓘(ℝ, E) ∞ (fun q => genValues e (τ q) s) z := fun s => hτs _ z hz
  have hD : ∀ v s, fderiv ℝ emb z v s = repDeriv ι (rightLogDeriv 𝓘(ℝ, E)
      (fun q => genValues e (τ q) s) z v) * ι (genValues e (τ z) s) := fun v s =>
    congrFun (fderiv_rep_tuple (x := fun q => genValues e (τ q)) hι hgen v) s
  have hz' : z ∈ ball (0 : Fin g → EuclideanSpace ℝ (Fin k)) δ ×ˢ
      ball (0 : EuclideanSpace ℝ (Fin l)) δ := by rwa [ball_prod_same]
  have hrep0 : ∀ (x : G) (v : E), repDeriv (E := E) ι v * ι x = 0 → v = 0 := fun x v hv => by
    refine repDeriv_injective hι hinj ?_
    simpa [mul_assoc, ← map_mul] using congrArg (· * ι x⁻¹) hv
  -- each handle moves in the kernel of its linearised commutator
  have hp : ∀ i, handleMap (chartAdRep 𝓘(ℝ, E)) (genValues e (τ z) (.inl i))
      (genValues e (τ z) (.inr i))
      (rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inl i)) z (0, ξ),
        rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inr i)) z (0, ξ)) = 0 := fun i => by
    have hci : ContMDiffAt 𝓘(ℝ, (Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l))
        𝓘(ℝ, E) ∞ (fun q => ⁅genValues e (τ q) (.inl i), genValues e (τ q) (.inr i)⁆) z := by
      have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
      simp only [commutatorElement_def]
      exact (((hgen _).mul (hgen _)).mul (hgen _).inv).mul (hgen _).inv
    have hd : HasFDerivAt (fun q => matrixCommutators (emb q) i) _ z :=
      (hasFDerivAt_rep_comp_right hι hci).congr_of_eventuallyEq
        (.of_forall fun q => congrFun (matrixCommutators_comp hunit (genValues e (τ q))) i)
    have hdiff : DifferentiableAt ℝ (matrixCommutators ∘ emb) z :=
      ((analyticOnNhd_matrixCommutators _ (mem_univ _)).comp
        (hb.analyticOn z hz')).differentiableAt
    have h₀ : fderiv ℝ (fun q => matrixCommutators (emb q) i) z (0, ξ) = 0 := by
      have h₁ := congrFun h i
      rw [show (fun q => matrixCommutators (emb q) i) = fun q => (matrixCommutators ∘ emb) q i
        from rfl, fderiv_apply hdiff i]
      simpa using h₁
    rw [hd.fderiv] at h₀
    rw [← rightLogDeriv_commutator (hgen _) (hgen _)]
    exact hrep0 _ _ (by simpa [rightLogDeriv] using h₀)
  choose w hw using fun i => (hker z hz i _ (hp i)).exists
  -- a handle does not see the first coordinates of the others
  have hoff : ∀ i l' v, l' ≠ i → ∀ s, Sum.elim id id s = i →
      fderiv ℝ emb z (Pi.single l' v, 0) s = 0 := fun i l' v hne s hs => by
    have hline : HasDerivAt (fun t : ℝ => z + t •
        ((Pi.single l' v, 0) : (Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l)))
        (Pi.single l' v, 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        ((Pi.single l' v, 0) : (Fin g → EuclideanSpace ℝ (Fin k)) ×
          EuclideanSpace ℝ (Fin l))).const_add z
    have hd : HasDerivAt (fun t : ℝ => emb (z + t •
        ((Pi.single l' v, 0) : (Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l))) s)
        (fderiv ℝ emb z (Pi.single l' v, 0) s) 0 :=
      hasDerivAt_pi.1 (HasFDerivAt.comp_hasDerivAt (l := emb) (l' := fderiv ℝ emb z) 0 (by
        rw [zero_smul, add_zero]
        exact (hb.analyticOn z hz').differentiableAt.hasFDerivAt) hline) s
    have hev : ∀ᶠ t : ℝ in 𝓝 0, emb (z + t •
        ((Pi.single l' v, 0) : (Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l))) s =
        emb z s := by
      have h0 : z + (0 : ℝ) • ((Pi.single l' v, 0) :
          (Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l)) = z := by
        rw [zero_smul, add_zero]
      filter_upwards [hline.continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (x := _) (h0.symm ▸ hz))] with t ht
      have heq := hdet _ ht z hz (by simp) i (by simp [hne.symm])
      rcases s with s | s
      · obtain rfl : s = i := hs
        exact congrArg ι heq.1
      · obtain rfl : s = i := hs
        exact congrArg ι heq.2
    exact hd.unique ((hasDerivAt_const (0 : ℝ) (emb z s)).congr_of_eventuallyEq hev)
  have hsum : (fun i => w i) = ∑ i, Pi.single i (w i) := (Finset.univ_sum_single w).symm
  have hkey : fderiv ℝ emb z (-w, ξ) = 0 := by
    funext s
    set i := Sum.elim id id s with hi
    have hsplit : ((-w, ξ) : (Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l)) =
        (0, ξ) - ∑ l', (Pi.single l' (w l'), 0) := by
      rw [Prod.ext_iff]
      simp [Prod.fst_sum, Prod.snd_sum, Finset.univ_sum_single w]
    rw [hsplit, map_sub, map_sum, Pi.sub_apply, Finset.sum_apply,
      Finset.sum_eq_single i (fun l' _ hne => hoff i l' _ hne s hi.symm) (by simp)]
    rcases s with s | s
    · rw [hD, hD, show rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inl s)) z
        (Pi.single i (w i), 0) = _ from congrArg Prod.fst (hw s), sub_self]
      rfl
    · rw [hD, hD, show rightLogDeriv 𝓘(ℝ, E) (fun q => genValues e (τ q) (.inr s)) z
        (Pi.single i (w i), 0) = _ from congrArg Prod.snd (hw s), sub_self]
      rfl
  have hid := HasFDerivAt.comp z (g := χ)
    (hb.analyticOn_symm _ (hb.mapsTo hz').2).differentiableAt.hasFDerivAt
    (hb.analyticOn z hz').differentiableAt.hasFDerivAt
  have h1 : fderiv ℝ χ (emb z) (fderiv ℝ emb z (-w, ξ)) = (-w, ξ) :=
    DFunLike.congr_fun (hid.unique ((hasFDerivAt_id z).congr_of_eventuallyEq
      (eventually_of_mem (hb.isOpen_box.mem_nhds hz') hb.left_inv))) (-w, ξ)
  rw [hkey, map_zero] at h1
  exact (congrArg Prod.snd h1).symm

variable [ConnectedSpace G] {Λ : Matrix (Fin N) (Fin N) ℂ → E →L[ℝ] E}
  (hΛa : AnalyticOnNhd ℝ Λ univ) (hΛ : ∀ k w, chartAd 𝓘(ℝ, E) k (Λ (ι k) w) = Λ (ι k) w)
  (hΛreg : ∀ k : G, (∀ x y, chartAd 𝓘(ℝ, E) k x = x → chartAd 𝓘(ℝ, E) k y = y →
      structureForm 𝓘(ℝ, E) G x y = 0) → ∀ x, chartAd 𝓘(ℝ, E) k x = x → ∃ w, Λ (ι k) w = x)
  (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ x : E, x ≠ 0 → 0 < Bc x x)
  {t : Submodule ℝ E} (habel : ∀ x ∈ t, ∀ y ∈ t, structureForm 𝓘(ℝ, E) G x y = 0)
  (hmax : ∀ y, (∀ x ∈ t, structureForm 𝓘(ℝ, E) G x y = 0) → y ∈ t)
  {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] (j : P →* G)
  [DiscreteTopology j.ker] {c : G → G → P} (hc : Continuous fun x : G × G => c x.1 x.2)
  (hjc : ∀ a b, j (c a b) = ⁅a, b⁆)

include hc hjc in
omit [T2Space G] [CompactSpace G] in
/-- Turning a handle does not change its lifted commutator. -/
theorem commutatorLift_turn [IsTopologicalGroup G] (a b : G) :
    c (a * b * a⁻¹ * a⁻¹ * (a * b * a⁻¹)⁻¹) (a * b⁻¹ * a⁻¹) = c a b := by
  let f : G × G → P := fun q => c (q.1 * q.2 * q.1⁻¹ * q.1⁻¹ * (q.1 * q.2 * q.1⁻¹)⁻¹)
    (q.1 * q.2⁻¹ * q.1⁻¹) * (c q.1 q.2)⁻¹
  have hf : Continuous f := by
    have h1 : Continuous fun q : G × G => c (q.1 * q.2 * q.1⁻¹ * q.1⁻¹ * (q.1 * q.2 * q.1⁻¹)⁻¹)
        (q.1 * q.2⁻¹ * q.1⁻¹) :=
      hc.comp (f := fun q : G × G => (q.1 * q.2 * q.1⁻¹ * q.1⁻¹ * (q.1 * q.2 * q.1⁻¹)⁻¹,
        q.1 * q.2⁻¹ * q.1⁻¹)) (by fun_prop)
    exact h1.mul hc.inv
  have h := eq_of_map_eq_of_isPreconnected j isPreconnected_univ hf.continuousOn
    (fun q _ q' _ => by
      simp only [f, map_mul, map_inv, hjc, commutatorElement_turn, mul_inv_cancel])
    (mem_univ (a, b)) (mem_univ ((1 : G), (1 : G)))
  simpa [f, mul_inv_eq_one] using h

include hι hinj hunit hτs hM hdet hker hΛa hΛ hΛreg hB hsym hpos habel hmax hc hjc in
/-- **Full points over almost all values.**  In a box whose base point has every `a b a⁻¹` fixing
exactly `t`, a point with good handles over a value near `0` is full if at it the products of
neighbouring `a b a⁻¹` are regular and boxes cover its preconnected fibre. -/
theorem eventually_isFullAt_of_good (hg : 2 ≤ g) (hδ : 0 < δ)
    (hvel : ∀ z ∈ ball 0 δ, ∀ u : π → E,
      (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (τ z a) (u b)) →
        ∃! w, ∀ γ, rightLogDeriv 𝓘(ℝ, E) (fun q => τ q γ) z w = u γ)
    (hb : IsBox (range fun ψ : π →* G => ι ∘ genValues e ψ) (liftValues ι c)
      (fun z => ι ∘ genValues e (τ z)) χ W (ball 0 δ) (ball 0 δ))
    (ht : ∀ i v, chartAd 𝓘(ℝ, E) (genValues e (τ 0) (.inl i) * genValues e (τ 0) (.inr i) *
      (genValues e (τ 0) (.inl i))⁻¹) v = v ↔ v ∈ t) :
    ∀ᶠ μ in 𝓝 (0 : EuclideanSpace ℝ (Fin l)), ∀ u, (u, μ) ∈ ball 0 δ →
      (∀ i, IsGoodPair ι Λ Bc (genValues e (τ (u, μ)) (.inl i)) (genValues e (τ (u, μ)) (.inr i))) →
      (∀ i i' : Fin g, (i' : ℕ) = i + 1 → ∀ x y,
        chartAd 𝓘(ℝ, E) (genValues e (τ (u, μ)) (.inl i) * genValues e (τ (u, μ)) (.inr i) *
          (genValues e (τ (u, μ)) (.inl i))⁻¹ * (genValues e (τ (u, μ)) (.inl i') *
            genValues e (τ (u, μ)) (.inr i') * (genValues e (τ (u, μ)) (.inl i'))⁻¹)) x = x →
        chartAd 𝓘(ℝ, E) (genValues e (τ (u, μ)) (.inl i) * genValues e (τ (u, μ)) (.inr i) *
          (genValues e (τ (u, μ)) (.inl i))⁻¹ * (genValues e (τ (u, μ)) (.inl i') *
            genValues e (τ (u, μ)) (.inr i') * (genValues e (τ (u, μ)) (.inl i'))⁻¹)) y = y →
        structureForm 𝓘(ℝ, E) G x y = 0) →
      IsPreconnected {x | x ∈ range (fun ψ : π →* G => ι ∘ genValues e ψ) ∧
        liftValues ι c x = liftValues ι c (ι ∘ genValues e (τ (u, μ)))} →
      (∀ x ∈ range (fun ψ : π →* G => ι ∘ genValues e ψ),
        liftValues ι c x = liftValues ι c (ι ∘ genValues e (τ (u, μ))) →
        ∃ (τ' : (Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l) →
            (Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ))
          (χ' : (Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ) →
            (Fin g → EuclideanSpace ℝ (Fin k)) × EuclideanSpace ℝ (Fin l))
          (W' : Set (Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ))
          (I' : Set (Fin g → EuclideanSpace ℝ (Fin k))) (J' : Set (EuclideanSpace ℝ (Fin l))),
          x ∈ W' ∧ IsBox (range fun ψ : π →* G => ι ∘ genValues e ψ) (liftValues ι c)
            τ' χ' W' I' J') →
      IsFullAt (pairFlow (repDeriv (E := E) ι) fun v M => Λ M v)
        (range fun ψ : π →* G => ι ∘ genValues e ψ) (ι ∘ genValues e (τ (u, μ))) := by
  filter_upwards [exists_nhds_forall_functional_eq_zero Bc hB hsym hpos habel hmax e hδ hτs hvel hM
    hdet hker ht] with μ hfun u hu hgood hreg hconn hboxes
  set H := range fun ψ : π →* G => ι ∘ genValues e ψ with hHdef
  set flow := pairFlow (g := g) (repDeriv (E := E) ι) fun v M => Λ M v with hflow
  have hφ : ∀ i, AnalyticOnNhd ℝ
      (fun q : ℝ × (Fin g ⊕ Fin g → Matrix (Fin N) (Fin N) ℂ) => flow i q.1 q.2) univ :=
    analyticOnNhd_pairFlow fun v M hM =>
      ((ContinuousLinearMap.apply ℝ E v).analyticAt _).comp (hΛa M hM)
  have h0 : ∀ i x, flow i 0 x = x := pairFlow_zero
  have hinv : ∀ i t x, flow i (-t) (flow i t x) = x :=
    pairFlow_neg_pairFlow (star_repDeriv hι hinj hunit)
  have hH := pairFlow_mem_range hι hinj hunit e hΛ
  have hF := fun q : LetterIndex g E => liftValues_letterFlow hι hinj hunit e hΛa hΛ j hc hjc q
  have hbox : (u, μ) ∈ ball (0 : Fin g → EuclideanSpace ℝ (Fin k)) δ ×ˢ
      ball (0 : EuclideanSpace ℝ (Fin l)) δ := by rwa [ball_prod_same]
  refine exists_isFullAt_of_rates hφ h0 hinv hH Subtype.val hF hb hbox
    (fderiv_mem_letterSpan hι hinj e hΛa hΛ Bc hB hsym hpos hM hτs hg hu hgood) ?_
  by_contra hne
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  have hf' : ∀ i, ∀ w ∈ ball (0 : Fin g → EuclideanSpace ℝ (Fin k)) δ,
      LinearMap.toContinuousLinearMap f (fderiv ℝ χ (ι ∘ genValues e (τ (w, μ)))
        (deriv (fun t => flow i t (ι ∘ genValues e (τ (w, μ)))) 0)).2 = 0 := fun i w hw =>
    hle (Submodule.subset_span ⟨(⟨w, hw⟩, i), rfl⟩)
  refine hf (hfun f fun i i' hii' => ?_)
  let y : (Fin g → EuclideanSpace ℝ (Fin k)) → G := fun w =>
    genValues e (τ (w, μ)) (.inl i) * genValues e (τ (w, μ)) (.inr i) *
      (genValues e (τ (w, μ)) (.inl i))⁻¹ * (genValues e (τ (w, μ)) (.inl i') *
        genValues e (τ (w, μ)) (.inr i') * (genValues e (τ (w, μ)) (.inl i'))⁻¹)
  have hy : AnalyticOnNhd ℝ (fun w => ι (y w)) (ball 0 δ) := fun w hw => by
    let σ : Matrix (Fin N) (Fin N) ℂ →L[ℝ] Matrix (Fin N) (Fin N) ℂ :=
      LinearMap.toContinuousLinearMap
        (starLinearEquiv ℝ (A := Matrix (Fin N) (Fin N) ℂ)).toLinearMap
    have hs : ∀ s, AnalyticAt ℝ (fun v => ι (genValues e (τ (v, μ)) s)) w := fun s =>
      ((ContinuousLinearMap.proj (R := ℝ) s).analyticAt _).comp
        ((hb.analyticOn (w, μ) ⟨hw, hbox.2⟩).comp₂ analyticAt_id analyticAt_const)
    have hst : ∀ s, AnalyticAt ℝ (fun v => ι (genValues e (τ (v, μ)) s)⁻¹) w := fun s => by
      refine AnalyticAt.congr ((σ.analyticAt _).comp (hs s)) (.of_forall fun v => ?_)
      exact star_rep hunit _
    simp only [y, map_mul]
    exact (((hs _).mul (hs _)).mul (hst _)).mul (((hs _).mul (hs _)).mul (hst _))
  obtain ⟨O, hO, -, hOd, hOreg⟩ := exists_open_dense_regular Bc hB hsym hpos hι hinj isOpen_ball
    (convex_ball 0 δ) hy hbox.1 (hreg i i' hii')
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  refine ⟨O, hO, hOd, fun w hwO hw ζ hζ => ?_⟩
  have hwb : (w, μ) ∈ ball (0 : Fin g → EuclideanSpace ℝ (Fin k)) δ ×ˢ
      ball (0 : EuclideanSpace ℝ (Fin l)) δ := by rwa [ball_prod_same]
  obtain ⟨v, hv⟩ := exists_chartAd_field_eq (F := fun k => Λ (ι k)) hΛreg
    (a := genValues e (τ (w, μ)) (.inl i)) (b := genValues e (τ (w, μ)) (.inr i))
    (c := genValues e (τ (w, μ)) (.inl i')) (d := genValues e (τ (w, μ)) (.inr i'))
    (hOreg w hwO) hζ
  obtain ⟨e', s, ψ, -, hval, hψ, hψ0, hs, hcurve⟩ := exists_rotatedTwist_curve e hι hinj hunit hΛ
    hΛa isOpen_ball (fun z hz γ => hτs γ z hz) hM hb.isOpen_source hb.analyticOn_symm
    (fun z hz => by
      have hz' : z ∈ ball (0 : Fin g → EuclideanSpace ℝ (Fin k)) δ ×ˢ
          ball (0 : EuclideanSpace ℝ (Fin l)) δ := by rwa [ball_prod_same]
      exact ⟨(hb.mapsTo hz').2, hb.left_inv z hz'⟩)
    (fun φ hφW => genValues_injective e (hinj.comp_left (hb.right_inv _ ⟨⟨φ, rfl⟩, hφW⟩).2))
    ⟨(i, i'), hii'⟩ v
  obtain ⟨hsd, -, hcd, -, h1, h2, h3⟩ := hcurve (w, μ) hw
  simp only at h1 h2 h3
  rw [hv, hM _ hw] at h1
  rw [hv] at h2
  refine ⟨_, ?_, h1, h2, h3⟩
  -- the turned handles have the lifted commutators of the handles
  have hlift : ∀ φ : π →* G, (fun m => c (genValues e' φ (.inl m)) (genValues e' φ (.inr m))) =
      fun m => c (genValues e φ (.inl m)) (genValues e φ (.inr m)) := fun φ => funext fun m => by
    have h := hval φ m
    by_cases hm : m = i
    · subst hm
      simp only [↓reduceIte, Prod.mk.injEq] at h
      rw [h.1, h.2, commutatorLift_turn j hc hjc]
    · simp only [hm, ↓reduceIte, Prod.mk.injEq] at h
      rw [h.1, h.2]
  have hx : ι ∘ genValues e' (τ (w, μ)) ∈ H := by
    have hrel : FreeGroup.lift (genValues e' (τ (w, μ))) (freeRelator g) = 1 := by
      have h := map_prod_commutatorLift j (MonoidHom.id G) (c := c) hjc (genValues e' (τ (w, μ)))
      rw [hlift, map_prod_commutatorLift j (MonoidHom.id G) (c := c) hjc,
        lift_genValues_freeRelator] at h
      simpa using h.symm
    exact ⟨homOfValues e _ hrel, by simp only [genValues_homOfValues]⟩
  have hCF : ∀ x ∈ H, ∀ x' ∈ H, liftValues ι c x = liftValues ι c x' →
      matrixCommutators x = matrixCommutators x' := by
    rintro _ ⟨φ, rfl⟩ _ ⟨φ', rfl⟩ h
    rw [liftValues_comp hinj, liftValues_comp hinj] at h
    simp only [matrixCommutators_comp hunit]
    funext m
    rw [← hjc, congrFun h m, hjc]
  have hxF : liftValues ι c (ι ∘ genValues e' (τ (w, μ))) =
      liftValues ι c (ι ∘ genValues e (τ (u, μ))) := by
    refine Eq.trans ?_ (hb.eq_of_snd_eq (w, μ) hwb (u, μ) hbox rfl)
    rw [liftValues_comp hinj, liftValues_comp hinj, hlift]
  have hkill := apply_snd_velocity_eq_zero_of_fibre hφ h0 hH hb analyticOnNhd_matrixCommutators hCF
    hbox (fun ξ => eq_zero_of_fderiv_matrixCommutators_eq_zero hι hinj hunit e hτs hdet hker hb
      hu) hconn hboxes hf' hwb.1 hx hxF (⟨(i, i'), hii'⟩, 4, v)
    (c := fun t => fun m => ι (genValues e (ψ t (w, μ)) m)) (by rw [hψ0]; rfl) hcd
    (.of_forall fun t => ⟨ψ t (w, μ), rfl⟩) (.of_forall fun t => by
      show _ = liftValues ι c (pairFlow (repDeriv (E := E) ι) (fun w M => Λ M w) _ t _)
      rw [← hψ]
      show liftValues ι c (ι ∘ genValues e (ψ t (w, μ))) = _
      rw [liftValues_comp hinj, liftValues_comp hinj, hlift])
  -- the velocity of the motion
  have hc0 : (fun m => ι (genValues e (ψ 0 (w, μ)) m)) = ι ∘ genValues e (τ (w, μ)) := by
    rw [hψ0]
    rfl
  have hd₁ : HasDerivAt (fun t => s (t, (w, μ))) (fderiv ℝ s (0, (w, μ)) (1, 0)) 0 :=
    (hsd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      (f := fun t : ℝ => (t, (w, μ))) 0
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (w, μ)))
  have hd₂ : HasDerivAt (fun t => χ fun m => ι (genValues e (ψ t (w, μ)) m))
      (fderiv ℝ χ (ι ∘ genValues e (τ (w, μ)))
        (deriv (fun t => fun m => ι (genValues e (ψ t (w, μ)) m)) 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := χ) 0 (by
      rw [hc0]
      exact (hb.analyticOn_symm _ (hb.mapsTo hwb).2).differentiableAt.hasFDerivAt) hcd.hasDerivAt
  rw [← funext fun t => hs t (w, μ)] at hd₂
  rw [hd₁.unique hd₂]
  exact hkill

end Surface

section Null

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {π : Type} [Group π] {g : ℕ} (e : π ≃* SurfaceGroup g)
  {B : E →L[ℝ] E →L[ℝ] ℝ}
  (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = B a b)
  (hsym : ∀ a b : E, B a b = B b a) (hpos : ∀ a : E, a ≠ 0 → 0 < B a a)
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure] {ρ : X → (π →* G)}
  {V : Set X} (hV : IsOpen V)
  (hρ : ∀ y ∈ V, ∀ γ, ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, E) ∞ (fun q => ρ q γ) y)

include e hB hsym hpos hV hρ in
/-- **Singular sewing values are null.**  In a smooth family whose velocities and the coboundaries
span the cocycles, the parameters at which the product of the `a * b * a⁻¹` of two neighbouring
handles is singular form a null set. -/
theorem measure_setOf_singular_sewingValue_eq_zero (hg : 2 ≤ g)
    (hvel : ∀ y ∈ V, ∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (ρ y a) (u b)) →
      ∃ v z, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun q => ρ q γ) y v +
        (z - chartAd 𝓘(ℝ, E) (ρ y γ) z))
    {i j : Fin g} (hij : (j : ℕ) = i + 1) :
    μ {y ∈ V | ∃ x x', let u := genValues e (ρ y) (.inl i) * genValues e (ρ y) (.inr i) *
        (genValues e (ρ y) (.inl i))⁻¹ * (genValues e (ρ y) (.inl j) * genValues e (ρ y) (.inr j) *
          (genValues e (ρ y) (.inl j))⁻¹)
      chartAd 𝓘(ℝ, E) u x = x ∧ chartAd 𝓘(ℝ, E) u x' = x' ∧
        structureForm 𝓘(ℝ, E) G x x' ≠ 0} = 0 := by
  have hne : i ≠ j := fun h => by rw [h] at hij; omega
  obtain ⟨e₁, hA₁, hB₁, ho₁⟩ := exists_secondCurve_equiv e i
  obtain ⟨e₂, hA₂, hB₂, ho₂⟩ := exists_secondCurve_equiv e₁ i
  obtain ⟨e', -, hBi, -, -, -⟩ := exists_sewingCurve_equiv e₂ hij
  let s : OffHandle j := ⟨.inr i, hne⟩
  have hsing := measure_image_singular_genValue_eq_zero e' hB hsym hpos hV hρ s μ
    (ContinuousLinearMap.id ℝ X) (Nat.le_add_right _ 2)
  rw [ContinuousLinearMap.coe_id', image_id] at hsing
  refine measure_mono_null (fun y hy => ?_)
    (measure_union_null (measure_setOf_handle_fixed_eq_zero e' hB hsym hpos hg μ hV hρ j) hsing)
  obtain ⟨hyV, x, x', hx, hx', hne'⟩ := hy
  by_cases h : ∀ η, chartAd 𝓘(ℝ, E) (ρ y (e'.symm (surfaceA g j))) η = η →
      chartAd 𝓘(ℝ, E) (ρ y (e'.symm (surfaceB g j))) η = η → η ∈ centerSubmodule 𝓘(ℝ, E) G
  · have hval : genValues e' (ρ y) s.1 = (genValues e (ρ y) (.inl i) * genValues e (ρ y) (.inr i) *
        (genValues e (ρ y) (.inl i))⁻¹ * (genValues e (ρ y) (.inl j) * genValues e (ρ y) (.inr j) *
          (genValues e (ρ y) (.inl j))⁻¹))⁻¹ := by
      show ρ y (e'.symm (surfaceB g i)) = _
      rw [hBi, hB₂, (ho₂ j hne.symm).1, (ho₂ j hne.symm).2, (ho₁ j hne.symm).1,
        (ho₁ j hne.symm).2, hA₁]
      simp only [genValues, surfaceA, surfaceB, map_mul, map_inv]
      group
    have hinv : ∀ {w : G} {v : E}, chartAd 𝓘(ℝ, E) w v = v → chartAd 𝓘(ℝ, E) w⁻¹ v = v :=
      fun {w v} h => by
        conv_lhs => rw [← h]
        simpa using chartAd_apply_inv 𝓘(ℝ, E) w⁻¹ v
    exact Or.inr ⟨hyV, hvel y hyV, h, x, x', hval ▸ hinv hx, hval ▸ hinv hx', hne'⟩
  · push Not at h
    obtain ⟨η, h₁, h₂, h₃⟩ := h
    exact Or.inl ⟨hyV, hvel y hyV, η, h₃, h₁, h₂⟩

end Null

section Near

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {π : Type} [Group π] {n : ℕ} (e : π ≃* SurfaceGroup (n + 1)) (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
  {N : ℕ} {ι : G →* Matrix (Fin N) (Fin N) ℂ} (hι : Continuous ι) (hinj : Injective ι)
  (hunit : ∀ k, ι k ∈ Matrix.unitaryGroup (Fin N) ℂ)
  {Λ : Matrix (Fin N) (Fin N) ℂ → E →L[ℝ] E}
  (hΛa : AnalyticOnNhd ℝ Λ univ) (hΛ : ∀ k w, chartAd 𝓘(ℝ, E) k (Λ (ι k) w) = Λ (ι k) w)
  (hΛreg : ∀ k : G, (∀ x y, chartAd 𝓘(ℝ, E) k x = x → chartAd 𝓘(ℝ, E) k y = y →
      structureForm 𝓘(ℝ, E) G x y = 0) → ∀ x, chartAd 𝓘(ℝ, E) k x = x → ∃ w, Λ (ι k) w = x)
  (hΛzero : ∀ k : G, ¬(∀ x y, chartAd 𝓘(ℝ, E) k x = x → chartAd 𝓘(ℝ, E) k y = y →
      structureForm 𝓘(ℝ, E) G x y = 0) → Λ (ι k) = 0)
  {t : Submodule ℝ E} (habel : ∀ x ∈ t, ∀ y ∈ t, structureForm 𝓘(ℝ, E) G x y = 0)
  (hmax : ∀ y, (∀ x ∈ t, structureForm 𝓘(ℝ, E) G x y = 0) → y ∈ t)
  {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] (j : P →* G)
  [DiscreteTopology j.ker] {c : G → G → P} (hc : Continuous fun x : G × G => c x.1 x.2)
  (hjc : ∀ a b, j (c a b) = ⁅a, b⁆) (hconn : ∀ y, IsPreconnected {q : G × G | c q.1 q.2 = y})

include hB hsym hpos hι hinj hunit hΛa hΛ hΛreg hΛzero habel hmax hc hjc hconn in
/-- **Full points near a turned tuple.**  If every `a * b * a⁻¹` of `φ` fixes exactly `t` and
every handle only central vectors, every neighbourhood of the tuple of lifted commutators of `φ`
has the tuple of a representation over the same product that is full. -/
theorem exists_isFullAt_near (hn : 1 ≤ n) {φ : π →* G}
    (ht : ∀ i v, chartAd 𝓘(ℝ, E) (genValues e φ (.inl i) * genValues e φ (.inr i) *
      (genValues e φ (.inl i))⁻¹) v = v ↔ v ∈ t)
    (hirr : ∀ i y, chartAd 𝓘(ℝ, E) (genValues e φ (.inl i)) y = y →
      chartAd 𝓘(ℝ, E) (genValues e φ (.inr i)) y = y → y ∈ centerSubmodule 𝓘(ℝ, E) G)
    {T : Set (Fin n → P)} (hT : T ∈ 𝓝 fun i : Fin n =>
      c (genValues e φ (.inl i.castSucc)) (genValues e φ (.inr i.castSucc))) :
    ∃ ψ : π →* G,
      (List.ofFn fun i => c (genValues e ψ (.inl i)) (genValues e ψ (.inr i))).prod =
        (List.ofFn fun i => c (genValues e φ (.inl i)) (genValues e φ (.inr i))).prod ∧
      (fun i : Fin n => c (genValues e ψ (.inl i.castSucc)) (genValues e ψ (.inr i.castSucc))) ∈
        T ∧
      IsFullAt (pairFlow (g := n + 1) (repDeriv (E := E) ι) fun v M => Λ M v)
        (range fun ψ : π →* G => ι ∘ genValues e ψ) (ι ∘ genValues e ψ) := by
  classical
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have hg : 2 ≤ n + 1 := by omega
  have : Nontrivial (Fin (n + 1)) := Fin.nontrivial_iff_two_le.2 hg
  borelize G
  let μG : Measure G := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μG := ⟨Measure.haarMeasure_self⟩
  have : μG.IsMulRightInvariant := ContinuousMap.isMulRightInvariant_of_isHaarMeasure μG
  obtain ⟨O₀, O, -, hO, hsub, hOnull, -, hOinv, -, hOirr, hgood⟩ :=
    exists_isOpen_goodHandle_irreducible hι hinj hunit Bc hB hsym hpos hΛa hΛ hΛreg hΛzero μG
  obtain ⟨k₁, l₁, hboxes⟩ := exists_boxes hι hinj e (F := liftValues ι c) hc hjc
    (fun y => liftValues_comp hinj c y) Bc hB hsym hpos (by omega)
  obtain ⟨δ, τ, K, χ, W, hδ, h0, -, hb, hs, hvel, hK, hker, -, hdet⟩ := hboxes φ hirr
  obtain ⟨S, hS, hSo, h0S⟩ := _root_.eventually_nhds_iff.1
    (eventually_isFullAt_of_good hι hinj hunit e hs hK hdet hker hΛa hΛ hΛreg Bc hB hsym hpos habel
      hmax j hc hjc hg hδ hvel hb (by rw [h0]; exact ht))
  let vol : Measure ((Fin (n + 1) → EuclideanSpace ℝ (Fin k₁)) × EuclideanSpace ℝ (Fin l₁)) :=
    Measure.addHaar
  have hρ : ∀ y ∈ ball (0 : (Fin (n + 1) → EuclideanSpace ℝ (Fin k₁)) × EuclideanSpace ℝ (Fin l₁))
      δ, ∀ γ, ContMDiffAt
        𝓘(ℝ, (Fin (n + 1) → EuclideanSpace ℝ (Fin k₁)) × EuclideanSpace ℝ (Fin l₁)) 𝓘(ℝ, E) ∞
        (fun q => τ q γ) y := fun y hy γ => hs γ y hy
  have hspan : ∀ y ∈ ball 0 δ, ∀ u : π → E,
      (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (τ y a) (u b)) →
      ∃ v z, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun q => τ q γ) y v +
        (z - chartAd 𝓘(ℝ, E) (τ y γ) z) := fun y hy u hu => by
    obtain ⟨w, hw, -⟩ := hvel y hy u hu
    exact ⟨w, 0, fun γ => by simp [hw γ]⟩
  have hcc : ∀ i, ContinuousOn
      (fun q => c (genValues e (τ q) (.inl i)) (genValues e (τ q) (.inr i))) (ball 0 δ) :=
    fun i z hz => (hc.continuousAt.comp
      (f := fun q => (genValues e (τ q) (.inl i), genValues e (τ q) (.inr i)))
      ((hs _ z hz).continuousAt.prodMk (hs _ z hz).continuousAt)).continuousWithinAt
  -- off a null set the handles are good, their values regular, the sewing values regular
  choose l hl using fun i : Fin (n + 1) => exists_ne i
  have hgoodnull : ∀ i, vol {y ∈ ball 0 δ |
      (genValues e (τ y) (.inl i), genValues e (τ y) (.inr i)) ∉ O} = 0 := fun i => by
    refine measure_mono_null (fun y hy => ?_) (measure_union_null
      (measure_setOf_handle_fixed_eq_zero e hB hsym hpos hg vol isOpen_ball hρ (l i))
      (measure_setOf_genValues_mem_eq_zero e hB hsym hpos μG vol hρ (l i)
        (N := (fun f => (f ⟨.inl i, (hl i).symm⟩, f ⟨.inr i, (hl i).symm⟩)) ⁻¹' Oᶜ)
        (measure_pi_preimage_pair_eq_zero μG
          (fun h => Sum.inl_ne_inr (congrArg Subtype.val h)) hOnull)
        fun k f hf hk => hf (by simpa [mul_assoc] using hOinv _ _ k⁻¹ hk)))
    by_cases hfix : ∀ η, chartAd 𝓘(ℝ, E) (τ y (e.symm (surfaceA (n + 1) (l i)))) η = η →
        chartAd 𝓘(ℝ, E) (τ y (e.symm (surfaceB (n + 1) (l i)))) η = η →
          η ∈ centerSubmodule 𝓘(ℝ, E) G
    · exact .inr ⟨hy.1, hspan y hy.1, hfix, hy.2⟩
    · push Not at hfix
      obtain ⟨η, h₁, h₂, h₃⟩ := hfix
      exact .inl ⟨hy.1, hspan y hy.1, η, h₃, h₁, h₂⟩
  have hbad := measure_union_null (measure_union_null (measure_iUnion_null hgoodnull)
    (measure_iUnion_null fun i => measure_setOf_criticalValue_eq_zero e hB hsym hpos isOpen_ball
      hρ (hl i).symm vol))
    (measure_iUnion_null fun q : {q : Fin (n + 1) × Fin (n + 1) // (q.2 : ℕ) = q.1 + 1} =>
      measure_setOf_singular_sewingValue_eq_zero e hB hsym hpos vol isOpen_ball hρ hg hspan q.2)
  have hnear : ContinuousOn (fun q (i : Fin n) => c (genValues e (τ q) (.inl i.castSucc))
      (genValues e (τ q) (.inr i.castSucc))) (ball 0 δ ∩ Prod.snd ⁻¹' S) :=
    continuousOn_pi.2 fun i => (hcc i.castSucc).mono inter_subset_left
  obtain ⟨⟨u, μ⟩, ⟨⟨hu, hμ⟩, hval⟩, hoff⟩ := inter_compl_nonempty_iff.2 fun h =>
    ((hnear.isOpen_inter_preimage (isOpen_ball.inter (hSo.preimage continuous_snd))
      isOpen_interior).measure_pos vol ⟨0, ⟨mem_ball_self hδ, h0S⟩,
        by simpa [mem_preimage, h0] using mem_interior_iff_mem_nhds.2 hT⟩).ne'
      (measure_mono_null h hbad)
  simp only [mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists] at hoff
  obtain ⟨⟨hgd, hcrit⟩, hsew⟩ := hoff
  have hmem : ∀ i, (genValues e (τ (u, μ)) (.inl i), genValues e (τ (u, μ)) (.inr i)) ∈ O :=
    fun i => by_contra fun h => hgd i ⟨hu, h⟩
  have hirr' : ∀ i η, chartAd 𝓘(ℝ, E) (genValues e (τ (u, μ)) (.inl i)) η = η →
      chartAd 𝓘(ℝ, E) (genValues e (τ (u, μ)) (.inr i)) η = η → η ∈ centerSubmodule 𝓘(ℝ, E) G :=
    fun i => hOirr _ _ (hsub (hmem i))
  have hreg : ∀ i a b,
      c a b = c (genValues e (τ (u, μ)) (.inl i)) (genValues e (τ (u, μ)) (.inr i)) →
      ∀ x, chartAd 𝓘(ℝ, E) a x = x → chartAd 𝓘(ℝ, E) b x = x →
        x ∈ centerSubmodule 𝓘(ℝ, E) G := fun i a b hab x hxa hxb => by_contra fun hx => by
    refine hcrit i ⟨hu, hspan _ hu, fun η => hirr' (l i) η, hirr' i, a, b, x, ?_, hxa, hxb, ?_⟩
    · by_contra! h
      exact hx ((mem_centerSubmodule 𝓘(ℝ, E)).2 fun v => by rw [structureForm_swap, h v, neg_zero])
    · rw [← hjc, ← hab, hjc, commutatorElement_def]
  refine ⟨τ (u, μ), ?_, interior_subset hval, hS μ hμ u hu (fun i => ?_)
    (fun i i' hii' x y hx hy => by_contra fun h => hsew ⟨(i, i'), hii'⟩ ⟨hu, x, y, hx, hy, h⟩)
    (isPreconnected_setOf_range_eq e j hjc hconn
      (ev := fun y : Fin (n + 1) ⊕ Fin (n + 1) → G => ι ∘ y)
      (continuous_pi fun s => hι.comp (continuous_apply s))
      (fun y => liftValues_comp hinj c y) (τ (u, μ))) ?_⟩
  · have hcont : ContinuousOn (fun q =>
        (List.ofFn fun i => c (genValues e (τ q) (.inl i)) (genValues e (τ q) (.inr i))).prod)
        (ball 0 δ) := by
      simp only [List.ofFn_eq_map]
      exact continuousOn_list_prod _ fun i _ => hcc i
    have h := eq_of_map_eq_of_isPreconnected j (convex_ball 0 δ).isPreconnected hcont
      (fun q _ q' _ => by simp only [map_prod_commutatorLift_genValues e j hjc]) hu
      (mem_ball_self hδ)
    simpa [h0] using h
  · have h := hgood _ _ (hsub (hmem i))
    exact ⟨hΛreg _ h.1, h.2⟩
  · rintro _ ⟨ψ, rfl⟩ hψ
    rw [liftValues_comp hinj, liftValues_comp hinj] at hψ
    obtain ⟨δ', τ', -, χ', W', -, -, hW', hb', -⟩ :=
      hboxes ψ fun i v ha hb => hreg i _ _ (congrFun hψ i) v ha hb
    exact ⟨_, χ', W', _, _, hW', hb'⟩

end Near

end Goldman.CompactErgodicity.Orbit
