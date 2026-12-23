/-
Diffeomorphisms of the symmetric products of surfaces in a family of complex structures.
-/
import Canon.Lemmas.FloerAnalysis.CONT.SymFamily.PulledBackStructure
import Canon.Lemmas.FloerAnalysis.CONT.SymFamily.Transfer
import Canon.Lemmas.FloerAnalysis.CONT.SymFamily.Trivialisation

/-!
# The symmetric products of a family of surfaces

Let Riemann surfaces `R t` be a surface `S` with complex structures for which the charts of a
complex family are holomorphic at the parameter `t`.  A trivialisation of the family gives
diffeomorphisms `Φ t : Sym^d(S) → Sym^d(R t)` that are the identity on the points outside a
neighbourhood of the tuples with a repeated point, and with which the complex structure of
`Sym^d(R t)` pulls back to coefficients that are smooth in the parameter and the point together.

## Main results

* `FloerAnalysis.SymFamily.IsComplexFamily.IsTrivialisation.toDiffeomorph`: the diffeomorphisms.
* `FloerAnalysis.SymFamily.IsComplexFamily.IsTrivialisation.contDiffOn_coefficients`: the pulled
  back complex structures vary smoothly.
* `FloerAnalysis.SymFamily.IsComplexFamily.IsTrivialisation.contMDiff_comp_mk`: the
  trivialisation is smooth in the parameter and a tuple of points.
* `FloerAnalysis.SymFamily.IsComplexFamily.IsTrivialisation.pullbackPath_toDiffeomorph_base`:
  at the base parameter the pullback is the complex structure itself.
-/

noncomputable section

open Set Function Filter SymmetricProductSpace
open scoped Manifold ContDiff Topology
open HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport

namespace FloerAnalysis.SymFamily.IsComplexFamily

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {κ : Type*} {T : Set ℝ} {U : κ → Set S} {φ : κ → ℝ → S → ℂ} {d : ℕ}
  {hA : IsComplexFamily T U φ} {t₀ : ℝ} {J : Set ℝ} {W : Set (SymmetricProductSpace S d)}
  {G G' : ℝ × SymmetricProductSpace S d → SymmetricProductSpace S d}

namespace IsTrivialisation

/-- Near a pair the inverse map stays in the domain of an adapted chart that contains its value. -/
theorem eventually_mem_symSource (hG : hA.IsTrivialisation t₀ J W G G')
    {q : ℝ × SymmetricProductSpace S d} (hq : q.1 ∈ J) {I : Set ℝ} {V : Set S} {ψ : ℝ → S → ℂ}
    (a : hA.IsAdapted I V ψ) (hqa : (q.1, G' q) ∈ a.chart.symSource d) :
    ∀ᶠ q' in 𝓝 q, (q'.1, G' q') ∈ a.chart.symSource d :=
  (continuousAt_fst.prodMk (hG.continuousAt_inv q ⟨hq, mem_univ _⟩)).preimage_mem_nhds
    ((a.chart.isOpen_symSource d).mem_nhds hqa)

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [RiemannSurface R] [Nonempty R]
  {ι : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R}

/-- The trivialisation at `t` is smooth into the symmetric product of a surface for which the
family is holomorphic at `t`. -/
theorem contMDiff_toFun (hG : hA.IsTrivialisation t₀ J W G G') {t : ℝ} (ht : t ∈ J)
    (hR : (hA.comp_diffeomorph ι.symm).IsBasedAt t) :
    ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (fun x => map ι (G' (t, x))) := by
  classical
  intro x
  obtain ⟨I, V, ψ, htI, hF, a⟩ :=
    hA.exists_adapted (hG.times_subset ht) (points (G' (t, x))).toFinset
  have hmem : (t, G' (t, x)) ∈ a.chart.symSource d :=
    ⟨htI, fun q hq => hF (Multiset.mem_toFinset.2 hq)⟩
  have hcm := a.chart.coord_mem hmem
  dsimp only at hcm
  have h1 : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun x' => a.chart.coord t (G' (t, x'))) x :=
    (hG.contMDiffAt_coord_inv (t, x) ⟨ht, mem_univ _⟩ I V ψ a hmem).comp x
      ((contMDiff_const.prodMk contMDiff_id) x)
  have h2 : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun e => (a.comp_diffeomorph ι.symm).chart.point t e) (a.chart.coord t (G' (t, x))) :=
    (a.comp_diffeomorph ι.symm).contMDiffAt_point_base hR htI
      (by rw [a.chart.symTarget_comp ι.symm]; exact hcm)
  refine (h2.comp x h1).congr_of_eventuallyEq ?_
  filter_upwards [(Continuous.prodMk_right t).continuousAt.eventually
    (hG.eventually_mem_symSource (q := (t, x)) ht a hmem)] with x' hx'
  have e1 := a.chart.point_comp ι.symm (a.chart.coord_mem hx')
  have e2 := a.chart.point_coord hx'
  dsimp only at e1 e2 ⊢
  rw [e2] at e1
  exact e1.symm

/-- The inverse of the trivialisation at `t` is smooth on the symmetric product of a surface for
which the family is holomorphic at `t`. -/
theorem contMDiff_invFun (hG : hA.IsTrivialisation t₀ J W G G') {t : ℝ} (ht : t ∈ J)
    (hR : (hA.comp_diffeomorph ι.symm).IsBasedAt t) :
    ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (fun y => G (t, map ι.symm y)) := by
  classical
  intro y
  obtain ⟨I, V, ψ, htI, hF, a⟩ :=
    hA.exists_adapted (hG.times_subset ht) (points (map ι.symm y)).toFinset
  have hmem : (t, map ι.symm y) ∈ a.chart.symSource d :=
    ⟨htI, fun q hq => hF (Multiset.mem_toFinset.2 hq)⟩
  have hmem' := (a.chart.mem_symSource_comp ι.symm).2 hmem
  have h1 : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun y => (a.comp_diffeomorph ι.symm).chart.coord t y) y :=
    (a.comp_diffeomorph ι.symm).contMDiffAt_coord_base hR htI hmem'.2
  have hval : (a.comp_diffeomorph ι.symm).chart.coord t y = a.chart.coord t (map ι.symm y) :=
    a.chart.coord_comp ι.symm t y
  have h2 : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun e => G (t, a.chart.point t e)) ((a.comp_diffeomorph ι.symm).chart.coord t y) := by
    rw [hval]
    exact (hG.isSmoothAt (t, map ι.symm y) ⟨ht, mem_univ _⟩ I V ψ a hmem).comp _
      ((contDiff_const.prodMk contDiff_id).contMDiff _)
  refine (h2.comp y h1).congr_of_eventuallyEq ?_
  filter_upwards [((a.comp_diffeomorph ι.symm).chart.isOpen_symSource d).preimage
    (Continuous.prodMk_right t) |>.mem_nhds hmem'] with y' hy'
  have e1 := a.chart.point_coord ((a.chart.mem_symSource_comp ι.symm).1 hy')
  have e2 := a.chart.coord_comp ι.symm t y'
  dsimp only [comp_apply] at e1 ⊢
  rw [e2, e1]

/-- **The trivialisation at `t`**, a diffeomorphism onto the symmetric product of a surface for
which the family is holomorphic at `t`. -/
def toDiffeomorph (hG : hA.IsTrivialisation t₀ J W G G') {t : ℝ} (ht : t ∈ J)
    (hR : (hA.comp_diffeomorph ι.symm).IsBasedAt t) :
    SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ SymmetricProductSpace R d where
  toFun x := map ι (G' (t, x))
  invFun y := G (t, map ι.symm y)
  left_inv x := by
    show G (t, map ι.symm (map ι (G' (t, x)))) = x
    rw [SymmetricProductSpace.map_map, show ⇑ι.symm ∘ ⇑ι = fun p => p from
      funext ι.symm_apply_apply, SymmetricProductSpace.map_id', hG.right_inv t ht]
  right_inv y := by
    show map ι (G' (t, G (t, map ι.symm y))) = y
    rw [hG.left_inv t ht, SymmetricProductSpace.map_map, show ⇑ι ∘ ⇑ι.symm = fun p => p from
      funext ι.apply_symm_apply, SymmetricProductSpace.map_id']
  contMDiff_toFun := hG.contMDiff_toFun ht hR
  contMDiff_invFun := hG.contMDiff_invFun ht hR

theorem toDiffeomorph_apply (hG : hA.IsTrivialisation t₀ J W G G') {t : ℝ} (ht : t ∈ J)
    (hR : (hA.comp_diffeomorph ι.symm).IsBasedAt t) (x : SymmetricProductSpace S d) :
    hG.toDiffeomorph ht hR x = map ι (G' (t, x)) :=
  rfl

/-- Outside `W` the trivialisation is the map of the points. -/
theorem toDiffeomorph_mk (hG : hA.IsTrivialisation t₀ J W G G') {t : ℝ} (ht : t ∈ J)
    (hR : (hA.comp_diffeomorph ι.symm).IsBasedAt t) {p : Fin d → S}
    (hp : SymmetricProductSpace.mk p ∉ W) :
    hG.toDiffeomorph ht hR (SymmetricProductSpace.mk p) =
      SymmetricProductSpace.mk fun k => ι (p k) := by
  rw [toDiffeomorph_apply]
  conv_lhs => rw [← hG.apply_of_notMem t ht _ hp, hG.left_inv t ht, map_mk]
  rfl

/-- The coordinates of a transferred chart after the trivialisation. -/
theorem coord_toDiffeomorph (hG : hA.IsTrivialisation t₀ J W G G') {t : ℝ} (ht : t ∈ J)
    (hR : (hA.comp_diffeomorph ι.symm).IsBasedAt t) {I : Set ℝ} {V : Set S} {ψ : ℝ → S → ℂ}
    (a : hA.IsAdapted I V ψ) (x : SymmetricProductSpace S d) :
    (a.comp_diffeomorph ι.symm).chart.coord t (hG.toDiffeomorph ht hR x) =
      a.chart.coord t (G' (t, x)) := by
  refine (a.chart.coord_comp ι.symm t _).trans ?_
  rw [toDiffeomorph_apply, SymmetricProductSpace.map_map, show ⇑ι.symm ∘ ⇑ι = fun p => p from
    funext ι.symm_apply_apply, SymmetricProductSpace.map_id']

/-- The domain of the transferred coordinates, after the trivialisation. -/
theorem toDiffeomorph_mem_symSource (hG : hA.IsTrivialisation t₀ J W G G') {t : ℝ} (ht : t ∈ J)
    (hR : (hA.comp_diffeomorph ι.symm).IsBasedAt t) {I : Set ℝ} {V : Set S} {ψ : ℝ → S → ℂ}
    (a : hA.IsAdapted I V ψ) {x : SymmetricProductSpace S d}
    (hx : (t, G' (t, x)) ∈ a.chart.symSource d) :
    (t, hG.toDiffeomorph ht hR x) ∈ (a.comp_diffeomorph ι.symm).chart.symSource d := by
  refine (a.chart.mem_symSource_comp ι.symm).2 ?_
  rwa [toDiffeomorph_apply, SymmetricProductSpace.map_map, show ⇑ι.symm ∘ ⇑ι = fun p => p from
    funext ι.symm_apply_apply, SymmetricProductSpace.map_id']

/-- The derivative of coordinates at the base parameter is injective. -/
theorem injective_mfderiv_coord_base {hB : IsComplexFamily T U φ} {t : ℝ} (hb : hB.IsBasedAt t)
    {I : Set ℝ} {V : Set S} {ψ : ℝ → S → ℂ} (a : hB.IsAdapted I V ψ)
    {x : SymmetricProductSpace S d} (hx : (t, x) ∈ a.chart.symSource d) :
    Injective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (fun x : SymmetricProductSpace S d => a.chart.coord t x) x) := by
  have hc : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
      (fun x : SymmetricProductSpace S d => a.chart.coord t x) x :=
    (a.contMDiffAt_coord_base hb hx.1 hx.2).mdifferentiableAt (by simp)
  have hcm := a.chart.coord_mem hx
  dsimp only at hcm
  have hp := (a.contMDiffAt_point_base hb hx.1 hcm).mdifferentiableAt (n := ∞) (by simp)
  have h := mfderiv_comp x hp hc
  have hev : ((fun e => a.chart.point t e) ∘ fun x : SymmetricProductSpace S d =>
      a.chart.coord t x) =ᶠ[𝓝 x] id := by
    filter_upwards [((a.chart.isOpen_symSource d).preimage
      (Continuous.prodMk_right t)).mem_nhds hx] with z hz
    exact a.chart.point_coord (p := (t, z)) hz
  rw [hev.mfderiv_eq, mfderiv_id] at h
  intro v w hvw
  exact (ContinuousLinearMap.ext_iff.1 h v).trans ((congrArg
    (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (fun e => a.chart.point t e)
      (a.chart.coord t x)) hvw).trans (ContinuousLinearMap.ext_iff.1 h w).symm)

/-- At the base parameter the trivialisation carries the complex structure to the complex
structure. -/
theorem pullbackPath_toDiffeomorph_base (hG : hA.IsTrivialisation t₀ J W G G')
    (hb : hA.IsBasedAt t₀) (hR : (hA.comp_diffeomorph ι.symm).IsBasedAt t₀) :
    pullbackPath (hG.toDiffeomorph hG.base_mem hR)
        (complexStructurePath (SymmetricProductSpace R d)) =
      complexStructurePath (SymmetricProductSpace S d) := by
  classical
  refine (eq_pullbackPath fun s x v => ?_).symm
  set Φ := hG.toDiffeomorph hG.base_mem hR with hΦdef
  obtain ⟨I, V, ψ, htI, hF, a⟩ :=
    hA.exists_adapted (hG.times_subset hG.base_mem) (points x).toFinset
  have hmem : (t₀, x) ∈ a.chart.symSource d :=
    ⟨htI, fun q hq => hF (Multiset.mem_toFinset.2 hq)⟩
  have hG'₀ : ∀ z, G' (t₀, z) = z := fun z => by
    conv_lhs => rw [← hG.apply_base z]
    exact hG.left_inv t₀ hG.base_mem z
  have hmem' : (t₀, Φ x) ∈ (a.comp_diffeomorph ι.symm).chart.symSource d :=
    hG.toDiffeomorph_mem_symSource hG.base_mem hR a (by rw [hG'₀]; exact hmem)
  set c : SymmetricProductSpace R d → Fin d → ℂ :=
    fun y => (a.comp_diffeomorph ι.symm).chart.coord t₀ y with hcdef
  have hcR : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) c (Φ x) :=
    ((a.comp_diffeomorph ι.symm).contMDiffAt_coord_base hR htI hmem'.2).mdifferentiableAt
      (by simp)
  have hcC : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) c (Φ x) :=
    ((a.comp_diffeomorph ι.symm).contMDiffAt_coord_base_complex hR htI
      hmem'.2).mdifferentiableAt (by simp)
  have h0 : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ)
      (fun y : SymmetricProductSpace S d => a.chart.coord t₀ y) x :=
    (a.contMDiffAt_coord_base_complex hb htI hmem.2).mdifferentiableAt (by simp)
  have heq : (c ∘ Φ) = fun y : SymmetricProductSpace S d => a.chart.coord t₀ y :=
    funext fun y => (hG.coord_toDiffeomorph hG.base_mem hR a y).trans (by rw [hG'₀])
  have hchain : ∀ w : Fin d → ℂ,
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (fun y : SymmetricProductSpace S d =>
        a.chart.coord t₀ y) x w =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) c (Φ x)
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ x w) := fun w => by
    rw [← heq]
    exact ContinuousLinearMap.ext_iff.1
      (mfderiv_comp x hcR ((Φ.contMDiff x).mdifferentiableAt (by simp))) w
  refine injective_mfderiv_coord_base hR (a.comp_diffeomorph ι.symm) hmem' ?_
  refine (hchain _).symm.trans ((mfderiv_real_smul_I h0 v).trans ?_)
  exact (congrArg _ (hchain v)).trans (mfderiv_real_smul_I hcC _).symm

/-- The trivialisation read on tuples of points depends smoothly on the parameter and the points
together. -/
theorem contMDiff_comp_mk (hG : hA.IsTrivialisation t₀ J W G G') {τ : ℝ → ℝ}
    (hτ : ContDiff ℝ ∞ τ) (hτJ : ∀ a, τ a ∈ J) :
    ContMDiff (𝓘(ℝ, ℝ).prod (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ))) 𝓘(ℝ, Fin d → ℂ) ∞
      (fun q : ℝ × (Fin d → S) => G (τ q.1, SymmetricProductSpace.mk q.2)) := by
  classical
  intro q₀
  obtain ⟨I, V, ψ, ht, hF, a⟩ :=
    hA.exists_adapted (hG.times_subset (hτJ q₀.1)) (Finset.univ.image q₀.2)
  have hmem : ∀ k, (τ q₀.1, q₀.2 k) ∈ I ×ˢ V := fun k =>
    ⟨ht, hF (Finset.mem_image_of_mem _ (Finset.mem_univ k))⟩
  have hsrc : ((τ q₀.1, SymmetricProductSpace.mk q₀.2) :
      ℝ × SymmetricProductSpace S d) ∈ a.chart.symSource d := by
    refine ⟨ht, fun x hx => ?_⟩
    obtain ⟨k, rfl⟩ := mem_points_mk.1 hx
    exact (hmem k).2
  have hτm : ContMDiffAt (𝓘(ℝ, ℝ).prod (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)))
      𝓘(ℝ, ℝ) ∞ (fun q : ℝ × (Fin d → S) => τ q.1) q₀ :=
    (hτ.contMDiff.comp contMDiff_fst) q₀
  have hψ : ∀ k, ContMDiffAt (𝓘(ℝ, ℝ).prod (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)))
      𝓘(ℝ, ℂ) ∞ (fun q : ℝ × (Fin d → S) => ψ (τ q.1) (q.2 k)) q₀ := fun k =>
    (a.chart.contMDiffOn.contMDiffAt ((a.chart.isOpen_times.prod a.chart.isOpen_domain).mem_nhds
      (hmem k))).comp q₀ (f := fun q : ℝ × (Fin d → S) => (τ q.1, q.2 k))
      (hτm.prodMk ((Manifold.contMDiff_pi_apply (n := ∞) (fun _ : Fin d => 𝓘(ℝ, ℂ))
        (M := fun _ : Fin d => S) k).comp contMDiff_snd q₀))
  have hy : ContMDiffAt (𝓘(ℝ, ℝ).prod (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)))
      𝓘(ℝ, ℝ × (Fin d → ℂ)) ∞
      (fun q : ℝ × (Fin d → S) =>
        (τ q.1, a.chart.coord (τ q.1) (SymmetricProductSpace.mk q.2))) q₀ := by
    refine hτm.prodMk_space (contMDiffAt_pi_space.2 fun i => ?_)
    have hpoly : ContDiff ℝ ∞ fun v : Fin d → ℂ =>
        (∏ k, (Polynomial.X - Polynomial.C (v k))).coeff i :=
      contDiff_iff_contDiffAt.2 fun v =>
        contDiffAt_coeff_prod_sub _ (fun k _ => (contDiff_apply ℝ ℂ k).contDiffAt) _
    refine ((hpoly.contMDiff _).comp q₀
      (f := fun q : ℝ × (Fin d → S) => fun k => ψ (τ q.1) (q.2 k))
      (contMDiffAt_pi_space.2 hψ)).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    exact coefficients_mk _ _ _
  refine ((hG.isSmoothAt (τ q₀.1, SymmetricProductSpace.mk q₀.2) ⟨hτJ _, mem_univ _⟩ I V ψ a
    hsrc).comp q₀ (f := fun q : ℝ × (Fin d → S) =>
      (τ q.1, a.chart.coord (τ q.1) (SymmetricProductSpace.mk q.2))) hy).congr_of_eventuallyEq ?_
  have hcont : ContinuousAt (fun q : ℝ × (Fin d → S) =>
      ((τ q.1, SymmetricProductSpace.mk q.2) : ℝ × SymmetricProductSpace S d)) q₀ :=
    ((hτ.continuous.comp continuous_fst).prodMk
      (SymmetricProductSpace.mk.continuous.comp continuous_snd)).continuousAt
  filter_upwards [hcont.preimage_mem_nhds ((a.chart.isOpen_symSource d).mem_nhds hsrc)] with q hq
  simp only [comp_apply]
  rw [a.chart.point_coord (p := (τ q.1, SymmetricProductSpace.mk q.2)) hq]

end IsTrivialisation

/-- **The pulled back complex structures of the symmetric products vary smoothly.** -/
theorem IsTrivialisation.contDiffOn_coefficients (hG : hA.IsTrivialisation t₀ J W G G')
    {R : ℝ → Type} [∀ b, TopologicalSpace (R b)] [∀ b, ChartedSpace ℂ (R b)]
    [∀ b, RiemannSurface (R b)] [∀ b, Nonempty (R b)]
    (ι : ∀ b, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R b) {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    (hτJ : ∀ b, τ b ∈ J) (hR : ∀ b, (hA.comp_diffeomorph (ι b).symm).IsBasedAt (τ b))
    (x₀ : SymmetricProductSpace S d) :
    ContDiffOn ℝ ∞
      (fun b : ℝ × (ℝ × (Fin d → ℂ)) => coefficients
        (pullbackPath (hG.toDiffeomorph (hτJ b.1) (hR b.1))
          (complexStructurePath (SymmetricProductSpace (R b.1) d))) x₀ b.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) := by
  classical
  rintro ⟨b₀, s₀, e₀⟩ ⟨-, -, he₀⟩
  set σ : (Fin d → ℂ) → SymmetricProductSpace S d :=
    ⇑(extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm with hσdef
  obtain ⟨I, V, ψ, htI, hF, a⟩ := hA.exists_adapted (hG.times_subset (hτJ b₀))
    (points (G' (τ b₀, σ e₀))).toFinset
  have hmem : (τ b₀, G' (τ b₀, σ e₀)) ∈ a.chart.symSource d :=
    ⟨htI, fun q hq => hF (Multiset.mem_toFinset.2 hq)⟩
  have hg : ∀ w : ℝ × (Fin d → ℂ), w.2 ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target →
      ContMDiffAt 𝓘(ℝ, ℝ × (Fin d → ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) ∞
        (fun w : ℝ × (Fin d → ℂ) => (τ w.1, σ w.2)) w := fun w hw =>
    ((hτ.comp contDiff_fst).contMDiff w).prodMk
      (((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hw)).comp w contDiff_snd.contMDiff.contMDiffAt)
  let A : ℝ × (Fin d → ℂ) → Fin d → ℂ := fun w => a.chart.coord (τ w.1) (G' (τ w.1, σ w.2))
  have hev : ∀ᶠ w in 𝓝 (b₀, e₀), w.2 ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target ∧
      (τ w.1, G' (τ w.1, σ w.2)) ∈ a.chart.symSource d :=
    Filter.Eventually.and (continuousAt_snd.preimage_mem_nhds
        ((isOpen_extChartAt_target (I := 𝓘(ℝ, Fin d → ℂ)) x₀).mem_nhds he₀))
      ((hg (b₀, e₀) he₀).continuousAt.eventually
        (hG.eventually_mem_symSource (q := (τ b₀, σ e₀)) (hτJ b₀) a hmem))
  have hA' : ∀ᶠ w in 𝓝 (b₀, e₀), ContDiffAt ℝ ∞ A w := by
    filter_upwards [hev] with w hw
    exact ((hG.contMDiffAt_coord_inv (τ w.1, σ w.2) ⟨hτJ w.1, mem_univ _⟩ I V ψ a hw.2).comp w
      (hg w hw.1)).contDiffAt
  let D : ℝ × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun w =>
    (fderiv ℝ A w).comp (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℂ))
  have hDsm : ContDiffAt ℝ ∞ D (b₀, e₀) :=
    ((hA'.self_of_nhds).fderiv_right (m := ∞) le_rfl).clm_comp contDiffAt_const
  have hDeq : ∀ᶠ w in 𝓝 (b₀, e₀), Injective (D w) ∧ ∀ s, coefficients
      (pullbackPath (hG.toDiffeomorph (hτJ w.1) (hR w.1))
        (complexStructurePath (SymmetricProductSpace (R w.1) d))) x₀ (s, w.2) =
      (D w).inverse.comp
        (((Complex.I • ContinuousLinearMap.id ℂ (Fin d → ℂ)).restrictScalars ℝ).comp (D w)) := by
    filter_upwards [hev, hA'] with w hw hAw
    set Φ := hG.toDiffeomorph (hτJ w.1) (hR w.1) with hΦdef
    set a' := a.comp_diffeomorph (ι w.1).symm with ha'
    have hmem' : (τ w.1, Φ (σ w.2)) ∈ a'.chart.symSource d :=
      hG.toDiffeomorph_mem_symSource (hτJ w.1) (hR w.1) a hw.2
    have hfun : (fun y => (fun z => a'.chart.coord (τ w.1) z) (Φ (σ y))) =
        fun y => A (w.1, y) :=
      funext fun y => hG.coord_toDiffeomorph (hτJ w.1) (hR w.1) a _
    have hD : fderiv ℝ (fun y => A (w.1, y)) w.2 = D w :=
      (HasFDerivAt.comp (g := A) (f := fun y => (w.1, y)) w.2
        (hAw.differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_right w.1 w.2)).fderiv
    have hcR : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ)
        (fun z => a'.chart.coord (τ w.1) z) (Φ (σ w.2)) :=
      (a'.contMDiffAt_coord_base (hR w.1) hmem'.1 hmem'.2).mdifferentiableAt (by simp)
    have hcC : MDifferentiableAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ)
        (fun z => a'.chart.coord (τ w.1) z) (Φ (σ w.2)) :=
      (a'.contMDiffAt_coord_base_complex (hR w.1) hmem'.1 hmem'.2).mdifferentiableAt (by simp)
    have hcm := a'.chart.coord_mem hmem'
    dsimp only at hcm
    have hinj := injective_fderiv_comp_extChartAt_symm (Φ := Φ) hw.1 hcR
      ((a'.contMDiffAt_point_base (hR w.1) hmem'.1 hcm).mdifferentiableAt (by simp))
      (by
        filter_upwards [((a'.chart.isOpen_symSource d).preimage
          (Continuous.prodMk_right (τ w.1))).mem_nhds hmem'] with z hz
        exact a'.chart.point_coord (p := (τ w.1, z)) hz)
    have hform := fun s => coefficients_pullbackPath_complexStructurePath hw.1 hcC hcR hinj s
    rw [hfun, hD] at hinj
    refine ⟨hinj, fun s => ?_⟩
    rw [hform s, hfun, hD]
  obtain ⟨L, hL⟩ : ∃ L : (Fin d → ℂ) ≃L[ℝ] (Fin d → ℂ),
      (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = D (b₀, e₀) :=
    ⟨(LinearEquiv.ofInjectiveEndo (D (b₀, e₀) : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ))
      hDeq.self_of_nhds.1).toContinuousLinearEquiv, by ext v; rfl⟩
  have hinv : ContDiffAt ℝ ∞ (fun w => (D w).inverse.comp
      (((Complex.I • ContinuousLinearMap.id ℂ (Fin d → ℂ)).restrictScalars ℝ).comp (D w)))
      (b₀, e₀) :=
    ((hL ▸ contDiffAt_map_inverse L : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse
      (D (b₀, e₀))).comp (b₀, e₀) hDsm).clm_comp (contDiffAt_const.clm_comp hDsm)
  have hfin := hinv.comp (b₀, (s₀, e₀))
    (f := fun b : ℝ × (ℝ × (Fin d → ℂ)) => (b.1, b.2.2))
    (contDiffAt_fst.prodMk (contDiffAt_snd.comp _ contDiffAt_snd))
  refine (hfin.congr_of_eventuallyEq ?_).contDiffWithinAt
  have hproj : ContinuousAt (fun b : ℝ × (ℝ × (Fin d → ℂ)) => (b.1, b.2.2)) (b₀, (s₀, e₀)) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousAt
  filter_upwards [hproj.eventually hDeq] with b hb
  exact hb.2 b.2.1


end FloerAnalysis.SymFamily.IsComplexFamily
