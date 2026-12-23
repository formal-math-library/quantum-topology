/-
The cones of a continuous family of layer critical connections.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CutContinuity
import Canon.InstantonFloer.Closed.Proofs.Casson.CutSlab
import Canon.InstantonFloer.Closed.Proofs.Casson.PrimitiveFields

/-!
# Cones of families of layer critical connections

A continuous family of connections critical for layers is cut along a slab above them.  Continuous
families of velocities of the two sides which take the orbit to covariant derivatives, of forms
with given periods on the slab and of their curvatures, with the primitives of the jumps, give a
continuous family of cones over the finite complexes.  Each is exact as soon as closed forms on
the sides are velocities up to based exact ones and its last map meets every parallel function.

## Main results

* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_coneFamily`: the cones.
-/

open Set Module Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Casson

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o o' : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o'} {Q : Type*} [TopologicalSpace Q]
  {F₀ F₁ F₂ F₃ : Type*}
  [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀] [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [NormedAddCommGroup F₃] [InnerProductSpace ℝ F₃]
  [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂] [FiniteDimensional ℝ F₃]

namespace CollarLayers

variable {g N : ℕ} (C : CollarLayers o g) {T : Fin N → SU2Rep.TwistCurve g}
  {P : PerturbationFamily e} {π : Q → P.Element} {s : Q → Fin N → ℝ}
  {ν : Fin N → Form M → Form M}
  (hν : ∀ k B, IsConnection B →
    IsGradient e ((C.isLayer_layerMap e (T k) (layerHeight k)).datum.eval e) B (ν k B))
  (hgrad : ∀ q B, IsConnection B → ∀ c x, P.gradient (π q) B c x = ∑ k, s q k • ν k B c x)
include hν hgrad

/-- **The cones of a continuous family.**  The sides are the manifold below `b` and above `a`, the
forms on the slab are cut off by `χ`, and the base point has the height `t₀`. -/
theorem exists_coneFamily {A : Q → Form M} (hA : ∀ q, A q ∈ criticalSet P (π q))
    (hAc : ∀ c, Continuous fun p : Q × M => A p.1 c p.2)
    {a₁ a₂ a b b₂ b₁ t₀ : ℝ} (h0 : 0 ≤ a₁) (ha₁ : 2 * N - 1 / 2 ≤ a₁) (ha₂ : a₁ < a₂)
    (ha : a₂ < a) (ht₀ : t₀ ∈ Ioo a b) (hb : b < b₂) (hb₂ : b₂ < b₁)
    {χ : M → ℝ} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ)
    (hone : ∀ x ∈ C.heights (Icc a₂ b₂), χ =ᶠ[𝓝 x] fun _ => 1)
    (hsupp : tsupport χ ⊆ C.heights (Ioo a₁ b₁))
    {coord : ℍ[ℝ] →ₗ[ℝ] F₀} {vec : F₀ →ₗ[ℝ] ℍ[ℝ]} (hcv : ∀ v, coord (vec v) = v)
    (hcoord : ∀ v : ℍ[ℝ], v.re = 0 → coord v = 0 → v = 0)
    {J : Q → F₀ →ₗ[ℝ] F₁} {D : Q → F₁ →ₗ[ℝ] F₂} {R : Q → F₂ →ₗ[ℝ] F₃}
    (hDJ : ∀ q v, D q (J q v) = 0) (hJ : ∀ v, Continuous fun q => J q v)
    (hD : ∀ f, Continuous fun q => D q f) (hR : ∀ z, Continuous fun q => R q z)
    {velU velV : Q → F₁ →ₗ[ℝ] formFields e}
    (hvelU : ∀ f, ContinuousOn (fun p : Q × M => (velU p.1 f).1 p.2) (univ ×ˢ C.below b₁))
    (hvelV : ∀ f, ContinuousOn (fun p : Q × M => (velV p.1 f).1 p.2) (univ ×ˢ C.above a₁))
    (hparU : ∀ q v, ∃ ψ, ψ (C.collar (C.base, t₀)) = vec v ∧
      IsPrimitiveOn e (A q) (toPair (velU q (J q v)).1).2 (C.below b₁) ψ)
    (hparV : ∀ q v, ∃ ψ, ψ (C.collar (C.base, t₀)) = vec v ∧
      IsPrimitiveOn e (A q) (toPair (velV q (J q v)).1).2 (C.above a₁) ψ)
    {w : Q → F₂ →ₗ[ℝ] Form M} {β : Q → F₃ →ₗ[ℝ] Form M}
    (hws : ∀ q z c, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (w q z c) (C.heights (Ioo a₁ b₁)))
    (hwre : ∀ q z c, ∀ x ∈ C.heights (Ioo a₁ b₁), (w q z c x).re = 0)
    (hwc : ∀ z c, ContinuousOn (fun p : Q × M => w p.1 z c p.2) (univ ×ˢ C.heights (Ioo a₁ b₁)))
    (hwd : ∀ z c i, ContinuousOn (fun p : Q × M => e.deriv i (w p.1 z c) p.2)
      (univ ×ˢ C.heights (Ioo a₁ b₁)))
    (hβs : ∀ q u c, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (β q u c) (C.heights (Ioo a₁ b₁)))
    (hβre : ∀ q u c, ∀ x ∈ C.heights (Ioo a₁ b₁), (β q u c x).re = 0)
    (hβc : ∀ u c, ContinuousOn (fun p : Q × M => β p.1 u c p.2) (univ ×ˢ C.heights (Ioo a₁ b₁)))
    (hβd : ∀ u c i, ContinuousOn (fun p : Q × M => e.deriv i (β p.1 u c) p.2)
      (univ ×ˢ C.heights (Ioo a₁ b₁)))
    (hcurl : ∀ q z, ∀ x ∈ C.heights (Ioo a b), ∀ c,
      starCovCurl e (A q) (w q z) c x = β q (R q z) c x)
    (hclosed : ∀ q u, ∀ x ∈ C.heights (Ioo a b), covAdjoint e (A q) (β q u) x = 0)
    (hjump : ∀ q f, ∃ ψ, ψ (C.collar (C.base, t₀)) = 0 ∧ IsPrimitiveOn e (A q)
      ((toPair (velU q f).1).2 - (toPair (velV q f).1).2 - w q (D q f))
      (C.heights (Ioo a₂ b₂)) ψ)
    {ι : Type*} (loop : ι → Path (C.collar (C.base, t₀)) (C.collar (C.base, t₀)))
    (hloop : ∀ i t, loop i t ∈ C.heights (Ioo a b))
    (hper : ∀ q z, (∀ i, period e (A q) (w q z) (loop i) = 0) → z = 0)
    (hdec : ∀ q, ∀ u v : formFields e,
      (∀ x ∈ C.below b, (formHessian P (π q) (hA q).1 u).1 x = 0) →
      (∀ x ∈ C.above a, (formHessian P (π q) (hA q).1 v).1 x = 0) →
      ∃ γU γV f, fieldValue coord (C.collar (C.base, t₀)) γU = 0 ∧
        fieldValue coord (C.collar (C.base, t₀)) γV = 0 ∧
        (∀ x ∈ C.below b, u.1 x = (gaugeEnd (hA q).1 γU + velU q f).1 x) ∧
        ∀ x ∈ C.above a, v.1 x = (gaugeEnd (hA q).1 γV + velV q f).1 x) :
    ∃ (punct : Q → F₃ →ₗ[ℝ] formFields e)
      (cone : Q → ConeData (functionFields e) (formFields e) F₀ F₁ F₂ F₃),
      (∀ q u c x, (toPair (punct q u).1).2 c x = χ x • β q u c x) ∧
      (∀ q, (cone q).d = gaugeEnd (hA q).1 ∧ (cone q).δ = gaugeAdjoint (hA q).1 ∧
        (cone q).P = formHessian P (π q) (hA q).1 ∧
        (cone q).J = J q ∧ (cone q).D = D q ∧ (cone q).R = R q) ∧
      (∀ q v, (toPair ((cone q).Φ₀ v).1).1 (C.collar (C.base, t₀)) = -vec v) ∧
      (∀ q u, restrict (functionFields e) (C.below b) ((cone q).Φ₃ u) =
          restrict (functionFields e) (C.below b) (-gaugeAdjoint (hA q).1 (punct q u)) ∧
        restrict (functionFields e) (C.above a) ((cone q).Φ₃ u) =
          restrict (functionFields e) (C.above a) 0) ∧
      (∀ q, (∀ γ, gaugeEnd (hA q).1 γ = 0 → (∀ u, ⟪γ, (cone q).Φ₃ u⟫ = 0) → γ = 0) →
        (cone q).IsExact) ∧
      (∀ v, Continuous fun q => (cone q).Φ₀ v) ∧ (∀ f, Continuous fun q => (cone q).Φ₁ f) ∧
      (∀ z, Continuous fun q => (cone q).Φ₂ z) ∧ ∀ u, Continuous fun q => (cone q).Φ₃ u := by
  have hab : a < b := ht₀.1.trans ht₀.2
  let x₀ := C.collar (C.base, t₀)
  have hsub : ∀ {l h l' h' : ℝ}, l' ≤ l → h ≤ h' → C.heights (Ioo l h) ⊆ C.heights (Ioo l' h') :=
    fun hl hh => image_mono (prod_mono subset_rfl (Ioo_subset_Ioo hl hh))
  have hIcc : C.heights (Icc a b) ⊆ C.heights (Ioo a₂ b₂) :=
    image_mono (prod_mono subset_rfl (Icc_subset_Ioo ha hb))
  -- the pieces
  have hU : IsOpen (C.below b) := C.isOpen_below (by linarith)
  have hV : IsOpen (C.above a) := C.isOpen_above a
  have hS : C.below b ∩ C.above a = C.heights (Ioo a b) := C.below_inter_above (by linarith)
  have hx₀ : x₀ ∈ C.heights (Ioo a b) := C.collar_mem_heights.2 ht₀
  have hev : vanishing (functionFields e) (C.below b ∩ C.above a) ≤
      LinearMap.ker (fieldValue coord x₀) := vanishing_le_ker_fieldValue coord (hS ▸ hx₀)
  have hbelow : ∀ {l h : ℝ}, l ≤ h → C.below l ⊆ C.below h := fun hlh =>
    union_subset_union_right _ (image_mono (prod_mono subset_rfl (Iio_subset_Iio hlh)))
  have habove : ∀ {l h : ℝ}, l ≤ h → C.above h ⊆ C.above l := fun hlh =>
    compl_subset_compl.2 (union_subset_union_right _
      (image_mono (prod_mono subset_rfl (Icc_subset_Icc_right hlh))))
  have hSU : C.heights (Ioo a₂ b₂) ⊆ C.below b₁ ∩ C.above a₁ := by
    rw [C.below_inter_above h0]
    exact hsub ha₂.le hb₂.le
  -- the forms on the slab
  obtain ⟨cut, -, hcut, hcutc, hPcut, -⟩ := C.exists_slabFields hν hgrad (fun q => (hA q).1) hAc
    ha₁ hχ hone hsupp w hws hwre hwc hwd
  obtain ⟨punct, hpunctEq, hpunct, hpunctc, -, hδpunct⟩ := C.exists_slabFields hν hgrad
    (fun q => (hA q).1) hAc ha₁ hχ hone hsupp β hβs hβre hβc hβd
  have hIoo : ∀ x ∈ C.heights (Ioo a b), x ∈ C.heights (Icc a₂ b₂) := fun x hx =>
    image_mono (prod_mono subset_rfl Ioo_subset_Icc_self)
      (hIcc (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self) hx))
  -- the functions
  obtain ⟨parU, hparU₀, hparU₁, hparUc, -⟩ := exists_primitiveFields e
    (C.isOpen_below (by linarith))
    (C.isConnected_below (by linarith)).isPreconnected
    (isOpen_compl_iff.1 (by rw [compl_compl]; exact C.isOpen_above b))
    (K := (C.above b)ᶜ) (fun x hx => by
      rcases not_not.1 hx with h | ⟨⟨p', t⟩, ⟨-, ht⟩, rfl⟩
      exacts [Or.inl h, Or.inr (C.collar_mem_heights.2 (show t < b₁ by linarith [ht.2]))])
    (fun q => (hA q).1) hAc (b := fun q => velU q ∘ₗ J q)
    (fun v => continuousOn_apply_vector (hJ v) hvelU) (x₀ := x₀)
    (fun h => (C.collar_mem_above (by linarith)).1 h |>.not_gt ht₀.2)
    (η := fun _ => vec) (fun _ => continuous_const) hparU
  obtain ⟨parV, hparV₀, hparV₁, hparVc, -⟩ := exists_primitiveFields e (C.isOpen_above a₁)
    (C.isConnected_above h0).isPreconnected (C.isOpen_below (by linarith)).isClosed_compl
    (K := (C.below a)ᶜ) (fun x hx hx' => by
      rcases hx' with h | ⟨⟨p', t⟩, ⟨-, ht⟩, rfl⟩
      exacts [hx (Or.inl h), hx (Or.inr (C.collar_mem_heights.2 (show t < a by linarith [ht.2])))])
    (fun q => (hA q).1) hAc (b := fun q => velV q ∘ₗ J q)
    (fun v => continuousOn_apply_vector (hJ v) hvelV) (x₀ := x₀)
    (fun h => ((C.collar_mem_below (by linarith)).1 h).not_gt ht₀.1)
    (η := fun _ => vec) (fun _ => continuous_const) hparV
  obtain ⟨gap, hgap₀, hgap₁, hgapc, hdgap⟩ := exists_primitiveFields e
    (C.isOpen_heights isOpen_Ioo)
    (C.isConnected_heights (isConnected_Ioo (by linarith))).isPreconnected
    ((isCompact_univ.prod isCompact_Icc).image C.isLocalDiffeomorph.contMDiff.continuous).isClosed
    hIcc (fun q => (hA q).1) hAc (b := fun q => velU q - velV q - cut q ∘ₗ D q)
    (fun f => by
      have h1 := (hvelU f).mono (prod_mono subset_rfl fun x hx => (hSU hx).1)
      have h2 := (hvelV f).mono (prod_mono subset_rfl fun x hx => (hSU hx).2)
      have h3 := continuousOn_apply_vector (L := cut) (S := C.heights (Ioo a₂ b₂)) (hD f)
        fun z => (hcutc z).continuousOn
      have h12 := (continuousOn_value_add_sub_neg (u := fun q => velU q f)
        (v := fun q => velV q f) h1 h2).2.1
      exact (continuousOn_value_add_sub_neg (u := fun q => velU q f - velV q f)
        (v := fun q => cut q (D q f)) h12 h3).2.1)
    (x₀ := x₀) (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self) hx₀)
    (η := fun _ => 0) (fun _ => continuous_const) (fun q f => by
      obtain ⟨ψ, hψ₀, hψ⟩ := hjump q f
      refine ⟨ψ, hψ₀, fun x hx => ⟨(hψ x hx).1, (hψ x hx).2.1, fun c => ?_⟩⟩
      rw [(hψ x hx).2.2 c]
      have hw := (hcut q (D q f) x (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self) hx)).1 c
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, Submodule.coe_sub, map_sub,
        Prod.snd_sub, Pi.sub_apply, hw])
  -- the fields of each cut
  let c : ∀ q, CutFields (hA q) (C.below b) (C.above a) (fieldValue coord x₀) F₁ F₂ F₃ := fun q =>
    { J := J q
      D := D q
      R := R q
      velU := velU q
      velV := velV q
      parU := parU q
      parV := parV q
      cut := cut q
      gap := gap q
      punct := punct q
      D_J := hDJ q
      val_parU := fun v => (congrArg coord (hparU₀ q v)).trans (hcv v)
      val_parV := fun v => (congrArg coord (hparV₀ q v)).trans (hcv v)
      gauge_parU := fun v x hx => hparU₁ q v x fun h => by
        rcases hx with hx | ⟨⟨p', t⟩, ⟨-, ht⟩, rfl⟩
        exacts [h (Or.inl hx), ((C.collar_mem_above (by linarith)).1 h).not_gt ht]
      gauge_parV := fun v x hx => hparV₁ q v x fun h => by
        rcases h with h | ⟨⟨p', t⟩, ⟨-, ht⟩, rfl⟩
        exacts [hx (Or.inl h), ((C.collar_mem_above (by linarith)).1 hx).not_gt ht]
      val_gap := fun f => (congrArg coord (hgap₀ q f)).trans (map_zero coord)
      gauge_gap := fun f x hx => hgap₁ q f x
        (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self) (hS.le hx))
      eq_zero_cut := fun z γ hγ h => eq_zero_of_periods (hA q).1 (C.isOpen_heights isOpen_Ioo)
        loop hloop
        (cut q) (fun z x hx => (hcut q z x (hIoo x hx)).1) (hper q)
        (hcoord _ ((isSmoothPair_toPair γ.1).2.1 x₀) hγ) (fun x hx => h x (hS.ge hx))
      hessian_cut := fun z x hx => formFields_apply_eq_iff.2 fun c => by
        rw [(hcut q z x (hIoo x (hS.le hx))).2.1 c,
          (hpunct q (R q z) x (hIoo x (hS.le hx))).1 c, hcurl q z x (hS.le hx) c]
      adjoint_punct := fun u x hx => functionFields_apply_eq_zero_iff.2 <| by
        rw [(hpunct q u x (hIoo x (hS.le hx))).2.2, hclosed q u x (hS.le hx)] }
  have hcov := C.below_union_above hab
  have hPU := fun q => C.isLocalOn_formHessian_below hν (hgrad q) (hA q).1
    (show 0 < b by linarith) (show 2 * N - 1 / 2 < b by linarith)
  have hPV := fun q => C.isLocalOn_formHessian_above hν (hgrad q) (hA q).1
    (show 2 * N - 1 / 2 ≤ a by linarith)
  have hex := fun q => (c q).isExact_cutData hU hV hcov hev (hPU q) (hPV q) (hdec q)
    fun γ hγ h => eq_zero_of_gaugeEnd_eq_zero (hA q).1 (hS ▸ C.isOpen_heights isOpen_Ioo)
      (hS ▸ (C.isConnected_heights (isConnected_Ioo hab)).isPreconnected) h (hS ▸ hx₀)
      (hcoord _ ((isSmoothPair_toPair γ.1).2.1 x₀) hγ)
  have hres := fun q => (c q).restrict_coneData hU hV hcov hev (hPU q) (hPV q) (hex q)
  refine ⟨punct, fun q => CutData.coneData (hex q), hpunctEq,
    fun q => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun q v => ?_, fun q u => (hres q).2.2.2 u,
    fun q => CutData.isExact_coneData (hex q), ?_⟩
  · have h := restrict_eq_iff.1 ((hres q).1 v).2 x₀ (by
      exact (C.collar_mem_above (by linarith)).2 ht₀.1)
    refine (congrArg (fun r : imaginaryValues => r.1 0) h).trans ?_
    show (toPair (-parV q v).1).1 x₀ = -vec v
    rw [Submodule.coe_neg, map_neg, Prod.fst_neg, Pi.neg_apply, hparV₀]
  · exact CutFields.continuous_coneData c hU hV hcov hev hPU hPV hex hJ hD hR
      (fun v => (hparUc v).continuousOn) (fun v => (hparVc v).continuousOn)
      (fun f => (hvelU f).mono (prod_mono subset_rfl (hbelow (by linarith))))
      (fun f => (hvelV f).mono (prod_mono subset_rfl (habove (by linarith))))
      (fun f => (hgapc f).continuousOn) (fun f => (hdgap f).continuousOn)
      (fun z => (hcutc z).continuousOn) (fun z => (hPcut z).continuousOn)
      (fun u => (hpunctc u).continuousOn) (fun u => (hδpunct u).continuousOn)

end CollarLayers

end FarTopology.InstantonClosed.Casson

end
