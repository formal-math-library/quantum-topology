import Canon.Other.Proofs.Lemmas.FiniteType.Goussarov.LinkFiltration
import Canon.Other.Proofs.Lemmas.Manifold.Casson.SplitTubes
import Canon.Other.Proofs.Lemmas.Manifold.LinkingClass
import Canon.Other.Proofs.Lemmas.Topology.TubeClassExtension

/-!
# Linking numbers in the result of a surgery

In surgery on some components of a framed link, the longitudes of those components bound meridian
discs of the new solid tori. So a curve off the link whose linking numbers with them and with one
further component are those of a combination of the longitudes is carried to a curve that is
null-homologous off that component.

## Main results

* `Canon.SpatialFramedLink.isNullHomologousCurve_surgery`
* `Canon.SpatialFramedLink.isUnitFramedSplitLink_surgery`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Real

namespace Canon.SpatialFramedLink

open Link Link.IsOpenTubeFamily

variable {F : SpatialFramedLink} {T : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {κ : Type*} [Fintype κ] {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : ManifoldOrientation (𝓡 3) N}

/-- A combination of relations vanishes. -/
theorem sum_smul_eq_zero_of_combination {ι κ A : Type*} [Fintype ι] [Fintype κ] [AddCommGroup A]
    {x : κ → ℤ} {m : κ → ι → ℤ} {v : ι → ℤ} {k : ι → A} (h : ∀ a, ∑ i, m a i • k i = 0)
    (hv : ∀ i, v i = ∑ a, x a * m a i) : ∑ i, v i • k i = 0 := by
  simp only [hv, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  simp [← Finset.smul_sum, h]

/-- A curve that links the surgered components and one more as a combination of their longitudes
does is null-homologous off that one after the surgery. -/
theorem isNullHomologousCurve_surgery (hT : F.toLink.HasTubeFramings T F.framingNumber)
    {b : κ → Fin F.numComponents} {σ : κ → Circle × ℂ → N} {ψ : SphereThree → N}
    (h : IsFramedSurgeryGluing (ManifoldOrientation.sphere 3) o (fun a => sphereTube T (b a)) σ ψ)
    {j : Fin F.numComponents} (hj : ∀ a, b a ≠ j)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ i, (i = j ∨ i ∈ range b) → AreDisjointLoops γ (F.curve i))
    (c : C(Circle, EuclideanSpace ℝ (Fin 3))) (hc : ∀ t : ℝ, c (Circle.exp (2 * π * t)) = γ t)
    (x : κ → ℤ)
    (hx : ∀ i (hi : i = j ∨ i ∈ range b),
      Canon.linkingNumber (hγ i hi) = ∑ a, x a * F.linkingMatrix (b a) i) :
    ∃ q : C(Circle, ↥(coreCircle (ψ ∘ sphereTube T j))ᶜ),
      (∀ z, (q z : N) = ψ (toSphereThree (c z))) ∧ IsNullHomologousCurve q := by
  classical
  set C := insert j (Finset.univ.image b) with hC
  let G : Link := F.toLink.sublink C
  let r : Fin G.numComponents → Fin F.numComponents := C.orderEmbOfFin rfl
  have hcore : ∀ i t, toSphereThree (F.curve i t) = sphereTube T i ((tubeCover (t, 0)).1, 0) :=
    fun i t => congrArg toSphereThree
      ((onSolidTorus_tubeCover (hT.1.periodic i) (t, 0)).trans (hT.1.core i t)).symm
  have hmem : ∀ {i}, i ∈ C ↔ i = j ∨ i ∈ range b := fun {i} => by simp [C, eq_comm]
  -- the exterior of the surgered components and of the further one, carried off the image of it
  have hoff : ∀ {p : EuclideanSpace ℝ (Fin 3)}, p ∈ G.complement →
      toSphereThree p ∈ (⋃ a, coreCircle (sphereTube T (b a)))ᶜ ∧
        toSphereThree p ∉ coreCircle (sphereTube T j) := fun {p} hp => by
    have key : ∀ i ∈ C, toSphereThree p ∉ coreCircle (sphereTube T i) := by
      rintro i hi ⟨z, hz⟩
      obtain ⟨a, rfl⟩ : i ∈ range r := (Finset.range_orderEmbOfFin C rfl).symm ▸ hi
      obtain ⟨⟨t, w⟩, ht⟩ := surjective_tubeCover (z, (0 : ℂ))
      obtain rfl : w = 0 := congrArg Prod.snd ht
      refine hp (mem_iUnion.2 ⟨a, t, toSphereThree_injective ?_⟩)
      rw [show G.curve a t = F.curve (r a) t from rfl, hcore, ← hz]
      exact congrArg (fun z' => sphereTube T (r a) (z', 0)) (congrArg Prod.fst ht)
    refine ⟨fun hm => ?_, key j (hmem.2 (.inl rfl))⟩
    obtain ⟨a, ha⟩ := mem_iUnion.1 hm
    exact key _ (hmem.2 (.inr ⟨a, rfl⟩)) ha
  have hK : coreCircle (sphereTube T j) ⊆ (⋃ a, coreCircle (sphereTube T (b a)))ᶜ := by
    rintro _ ⟨z, rfl⟩ hm
    obtain ⟨a, w, hw⟩ := mem_iUnion.1 hm
    exact hj a (hT.1.sphereTube_eq hw).1
  have hne : ∀ {p : SphereThree}, p ∈ (⋃ a, coreCircle (sphereTube T (b a)))ᶜ →
      p ∉ coreCircle (sphereTube T j) → ψ p ∉ coreCircle (ψ ∘ sphereTube T j) := by
    rintro p hp hpj ⟨z, hz⟩
    exact hpj ⟨z, h.injOn (hK ⟨z, rfl⟩) hp hz⟩
  let f : C(↥G.complement, ↥(coreCircle (ψ ∘ sphereTube T j))ᶜ) :=
    ⟨fun p => ⟨ψ (toSphereThree p), hne (hoff p.2).1 (hoff p.2).2⟩,
      (h.contMDiffOn.continuousOn.comp_continuous
        (continuous_toSphereThree.comp continuous_subtype_val) fun p => (hoff p.2).1).subtype_mk _⟩
  obtain ⟨k, hk⟩ := G.exists_eq_sum_linkingNumber_smul (singularHomologyMap 1 f)
  -- a longitude bounds a disc
  have hlong : ∀ a, ∑ i, F.linkingMatrix (b a) (r i) • k i = 0 := fun a => by
    let l : C(Circle, EuclideanSpace ℝ (Fin 3)) := ⟨fun z => onSolidTorus (T (b a)) (z, 1),
      (continuous_onSolidTorus (hT.1.periodic _) (hT.1.smooth _).continuous).comp (by fun_prop)⟩
    have hl : ∀ t : ℝ, l (Circle.exp (2 * π * t)) = T (b a) (t, 1) := fun t =>
      onSolidTorus_tubeCover (hT.1.periodic (b a)) (t, 1)
    have hloff : ∀ z, l z ∈ G.complement := fun z hm => by
      obtain ⟨i, t, ht⟩ := mem_iUnion.1 hm
      obtain ⟨⟨s, w⟩, hs⟩ := surjective_tubeCover (z, (0 : ℂ))
      have e : sphereTube T (b a) (z, 1) = sphereTube T (r i) ((tubeCover (t, 0)).1, 0) := by
        rw [← hcore, show F.curve (r i) t = l z from ht]
        rfl
      exact one_ne_zero (congrArg Prod.snd (hT.1.sphereTube_eq e).2)
    have hdis : ∀ i, AreDisjointLoops (fun t => T (b a) (t, 1)) (G.curve i) := fun i =>
      { contDiff_left := ((hT.1.smooth _).comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
        contDiff_right := (G.smooth i).of_le (by simp)
        periodic_left := fun t => hT.1.periodic _ t 1
        periodic_right := G.periodic i
        apply_ne := fun s t e => hloff (Circle.exp (2 * π * s))
          (mem_iUnion.2 ⟨i, t, e.symm.trans (hl s).symm⟩) }
    let l' : C(Circle, ↥G.complement) := ⟨fun z => ⟨l z, hloff z⟩, l.continuous.subtype_mk _⟩
    have h₁ := hk l' _ hdis hl
    rw [singularHomologyMap_loopHomologyClass] at h₁
    rw [show ∑ i, F.linkingMatrix (b a) (r i) • k i =
        ∑ i, Canon.linkingNumber (hdis i) • k i from Finset.sum_congr rfl fun i _ =>
      congrArg (· • k i) (linkingNumber_longitude hT (b a) (r i) (hdis i)).symm, ← h₁]
    have hdisc : ∀ x : ℂ, σ a (1, x) ∉ coreCircle (ψ ∘ sphereTube T j) := fun x => by
      rcases eq_or_ne x 0 with rfl | hx
      · rintro ⟨z, hz⟩
        have : σ a (1, 0) ∈ (⋃ a, coreCircle (σ a))ᶜ := h.image_compl ▸ ⟨_, hK ⟨z, rfl⟩, hz⟩
        exact this (mem_iUnion.2 ⟨a, 1, rfl⟩)
      · have hx' : (‖x‖ : ℂ) ≠ 0 := by simp [hx]
        have e : exchangeCircles (Circle.exp x.arg, (‖x‖ : ℂ)) = (1, x) := by
          simp [exchangeCircles, Complex.norm_mul_exp_arg_mul_I,
            Complex.arg_ofReal_of_nonneg (norm_nonneg x)]
        rw [← e, ← h.gluing a _ _ hx']
        refine hne (fun hm => ?_) ?_
        · obtain ⟨a', w, hw⟩ := mem_iUnion.1 hm
          exact hx' (congrArg Prod.snd (hT.1.sphereTube_eq hw).2).symm
        · rintro ⟨w, hw⟩
          exact hj a (hT.1.sphereTube_eq hw).1.symm
    refine loopHomologyClass_eq_zero_of_homotopic_const
      (c := ⟨σ a (1, 0), hdisc 0⟩) ⟨⟨⟨fun p => ⟨σ a (1, ((1 - (p.1 : ℝ) : ℝ) : ℂ) * p.2),
        hdisc _⟩, ((h.newTube_isOpenEmbedding a).continuous.comp (by fun_prop)).subtype_mk _⟩,
        fun z => Subtype.ext ?_, fun z => Subtype.ext ?_⟩⟩
    · have e : exchangeCircles (z, (1 : ℂ)) = (1, (z : ℂ)) := by simp [exchangeCircles]
      show σ a (1, ((1 - ((0 : unitInterval) : ℝ) : ℝ) : ℂ) * z) =
        ψ (sphereTube T (b a) (z, 1))
      rw [h.gluing a z 1 one_ne_zero, e]
      simp
    · simp
  -- so the curve has the class zero
  have hcoff : ∀ z, c z ∈ G.complement := fun z hm => by
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hm
    obtain ⟨s, rfl⟩ : ∃ s : ℝ, Circle.exp (2 * π * s) = z :=
      ⟨Complex.arg z / (2 * π), by rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]⟩
    exact (hγ (r i) (hmem.1 (C.orderEmbOfFin_mem rfl i))).apply_ne s t ((hc s).symm.trans ht.symm)
  let c' : C(Circle, ↥G.complement) := ⟨fun z => ⟨c z, hcoff z⟩, c.continuous.subtype_mk _⟩
  refine ⟨f.comp c', fun z => rfl, isNullHomologousCurve_of_toHomology_eq_zero _ ?_⟩
  refine Eq.trans (show _ = loopHomologyClass (f.comp c') by
    rw [loopHomologyClass, hurewiczHom_eq_toHomology]; rfl) ?_
  rw [← singularHomologyMap_loopHomologyClass, hk c' γ (fun i => hγ (r i) (hmem.1 (C.orderEmbOfFin_mem rfl i))) hc]
  exact sum_smul_eq_zero_of_combination hlong fun i =>
    hx (r i) (hmem.1 (C.orderEmbOfFin_mem rfl i))

/-- Components whose linking numbers, less unit framings of their own, are those of combinations
of the longitudes of the surgered ones form an algebraically split unit-framed link after the
surgery. -/
theorem isUnitFramedSplitLink_surgery (hT : F.toLink.HasTubeFramings T F.framingNumber)
    (hl : IsFramedLinkTubes (ManifoldOrientation.sphere 3) (sphereTube T))
    {b : κ → Fin F.numComponents} {σ : κ → Circle × ℂ → N} {ψ : SphereThree → N}
    (h : IsFramedSurgeryGluing (ManifoldOrientation.sphere 3) o (fun a => sphereTube T (b a)) σ ψ)
    {ι : Type*} [Finite ι] {μ : ι → Fin F.numComponents} (hμ : Injective μ)
    (hb : ∀ i a, b a ≠ μ i) {ε : ι → ℤ} (hε : ∀ i, ε i = 1 ∨ ε i = -1) {x : ι → κ → ℤ}
    (hx : ∀ i k, F.linkingMatrix (μ i) k - (if k = μ i then ε i else 0) =
      ∑ a, x i a * F.linkingMatrix (b a) k) :
    IsUnitFramedSplitLink o fun i => ψ ∘ sphereTube T (μ i) := by
  have hsub : ∀ i, range (sphereTube T (μ i)) ⊆ (⋃ a, coreCircle (sphereTube T (b a)))ᶜ :=
    fun i y hy hm => by
      obtain ⟨a, ha⟩ := mem_iUnion.1 hm
      exact disjoint_left.1 (hl.disjoint (hb i a).symm) hy (coreCircle_subset_range _ ha)
  have htube : ∀ i, IsOrientedTube o (coreCircle (ψ ∘ sphereTube T (μ i)))
      (ψ ∘ sphereTube T (μ i)) := fun i =>
    (hl.tube _).comp_of_subset (hsub i) h.injOn
      (fun _ hp => h.isLocalDiffeomorphAt hp) fun _ hp => h.preservesOrientationAt hp
  refine ⟨⟨htube, fun i i' hii => ?_, inferInstance⟩, fun i => ?_, fun i i' hii => ?_⟩
  · simp only [range_comp]
    exact disjoint_image_image fun y hy z hz e =>
      disjoint_left.1 (hl.disjoint (hμ.ne hii)) hy (h.injOn (hsub i hy) (hsub i' hz) e ▸ hz)
  · obtain ⟨δ, hδ⟩ : ∃ δ : ℤˣ, (δ : ℤ) = ε i := by
      rcases hε i with h' | h'
      · exact ⟨1, by simp [h']⟩
      · exact ⟨-1, by simp [h']⟩
    refine ⟨δ, ?_⟩
    rw [show (fun p : Circle × ℂ =>
        (ψ ∘ sphereTube T (μ i)) (p.1, p.2 * ((p.1 ^ (-(δ : ℤ)) : Circle) : ℂ))) =
      (ψ ∘ sphereTube T (μ i)) ∘ discTwist (-(δ : ℤ)) from funext fun p => by
        simp only [Function.comp_apply, discTwist_apply, mul_comm]]
    have ht := (htube i).comp_discTwist (-(δ : ℤ))
    refine ⟨ht, ?_⟩
    let c : C(Circle, EuclideanSpace ℝ (Fin 3)) :=
      ⟨fun z => onSolidTorus (T (μ i)) (z, ((z ^ (-(δ : ℤ)) : Circle) : ℂ)),
        (continuous_onSolidTorus (hT.1.periodic _) (hT.1.smooth _).continuous).comp
          (continuous_id.prodMk (continuous_subtype_val.comp (continuous_id.zpow _)))⟩
    obtain ⟨q, hq, hnull⟩ := isNullHomologousCurve_surgery hT h (hb i)
      (fun k _ => hT.1.areDisjointLoops_turned (μ i) k (-(δ : ℤ))) c (fun t => by
        show onSolidTorus (T (μ i)) (Circle.exp (2 * π * t),
          ((Circle.exp (2 * π * t) ^ (-(δ : ℤ)) : Circle) : ℂ)) = _
        rw [← onSolidTorus_tubeCover (hT.1.periodic _) (t, _), tubeCover, unitPoint,
          ← Circle.exp_zsmul, zsmul_eq_mul, mul_left_comm])
      (x i) fun k _ => by
        have hl' : AreDisjointLoops (fun t => T (μ i) (t, 1)) (F.curve k) := by
          have := hT.1.areDisjointLoops_turned (μ i) k 0
          simpa [unitPoint] using this
        refine ((hT.1.linkingNumber_turned _ (hl.tube _) _ k _ hl').trans (congrArg
          (fun a : ℤ => a + if k = μ i then -(δ : ℤ) else 0)
          (linkingNumber_longitude hT _ _ hl'))).trans (Eq.trans ?_ (hx i k))
        rw [← hδ, sub_eq_add_neg]
        split_ifs <;> simp
    convert hnull using 1
    exact ContinuousMap.ext fun z => Subtype.ext ((hq z).trans (by
      show _ = ψ (sphereTube T (μ i) (discTwist (-(δ : ℤ)) (z, 1)))
      rw [discTwist_apply, mul_one]
      rfl)).symm
  · let c : C(Circle, EuclideanSpace ℝ (Fin 3)) := ⟨fun z => onSolidTorus (T (μ i)) (z, 0),
      (continuous_onSolidTorus (hT.1.periodic _) (hT.1.smooth _).continuous).comp (by fun_prop)⟩
    have hne : ∀ k, (k = μ i' ∨ k ∈ range b) → μ i ≠ k := by
      rintro k (rfl | ⟨a, rfl⟩)
      exacts [hμ.ne hii, (hb i a).symm]
    exact isNullHomologousCurve_surgery hT h (hb i')
      (fun k hk => F.toLink.areDisjointLoops (hne k hk)) c
      (fun t => (onSolidTorus_tubeCover (hT.1.periodic _) (t, 0)).trans (hT.1.core _ t))
      (x i) fun k hk => by
        refine Eq.trans ?_ (hx i k)
        rw [if_neg (hne k hk).symm, sub_zero]
        exact (show F.linkingMatrix (μ i) k = F.toLink.linkingNumber (hne k hk) from
          dif_neg (hne k hk)).symm

end Canon.SpatialFramedLink

end
