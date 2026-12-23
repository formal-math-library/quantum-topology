/-
The fillings of the covers of the double branched cover of a topologically slice knot.
-/
import Canon.Bridge.Proofs.CassonGordon.EndClass
import Canon.Lemmas.CassonGordon.SliceBound.CharacterFilling
import Canon.Lemmas.CassonGordon.SliceBound.CoverDuality
import Canon.Lemmas.CassonGordon.SliceBound.CoverFilling
import Canon.Lemmas.CassonGordon.SliceBound.PrimitiveBound
import Canon.Lemmas.CassonGordon.Signature.FiniteQuotient
import Canon.Lemmas.CassonGordon.SliceCover.CharacterCover
import Canon.Lemmas.CassonGordon.SliceCover.CoverSmooth
import Canon.Lemmas.CassonGordon.SliceCover.SlicePlane
import Canon.Lemmas.CassonGordon.SliceCover.SphereEnd
import Canon.Lemmas.CassonGordon.SliceCover.TorsionCohomology

/-!
# Fillings from a slice disc

Let a knot be topologically slice and let the first homology of its double root cover `M` be
finite.  The classes of `M` that die in the double branched cover of the disc form a subgroup `L`
whose order squared divides that of the homology.  A character of prime power order `ψ` which
kills `L` extends, in a larger cyclic group of prime power order, over the branched cover of the
disc: every covering of `M` with the holonomy of `ψ` bounds a filling, and wherever that is
embedded in a closed manifold its fixed classes have signature zero and a weight negative on one
pair of primitive characters changes its signature by at most `4 (1 + n)`, `n` measuring the
primitive cohomology of degree one of the covering.

## Main results

* `CassonGordon.exists_sliceCharacterFilling`.
-/

open scoped Manifold ContDiff
open Metric Set Function TopManifold Topology CategoryTheory AlgebraicTopology MonoidAlgebra
  LinearMap.BilinForm Module Pointwise

noncomputable section

namespace CassonGordon

variable {G E Z N : Type} [CommGroup G] [Fintype G] [TopologicalSpace E]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) E] [MulAction G E] [TopologicalSpace Z] [MulAction G Z]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N] [MulAction G N]

/-- The bounds on a filling: wherever it is embedded its fixed classes have signature zero and,
if the primitive cohomology of degree one of the end has dimension at most `n φ(q)`, a weight at
one pair of primitive characters changes its signature by at most `4 (1 + n)`. -/
def CoverFilling.IsBounded (_F : CoverFilling G E Z N) (p q : ℕ) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X]
    [ContinuousConstSMul G X] [ContinuousConstSMul G E] (O : singularChain X 4 → X → Prop)
    (hO : IsOrientation O),
    (∀ g : G, MapsOrientation ((Homeomorph.smul g : X ≃ₜ X) : C(X, X)) O O) →
    ∀ j : C(Z, X), IsOpenEmbedding j → (∀ (g : G) (x : Z), j (g • x) = g • j x) →
      (Oriented.selfPairing hO (k := 2) rfl).signatureOn
          (classesIn (range j) 2 ⊓ fixedPart ⊤ (cohomologyRep G X 2)) = 0 ∧
      ∀ (n : ℕ) (g : G), orderOf g = q →
        finrank ℚ (primitivePart q (cohomologyRep G E 1 g)) ≤ n * q.totient →
        ∀ (χ : G →* Circle), Injective χ → ∀ w : ℚ[G], IsUnit w → w.mapDomain (·⁻¹) = w →
        ∀ i < Fintype.card G, ¬ p ∣ i →
        (∀ k, eigenIdempotent χ k = eigenIdempotent χ i →
          fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) k < 0) →
        (∀ k, eigenIdempotent χ k ≠ eigenIdempotent χ i →
          0 < fourierValue χ (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w) k) →
        (((Oriented.selfPairing hO (k := 2) rfl).weighted (cohomologyRep G X 2) w).signatureOn
            (classesIn (range j) 2) -
          (Oriented.selfPairing hO (k := 2) rfl).signatureOn (classesIn (range j) 2)).natAbs ≤
            4 * (1 + n)

/-- **The fillings of a slice disc.**  See the module docstring. -/
theorem exists_sliceCharacterFilling
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (C : Knot.CutOut K)
    (hK : IsTopologicallySliceKnot K.carrier) [PathConnectedSpace ↥(C.rootCover 2)]
    [Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of ↥(C.rootCover 2)))] :
    ∃ L : AddSubgroup (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥(C.rootCover 2))),
      Nat.card L ^ 2 ∣ Nat.card (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥(C.rootCover 2))) ∧
      ∀ (p a : ℕ), p.Prime → ∀ ψ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of ↥(C.rootCover 2)) →+ ZMod (p ^ (a + 1)),
        Surjective ψ → (∀ x ∈ L, ψ x = 0) →
        ∃ (b : ℕ) (_ : NeZero (p ^ (b + 1))) (ι : ZMod (p ^ (a + 1)) →+ ZMod (p ^ (b + 1))),
          a ≤ b ∧ Injective ι ∧
          ∀ (E : Type) [TopologicalSpace E] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) E]
            [MulAction (Multiplicative (ZMod (p ^ (b + 1)))) E] (π : C(E, ↥(C.rootCover 2)))
            (hπ : IsQuotientCoveringMap π (Multiplicative (ZMod (p ^ (b + 1))))),
            IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ π →
            ∀ (x₀ : ↥(C.rootCover 2)) (e₀ : π ⁻¹' {x₀}),
            (∀ γ : FundamentalGroup ↥(C.rootCover 2) x₀,
              hπ.fundamentalGroupToMulOpposite e₀ γ = MulOpposite.op (Multiplicative.ofAdd
                (ι (ψ (intLoopClass x₀ (Additive.ofMul γ)))))) →
            ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : T2Space Z)
              (_ : MulAction (Multiplicative (ZMod (p ^ (b + 1)))) Z)
              (_ : ContinuousConstSMul (Multiplicative (ZMod (p ^ (b + 1)))) Z)
              (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : SigmaCompactSpace N)
              (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) N) (_ : IsManifold (𝓡 4) ∞ N)
              (_ : MulAction (Multiplicative (ZMod (p ^ (b + 1)))) N)
              (F : CoverFilling (Multiplicative (ZMod (p ^ (b + 1)))) E Z N),
              F.IsBounded p (p ^ (b + 1)) := by
  obtain ⟨f, hf, hflat, hcone⟩ := exists_plane_of_isTopologicallySliceKnot hK
  obtain ⟨Ed, tE, pd, T, hpd, hs, h2, hpc, -, hT2, hpT, hTT, hfree, hfibT⟩ :=
    exists_doubleCover_compl_range_plane hf hflat isAcyclic_univ_of_contractibleSpace
  have hcone₂ := smul_mem_range_iff_mem K hcone
  have := Completion.t2Space (p := pd)
  have hU : ∀ u : Completion pd,
      ∃ e : OpenPartialHomeomorph (Completion pd) (EuclideanSpace ℝ (Fin 4)), u ∈ e.source :=
    exists_chart_completion hf hflat isAcyclic_univ_of_contractibleSpace hpd h2
  let csU := ChartedSpace.ofForallExistsChart (EuclideanSpace ℝ (Fin 4)) (Completion pd) hU
  have : PathConnectedSpace (Completion pd) := pathConnectedSpace_completion hf hflat hpd h2 hs
  have : LocallyPathConnectedSpace (Completion pd) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 4)) _
  have hslsc : SemilocallySimplyConnected (Completion pd) :=
    ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 4)) _
  -- the end
  obtain ⟨Φ₀, hΦ, hΦp, hΦr⟩ := exists_endEmbedding C hf hflat hcone hpd h2
  let Φ : C(↥(C.rootCover 2) × ↥(Ioi (1 : ℝ)), Completion pd) := ⟨Φ₀, hΦ.continuous⟩
  have hΦn : ∀ a, ‖Completion.proj (Φ a)‖ = a.2 := fun a => by
    rw [show Completion.proj (Φ a) = _ from hΦp a, norm_smul,
      mem_sphere_zero_iff_norm.1 (C.proj 2 a.1).2, mul_one,
      Real.norm_of_nonneg (zero_le_one.trans (le_of_lt a.2.2))]
  -- the classes which die
  set F₁ := (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).map
    (TopCat.ofHom (endSection Φ))).hom.toAddMonoidHom
  set F₂ := ((chainHomology 1).map (TopCat.ofHom (endSection Φ))).hom.toAddMonoidHom
  have : Finite ((chainHomology 1).obj (TopCat.of ↥(C.rootCover 2))) :=
    Finite.of_equiv _ (intCoeffEquiv 1 ↥(C.rootCover 2)).symm.toEquiv
  have hdvd : Nat.card F₂.ker ∣ Nat.card F₂.range :=
    card_ker_endClass_dvd hf hflat hcone₂ hpd hs h2 T hTT hfree hpT hfibT hΦ hΦn hΦr
  refine ⟨F₁.ker, ?_, ?_⟩
  · have hk : Nat.card F₁.ker = Nat.card F₂.ker := Nat.card_congr
      (((intCoeffEquiv 1 ↥(C.rootCover 2)).symm.toEquiv).subtypeEquiv fun x => by
        show F₁ x = 0 ↔ F₂ ((intCoeffEquiv 1 _).symm x) = 0
        obtain ⟨y, rfl⟩ := (intCoeffEquiv 1 ↥(C.rootCover 2)).surjective x
        rw [LinearEquiv.symm_apply_apply, ← (intCoeffEquiv 1 (Completion pd)).map_eq_zero_iff]
        exact Eq.congr_left (intCoeffEquiv_map _ y).symm)
    rw [hk, ← Nat.card_congr (intCoeffEquiv 1 ↥(C.rootCover 2)).toEquiv,
      AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup F₂.ker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange F₂).toEquiv, sq]
    exact mul_dvd_mul hdvd dvd_rfl
  intro p a hp ψ hψs hψL
  -- finite first homology of the completion
  obtain ⟨m₁, hm₁, hk₁⟩ :=
    exists_odd_zsmul_eq_zero_completion hf hflat hcone₂ hpd h2 hs T hTT hfree hpT hfibT 0
  obtain ⟨m₂, hm₂, hk₂⟩ :=
    exists_odd_zsmul_eq_zero_completion hf hflat hcone₂ hpd h2 hs T hTT hfree hpT hfibT 1
  have hfg := finite_homology_completion hf hflat hcone₂ hpd h2 1
  have hm₁0 : m₁ ≠ 0 := fun h => by simp [h] at hm₁
  have : Finite ((chainHomology 1).obj (TopCat.of (Completion pd))) := by
    have hfg' : AddGroup.FG ((chainHomology 1).obj (TopCat.of (Completion pd))) :=
      Module.Finite.iff_addGroup_fg.1 (by convert hfg; exact Subsingleton.elim _ _)
    exact AddCommGroup.finite_of_fg_isAddTorsion _ fun x =>
      isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨m₁, hm₁0, hk₁ x⟩
  have : Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Completion pd))) :=
    Finite.of_equiv _ (intCoeffEquiv 1 (Completion pd)).toEquiv
  have := subsingleton_singularCohomologyB_of_zsmul_eq_zero (fun h => by simp [h] at hm₂) hk₂
  -- the boundary has homology of odd order, so it is orientable
  have hodd : Odd (Nat.card F₂.range) := Nat.not_even_iff_odd.1 fun h => by
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' 2 (G := F₂.range) h.two_dvd
    have h2x : ((addOrderOf x : ℕ) : ℤ) ∣ m₁ :=
      addOrderOf_dvd_iff_zsmul_eq_zero.2 (Subtype.ext (hk₁ x.1))
    rw [hx] at h2x
    exact (Int.not_even_iff_odd.2 hm₁) (even_iff_two_dvd.2 h2x)
  have hoddY : Odd (Nat.card ((chainHomology 1).obj (TopCat.of ↥(C.rootCover 2)))) := by
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup F₂.ker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange F₂).toEquiv]
    exact hodd.mul (hodd.of_dvd_nat hdvd)
  obtain ⟨OY, hOY⟩ := exists_isOrientation_of_odd_zsmul_eq_zero (U := ↥(C.rootCover 2)) (n := 3)
    (by norm_num) (fun x => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) x, mem_chart_source _ x⟩)
    ((Int.odd_coe_nat _).2 hoddY) fun c => by
      obtain ⟨c, rfl⟩ := (intCoeffEquiv 1 ↥(C.rootCover 2)).surjective c
      rw [← map_zsmul, natCast_zsmul, card_nsmul_eq_zero', map_zero]
  obtain ⟨b, ι, B, tB, aB, q, hq, hab, hι, hB, hhol⟩ :=
    exists_extendedCover hslsc (endSection Φ) hp ψ hψs fun c hc => hψL c hc
  have hne : NeZero (p ^ (b + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  refine ⟨b, hne, ι, hab, hι, fun E tE cE aE π hπ hπd x₀ e₀ hmon => ?_⟩
  have := hq.toContinuousConstSMul
  have : ContinuousConstSMul (Multiplicative (ZMod (p ^ (b + 1)))) E := hπ.toContinuousConstSMul
  have : T2Space B := hq.isCoveringMap.t2Space
  have : T2Space E := hπ.isCoveringMap.t2Space
  obtain ⟨O, hO⟩ := exists_isOrientation_of_odd_zsmul_eq_zero (n := 4) (by norm_num) hU
    (m := m₁) hm₁ fun c => by
      obtain ⟨c, rfl⟩ := (intCoeffEquiv 1 (Completion pd)).surjective c
      rw [← map_zsmul, hk₁, map_zero]
  have hcore : ∀ r : ℝ, IsCompact ((fun u : Completion pd => ‖Completion.proj u‖) ⁻¹' Iic r) := by
    intro r
    convert isCompact_preimage_closedBall hf hpd h2 r using 1
    ext u
    simp
  obtain ⟨m, e, he, hm, hcpt, -, hmq, hqe, heg, -, hcl, hco⟩ :=
    exists_coverEnd hq Φ (n := fun u => ‖Completion.proj u‖) Completion.continuous_proj.norm
      hcore hΦ hΦn hΦr
  -- the part over the end is the given covering
  have hinj : Injective (endSection Φ) := hΦ.injective.comp fun a b h => (Prod.ext_iff.1 h).1
  obtain ⟨eB, heB⟩ := hhol x₀
  have : LocallyPathConnectedSpace ↥(C.rootCover 2) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  obtain ⟨h, hhg, hhm⟩ := exists_equivariant_homeomorph_fibre hq hinj hm hmq hπ e₀ eB
    fun γ => (heB γ).trans (hmon γ).symm
  obtain ⟨Cb, UC, -, -, hUCo, hUC, hCUC, -, NB, _, _, _, _, _, _, hsm, eN, heN, heNg, heNr,
    hlift⟩ := exists_coverSmooth C hf hcone hpd hΦ hΦp hΦr h2 hq hπd
  let ε : C(E × ℝ, B) := e.comp ⟨fun x => (h x.1, x.2), by fun_prop⟩
  obtain ⟨e', he', hee'⟩ := hlift ε fun y t => by
    show q (e (h y, t)) = _
    rw [hqe, hhm]
    rfl
  have hfreeB : ∀ (g : Multiplicative (ZMod (p ^ (b + 1)))) (x : B), g • x = x → g = 1 :=
    fun g x hx => hq.isCancelSMul.right_cancel g 1 x (hx.trans (one_smul _ x).symm)
  have himg : ∀ s : Set ℝ, ε '' (univ ×ˢ s) = e '' (univ ×ˢ s) := fun s => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
      exact ⟨_, ⟨trivial, hx⟩, rfl⟩
    · rintro _ ⟨⟨l, t⟩, ⟨-, hx⟩, rfl⟩
      exact ⟨(h.symm l, t), ⟨trivial, hx⟩, congrArg e (Prod.ext (h.apply_symm_apply l) rfl)⟩
  refine ⟨B, tB, ‹_›, aB, ‹_›, NB, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, {
      orientation := pullbackOrientation q O
      isOrientation := hO.pullback hq.isCoveringMap.isLocalHomeomorph
      mapsOrientation_smul := fun g f hf => by
        rw [show f = ((Homeomorph.smul g : B ≃ₜ B) : C(B, B)) from ContinuousMap.ext hf]
        exact mapsOrientation_smul_pullback hq O g
      free := hfreeB
      cylinder := ε
      isCylinderEnd := ⟨he.comp (h.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding,
        fun t => himg (Ici t) ▸ hcl t, fun t => himg (Ioi t) ▸ hco t⟩
      cylinder_smul := fun g l t => by
        show e (h (g • l), t) = g • e (h l, t)
        rw [hhg, heg]
      incl := eN
      isOpenEmbedding_incl := heN
      incl_smul := heNg
      contMDiff_smul := hsm
      singularNhd := UC
      isOpen_singularNhd := hUCo
      eq_one_of_mem := hUC
      exists_smul_mem := fun z hz => hCUC z (by rwa [heNr, mem_compl_iff, not_not] at hz)
      endMap := e'
      isLocalDiffeomorph_endMap := he'
      incl_endMap := hee' }, ?_⟩
  intro X _ _ _ _ _ _ OX hOX hgX j hj hje
  refine ⟨?_, fun n g hg h1' χ hχ w hu hw i hi hpi hneg hpos => ?_⟩
  · let eX : B ≃ₜ ↥(range j) := hj.isEmbedding.toHomeomorph
    have hef : ∀ y : ↥(range j), j (eX.symm y) = y := fun y => by
      rw [show j (eX.symm y) = (eX (eX.symm y) : X) from rfl, eX.apply_symm_apply]
    refine signatureOn_inf_fixedPart_eq_zero (π := q.comp eX.symm) (i := 1)
      ⟨hj.isOpen_range, fun g x ⟨u, hu⟩ => ⟨g • u, by rw [hje, hu]⟩,
        fun g x ⟨u, hu⟩ hx => hfreeB g u (hj.injective (by rw [hje, hu]; exact hx)),
        hq.isCoveringMap.isLocalHomeomorph.comp eX.symm.isLocalHomeomorph, fun x y => ?_⟩
      (hq.surjective.comp eX.symm.surjective) hOX (by norm_num) rfl
    show q (eX.symm x) = q (eX.symm y) ↔ _
    rw [hq.apply_eq_iff_mem_orbit]
    exact exists_congr fun g => by rw [← hj.injective.eq_iff, hje, hef, hef]
  refine natAbs_signatureOn_weighted_sub_le_of_cover hf hflat hcone₂ hpd h2 hTT hfree hpT hfibT hp
    (by rw [Fintype.card_multiplicative, ZMod.card]) hq hOX hgX hj hje g hg ?_ hχ hu hw hi hpi
    hneg hpos
  -- the end of the embedded filling, by duality on it
  obtain ⟨k, γ, hk, hγ⟩ := exists_holonomy_eq_pow hπ e₀ (ι.comp ψ)
    (fun h0 => by
      obtain ⟨c, hc⟩ := hψs 1
      have : Fact (1 < p ^ (a + 1)) := ⟨Nat.one_lt_pow a.succ_ne_zero hp.one_lt⟩
      have h1 : ι (ψ c) = 0 := DFunLike.congr_fun h0 c
      rw [hc] at h1
      exact one_ne_zero (hι (h1.trans (map_zero ι).symm)))
    hmon g⁻¹ ((orderOf_inv g).trans hg)
  obtain ⟨hfd, h2', h3'⟩ := primitivePart_cover_two_three hπ hOY e₀ g⁻¹ hk γ hγ
  rw [orderOf_inv, hg] at hfd h2' h3'
  refine hasPrimitiveEnd_of_collar _ ?_ (e := j.comp ε)
    (hj.comp (he.comp (h.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding))
    (by rintro _ ⟨y, rfl⟩; exact ⟨ε y, rfl⟩) (Homeomorph.smul g⁻¹) (fun l t => ?_) (fun t => ?_)
    (fun t => ?_) (h2'.trans_le h1') h3'
  · refine Set.ext fun x => ⟨fun ⟨u, hu⟩ => ⟨g • u, ?_⟩, fun ⟨u, hu⟩ => ⟨g⁻¹ • u, ?_⟩⟩
    · rw [hje, hu]
      exact smul_inv_smul g x
    · rw [hje, hu]
      rfl
  · show g⁻¹ • j (e (h l, t)) = j (e (h (g⁻¹ • l), t))
    rw [hhg, heg, hje]
  · rw [show (range j)ᶜ ∪ (j.comp ε) '' (univ ×ˢ Ici t) = (j '' (e '' (univ ×ˢ Ici t))ᶜ)ᶜ by
      rw [hj.injective.compl_image_eq, compl_compl, ← himg, ← image_comp, union_comm]; rfl]
    exact (hj.isOpenMap _ (hcl t).isOpen_compl).isClosed_compl
  · rw [show (range j)ᶜ ∪ (j.comp ε) '' (univ ×ˢ Ioi t) = (j '' (e '' (univ ×ˢ Ioi t))ᶜ)ᶜ by
      rw [hj.injective.compl_image_eq, compl_compl, ← himg, ← image_comp, union_comm]; rfl]
    exact ((hco t).image j.continuous).isClosed.isOpen_compl

end CassonGordon
