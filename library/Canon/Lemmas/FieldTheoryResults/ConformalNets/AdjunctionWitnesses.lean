/-
Separable witnesses of the adjunctions of the duality of a finite conformal net.
-/
import Canon.Lemmas.ConformalNet.Dual.AnnulusVacuum
import Canon.Lemmas.ConformalNet.Dual.CounitDualizable
import Canon.Lemmas.ConformalNet.Dual.Folded
import Canon.Lemmas.ConformalNet.Dual.FoldedDefectCoevaluation
import Canon.Lemmas.ConformalNet.Dual.FoldedExchanged
import Canon.Lemmas.ConformalNet.Dual.Triangle
import Canon.Lemmas.ConformalNet.Dual.TriangleBoundary
import Canon.Lemmas.ConformalNet.Dual.UnitSector
import Canon.Lemmas.ConformalNet.TensorNet
import Canon.Lemmas.FieldTheoryResults.ConformalNets.DefectModels
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SeparableTriangle
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorDefectAxioms

/-!
# Separable witnesses of the two adjunctions of a finite conformal net

For a finite conformal net the evaluation and the coevaluation are adjoint to one another on both
sides in the bicategory of defects and sectors on separable spaces: the two defects, their two
fusions and all four composites in each of the four triangle identities are defects on separable
spaces, and the units, the counits and all sectors in the identities are separable. The middle
composite of each identity comes with a separable vacuum sector.

## Main results

* `FieldTheoryResults.ConformalNets.exists_separable_counitData`: the counit on separable spaces throughout.
* `FieldTheoryResults.ConformalNets.exists_separable_adjunctions`: the two adjunctions with separable
  witnesses.
-/

open TopologicalSpace VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard)
open Net (CircleRep separated_innerArc_outerArc)
open Net.IsEvaluation (UnitsStandard counitSector)

variable {A : Net}

/-- The identity defect of a conformal net is a separable defect. -/
theorem isSeparableDefect_identity (hA : A.IsConformal) :
    IsSeparableDefect (BicolouredNet.identity A) :=
  ⟨hA.isDefect_identity, fun I => hA.separable I.oriented⟩

/-- **The data of the counit** of a finite conformal net, on separable spaces throughout. -/
theorem exists_separable_counitData (hA : A.IsConformal) (hf : A.IsFinite) :
    ∃ (C : CircleRep A) (_ : C.IsVacuum) (T : Net) (τ : Net.TensorProduct A A.reverse T)
      (r : BicolouredNet T Net.trivial) (s : BicolouredNet Net.trivial T)
      (hr : Net.IsEvaluation τ r) (hs : Net.IsCoevaluation τ.swap s) (_ : T.IsConformal)
      (hu : UnitsStandard (TensorUnit.unitRight T) (TensorUnit.unitLeft T))
      (F₁ : BicolouredNet T T)
      (tp : BicolouredNet.TensorProduct (TensorUnit.unitRight T) (TensorUnit.unitLeft T) r s F₁)
      (φF : BicolouredNet.Fusion r s F₁),
      IsSeparableDefect r ∧ IsSeparableDefect s ∧ IsSeparableDefect F₁ ∧
      (∀ x, tp.iso standard (φF.left standard x) =
        leftFactor _ (r.map (standard.leftPartIncl BiInterval.third_le_standard_hi) x)) ∧
      (∀ y, tp.iso standard (φF.right standard y) =
        rightFactor _ (s.map (standard.rightPartIncl BiInterval.standard_lo_le_third) y)) ∧
      (counitSector hr hs tp hA C hu).IsDualizable := by
  have := hA.separable upperHalf
  obtain ⟨S₀⟩ := nonempty_standardForm (A.alg upperHalf).alg
  obtain ⟨C, hC⟩ := hA.exists_vacuum S₀
  obtain ⟨T, hT, ⟨τ⟩⟩ := Net.exists_tensorProduct_alg A A.reverse
  obtain ⟨r, hrα, hr⟩ := Net.exists_isEvaluation_alg hA τ
  obtain ⟨s, hsα, hs⟩ := Net.exists_isCoevaluation_alg hA τ.swap
  have hTs : ∀ I, SeparableSpace (T.alg I).space := fun I => by
    have := hA.separable I
    have := hA.reverse.separable I
    rw [hT]
    exact HilbertTensor.separableSpace
  have hT' : T.IsConformal := τ.isConformal hA hA.reverse hTs
  have hr' : IsSeparableDefect r :=
    ⟨hr.isDefect hA, fun I => by rw [hrα]; exact hA.separable _⟩
  have hs' : IsSeparableDefect s :=
    ⟨hs.isDefect hA, fun I => by rw [hsα]; exact hA.separable _⟩
  obtain ⟨F₁, hFα, ⟨tp⟩⟩ := BicolouredNet.exists_tensorProduct_alg (TensorUnit.unitRight T)
    (TensorUnit.unitLeft T) r s
  have hFs : ∀ I, SeparableSpace (F₁.alg I).space := fun I => by
    have := hr'.separable I
    have := hs'.separable I
    rw [hFα]
    exact HilbertTensor.separableSpace
  have hF : IsSeparableDefect F₁ :=
    ⟨tp.isDefect hr'.isDefect hs'.isDefect hr'.separable hs'.separable, hFs⟩
  obtain ⟨ι, hι⟩ := hr.exists_leftPart_iso
  obtain ⟨κ, hκ⟩ := hs.exists_rightPart_iso
  obtain ⟨R⟩ := StandardForm.nonempty_relativeTensorProduct
    (ScalarBimodule.standard : StandardForm (Net.trivial.alg gluingInterval).alg)
    (hr.vacuumSector hA C).firstBimodule (hs.vacuumSector hA C).secondBimodule
  obtain ⟨φF, hφ⟩ := BicolouredNet.exists_scalarFusion_of_tensorProduct tp ι hι.1 hι.2.1 hι.2.2.1
    hι.2.2.2 κ hκ.1 hκ.2.1 hκ.2.2.1 hκ.2.2.2 (hr.isVacuum_vacuumSector hA C hC)
    (hs.isVacuum_vacuumSector hA C hC) ⟨_, R⟩
  have hu : UnitsStandard (TensorUnit.unitRight T) (TensorUnit.unitLeft T) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have := hFs standard
  have : SeparableSpace ((BicolouredNet.identity T).alg standard).space := hTs _
  obtain ⟨S⟩ := nonempty_standardForm (F₁.alg standard).alg
  obtain ⟨S'⟩ := nonempty_standardForm ((BicolouredNet.identity T).alg standard).alg
  exact ⟨C, hC, T, τ, r, s, hr, hs, hT', hu, F₁, tp, φF, hr', hs', hF,
    fun x => (hφ.1 standard x).trans (congrArg (leftFactor _) (hι.2.2.2 x)),
    fun y => (hφ.2 standard y).trans (congrArg (rightFactor _) (hκ.2.2.2 y)),
    Net.IsEvaluation.isDualizable_counitSector hr hs tp hA C hu hC hf S S'⟩

/-- **The two adjunctions with separable witnesses.** For a finite conformal net the evaluation
`r` and the coevaluation `s` are separable defects, their fusions `F₁ = r ⊛ s` and `G = s ⊛ r`
are separable defects, and there are dualisable separable units and counits making `r ⊣ s` and
`s ⊣ r`, all witnesses of the four triangle identities being separable. -/
theorem exists_separable_adjunctions (hA : A.IsConformal) (hf : A.IsFinite) :
    ∃ (T : Net) (τ : Net.TensorProduct A A.reverse T) (r : BicolouredNet T Net.trivial)
      (s : BicolouredNet Net.trivial T) (F₁ : BicolouredNet T T)
      (G : BicolouredNet Net.trivial Net.trivial) (φF : BicolouredNet.Fusion r s F₁)
      (φG : BicolouredNet.Fusion s r G) (η : Sector (BicolouredNet.identity Net.trivial) G)
      (ε : Sector F₁ (BicolouredNet.identity T)) (η' : Sector (BicolouredNet.identity T) F₁)
      (ε' : Sector G (BicolouredNet.identity Net.trivial)),
      (Net.IsEvaluation τ r ∧ Net.IsCoevaluation τ.swap s ∧ T.IsConformal) ∧
      (IsSeparableDefect r ∧ IsSeparableDefect s ∧ IsSeparableDefect F₁ ∧ IsSeparableDefect G) ∧
      (η.IsDualizable ∧ ε.IsDualizable ∧ η'.IsDualizable ∧ ε'.IsDualizable) ∧
      (SeparableSpace η.space ∧ SeparableSpace ε.space ∧ SeparableSpace η'.space ∧
        SeparableSpace ε'.space) ∧
      SatisfiesSeparableTriangle φF φG η ε ∧ SatisfiesSeparableTriangle' φF φG η ε ∧
        SatisfiesSeparableTriangle φG φF η' ε' ∧ SatisfiesSeparableTriangle' φG φF η' ε' := by
  obtain ⟨C, hC, T, τ, r, s, hr, hs, hT, hu, F₁, tp, φF, hr', hs', hF, hl, hrt, hε⟩ :=
    exists_separable_counitData hA hf
  have hH := hr.isVacuum_vacuumSector hA C hC
  have hK := hs.isVacuum_vacuumSector hA C hC
  obtain ⟨S₁, S₂, W₁, W₂, SL, k, hW₁, hW₁', hW₂, hW₂', hkl, hkl', hkr, hkr'⟩ :=
    Net.exists_annulusForms hA hC
  have := hT.separable gluingInterval
  obtain ⟨Tn⟩ := nonempty_standardForm (T.alg gluingInterval).alg
  obtain ⟨Y, W, ⟨a⟩, hW, hWi, hW', hker⟩ :=
    Net.IsEvaluation.exists_annulusAdjunction hr hs hA hC hf SL Tn
  -- the fusion of the coevaluation with the evaluation, on separable spaces
  let G₀ := Net.IsEvaluation.annulusGluing hr hs hA a W hW hW'
  obtain ⟨M, G₁, θ₁, θ₁', φ₁, hθ₁, hθ₁', h₁₁, h₂₁, hmap₁, hfirst₁, hsecond₁, hgen₁⟩ :=
    Net.exists_boundaryFusion hs hr hK hH G₀
  have := Net.separableSpace_gluing hA hr hs hH hK G₀
  obtain ⟨G, hGs, ⟨ν⟩⟩ := exists_separable_constant (G := G₁) ⟨G₀.space, M⟩ hθ₁ h₁₁ h₂₁
  let θ : ∀ I, M.toStarSubalgebra →ₗ[ℂ] (G.alg I).Elements := fun I =>
    (ν.hom I).toLinear ∘ₗ θ₁ I
  let θ' : ∀ I, (G.alg I).Elements →ₗ[ℂ] M.toStarSubalgebra := fun I =>
    θ₁' I ∘ₗ (ν.symm.hom I).toLinear
  have hθ : ∀ I, IsOrientedHom (M := ⟨G₀.space, M⟩) (I.positive = true) (θ I) := fun I =>
    (IsOrientedHom.of_hom (M := G₁.alg I) (N := G.alg I) (ν.hom I)).comp (hθ₁ I)
      (true_iff _).symm.to_iff
  have hθ' : ∀ I, IsOrientedHom (N := ⟨G₀.space, M⟩) (I.positive = true) (θ' I) := fun I =>
    (hθ₁' I).comp (IsOrientedHom.of_hom (M := G.alg I) (N := G₁.alg I) (ν.symm.hom I))
      (iff_true _).symm.to_iff
  have h₁ : ∀ I x, θ' I (θ I x) = x := fun I x =>
    (congrArg (θ₁' I) (ν.symm_hom_apply I _)).trans (h₁₁ I x)
  have h₂ : ∀ I x, θ I (θ' I x) = x := fun I x =>
    (congrArg (ν.hom I) (h₂₁ I _)).trans (ν.hom_symm_apply I x)
  have hmap : ∀ {I J : BiInterval} (f : BiInterval.Emb I J) x, G.map f (θ I x) = θ J x :=
    fun {I J} f x => (ν.natural f _).symm.trans (congrArg (ν.hom J) (hmap₁ f x))
  let φG : BicolouredNet.Fusion s r G :=
    φ₁.congr (DefectIso.refl _) (DefectIso.refl _) ν
  have hel : ∀ x, θ' standard (φG.left standard x) = θ₁' standard (φ₁.left standard x) := fun x =>
    congrArg (θ₁' standard) (ν.symm_hom_apply standard _)
  have her : ∀ y, θ' standard (φG.right standard y) = θ₁' standard (φ₁.right standard y) :=
    fun y => congrArg (θ₁' standard) (ν.symm_hom_apply standard _)
  have hfirst : ∀ x, G₀.ActsOnFirst
      ((hs.vacuumSector hA C).upper _ BiInterval.isUpper_leftPart x)
      (θ' _ (φG.left standard x)).1 := fun x => by rw [hel]; exact hfirst₁ x
  have hsecond : ∀ y, G₀.ActsOnSecond
      ((hr.vacuumSector hA C).upper _ BiInterval.isUpper_rightPart y)
      (θ' _ (φG.right standard y)).1 := fun y => by rw [her]; exact hsecond₁ y
  have hgen : M.IsGeneratedBy (Set.range (fun x => (θ' _ (φG.left standard x)).1) ∪
      Set.range fun y => (θ' _ (φG.right standard y)).1) := by
    simp only [hel, her]
    exact hgen₁
  have hnat : ∀ {I J : BiInterval} (f : BiInterval.Emb I J) x, θ' J (G.map f x) = θ' I x :=
    fun {I J} f x => by
      refine (congrArg (fun w => θ' J (G.map f w)) (h₂ I x).symm).trans ?_
      exact (congrArg (θ' J) (hmap f _)).trans (h₁ J _)
  have hsur : ∀ {I J : BiInterval} (f : BiInterval.Emb I J), Function.Surjective (G.map f) :=
    fun {I J} f y => ⟨θ I (θ' J y), (hmap f _).trans (h₂ J y)⟩
  have hG : IsSeparableDefect G := ⟨isDefect_of_surjective_map hsur hGs, hGs⟩
  -- the representation of the inner arc and the unit
  obtain ⟨n, P, hP, ho, hone, hne⟩ := hC.exists_nonzero_centralFamily hA hf
  have hone' : ∑ i, C.projAct (P i) = 1 := by
    rw [← Finset.sum_congr rfl fun i _ =>
      C.act_proj (P i) separated_innerArc_outerArc.left_length, ← _root_.map_sum, hone,
      _root_.map_one]
  obtain ⟨π, hπ, hv, hcl, hcr, hfull⟩ := Net.IsEvaluation.exists_unitRep hr hs hA a W hW hW' hWi k
    hkl hkr W₁ hW₁ hW₁' hC P (fun i => (hP i).2) hone' φG hfirst hsecond
    (hgen.2 (subset_generated _))
  obtain ⟨e, v, hv₁, hvfix, hrank, horb, hmin, hstar, hidem, horth⟩ :=
    Net.IsEvaluation.exists_annulusMinimal W₁ hW₁ P ho hne π hπ hfull
  obtain ⟨Jc, hJc, hJ₁, hJ₂⟩ := Net.IsEvaluation.exists_annulusVacuum hr hs hA W₁ hW₁ P ho a W hW
    hW' hWi hker W₂ hW₂ hW₂' k hkl hkl' hkr hkr' φG hfirst hsecond hgen hC (fun i => (hP i).2)
    hone π hv hcl hcr hfull e v hv₁ hvfix hrank horb hmin hstar hidem horth
  obtain ⟨j, hj⟩ := exists_conjugation S₁.space
  obtain ⟨Sₘ, W₀, hW₀, hW₀r, he, hη⟩ := Net.IsEvaluation.exists_unitCorner
    (M := ⟨G₀.space, M⟩) hθ hθ' h₁ h₂ hnat π hπ P
    ho hone (fun b => (hfull b).trans
      (forall_congr' fun i => by rw [CircleRep.conj_projAct W₁ hW₁])) e v hv₁ hvfix
    hrank horb hmin hstar hidem horth hj
  obtain ⟨k', hk'⟩ := exists_conjugation C.space
  have hp := Net.IsEvaluation.satisfiesTriangle_of_corner hr hs tp hA C hu hC hf hT hF.isDefect G₀
    hG.isDefect φG hθ hθ' h₁ h₂ hmap hfirst hsecond hgen hl hrt _ he Sₘ W₀ hW₀ hW₀r Jc hJc hJ₁ hJ₂
  have hq := Net.IsEvaluation.triangles_of_boundaryRep hr hs hA tp hu hC hT hF.isDefect hl hrt
    hG.isDefect (ψ := φG) (M := ⟨G₀.space, M⟩) hθ' hnat π hπ
    (fun x => Net.IsEvaluation.boundaryRep_left hr hs hA a W hW hW' π
      (fun x => θ' standard (φG.left standard x)) hfirst hcl x)
    (fun y => Net.IsEvaluation.boundaryRep_right hr hs hA a W hW hW' hWi π
      (fun y => θ' standard (φG.right standard y)) hsecond hcr y) hj hj hk'
  -- the separable models of the fusions with three factors
  obtain ⟨Q₀, tpQ, c, b, -⟩ :=
    Net.exists_triangleFusion hA hr hs hH hK G₀ φG hθ hθ' h₁ h₂ hmap hfirst hsecond tp φF hl hrt
  obtain ⟨Q, hQα, ⟨πQ⟩⟩ := exists_iso_on_algebras
    (M := fun I => tensorAlg (r.alg I) (G.alg I)) tpQ.iso tpQ.bijective
  obtain ⟨tpQ'⟩ := nonempty_tensorProduct_of_iso tpQ πQ.symm
  obtain ⟨tpQs⟩ := nonempty_tensorProduct_exchanged tpQ'
  have hQsep : ∀ I, SeparableSpace (Q.alg I).space := fun I => by
    have := hr'.separable I
    have := hGs I
    rw [hQα]
    exact HilbertTensor.separableSpace
  have hQ : IsSeparableDefect Q :=
    ⟨tpQ'.isDefect hr'.isDefect hG.isDefect hr'.separable hGs, hQsep⟩
  have hQs : IsSeparableDefect Q.exchanged :=
    ⟨tpQs.isDefect (hr.exchanged.isDefect hA)
      (isDefect_of_surjective_map (fun f => hsur f.exchanged) fun I => hGs I.exchanged)
      (fun I => hr'.separable I.exchanged) fun I => hGs I.exchanged,
      fun I => hQsep I.exchanged⟩
  obtain ⟨KG, hKG⟩ := BicolouredNet.exists_constant_vacuum (M := ⟨G₀.space, M⟩) hθ' h₁ h₂ hmap Sₘ
  obtain ⟨L, U, hU⟩ := Sector.exists_tensorProduct tpQ' tpQ' (hr.vacuumSector hA C) KG
  have hL : L.IsVacuum := by
    have := hr'.separable standard
    have := hGs standard
    exact hU.isVacuum hH hKG (NormalStarAlgHom.id _) Function.bijective_id (NormalStarAlgHom.id _)
      Function.bijective_id
  obtain ⟨jL, hjL⟩ := exists_conjugation L.rotated.space
  obtain ⟨β⟩ := hs.nonempty_iso_exchanged hr
  obtain ⟨γ⟩ := hr.nonempty_iso_exchanged hs
  obtain ⟨κ, -, -⟩ := φF.exists_iso Net.isConformal_trivial
    (φF.exchanged.congr β.symm γ.symm (DefectIso.refl _))
  have hQr : ∀ {X}, BicolouredNet.Fusion r G X →
      ∃ X', IsSeparableDefect X' ∧ (∃ J : Sector X' X', J.IsVacuum) ∧
        Nonempty (DefectIso X X') := fun φ => by
    obtain ⟨μ, -, -⟩ := φ.exists_iso Net.isConformal_trivial c
    exact ⟨Q, hQ, ⟨L, hL⟩, ⟨μ.trans πQ⟩⟩
  have hQl : ∀ {X}, BicolouredNet.Fusion s F₁ X →
      ∃ X', IsSeparableDefect X' ∧ (∃ J : Sector X' X', J.IsVacuum) ∧
        Nonempty (DefectIso X X') := fun φ => by
    obtain ⟨μ, -, -⟩ := φ.exists_iso hT
      ((b.congr (DefectIso.refl _) (DefectIso.refl _) πQ).exchanged.congr γ.symm κ
        (DefectIso.refl _))
    exact ⟨Q.exchanged, hQs, ⟨_, hL.rotated.turned hjL⟩, ⟨μ⟩⟩
  -- the units and counits
  have hidT := isSeparableDefect_identity hT
  have hidC := isSeparableDefect_identity Net.isConformal_trivial
  have := hidT.separable standard
  have := hidC.separable standard
  have := hF.separable standard
  have := hG.separable standard
  have hη' := Sector.IsDualizable.turned hk' hε
  have hε' := Sector.IsDualizable.turned hj hη
  have hηs := separableSpace_of_isDualizable hη
  have hεs := separableSpace_of_isDualizable hε
  have hηs' := separableSpace_of_isDualizable hη'
  have hεs' := separableSpace_of_isDualizable hε'
  exact ⟨T, τ, r, s, F₁, G, φF, φG, _, _, _, _, ⟨hr, hs, hT⟩, ⟨hr', hs', hF, hG⟩,
    ⟨hη, hε, hη', hε'⟩,
    ⟨hηs, hεs, hηs', hεs'⟩,
    satisfiesSeparableTriangle_of_models hT Net.isConformal_trivial hr' hηs hεs hQr hp.1,
    satisfiesSeparableTriangle'_of_models hT Net.isConformal_trivial hs' hηs hεs hQl (hq.1 hp.1),
    satisfiesSeparableTriangle_of_models Net.isConformal_trivial hT hs' hηs' hεs' hQl
      (hq.2 (hp.2 j hj k' hk')),
    satisfiesSeparableTriangle'_of_models Net.isConformal_trivial hT hr' hηs' hεs' hQr
      (hp.2 j hj k' hk')⟩

end FieldTheoryResults.ConformalNets
