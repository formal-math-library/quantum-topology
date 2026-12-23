/-
Classes that the splits at all components kill up to torsion are torsion where the dots are
injective.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.IntegralValue
import Canon.Bridge.Proofs.LevineZemke.GaussianChains
import Canon.Bridge.Proofs.LevineZemke.Homology
import Canon.Bridge.Proofs.LevineZemke.Pullback

/-!
# Classes killed by the splits at all components

Let cobordisms out of a drawn link pull one back to multiples of the variables, one for each
component, and let the integral values of each and of its reverse kill a class up to torsion.
Then the dots at the points of all components kill a Gaussian cycle of that class up to torsion
boundaries, and where such cycles are rationally boundaries the class is torsion.

## Main results

* `ClarkMorrisonWalker.exists_smul_eq_zero_of_pullbacks`: the class is torsion.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

attribute [local instance] Mat_.linear

namespace ClarkMorrisonWalker

open BarNatan (OrientedTangleDiagram)
open Canon.ClarkMorrisonWalker (FormalComparison plainFunctor gaussianUnitI scalarMap)
open Canon.LinkHomology (Chains formalChains khovanovDifferential khovanovChains componentPoint
  componentAction pointDot heightChains)
open Canon.VirtualTangleDiagram (changeRingHom gaussianClass)

variable {X : OrientedTangleDiagram []} {F : Knot.Frame X.toCode}

/-- An element that goes to torsion on tensoring with the Gaussian integers is torsion. -/
theorem smul_eq_zero_of_smul_tmul {M : Type} [AddCommGroup M] [Module ℤ M] {n : ℤ} {y : M}
    (h : n • ((1 : GaussianInt) ⊗ₜ[ℤ] y) = 0) : n • y = 0 := by
  let re : GaussianInt →ₗ[ℤ] ℤ :=
    (AddMonoidHom.mk' (fun z : GaussianInt => z.re) fun _ _ => rfl).toIntLinearMap
  let f := (TensorProduct.lid ℤ M).toLinearMap ∘ₗ re.rTensor M
  have e : f ((1 : GaussianInt) ⊗ₜ[ℤ] y) = y := by
    simp only [f, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.lid_tmul]
    rw [show re 1 = 1 from rfl]
    exact (int_smul_eq_zsmul _ _ _).trans (one_zsmul y)
  rw [← e, ← map_zsmul, h, map_zero]

variable (κ : FormalComparison (plainFunctor GaussianInt gaussianUnitI)
    F.toDrawing.isPlanar_ofLinkDiagram)

/-- **A class of a bidegree has a Khovanov cycle of the bidegree**, and a formal map that kills the
class up to torsion kills the cycle up to torsion boundaries; the class is torsion if the cycle is
a torsion boundary. -/
theorem exists_cycle_of_mem_homologyPart {r j : ℤ}
    {x : (khFunctor GaussianInt gaussianI r).obj (recordComplex GaussianInt gaussianI X)}
    (hx : x ∈ homologyPart (recordComplex GaussianInt gaussianI X)
      (fun _ p => X.toCode.1.stateShift X.toCode.2 p.1) r j) :
    ∃ v ∈ khovanovChains GaussianInt (X.toCode.1.toLinkDiagram X.toCode.2) r j,
      khovanovDifferential GaussianInt _ v = 0 ∧
      (∀ (χ : drawnBracket X F ⟶ drawnBracket X F) (u : GaussianInt) (n : ℤ),
        n • ((khHomologyFunctor GaussianInt gaussianI r).map
          (Diagram.PD.readClass (ω := gaussianI) (o := X.toCode.2) (o' := X.toCode.2)
            (κ.liftClass κ (h := Canon.ClarkMorrisonWalker.isSquareZero _ _ _)
              (h' := Canon.ClarkMorrisonWalker.isSquareZero _ _ _)
              (u • gaussianClass χ)))).hom x = 0 →
        n • (u • formalChains GaussianInt χ) v ∈
          LinearMap.range (khovanovDifferential GaussianInt _)) ∧
      ∀ n : ℤ, n • v ∈ LinearMap.range (khovanovDifferential GaussianInt
        (X.toCode.1.toLinkDiagram X.toCode.2)) → n • x = 0 := by
  have hinj : ∀ (C : Type) [Fintype C] [DecidableEq C], Function.Injective
      (Canon.ClarkMorrisonWalker.plainHom
        (S := Canon.ClarkMorrisonWalker.DisorientedSmoothing.empty)
        (T := Canon.ClarkMorrisonWalker.DisorientedSmoothing.ofCircles C)
        GaussianInt gaussianUnitI) := fun _ _ _ => Canon.ClarkMorrisonWalker.plainHom_injective
  have hP := F.toDrawing.isPlanar
  obtain ⟨z, hz, rfl⟩ := hx
  let K := (khChains GaussianInt gaussianI).obj (recordComplex GaussianInt gaussianI X)
  let T : K ≅ drawnChains X := recordToDrawn X
  have hdeg : T.hom.f r (K.iCycles r z) ∈ Canon.ClarkMorrisonWalker.khDegree GaussianInt
      gaussianUnitI (X.toCode.1.toLinkDiagram X.toCode.2) r j :=
    ((X.toCode.1.isChainComparison_disorientedComplex X.toCode.2).map_homogeneousChains r j).le
      ⟨K.iCycles r z, hz, by rfl⟩
  obtain ⟨v, hv, hvz⟩ := (κ.map_khovanovChains hinj r j).ge hdeg
  have hd : ∀ w, (drawnChains X).d r (r + 1) (κ.chainsOfLabels r w) =
      κ.chainsOfLabels (r + 1) (khovanovDifferential GaussianInt _ w) := fun w => by
    refine Eq.trans ?_ (κ.khDifferential_chainsOfLabels hP rfl w)
    show undottedAct ((drawnComplex X).d r (r + 1)) _ = _
    rw [Canon.ClarkMorrisonWalker.disorientedComplex_d]
    rfl
  have hd' : ∀ w, (drawnChains X).d (r - 1) r (κ.chainsOfLabels (r - 1) w) =
      κ.chainsOfLabels r (khovanovDifferential GaussianInt _ w) := fun w => by
    refine Eq.trans ?_ (κ.khDifferential_chainsOfLabels hP (sub_add_cancel r 1) w)
    show undottedAct ((drawnComplex X).d (r - 1) r) _ = _
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, (sub_add_cancel r 1).symm⟩
    rw [add_sub_cancel_right, Canon.ClarkMorrisonWalker.disorientedComplex_d]
    rfl
  have hcycle : khovanovDifferential GaussianInt _ v = 0 := by
    refine κ.injOn_chainsOfLabels hinj (r := r + 1) ?_ (zero_mem _) ?_
    · exact Canon.LinkHomology.khovanovDifferential_mem_heightChains hP
        (Canon.LinkHomology.khovanovChains_le_heightChains r j hv)
    · rw [← hd, map_zero, hvz]
      exact (congr($(T.hom.comm r (r + 1)).hom (K.iCycles r z))).trans
        ((congrArg (T.hom.f (r + 1)) (d_iCycles z)).trans (map_zero _))
  have hback : T.inv.f r (κ.chainsOfLabels r v) = K.iCycles r z := by
    rw [hvz]
    exact congr($(T.hom_inv_id).f r (K.iCycles r z))
  refine ⟨v, hv, hcycle, fun χ u n h => ?_, fun n h => ?_⟩
  · rw [gaussianClass, ← Functor.map_smul, FormalComparison.liftClass_quotient_map,
      FormalComparison.lift_smul] at h
    have h₁ := (congrArg (fun Ψ => n • ((khHomologyFunctor GaussianInt gaussianI r).map Ψ).hom
      (K.homologyπ r z)) (Diagram.PD.readClass_quotient_map _).symm).trans h
    erw [homologyMap_homologyπ] at h₁
    obtain ⟨a, ha⟩ := (homologyπ_eq_zero_iff _).1 ((map_zsmul _ n _).trans h₁)
    rw [map_zsmul] at ha
    erw [iCycles_cyclesMap] at ha
    obtain ⟨w, hwmem, hw⟩ := κ.exists_chainsOfLabels_eq hinj (T.hom.f (r - 1) a)
    refine ⟨w, κ.injOn_chainsOfLabels hinj (r := r) ?_ ?_ ?_⟩
    · have h := Canon.LinkHomology.khovanovDifferential_mem_heightChains hP hwmem
      rwa [sub_add_cancel] at h
    · exact zsmul_mem (Submodule.smul_mem _ _ (Canon.LinkHomology.formalChains_mem_heightChains χ
        (Canon.LinkHomology.khovanovChains_le_heightChains r j hv))) n
    · rw [← hd', hw, map_zsmul, ← khChainsMap_lift_scalarMap_chainsOfLabels κ κ χ u r v, hvz]
      refine (congr($(T.hom.comm (r - 1) r).hom a)).trans ((congrArg (T.hom.f r) ha).trans ?_)
      refine (map_zsmul _ n _).trans (congrArg (n • ·) ?_)
      have e := khChains_readChainMap_comp_recordToDrawn (X := X) (Y := X)
        (κ.lift κ (h := Canon.ClarkMorrisonWalker.isSquareZero _ _ _)
          (h' := Canon.ClarkMorrisonWalker.isSquareZero _ _ _)
          (changeRingHom (Int.castRingHom GaussianInt) χ) ≫ scalarMap _ u)
      exact congr($(congrArg (fun φ : K ⟶ drawnChains X => φ.f r) e).hom (K.iCycles r z))
  · obtain ⟨w, hw⟩ := h
    refine (map_zsmul _ n _).symm.trans ((homologyπ_eq_zero_iff _).2 ?_)
    refine ⟨T.inv.f (r - 1) (κ.chainsOfLabels (r - 1) w), ?_⟩
    refine Eq.trans ?_ ((map_zsmul _ n z).trans (congrArg (n • ·) hback.symm)).symm
    refine Eq.trans ?_ (((congrArg (T.inv.f r) ((hd' w).trans ((congrArg _ hw).trans
      (map_zsmul _ n _)))).trans (map_zsmul _ n _)))
    exact congr($(T.inv.comm (r - 1) r).hom (κ.chainsOfLabels (r - 1) w))

variable {so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)}

open MvPolynomial (X) in
/-- **A class that the splits at all components kill up to torsion is torsion**, if no other
cycle of its bidegree is killed by the dots at all components up to torsion. -/
theorem exists_smul_eq_zero_of_pullbacks {r q : ℤ}
    {y : khovanovValue r (recordBracket X so)}
    (hy : y ∈ BarNatan.khovanovHomologyPart X Fin.instLinearOrder (so X) r q)
    (hsplit : ∀ i : Fin F.n, ∃ (Y : OrientedTangleDiagram []) (G : Knot.Frame Y.toCode)
      (S : Knot.LinkCobordism F.link G.link) (γ : SaddleGraph (Fin F.n) (Fin G.n)) (c : ℤ)
      (g₁ : ∀ s, khovanovValue s (recordBracket X so) →ₗ[ℤ] khovanovValue s (recordBracket Y so))
      (g₂ : ∀ s, khovanovValue s (recordBracket Y so) →ₗ[ℤ] khovanovValue s (recordBracket X so)),
      c ≠ 0 ∧ Knot.HasPullback comparison F G S γ ∧ γ.pullback 1 = c • MvPolynomial.X i ∧
        IsIntegralValue so F G S g₁ ∧ IsIntegralValue so G F S.reverse g₂ ∧
        ∃ n : ℤ, n ≠ 0 ∧ n • g₂ r (g₁ r y) = 0)
    (hker : ∀ v ∈ khovanovChains GaussianInt F.drawnDiagram.diagram r q,
      khovanovDifferential GaussianInt _ v = 0 →
      (∀ i : Fin F.n, ∃ n : ℤ, n ≠ 0 ∧
        n • pointDot GaussianInt F.drawnDiagram.diagram (componentPoint F.drawnDiagram i) v ∈
          LinearMap.range (khovanovDifferential GaussianInt _)) →
      ∃ n : ℤ, n ≠ 0 ∧ n • v ∈ LinearMap.range (khovanovDifferential GaussianInt _)) :
    ∃ n : ℤ, n ≠ 0 ∧ n • y = 0 := by
  set E := recordHomologyEquiv so comparison X F r
  have hx : E.symm (1 ⊗ₜ[ℤ] y) ∈ homologyPart (recordComplex GaussianInt gaussianI X)
      (fun _ p => X.toCode.1.stateShift X.toCode.2 p.1) r q := by
    obtain ⟨x, hx, e⟩ := (map_recordHomologyEquiv_homologyPart so comparison X F r q).ge
      (Submodule.tmul_mem_baseChange_of_mem (1 : GaussianInt) hy)
    rwa [← e, show E.symm (E.toLinearMap x) = x from E.symm_apply_apply x]
  obtain ⟨v, hv, hd, hχ, htor⟩ :=
    exists_cycle_of_mem_homologyPart (F := F) (comparison F.drawnDiagram) hx
  obtain ⟨n, hn, hnv⟩ := hker v hv hd fun i => by
    obtain ⟨Y, G, S, γ, c, g₁, g₂, hc, ⟨φ, φ', a, a', hφ, hφ', heq⟩, hγ, ⟨Φ, hΦ, e₁⟩,
      ⟨Ψ, hΨ, e₂⟩, n, hn, h0⟩ := hsplit i
    obtain rfl := hΦ.eq hφ
    obtain rfl := hΨ.eq hφ'
    have hcomp : (comparison F.drawnDiagram).liftClass (comparison G.drawnDiagram)
          (h := Canon.ClarkMorrisonWalker.isSquareZero _ _ _)
          (h' := Canon.ClarkMorrisonWalker.isSquareZero _ _ _) (a • gaussianClass φ) ≫
        (comparison G.drawnDiagram).liftClass (comparison F.drawnDiagram)
          (h' := Canon.ClarkMorrisonWalker.isSquareZero _ _ _) (a' • gaussianClass φ') =
        (comparison F.drawnDiagram).liftClass (comparison F.drawnDiagram)
          (h := Canon.ClarkMorrisonWalker.isSquareZero _ _ _)
          (h' := Canon.ClarkMorrisonWalker.isSquareZero _ _ _)
          ((a * a') • gaussianClass (φ ≫ φ')) := by
      rw [FormalComparison.liftClass_comp, Linear.smul_comp, Linear.comp_smul, smul_smul,
        ← Canon.VirtualTangleDiagram.gaussianClass_comp]
    have hm := hχ (φ ≫ φ') (a * a') n (E.injective (by
      refine Eq.trans ((map_zsmul _ n _).trans (congrArg (n • ·) ?_)) ((show n • ((1 : GaussianInt)
        ⊗ₜ[ℤ] g₂ r (g₁ r y)) = 0 from
          ((map_zsmul (f := ((TensorProduct.mk ℤ GaussianInt (khovanovValue r (recordBracket X so)))
            (1 : GaussianInt)).toAddMonoidHom) n (g₂ r (g₁ r y))).symm).trans
            ((congrArg _ h0).trans (map_zero _))).trans
              (map_zero E).symm)
      rw [← hcomp]
      refine (congrArg _ (read_comp_apply _ _ r _)).trans ((e₂ r _).trans ?_)
      rw [show recordHomologyEquiv so comparison Y G r _ = (g₁ r).baseChange GaussianInt
        (1 ⊗ₜ[ℤ] y) from (e₁ r _).trans (congrArg _ (E.apply_symm_apply _)),
        LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]))
    have h1 := heq 1 v hd
    rw [map_one] at h1
    rw [Canon.LinkHomology.formalChains_comp] at hm
    have hs := sub_mem hm (zsmul_mem h1 n)
    rw [← smul_sub] at hs
    erw [sub_sub_cancel, hγ] at hs
    erw [map_zsmul (componentAction GaussianInt F.drawnDiagram),
      Canon.LinkHomology.componentAction_X, LinearMap.smul_apply] at hs
    rw [Canon.LinkHomology.signedDot, LinearMap.smul_apply, smul_smul, smul_smul] at hs
    exact ⟨_, mul_ne_zero (mul_ne_zero hn hc) (by split_ifs <;> simp), hs⟩
  refine ⟨n, hn, smul_eq_zero_of_smul_tmul ?_⟩
  rw [← E.apply_symm_apply (1 ⊗ₜ[ℤ] y), ← map_zsmul, htor n hnv, map_zero]

end ClarkMorrisonWalker

end
