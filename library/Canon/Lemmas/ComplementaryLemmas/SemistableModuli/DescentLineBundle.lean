/-
The determinant line bundle on the moduli space of semistable bundles.
-/
import Canon.Lemmas.ComplementaryLemmas.SemistableModuli.DescentPower
import Canon.Lemmas.ClassicalLanglands.StackLineBundle.Restriction
import Canon.Lemmas.FurtherNotions.StackPullback
import Canon.Lemmas.FurtherProofs.BundleQuotient.AmpleGenerator

/-!
# The determinant line bundle on the moduli space of semistable bundles

The moduli space of semistable bundles of a reductive group on a curve carries a line bundle whose
inverse image on the families of bundles is inverse to the determinant of cohomology of a
representation of determinant one, if the representation is a block of one that cuts out the charts
of the moduli space. For covectors of two consecutive lengths the theory of the charts gives two
consecutive powers of this line bundle.

## Main results

* `ComplementaryLemmas.SemistableModuli.exists_determinant`: the line bundle.
-/

noncomputable section

universe u v w

open CategoryTheory MonoidalCategory Limits CartesianMonoidalCategory AlgebraicGeometry
open BundleQuotient ClassicalLanglands RightComodule StatementNotions Polynomial HopfAlgebra
open ClassicalLanglands.BunG (TwoChartTorsor Model)
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)
open AlgebraicGeometry.Scheme (LineClass)
open AlgebraicGeometry.Scheme.Modules (structureModule)

namespace ComplementaryLemmas.SemistableModuli

section Stack

variable {k : Type u} [Field k] {Y : Type w} [Category.{v} Y]
  {π : Y ⥤ Over (Spec (CommRingCat.of k))} {S : Over (Spec (CommRingCat.of k))}
  {q : ∀ y, π.obj y ⟶ S} (hq : ∀ {a b} (f : a ⟶ b), π.map f ≫ q b = q a)

/-- The inverse image on a stack of a product of line bundles on a scheme. -/
theorem nonempty_ofScheme_iso_tensor {N N' N'' : S.left.Modules} (hN : N.IsInvertible)
    (hN' : N'.IsInvertible) (hN'' : N''.IsInvertible)
    (h : LineClass.mk N'' hN'' = LineClass.mk N hN * LineClass.mk N' hN') :
    Nonempty (StackModule.ofScheme q hq N'' ≅
      (StackModule.ofScheme q hq N).tensor (StackModule.ofScheme q hq N')) := by
  obtain ⟨F, rfl, hF⟩ := StackModule.exists_ofScheme_eq hq
  have h₁ := isLineBundle_schemeModule hN
  have h₂ := isLineBundle_schemeModule hN'
  obtain ⟨i⟩ := (universalClass_eq_iff (isLineBundle_schemeModule hN'') (h₁.tensor h₂)).1 (by
    rw [universalClass_schemeModule hN'', universalClass_tensor h₁ h₂,
      universalClass_schemeModule hN, universalClass_schemeModule hN', h])
  rw [hF, hF, hF]
  exact ⟨(StackModule.pullbackFunctor F).mapIso i ≪≫
    eqToIso (StackModule.pullback_tensor _ _ F)⟩

/-- The inverse image on a stack of an inverse image on a scheme. -/
theorem nonempty_ofScheme_pullback {S' : Over (Spec (CommRingCat.of k))} (g : S ⟶ S')
    {q' : ∀ y, π.obj y ⟶ S'} (hq' : ∀ {a b} (f : a ⟶ b), π.map f ≫ q' b = q' a)
    (h : ∀ y, q y ≫ g = q' y) {N : S'.left.Modules} (hN : N.IsInvertible) :
    Nonempty (StackModule.ofScheme q' hq' N ≅
      StackModule.ofScheme q hq ((Scheme.Modules.pullback g.left).obj N)) := by
  have := hN.isQuasicoherent
  rw [StackModule.ofScheme_eq, StackModule.ofScheme_eq]
  exact ⟨FurtherNotions.StackPullback.ofQuasicoherentCompIso q hq g q' hq' h N⟩

end Stack

/-- There is a line bundle inverse to a line bundle on the stack of bundles. -/
theorem exists_isLineBundle_tensor_iso {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {X : Over (Spec (CommRingCat.of k))}
    {L : StackModule (Bun.toBase (C := X) (G := (Spec (.of H)).asOver (Spec (.of k))))}
    (hL : L.IsLineBundle) :
    ∃ G : StackModule (Bun.toBase (C := X) (G := (Spec (.of H)).asOver (Spec (.of k)))),
      G.IsLineBundle ∧ Nonempty (G.tensor L ≅
        StackModule.const _ (structureModule (Spec (CommRingCat.of k)))) := by
  have hG : hL.dual.IsLineBundle :=
    ⟨fun y ↦ Scheme.Modules.isLocallyFreeOfRank_one_dual (hL.isLocallyFree y)⟩
  have hO := StackModule.isLocallyFreeOfRank_one_structureModule (Spec (CommRingCat.of k))
  have hone := StackModule.isLineBundle_const (Bun.toBase (C := X)
    (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) hO
  refine ⟨hL.dual, hG, (StackModule.IsLineBundle.class_eq_iff (hG.tensor hL) hone).1 ?_⟩
  have h₁ : hG.class = hL.class⁻¹ := Units.ext (StackModule.mk_dual_eq hL)
  have h₂ : hone.class = 1 := Bun.constClass_eq_one hO
  rw [StackModule.IsLineBundle.class_eq_mul (hG.tensor hL) hG hL (Iso.refl _), h₁, h₂,
    inv_mul_cancel]

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}

/-- There are settings for covectors of two consecutive lengths that detect semistable bundles. -/
theorem exists_detectsSemistable_succ (C : TwoChartCover X.hom) (hH : IsReductive k H)
    {V : BlockRepresentation k H} (hV : V.IsIrreducible) : ∃ D D' : Setting C.toTwoChartCurve H,
      D.toBlockRepresentation = V ∧ D'.toBlockRepresentation = V ∧ D'.r = D.r + 1 ∧
        D.DetectsSemistable ∧ D'.DetectsSemistable := by
  have := C.infinite_point
  obtain ⟨D, rfl, -, hm, he, hr⟩ := exists_setting C.toTwoChartCurve V Set.infinite_univ
    (Module.finrank k (C.toTwoChartCurve.A ⧸
      LinearMap.range (C.toTwoChartCurve.twistedDifference (-1))) + 1)
    fun _ e ↦ (V.n * e) ^ 3 + V.n * (2 * e)
  let D' : Setting C.toTwoChartCurve H := { D with
    r := D.r + 1
    x := Infinite.natEmbedding _ ∘ Fin.val
    injective_x := (Infinite.natEmbedding _).injective.comp Fin.val_injective
    r_pos := D.r.succ_pos }
  exact ⟨D, D', rfl, rfl, rfl, D.detectsSemistable hH hV he hr,
    D'.detectsSemistable hH hV he (hr.trans (Nat.lt_succ_self _))⟩

/-- **The determinant line bundle** on the moduli space of semistable bundles: its inverse image on
the families of bundles is inverse to the determinant of cohomology of the representation `W`. -/
theorem exists_determinant (C : TwoChartCover X.hom) (hH : IsReductive k H)
    (hline : ∀ T T' : TwoChartTorsor H C.toTwoChartCurve k,
      ∃ F : TwoChartTorsor H C.toTwoChartCurve k[X],
        Nonempty (TwoChartTorsor.Hom (aeval (0 : k)) F T) ∧
          Nonempty (TwoChartTorsor.Hom (aeval (1 : k)) F T'))
    {V : BlockRepresentation k H} (hV : V.IsIrreducible) {b : ℕ} {W : FDComod.{u, u} k H}
    (e : Module.Basis (Fin (Fintype.card {i // V.block i = b})) k W)
    (he : ∀ i l, V.blockCoeff b i l = HopfAlgebra.antipode k (FDComod.coeff W e l i))
    (he' : (Matrix.of (FDComod.coeff W e)).det = 1) :
    ∃ (c : Cocone (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := H)) ⋙ Bun.toBase))
      (N : c.pt.left.Modules), IsModuliSpace c ∧ N.IsInvertible ∧
        Nonempty ((StackModule.ofScheme c.ι.app (Cocone.w c) N).tensor
          ((Bun.detCohomologyModule W (structureModule X.left)).pullback
            (ObjectProperty.ι Bun.HasSemistableAdjoint)) ≅
              StackModule.const _ (structureModule (Spec (CommRingCat.of k)))) := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  obtain ⟨T, M, hM⟩ := exists_model_hasSemistableAdjoint H C hH
  obtain ⟨D, D', hDV, hDV', hr, hD, hD'⟩ := exists_detectsSemistable_succ C hH hV
  obtain ⟨G, hG, h⟩ := exists_isLineBundle_tensor_iso (Bun.isLineBundle_normalisedDet (C := X) W
    (DetCohomology.isVectorBundle_structureModule _))
  have key (D : Setting C.toTwoChartCurve H) (hDV : D.toBlockRepresentation = V)
      (hD : D.DetectsSemistable) : ∃ (c : Cocone (ObjectProperty.ι
        (Bun.HasSemistableAdjoint (C := X) (H := H)) ⋙ Bun.toBase)) (N : c.pt.left.Modules),
        IsModuliSpace c ∧ N.IsInvertible ∧
          Nonempty (StackModule.ofScheme c.ι.app (Cocone.w c) N ≅
            (G.tensorPow D.r).pullback (ObjectProperty.ι Bun.HasSemistableAdjoint)) := by
    subst hDV
    obtain ⟨l, w, h₀⟩ := (hD.2 T M).1 hM
    exact exists_ofScheme_iso_tensorPow D hD hμ hline h₀ (hV.det_eq_one b) e he he' hG h
  obtain ⟨c, N, hc, hN, ⟨i⟩⟩ := key D hDV hD
  obtain ⟨c', N', hc', hN', ⟨i'⟩⟩ := key D' hDV' hD'
  let φ := hc.nonempty_isColimit.some.coconePointUniqueUpToIso hc'.nonempty_isColimit.some
  have hφ (y) : c.ι.app y ≫ φ.hom = c'.ι.app y :=
    IsColimit.comp_coconePointUniqueUpToIso_hom _ _ y
  have hN₁ := hN'.pullback φ.hom.left
  obtain ⟨i₁⟩ := nonempty_ofScheme_pullback (Cocone.w c) φ.hom (Cocone.w c') hφ hN'
  obtain ⟨L, hL, hLN⟩ := LineClass.mk_surjective (LineClass.mk _ hN₁ * (LineClass.mk N hN)⁻¹)
  obtain ⟨i₂⟩ := nonempty_ofScheme_iso_tensor (Cocone.w c) hL hN hN₁
    (by rw [hLN, inv_mul_cancel_right])
  let F : ObjectProperty.FullSubcategory (Bun.HasSemistableAdjoint (C := X) (H := H)) ⥤ _ :=
    ObjectProperty.ι _
  have hP := isLineBundle_ofScheme (Cocone.w c) (isLocallyFreeOfRank_one hL)
  have hQ := isLineBundle_ofScheme (Cocone.w c) (isLocallyFreeOfRank_one hN)
  have hGF := hG.pullback_coherent F
  have hpow (n : ℕ) : ((hG.tensorPow n).pullback_coherent F).class = hGF.class ^ n := by
    rw [← map_pullback_class (hG.tensorPow n), hG.class_tensorPow, map_pow, map_pullback_class]
  have h₁ : hP.class = hGF.class := by
    have h₂ := (hQ.class_eq_iff ((hG.tensorPow D.r).pullback_coherent F)).2 ⟨i⟩
    have h₃ := StackModule.IsLineBundle.class_eq_mul ((hG.tensorPow D'.r).pullback_coherent F)
      hP hQ (i'.symm ≪≫ i₁ ≪≫ i₂)
    rw [h₂, hpow, hpow, hr, pow_succ'] at h₃
    exact (mul_right_cancel h₃).symm
  obtain ⟨i₃⟩ := (hP.class_eq_iff hGF).1 h₁
  obtain ⟨i₄⟩ := nonempty_iso_detCohomologyModule
    (StackModule.isLocallyFreeOfRank_one_structureModule X.left) W e he' hG h
  refine ⟨c, L, hc, hL, ⟨StackModule.tensorIsoOfIso i₃ (Iso.refl _) ≪≫
    eqToIso (StackModule.pullback_tensor _ _ F).symm ≪≫ (StackModule.pullbackFunctor F).mapIso i₄ ≪≫
      eqToIso (StackModule.pullback_const _ F)⟩⟩

end ComplementaryLemmas.SemistableModuli
