import Canon.DerivedGeometry.SchematicMap
import Canon.Lemmas.DerivedGeometry.SmoothPoints.AffineOpens
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.IdentityPoint
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.AffineLocus
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.SectionPullback
import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.SmoothPushforward

/-!
# Affine opens of the base change to a smooth affine

Let `x₀` be a smooth point of `X` and `f : V ⟶ X` separated.  An affine open of the base change
of `f` to the affine of `x₀` is smooth over `V`, and so are its basic opens.

## Main results

* `DerivedGeometry.Prestack.isSmoothPoint_affineOpen`: affine opens.
* `DerivedGeometry.Prestack.isSmoothPoint_elementOpen`: their basic opens.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat
open CategoryTheory.Limits (pullbackLeftPullbackSndIso pullbackLeftPullbackSndIso_hom_fst)

noncomputable section

namespace DerivedGeometry.Prestack

section

variable {k : Type u} [CommRing k] {X V W : Prestack k} [Quasicategory X.points]
  [Quasicategory V.points] [Quasicategory W.points]

/-- A smooth point of the base change of a map to a smooth affine is smooth over the source. -/
theorem isSmoothPoint_of_smooth_baseChange {F : V.points ⟶ X.points}
    (hF : F ≫ X.proj = V.proj) {x₀ : X.points _⦋0⦌} (hx₀ : IsSmoothPoint X x₀)
    {φ : W.points ⟶ V.points} (hφ : φ ≫ V.proj = W.proj)
    {r : W.points ⟶ altSlice (SSet.const x₀ : Δ[0] ⟶ X.points)}
    (sq : IsPullback φ r F (altSlice.forget _)) {c : W.points _⦋0⦌} (hc : IsSmoothPoint W c) :
    IsSmoothPoint V (φ.app _ c) := by
  have hφl : leftFibrations φ := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    sq.flip (altSlice.leftFibrations_forget _)
  let σc := altSlice.forget (SSet.const c : Δ[0] ⟶ W.points)
  have hσc : leftFibrations σc := altSlice.leftFibrations_forget _
  have hic := InfinityCat.HomInitial.isStronglyInitial_identity (X := W.points) c
  have hsc : IsSmoothPoint W (σc.app _ (identityPoint c)) :=
    Eq.mpr (congrArg (IsSmoothPoint W) (SSet.yonedaEquiv_const c)) hc
  have hpt : (σc ≫ φ).app _ (identityPoint c) = φ.app _ c :=
    congrArg (φ.app _) (SSet.yonedaEquiv_const c)
  refine Eq.mp (congrArg (IsSmoothPoint V) hpt)
    (isSmoothPoint_of_baseChanges (p := σc ≫ φ)
      (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hσc hφl) hic fun b ↦ ?_)
  let σb := altSlice.forget (SSet.const b : Δ[0] ⟶ V.points)
  have hb : leftFibrations σb := altSlice.leftFibrations_forget _
  have hid := InfinityCat.HomInitial.isStronglyInitial_identity (X := V.points) b
  obtain ⟨d, hd, hds⟩ := exists_smooth_pullback hx₀ (σb ≫ F)
    (by rw [Category.assoc, hF]
        exact MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hb V.2) hid
  let e := ((IsPullback.of_hasPullback σb φ).paste_vert sq).isoIsPullback _ _
    (IsPullback.of_hasPullback (σb ≫ F) (altSlice.forget _))
  let d₁ := e.inv.app _ d
  have hd₁ : IsStronglyInitial d₁ := (InfinityCat.isStronglyInitial_app_iff_of_isIso e.inv d).2 hd
  have hfd : (Limits.pullback.fst σb φ).app _ d₁ =
      (Limits.pullback.fst (σb ≫ F) (altSlice.forget _)).app _ d := by
    have h : e.inv ≫ Limits.pullback.fst σb φ =
        Limits.pullback.fst (σb ≫ F) (altSlice.forget _) :=
      IsPullback.isoIsPullback_inv_fst _ _ _ _
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) d
  let π := Limits.pullback.snd σb φ
  have hπ : leftFibrations π :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) σb φ hb
  obtain ⟨v, hv, hvs⟩ := exists_smooth_baseChange (Y := W) hσc hic hsc hπ hd₁
  let ι := pullbackLeftPullbackSndIso σb φ σc
  refine ⟨ι.hom.app _ v, (InfinityCat.isStronglyInitial_app_iff_of_isIso ι.hom v).2 hv,
    fun η ↦ ?_⟩
  have h₁ : (Limits.pullback.fst σb (σc ≫ φ)).app _ (ι.hom.app _ v) =
      (Limits.pullback.fst σb φ).app _ ((Limits.pullback.fst π σc).app _ v) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullbackLeftPullbackSndIso_hom_fst σb φ σc) (op ⦋0⦌)) v
  obtain ⟨a₁⟩ := hid.nonempty_edge ((Limits.pullback.fst σb φ).app _ d₁)
  obtain ⟨a₂⟩ := hd₁.nonempty_edge ((Limits.pullback.fst π σc).app _ v)
  obtain ⟨τ⟩ := hid.nonempty_compStruct a₁ (a₂.map (Limits.pullback.fst σb φ)) (η.ofEq rfl h₁)
  have hp₁ : animatedAlgebras.IsSmooth (((σb ≫ F) ≫ X.proj).app _ a₁.edge) :=
    hds (a₁.ofEq rfl hfd)
  rw [Category.assoc, hF] at hp₁
  have h₁' : animatedAlgebras.IsSmooth ((a₁.map σb).map V.proj).edge := hp₁
  have h₂ : animatedAlgebras.IsSmooth ((π ≫ W.proj).app _ a₂.edge) := hvs a₂
  rw [← hφ, ← Category.assoc, ← Limits.pullback.condition, Category.assoc] at h₂
  have h₃ : animatedAlgebras.IsSmooth
      (((a₂.map (Limits.pullback.fst σb φ)).map σb).map V.proj).edge := h₂
  have h₄ : animatedAlgebras.IsSmooth (((η.ofEq rfl h₁).map σb).map V.proj).edge :=
    animatedAlgebras.IsSmooth.comp ((τ.map σb).map V.proj) h₁' h₃
  exact h₄

end

variable {k : Type u} [Field k] [CharZero k] {X V : Prestack k} [Quasicategory X.points]
  [Quasicategory V.points] {f : V ⟶ X}

/-- **Affine opens of the base change are smooth points of the source.** -/
theorem isSmoothPoint_affineOpen (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hfsep : IsSeparatedMap f) {x₀ : X.points _⦋0⦌} (hx₀ : IsSmoothPoint X x₀)
    {P : Set ((pointFibreProduct (Hom.points f) x₀ : SSet.{u + 1}) _⦋0⦌)}
    (hP : IsZariskiOpen (animatedAlgebras.piZero k) (baseChangeProj f x₀) P)
    {c : (InfinityCat.fullSubcomplex
      (pointFibreProduct (Hom.points f) x₀ : SSet.{u + 1}) P : SSet.{u + 1}) _⦋0⦌}
    (hc : IsStronglyInitial c) : IsSmoothPoint V c.1.1.1 := by
  let W : Prestack k := ⟨Over.mk (baseChangeProj f x₀), leftFibrations_baseChangeProj f x₀⟩
  have := animatedAlgebras.quasicategory k
  have : Quasicategory W.points := quasicategory_of_leftFibrations W.2
  exact isSmoothPoint_of_smooth_baseChange (W := W) (Hom.points_proj f) hx₀
    (φ := (pointFibreProduct (Hom.points f) x₀).ι ≫ fst _ _) (Category.assoc _ _ _)
    (isPullback_fibreProduct (Hom.points f) _)
    (isSmoothPoint_of_isAffineOpenPoint (Y := W) hT
      (fun y ↦ let ⟨w, hw, _⟩ := (hfsep x₀).exists_initial y; ⟨w, hw⟩) ⟨P, hP, c.2, hc⟩)

/-- **Basic opens of affine opens are smooth points of the source.** -/
theorem isSmoothPoint_elementOpen (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hfsep : IsSeparatedMap f) {x₀ : X.points _⦋0⦌} (hx₀ : IsSmoothPoint X x₀)
    {P : Set ((pointFibreProduct (Hom.points f) x₀ : SSet.{u + 1}) _⦋0⦌)}
    (hopen : IsZariskiOpen (animatedAlgebras.piZero k) (baseChangeProj f x₀) P)
    (hP : ∀ a b, SSet.Edge a b → a ∈ P → b ∈ P)
    {c : DiscretePoint ((InfinityCat.fullSubcomplex
      (pointFibreProduct (Hom.points f) x₀ : SSet.{u + 1}) P).ι ≫ baseChangeProj f x₀)}
    (hc : IsStronglyInitial c.pt) {r : c.R}
    {w : (pointFibreProduct (Hom.points f) x₀ : SSet.{u + 1}) _⦋0⦌}
    {hw : w ∈ (InfinityCat.fullSubcomplex (pointFibreProduct (Hom.points f) x₀ : SSet.{u + 1})
      (elementOpen c r)).obj (op ⦋0⦌)}
    (hwi : IsStronglyInitial (X := (InfinityCat.fullSubcomplex
      (pointFibreProduct (Hom.points f) x₀ : SSet.{u + 1}) (elementOpen c r) : SSet.{u + 1}))
        ⟨w, hw⟩) :
    IsSmoothPoint V w.1.1 := by
  have := animatedAlgebras.quasicategory k
  let fW := (pointFibreProduct (Hom.points f) x₀).ι ≫ fst _ _
  let ι := (InfinityCat.fullSubcomplex (pointFibreProduct (Hom.points f) x₀ : SSet.{u + 1}) P).ι
  have hpW := leftFibrations_baseChangeProj f x₀
  have hι : leftFibrations ι := InfinityCat.leftFibrations_fullSubcomplex_ι P hP
  have hp : leftFibrations (ι ≫ fW) := MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hι
    (leftFibrations_pointFibreProduct_fst _ _)
  have hpS : leftFibrations (ι ≫ baseChangeProj f x₀) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hι hpW
  let θ : c.R ⟶ CommAlgCat.of k (Localization.Away r) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k c.R (Localization.Away r))
  have hθ : InvertsUniversally θ r := InvertsUniversally.of_isLocalization θ r
    ((show θ.hom.toRingHom.toAlgebra = (inferInstance : Algebra c.R (Localization.Away r)) from
      Algebra.algebra_ext _ _ fun _ ↦ rfl) ▸ inferInstance)
  obtain ⟨z, hz, l, hl, hlθ⟩ := DiscretePoint.exists_lift hpS c θ
  let C' : DiscretePoint (ι ≫ baseChangeProj f x₀) := ⟨z, _, hz⟩
  have hl' : InvertsUniversally (DiscretePoint.hom (y := C') l) r := hlθ.symm ▸ hθ
  have hs : IsSmoothPoint V ((ι ≫ fW).app _ z) :=
    isSmoothPoint_localisation hT hp hc (isSmoothPoint_affineOpen hT hfsep hx₀ hopen hc) l
      (DiscretePoint.isCoCartesianEdge_piZero hT (y := C') hl hθ)
      (DiscretePoint.invertsUniversally_pointMap (y := C') l hl')
  obtain ⟨hm, hzi⟩ := exists_isStronglyInitial_elementOpen hT hpW hP hc (v := C') l hl hθ
  have := quasicategory_of_leftFibrations hpW
  obtain ⟨j⟩ := hzi.nonempty_edge ⟨w, hw⟩
  exact IsSmoothPoint.of_isInvertibleEdge hs (j.map ((InfinityCat.fullSubcomplex _ _).ι ≫ fW))
    ((hzi.isInvertibleEdge hwi j).map _)

end DerivedGeometry.Prestack
