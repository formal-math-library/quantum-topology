/-
Triangle identities on separable defects and sectors.
-/
import Canon.Lemmas.ConformalNet.Dual.DefectIsoTransport
import Canon.Lemmas.ConformalNet.Dual.FusionUnique
import Canon.Lemmas.ConformalNet.Dual.UnitFusion
import Canon.Lemmas.VonNeumann.AdjunctionSeparable
import Canon.Lemmas.VonNeumann.ConnesFusion.Relabel
import Canon.Lemmas.VonNeumann.StandardForm.Existence
import Canon.Lemmas.FieldTheoryResults.ConformalNets.PaddedDefect

/-!
# Triangle identities on separable defects and sectors

In a triangle identity of an adjunction of defects the four intermediate composites are known up
to isomorphism only. When the middle one has an isomorphic copy that is a defect on separable
spaces with a vacuum sector, the identity holds with four defects on separable spaces, six
separable sectors and a separable vacuum sector of the middle defect, the associator becoming the
identity.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsSeparableDefect`: a defect on separable spaces.
* `FieldTheoryResults.ConformalNets.SatisfiesSeparableTriangle`,
  `FieldTheoryResults.ConformalNets.SatisfiesSeparableTriangle'`: triangle identities with separable
  witnesses.

## Main results

* `FieldTheoryResults.ConformalNets.satisfiesSeparableTriangle_of_models`,
  `FieldTheoryResults.ConformalNets.satisfiesSeparableTriangle'_of_models`: such witnesses exist.
* `FieldTheoryResults.ConformalNets.exists_separable_adjoint`: the adjoint of a dualisable sector between
  separable defects is separable.
-/

open TopologicalSpace VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval (standard)

variable {A B C : Net}

/-- A defect on separable spaces. -/
structure IsSeparableDefect (D : BicolouredNet A B) : Prop where
  /-- It is a defect. -/
  isDefect : D.IsDefect
  /-- Its algebras act on separable spaces. -/
  separable : ∀ I, SeparableSpace (D.alg I).space

/-- A padded separable defect is one. -/
theorem IsSeparableDefect.padded {D : BicolouredNet A B} (h : IsSeparableDefect D) (a b : NNReal) :
    IsSeparableDefect (D.padded a b) :=
  ⟨isDefect_padded h.isDefect a b, fun I => h.separable (I.pad a b)⟩

section Sectors

variable {D E F : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C} {G₁ G₂ : BicolouredNet A C}

/-- A vacuum sector of a defect on a separable standard space is separable. -/
theorem separableSpace_of_isVacuum [SeparableSpace (D.alg standard).space] {V : Sector D D}
    (h : V.IsVacuum) : SeparableSpace V.space := by
  obtain ⟨S, U, -, -⟩ := h
  have : SeparableSpace S.space := StandardForm.separableSpace S
  have U' : S.space ≃ₗᵢ[ℂ] V.space := U
  exact U'.surjective.denseRange.separableSpace U'.continuous

/-- A dualisable sector between defects on separable standard spaces is separable. -/
theorem separableSpace_of_isDualizable [SeparableSpace (D.alg standard).space]
    [SeparableSpace (E.alg standard).space] {H : Sector D E} (h : H.IsDualizable) :
    SeparableSpace H.space := by
  obtain ⟨K, S, T, ⟨a⟩⟩ := h
  exact a.separableSpace

/-- An identity sector of a defect on a separable standard space is separable. -/
theorem separableSpace_of_isLeftIdentity [SeparableSpace (D.alg standard).space]
    {φ : BicolouredNet.Fusion (BicolouredNet.identity A) D F} {L : Sector F D}
    (h : L.IsLeftIdentity φ) : SeparableSpace L.space := by
  obtain ⟨Φ, -, H, U, l, r, hH, -⟩ := h
  have := separableSpace_of_isVacuum hH
  exact U.surjective.denseRange.separableSpace U.continuous

/-- The same for a right identity sector. -/
theorem separableSpace_of_isRightIdentity [SeparableSpace (D.alg standard).space]
    {φ : BicolouredNet.Fusion D (BicolouredNet.identity B) F} {L : Sector F D}
    (h : L.IsRightIdentity φ) : SeparableSpace L.space := by
  obtain ⟨Φ, -, H, U, l, r, hH, -⟩ := h
  have := separableSpace_of_isVacuum hH
  exact U.surjective.denseRange.separableSpace U.continuous

/-- A horizontal fusion of separable sectors over a conformal net is separable. -/
theorem separableSpace_of_isHorizontalFusion (hB : B.IsConformal) {H : Sector D E}
    {K : Sector D₂ E₂} {L : Sector G₁ G₂} {φ : BicolouredNet.Fusion D D₂ G₁}
    {ψ : BicolouredNet.Fusion E E₂ G₂} (h : Sector.IsHorizontalFusion φ ψ H K L)
    [SeparableSpace H.space] [SeparableSpace K.space] : SeparableSpace L.space := by
  obtain ⟨G, U, -⟩ := h
  have := hB.separable gluingInterval
  have : SeparableSpace G.std.space := StandardForm.separableSpace G.std
  have : SeparableSpace H.firstBimodule.space := ‹SeparableSpace H.space›
  have : SeparableSpace K.secondBimodule.space := ‹SeparableSpace K.space›
  have := G.product.separableSpace
  exact U.surjective.denseRange.separableSpace U.continuous

/-- A vertical fusion of separable sectors over a separable defect is separable. -/
theorem separableSpace_of_isVerticalFusion [SeparableSpace (E.alg standard).space]
    {H : Sector D E} {K : Sector E F} {L : Sector D F} (h : Sector.IsVerticalFusion H K L)
    [SeparableSpace H.space] [SeparableSpace K.space] : SeparableSpace L.space := by
  obtain ⟨S, R, hR⟩ := h
  have : SeparableSpace S.space := StandardForm.separableSpace S
  have : SeparableSpace H.toBimodule.space := ‹SeparableSpace H.space›
  have : SeparableSpace K.toBimodule.space := ‹SeparableSpace K.space›
  have := R.separableSpace
  obtain ⟨U, -, -⟩ := hR
  exact U.surjective.denseRange.separableSpace U.continuous

/-- **Vertical fusion is carried along isomorphisms of all three defects.** -/
theorem isVerticalFusion_congr {D' E' F' : BicolouredNet A B} {H : Sector D E} {K : Sector E F}
    {L : Sector D F} (h : Sector.IsVerticalFusion H K L) (δ : DefectIso D' D)
    (ε : DefectIso E' E) (κ : DefectIso F' F) :
    Sector.IsVerticalFusion ((H.congrUpper δ).congrLower ε) ((K.congrUpper ε).congrLower κ)
      ((L.congrUpper δ).congrLower κ) := by
  obtain ⟨S, R, U, hl, hr⟩ := h
  obtain ⟨R'⟩ := (S.pullback (ε.hom standard) (ε.bijective standard)).nonempty_relativeTensorProduct
    ((H.congrUpper δ).congrLower ε).toBimodule ((K.congrUpper ε).congrLower κ).toBimodule
  have hlow : ∀ {D E E' : BicolouredNet A B} (M : Sector D E) (α : DefectIso E' E) y,
      ((M.congrLower α).toBimodule.right y).unop = (M.toBimodule.right (α.hom _ y)).unop :=
    fun M α y => congrArg (M.lower _ BiInterval.isLower_standard_reverse)
      (α.natural standard.flip y)
  obtain ⟨e, hel, her⟩ := R'.exists_unitary_relabel R (ε.hom standard) (ε.bijective standard)
    (LinearIsometryEquiv.refl ℂ H.space) (fun n v => DFunLike.congr_fun (hlow _ ε n) v)
    (LinearIsometryEquiv.refl ℂ K.space) (fun _ _ => rfl)
  exact ⟨_, R', e.trans U,
    fun x v => (congrArg U (hel x (δ.hom standard x) (fun _ => rfl) v)).trans (hl _ (e v)),
    fun y v => (congrArg U (her y (κ.hom standard y)
      (fun w => DFunLike.congr_fun (hlow _ κ y) w) v)).trans ((hr _ (e v)).trans
        (DFunLike.congr_fun (hlow (L.congrUpper δ) κ y).symm (U (e v))))⟩

/-- **The adjoint of a dualisable sector** between defects on separable standard spaces can be
given with its separability. -/
theorem exists_separable_adjoint [SeparableSpace (D.alg standard).space]
    [SeparableSpace (E.alg standard).space] {H : Sector D E} (h : H.IsDualizable) :
    ∃ (K : Sector E D) (S : StandardForm (D.alg standard).alg)
      (T : StandardForm (E.alg standard).alg),
      SeparableSpace K.space ∧ Nonempty (Bimodule.Adjunction S T H.toBimodule K.toBimodule) := by
  obtain ⟨K, S, T, ⟨a⟩⟩ := h
  exact ⟨K, S, T, a.separableSpace', ⟨a⟩⟩

/-- A left identity sector, carried along an isomorphism of the fusion. -/
theorem isLeftIdentity_congr_fusion {F' : BicolouredNet A B}
    {φ : BicolouredNet.Fusion (BicolouredNet.identity A) D F} {L : Sector F D}
    (h : L.IsLeftIdentity φ) (κ : DefectIso F F') :
    (L.congrUpper κ.symm).IsLeftIdentity
      (φ.congr (DefectIso.refl _) (DefectIso.refl _) κ) := by
  obtain ⟨Φ, hΦ, H, U, l, r, hH, hl, hr, h₁, h₂, h₃⟩ := h
  exact ⟨Φ, hΦ, H, U, l, r, hH, hl, hr,
    fun x v => (h₁ x v).trans (congrArg (fun z => L.upper _ BiInterval.isUpper_standard z (U v))
      (κ.symm_hom_apply _ _).symm),
    fun y v => (h₂ y v).trans (congrArg (fun z => L.upper _ BiInterval.isUpper_standard z (U v))
      (κ.symm_hom_apply _ _).symm), h₃⟩

/-- A right identity sector, carried along an isomorphism of the fusion. -/
theorem isRightIdentity_congr_fusion {F' : BicolouredNet A B}
    {φ : BicolouredNet.Fusion D (BicolouredNet.identity B) F} {L : Sector F D}
    (h : L.IsRightIdentity φ) (κ : DefectIso F F') :
    (L.congrUpper κ.symm).IsRightIdentity
      (φ.congr (DefectIso.refl _) (DefectIso.refl _) κ) := by
  obtain ⟨Φ, hΦ, H, U, l, r, hH, hl, hr, h₁, h₂, h₃⟩ := h
  exact ⟨Φ, hΦ, H, U, l, r, hH, hl, hr,
    fun x v => (h₁ x v).trans (congrArg (fun z => L.upper _ BiInterval.isUpper_standard z (U v))
      (κ.symm_hom_apply _ _).symm),
    fun y v => (h₂ y v).trans (congrArg (fun z => L.upper _ BiInterval.isUpper_standard z (U v))
      (κ.symm_hom_apply _ _).symm), h₃⟩

end Sectors

variable {F : BicolouredNet A B} {G : BicolouredNet B A} {FG : BicolouredNet A A}
  {GF : BicolouredNet B B}

/-- The triangle identity on `F` with all witnesses separable: four defects on separable spaces
six separable sectors and a separable vacuum sector `J` of `Q`, with the fields of
`BicolouredNet.SatisfiesTriangle`. -/
def SatisfiesSeparableTriangle (φ : BicolouredNet.Fusion F G FG)
    (ψ : BicolouredNet.Fusion G F GF) (η : Sector (BicolouredNet.identity B) GF)
    (ε : Sector FG (BicolouredNet.identity A)) : Prop :=
  ∃ (X P Q Y : BicolouredNet A B) (a : BicolouredNet.Fusion F (BicolouredNet.identity B) X)
      (b : BicolouredNet.Fusion FG F P) (c : BicolouredNet.Fusion F GF Q)
      (d : BicolouredNet.Fusion (BicolouredNet.identity A) F Y) (α : DefectIso P Q)
      (H : Sector F F) (J : Sector Q Q) (U₁ : Sector X Q) (U₂ : Sector P Y) (V : Sector X Y)
      (l : Sector Y F) (r : Sector X F),
    (IsSeparableDefect X ∧ IsSeparableDefect P ∧ IsSeparableDefect Q ∧ IsSeparableDefect Y) ∧
      (SeparableSpace H.space ∧ SeparableSpace J.space ∧ SeparableSpace U₁.space ∧
        SeparableSpace U₂.space ∧ SeparableSpace V.space ∧ SeparableSpace l.space ∧
        SeparableSpace r.space) ∧
      BicolouredNet.IsAssociator φ b ψ c α ∧ H.IsVacuum ∧ J.IsVacuum ∧
        Sector.IsHorizontalFusion a c H η U₁ ∧ Sector.IsHorizontalFusion b d ε H U₂ ∧
          Sector.IsVerticalFusion (U₁.congrLower α) U₂ V ∧
            l.IsLeftIdentity d ∧ r.IsRightIdentity a ∧ Sector.IsVerticalFusion V l r

/-- The triangle identity on `G` with all witnesses separable, with the fields of
`BicolouredNet.SatisfiesTriangle'`. -/
def SatisfiesSeparableTriangle' (φ : BicolouredNet.Fusion F G FG)
    (ψ : BicolouredNet.Fusion G F GF) (η : Sector (BicolouredNet.identity B) GF)
    (ε : Sector FG (BicolouredNet.identity A)) : Prop :=
  ∃ (X P Q Y : BicolouredNet B A) (a : BicolouredNet.Fusion (BicolouredNet.identity B) G X)
      (b : BicolouredNet.Fusion GF G P) (c : BicolouredNet.Fusion G FG Q)
      (d : BicolouredNet.Fusion G (BicolouredNet.identity A) Y) (α : DefectIso P Q)
      (H : Sector G G) (J : Sector Q Q) (U₁ : Sector X P) (U₂ : Sector Q Y) (V : Sector X Y)
      (l : Sector X G) (r : Sector Y G),
    (IsSeparableDefect X ∧ IsSeparableDefect P ∧ IsSeparableDefect Q ∧ IsSeparableDefect Y) ∧
      (SeparableSpace H.space ∧ SeparableSpace J.space ∧ SeparableSpace U₁.space ∧
        SeparableSpace U₂.space ∧ SeparableSpace V.space ∧ SeparableSpace l.space ∧
        SeparableSpace r.space) ∧
      BicolouredNet.IsAssociator ψ b φ c α ∧ H.IsVacuum ∧ J.IsVacuum ∧
        Sector.IsHorizontalFusion a b η H U₁ ∧ Sector.IsHorizontalFusion c d H ε U₂ ∧
          Sector.IsVerticalFusion U₁ (U₂.congrUpper α) V ∧
            l.IsLeftIdentity a ∧ r.IsRightIdentity d ∧ Sector.IsVerticalFusion V r l

variable {φ : BicolouredNet.Fusion F G FG} {ψ : BicolouredNet.Fusion G F GF}
  {η : Sector (BicolouredNet.identity B) GF} {ε : Sector FG (BicolouredNet.identity A)}

/-- Separable witnesses are witnesses. -/
theorem SatisfiesSeparableTriangle.satisfiesTriangle (h : SatisfiesSeparableTriangle φ ψ η ε) :
    BicolouredNet.SatisfiesTriangle φ ψ η ε := by
  obtain ⟨X, P, Q, Y, a, b, c, d, α, H, -, U₁, U₂, V, l, r, -, -, hass, hH, -, h⟩ := h
  exact ⟨X, P, Q, Y, a, b, c, d, α, H, U₁, U₂, V, l, r, hass, hH, h⟩

/-- Separable witnesses are witnesses, for the triangle identity on `G`. -/
theorem SatisfiesSeparableTriangle'.satisfiesTriangle' (h : SatisfiesSeparableTriangle' φ ψ η ε) :
    BicolouredNet.SatisfiesTriangle' φ ψ η ε := by
  obtain ⟨X, P, Q, Y, a, b, c, d, α, H, -, U₁, U₂, V, l, r, -, -, hass, hH, -, h⟩ := h
  exact ⟨X, P, Q, Y, a, b, c, d, α, H, U₁, U₂, V, l, r, hass, hH, h⟩

/-- **Separable witnesses for the triangle identity on `F`**, when `F` is a separable defect and
every fusion of `F` with `GF` is isomorphic to a separable defect with a vacuum sector. -/
theorem satisfiesSeparableTriangle_of_models (hA : A.IsConformal) (hB : B.IsConformal)
    (hF : IsSeparableDefect F) (hη : SeparableSpace η.space) (hε : SeparableSpace ε.space)
    (hQ : ∀ {Q : BicolouredNet A B}, BicolouredNet.Fusion F GF Q →
      ∃ Q', IsSeparableDefect Q' ∧ (∃ J : Sector Q' Q', J.IsVacuum) ∧
        Nonempty (DefectIso Q Q'))
    (h : BicolouredNet.SatisfiesTriangle φ ψ η ε) : SatisfiesSeparableTriangle φ ψ η ε := by
  obtain ⟨X, P, Q, Y, a, b, c, d, (α : DefectIso P Q), H, U₁, U₂, V, l, r, hass,
    hH, h₁, h₂, hV, hl, hr, hVlr⟩ := h
  obtain ⟨Q', hQ', ⟨J, hJ⟩, ⟨π⟩⟩ := hQ c
  obtain ⟨πX, -, -⟩ := a.exists_iso hB (BicolouredNet.rightUnitFusion hB hF.isDefect ⟨H, hH⟩)
  obtain ⟨πY, -, -⟩ := d.exists_iso hA (BicolouredNet.leftUnitFusion hA hF.isDefect ⟨H, hH⟩)
  have hX' := hF.padded 0 unitGap
  have hY' := hF.padded unitGap 0
  let πP : DefectIso P Q' := α.trans π
  let ιP : DefectIso Q' P := π.symm.trans α.symm
  let ιQ : DefectIso Q' Q := ιP.trans α
  have hιP : ∀ I x, ιP.hom I (πP.hom I x) = x := fun I x =>
    (congrArg (α.symm.hom I) (π.symm_hom_apply I _)).trans (α.symm_hom_apply I x)
  have hιQ : ∀ I x, ιQ.hom I (π.hom I x) = x := fun I x =>
    (congrArg (fun z => α.hom I (α.symm.hom I z)) (π.symm_hom_apply I x)).trans
      (α.hom_symm_apply I x)
  let U₁' : Sector (F.padded 0 unitGap) Q' := (U₁.congrUpper πX.symm).congrLower ιQ
  let U₂' : Sector Q' (F.padded unitGap 0) := (U₂.congrUpper ιP).congrLower πY.symm
  let V' : Sector (F.padded 0 unitGap) (F.padded unitGap 0) :=
    (V.congrUpper πX.symm).congrLower πY.symm
  let refl := fun {A B : Net} (D : BicolouredNet A B) => DefectIso.refl D
  have h₁' : Sector.IsHorizontalFusion (a.congr (refl _) (refl _) πX)
      (c.congr (refl _) (refl _) π) H η U₁' :=
    h₁.congr (refl _) (refl _) (refl _) (refl _) (κ₁ := πX) (κ₂ := π) (κ₁' := πX.symm)
      (κ₂' := ιQ) (fun I x => πX.symm_hom_apply I x) hιQ
  have h₂' : Sector.IsHorizontalFusion (b.congr (refl _) (refl _) πP)
      (d.congr (refl _) (refl _) πY) ε H U₂' :=
    h₂.congr (refl _) (refl _) (refl _) (refl _) (κ₁ := πP) (κ₂ := πY) (κ₁' := ιP)
      (κ₂' := πY.symm) hιP fun I x => πY.symm_hom_apply I x
  have hV' : Sector.IsVerticalFusion (U₁'.congrLower (refl Q')) U₂' V' :=
    isVerticalFusion_congr hV πX.symm ιP πY.symm
  have := hF.separable standard
  have := hQ'.separable standard
  have hHs : SeparableSpace H.space := separableSpace_of_isVacuum hH
  have hU₁ : SeparableSpace U₁'.space := separableSpace_of_isHorizontalFusion hB h₁'
  have hU₂ : SeparableSpace U₂'.space := separableSpace_of_isHorizontalFusion hA h₂'
  have : SeparableSpace (U₁'.congrLower (refl Q')).space := hU₁
  refine ⟨_, Q', Q', _, a.congr (refl _) (refl _) πX, b.congr (refl _) (refl _) πP,
    c.congr (refl _) (refl _) π, d.congr (refl _) (refl _) πY, refl Q', H, J, U₁', U₂', V',
    l.congrUpper πY.symm, r.congrUpper πX.symm, ⟨hX', hQ', hQ', hY'⟩,
    ⟨hHs, separableSpace_of_isVacuum hJ, hU₁, hU₂, separableSpace_of_isVerticalFusion hV',
      separableSpace_of_isLeftIdentity (L := l) hl,
      separableSpace_of_isRightIdentity (isRightIdentity_congr_fusion hr πX)⟩, fun I => ?_, hH,
    hJ,
    h₁', h₂', hV',
    isLeftIdentity_congr_fusion hl πY, isRightIdentity_congr_fusion hr πX,
    isVerticalFusion_congr hVlr πX.symm πY.symm (refl F)⟩
  obtain ⟨e₁, e₂, e₃⟩ := hass I
  exact ⟨fun x => congrArg (π.hom I) (e₁ x), fun x => congrArg (π.hom I) (e₂ x),
    fun x => congrArg (π.hom I) (e₃ x)⟩

/-- **Separable witnesses for the triangle identity on `G`**, when `G` is a separable defect and
every fusion of `G` with `FG` is isomorphic to a separable defect with a vacuum sector. -/
theorem satisfiesSeparableTriangle'_of_models (hA : A.IsConformal) (hB : B.IsConformal)
    (hG : IsSeparableDefect G) (hη : SeparableSpace η.space) (hε : SeparableSpace ε.space)
    (hQ : ∀ {Q : BicolouredNet B A}, BicolouredNet.Fusion G FG Q →
      ∃ Q', IsSeparableDefect Q' ∧ (∃ J : Sector Q' Q', J.IsVacuum) ∧
        Nonempty (DefectIso Q Q'))
    (h : BicolouredNet.SatisfiesTriangle' φ ψ η ε) : SatisfiesSeparableTriangle' φ ψ η ε := by
  obtain ⟨X, P, Q, Y, a, b, c, d, (α : DefectIso P Q), H, U₁, U₂, V, l, r, hass,
    hH, h₁, h₂, hV, hl, hr, hVrl⟩ := h
  obtain ⟨Q', hQ', ⟨J, hJ⟩, ⟨π⟩⟩ := hQ c
  obtain ⟨πX, -, -⟩ := a.exists_iso hB (BicolouredNet.leftUnitFusion hB hG.isDefect ⟨H, hH⟩)
  obtain ⟨πY, -, -⟩ := d.exists_iso hA (BicolouredNet.rightUnitFusion hA hG.isDefect ⟨H, hH⟩)
  have hX' := hG.padded unitGap 0
  have hY' := hG.padded 0 unitGap
  let πP : DefectIso P Q' := α.trans π
  let ιP : DefectIso Q' P := π.symm.trans α.symm
  let ιQ : DefectIso Q' Q := ιP.trans α
  have hιP : ∀ I x, ιP.hom I (πP.hom I x) = x := fun I x =>
    (congrArg (α.symm.hom I) (π.symm_hom_apply I _)).trans (α.symm_hom_apply I x)
  have hιQ : ∀ I x, ιQ.hom I (π.hom I x) = x := fun I x =>
    (congrArg (fun z => α.hom I (α.symm.hom I z)) (π.symm_hom_apply I x)).trans
      (α.hom_symm_apply I x)
  let U₁' : Sector (G.padded unitGap 0) Q' := (U₁.congrUpper πX.symm).congrLower ιP
  let U₂' : Sector Q' (G.padded 0 unitGap) := (U₂.congrUpper ιQ).congrLower πY.symm
  let V' : Sector (G.padded unitGap 0) (G.padded 0 unitGap) :=
    (V.congrUpper πX.symm).congrLower πY.symm
  let refl := fun {A B : Net} (D : BicolouredNet A B) => DefectIso.refl D
  have h₁' : Sector.IsHorizontalFusion (a.congr (refl _) (refl _) πX)
      (b.congr (refl _) (refl _) πP) η H U₁' :=
    h₁.congr (refl _) (refl _) (refl _) (refl _) (κ₁ := πX) (κ₂ := πP) (κ₁' := πX.symm)
      (κ₂' := ιP) (fun I x => πX.symm_hom_apply I x) hιP
  have h₂' : Sector.IsHorizontalFusion (c.congr (refl _) (refl _) π)
      (d.congr (refl _) (refl _) πY) H ε U₂' :=
    h₂.congr (refl _) (refl _) (refl _) (refl _) (κ₁ := π) (κ₂ := πY) (κ₁' := ιQ)
      (κ₂' := πY.symm) hιQ fun I x => πY.symm_hom_apply I x
  have hV' : Sector.IsVerticalFusion U₁' (U₂'.congrUpper (refl Q')) V' :=
    isVerticalFusion_congr hV πX.symm ιP πY.symm
  have := hG.separable standard
  have := hQ'.separable standard
  have hHs : SeparableSpace H.space := separableSpace_of_isVacuum hH
  have hU₁ : SeparableSpace U₁'.space := separableSpace_of_isHorizontalFusion hB h₁'
  have hU₂ : SeparableSpace U₂'.space := separableSpace_of_isHorizontalFusion hA h₂'
  have : SeparableSpace (U₂'.congrUpper (refl Q')).space := hU₂
  refine ⟨_, Q', Q', _, a.congr (refl _) (refl _) πX, b.congr (refl _) (refl _) πP,
    c.congr (refl _) (refl _) π, d.congr (refl _) (refl _) πY, refl Q', H, J, U₁', U₂', V',
    l.congrUpper πX.symm, r.congrUpper πY.symm, ⟨hX', hQ', hQ', hY'⟩,
    ⟨hHs, separableSpace_of_isVacuum hJ, hU₁, hU₂, separableSpace_of_isVerticalFusion hV',
      separableSpace_of_isLeftIdentity (L := l) hl,
      separableSpace_of_isRightIdentity (isRightIdentity_congr_fusion hr πY)⟩, fun I => ?_, hH,
    hJ,
    h₁', h₂', hV',
    isLeftIdentity_congr_fusion hl πX, isRightIdentity_congr_fusion hr πY,
    isVerticalFusion_congr hVrl πX.symm πY.symm (refl G)⟩
  obtain ⟨e₁, e₂, e₃⟩ := hass I
  exact ⟨fun x => congrArg (π.hom I) (e₁ x), fun x => congrArg (π.hom I) (e₂ x),
    fun x => congrArg (π.hom I) (e₃ x)⟩

end FieldTheoryResults.ConformalNets
