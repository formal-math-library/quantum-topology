/-
Surfaces over the square made from collared bordisms between bordisms.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.EmbedPlane
import Canon.Bridge.Proofs.Bord2.Geometry.EmbedSquare
import Canon.Bridge.Proofs.Bord2.Geometry.EmbedTwoGerm
import Canon.Bridge.Proofs.Bord2.Geometry.Slab
import Canon.Bridge.Proofs.Bord2.Geometry.Square
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Other.Proofs.Lemmas.TQFT.Extended.SignConnected
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse

/-!
# Bordisms between bordisms as squares, for any signs

A bordism between bordisms whose faces are slabs of Moore bordisms, embedded over the square, is
the square of a 2-bordism as soon as its interior carries signs agreeing with those of the source
and of the target.

## Main definitions

* `Bridge.Bord2.IsSquareSurface`: an embedding over the square with image a normalised 2-bordism.
* `Bridge.Bord2.sideDiffeomorph`: the cylinder over an object as the side of a square.

## Main results

* `Bridge.Bord2.exists_square_surface_of_agreeOn`, `Bridge.Bord2.exists_diffeomorph_square`.
-/

open Set Filter Topology Module Function
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

open Canon BordismB Unoriented.BordismB

variable {ε' : Type} [InvolutiveNeg ε'] {P Q : BordismPoints ε'}
  {M N : Unoriented.BordismB.ClosedManifold 0}

/-- A bordism with a diffeomorphism onto a slab, standard near the ends, is embedded in the
strip. -/
theorem isStripEmbedding_slabVal {Mo : MooreBordism P Q}
    (eM : M.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ P.toSubmanifold.Space)
    (eN : N.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ Q.toSubmanifold.Space) {S : Unoriented.BordismB M N}
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Slab Mo)
    (hin : ∃ η > 0, ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < η →
      ψ (S.inCollar p) = slabInCollar Mo (p.1, eM p.2))
    (hout : ∃ η > 0, ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < η →
      ψ (S.outCollar p) = slabOutCollar Mo (p.1, eN p.2)) :
    IsStripEmbedding S (P.toSubmanifold.incl ∘ eM) (Q.toSubmanifold.incl ∘ eN)
      (slabVal ∘ ψ) := by
  obtain ⟨η₁, hη₁, h₁⟩ := hin
  obtain ⟨η₂, hη₂, h₂⟩ := hout
  have h0 : ∀ {X : Type} (p : EuclideanHalfSpace 1 × X), p.1.1 0 = 0 →
      p.1 = Manifold.halfLineMk 0 := fun p hp =>
    Manifold.halfLine_ext ((show Manifold.halfLineCoord p.1 = 0 from hp).trans
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm)
  refine ⟨isSmoothDomain_slabVal.contMDiff.comp ψ.contMDiff,
    isSmoothDomain_slabVal.injective.comp ψ.injective, fun x => ?_,
    fun x => (slabVal_mem (ψ x)).2.1, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · rw [mfderiv_comp x (isSmoothDomain_slabVal.contMDiff.mdifferentiableAt (by simp))
      (ψ.mdifferentiable (by simp) x)]
    exact (Manifold.DomainChart.injective_mfderiv_val (exists_slabChart Mo) (ψ x)).comp
      (ψ.mfderivToContinuousLinearEquiv (by simp) x).injective
  · have h : ψ x ∈ slabInCollar Mo '' {p | p.1.1 0 = 0} := by
      rw [image_slabInCollar_bottom]; exact hx
    obtain ⟨⟨t, z⟩, ht, hz⟩ := h
    refine ⟨eM.symm z, ψ.injective ?_⟩
    show ψ x = ψ (S.inCollar (Manifold.halfLineMk 0, eM.symm z))
    rw [show Manifold.halfLineMk 0 = t from (h0 (t, z) ht).symm, h₁ (t, eM.symm z) (lt_of_eq_of_lt
        ht hη₁), eM.apply_symm_apply]
    exact hz.symm
  · have h : ψ x ∈ slabOutCollar Mo '' {p | p.1.1 0 = 0} := by
      rw [image_slabOutCollar_bottom]; exact hx
    obtain ⟨⟨t, z⟩, ht, hz⟩ := h
    refine ⟨eN.symm z, ψ.injective ?_⟩
    show ψ x = ψ (S.outCollar (Manifold.halfLineMk 0, eN.symm z))
    rw [show Manifold.halfLineMk 0 = t from (h0 (t, z) ht).symm, h₂ (t, eN.symm z) (lt_of_eq_of_lt
        ht hη₂), eN.apply_symm_apply]
    exact hz.symm
  · obtain ⟨η, hη, hσ⟩ := (isCollarProfile_slab Mo).exists_eq
    refine ⟨min η (min η₁ η₂), lt_min hη (lt_min hη₁ hη₂), fun p hp => ?_, fun p hp => ?_⟩
    · show slabVal (ψ (S.inCollar p)) = _
      rw [h₁ p (hp.trans_le ((min_le_right _ _).trans (min_le_left _ _)))]
      exact Prod.ext (hσ _ (Manifold.halfLineCoord_nonneg p.1) (hp.trans_le (min_le_left _ _))) rfl
    · show slabVal (ψ (S.outCollar p)) = _
      rw [h₂ p (hp.trans_le ((min_le_right _ _).trans (min_le_right _ _)))]
      exact Prod.ext (congrArg (1 - ·) (hσ _ (Manifold.halfLineCoord_nonneg p.1)
        (hp.trans_le (min_le_left _ _)))) rfl

/-- The cylinder over an object embedded as signed points is the cylinder over these points. -/
def sideDiffeomorph (eM : M.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ P.toSubmanifold.Space) :
    (cylinder M).carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯
      (Unoriented.BordismB.cylinder (pointManifold P)).carrier :=
  (cylinderDiffeomorph M).trans (((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).prodCongr eM).trans
    (Unoriented.BordismB.cylinderDiffeomorph (pointManifold P)).symm)

/-- The place of a point of the cylinder over an object on the side of a square. -/
theorem sideVal_sideDiffeomorph (eM : M.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ P.toSubmanifold.Space)
    (c : (cylinder M).carrier) :
    sideVal P (sideDiffeomorph eM c) = stripVal (P.toSubmanifold.incl ∘ eM) c :=
  congrArg (fun p : Icc (0 : ℝ) 1 × P.toSubmanifold.Space =>
      ((p.1 : ℝ), P.toSubmanifold.incl p.2))
    ((Unoriented.BordismB.cylinderDiffeomorph (pointManifold P)).apply_symm_apply _)

/-- The identification of the cylinder over points with the side of a square is the identity. -/
theorem sideDiffeomorph_refl (X : BordismPoints ε')
    (c : (Unoriented.BordismB.cylinder (pointManifold X)).carrier) :
    sideDiffeomorph (M := pointManifold X) (P := X)
      (Diffeomorph.refl (𝓡 0) X.toSubmanifold.Space ∞) c = c :=
  (isSmoothDomain_sideVal X).injective (sideVal_sideDiffeomorph _ _)

/-- `F` embeds `W` over the square with image the square of `R`, thin collars of the faces
being read by the profile of the collars and the identifications of the faces. -/
structure IsSquareSurface {S T : Unoriented.BordismB M N}
    (W : Unoriented.BordismB.TwoBordism S T)
    (eM : M.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ P.toSubmanifold.Space)
    (eN : N.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ Q.toSubmanifold.Space) {Mo No : MooreBordism P Q}
    (ψS : S.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Slab Mo) (ψT : T.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Slab No)
    (R : Canon.TwoBordism Mo No) (F : W.carrier → SurfaceAmbient) (ε : ℝ) : Prop where
  pos : 0 < ε
  contMDiff : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, SurfaceAmbient) ∞ F
  injective : Injective F
  injective_mfderiv : ∀ x,
    Injective (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, SurfaceAmbient) F x)
  range_eq : range F = squareSet R
  apply_sourceCollar : ∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
    F (W.sourceCollar p) = (collarProfile (p.1.1 0), slabVal (ψS p.2))
  apply_targetCollar : ∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < ε →
    F (W.targetCollar p) = (1 - collarProfile (p.1.1 0), slabVal (ψT p.2))
  apply_inCollar : ∀ p : EuclideanHalfSpace 1 × (cylinder M).carrier, p.1.1 0 < ε →
    F (W.inCollar p) = swapLinear (collarProfile (p.1.1 0),
      stripVal (P.toSubmanifold.incl ∘ eM) p.2)
  apply_outCollar : ∀ p : EuclideanHalfSpace 1 × (cylinder N).carrier, p.1.1 0 < ε →
    F (W.outCollar p) = swapLinear (1 - collarProfile (p.1.1 0),
      stripVal (Q.toSubmanifold.incl ∘ eN) p.2)
  mem_square : ∀ x, ((𝓡∂ 1).prod (𝓡∂ 1)).IsInteriorPoint x →
    (F x).1 ∈ Ioo (0 : ℝ) 1 ∧ (F x).2.1 ∈ Ioo (0 : ℝ) 1

/-- The open square, as heights and times. -/
def openSquare : Set SurfaceAmbient :=
  {q | q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2.1 ∈ Ioo (0 : ℝ) 1}

/-- Near the source edge an embedded bordism is the cylinder on the source curve. -/
theorem IsSquareMap.mem_cylinder_source {Mo No : MooreBordism P Q}
    {eM : M.carrier → BordismAmbient} {eN : N.carrier → BordismAmbient}
    {S T : Unoriented.BordismB M N} {W : Unoriented.BordismB.TwoBordism S T}
    {ψS : S.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Slab Mo} {ψT : T.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Slab No}
    {F : W.carrier → SurfaceAmbient} {ε c : ℝ}
    (hs : IsSquareMap W eM eN (slabVal ∘ ψS) (slabVal ∘ ψT) F ε c) {q : SurfaceAmbient}
    (h0 : 0 ≤ q.1) (hq : q.1 < c) (hτ : q.2.1 ∈ Icc (0 : ℝ) 1) :
    q ∈ (normalise Mo).toSubmanifold.cylinder.carrier ↔ ∃ x, F x = q := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := exists_profile_eq h0 (by linarith [hs.width_le])
    obtain ⟨p, hp⟩ : ∃ p, ψS p = (⟨q.2, h.2, hτ, trivial⟩ : Slab Mo) := ψS.surjective _
    exact ⟨W.sourceCollar (t, p), by
      rw [hs.apply_sourceCollar (t, p)
          (coord_lt_of_profile_lt hs.pos t (ht ▸ hq.trans_le hs.width_le_profile)),
        ht, comp_apply, hp]
      rfl⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hs.exists_sourceCollar x hq
    rw [hs.apply_sourceCollar p hp]
    exact ⟨trivial, (slabVal_mem _).1⟩

/-- Near the target edge an embedded bordism is the cylinder on the target curve. -/
theorem IsSquareMap.mem_cylinder_target {Mo No : MooreBordism P Q}
    {eM : M.carrier → BordismAmbient} {eN : N.carrier → BordismAmbient}
    {S T : Unoriented.BordismB M N} {W : Unoriented.BordismB.TwoBordism S T}
    {ψS : S.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Slab Mo} {ψT : T.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Slab No}
    {F : W.carrier → SurfaceAmbient} {ε c : ℝ}
    (hs : IsSquareMap W eM eN (slabVal ∘ ψS) (slabVal ∘ ψT) F ε c) {q : SurfaceAmbient}
    (h1 : q.1 ≤ 1) (hq : 1 - c < q.1) (hτ : q.2.1 ∈ Icc (0 : ℝ) 1) :
    q ∈ (normalise No).toSubmanifold.cylinder.carrier ↔ ∃ x, F x = q := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := exists_profile_eq (τ := 1 - q.1) (by linarith) (by linarith [hs.width_le])
    obtain ⟨p, hp⟩ : ∃ p, ψT p = (⟨q.2, h.2, hτ, trivial⟩ : Slab No) := ψT.surjective _
    exact ⟨W.targetCollar (t, p), by
      rw [hs.apply_targetCollar (t, p) (coord_lt_of_profile_lt hs.pos t
          (ht ▸ lt_of_lt_of_le (by linarith) hs.width_le_profile)),
        ht, sub_sub_cancel, comp_apply, hp]
      rfl⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hs.exists_targetCollar x hq
    rw [hs.apply_targetCollar p hp]
    exact ⟨trivial, (slabVal_mem _).1⟩

/-- An embedded bordism between slabs, with a signed surface on its interior which agrees with
the cylinders on the source and the target, is the normalisation of a 2-bordism up to a push of
the time. -/
theorem exists_square_surface_of_agreeOn {Mo No : MooreBordism P Q}
    (eM : M.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ P.toSubmanifold.Space)
    (eN : N.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ Q.toSubmanifold.Space) {S T : Unoriented.BordismB M N}
    {W : Unoriented.BordismB.TwoBordism S T}
    (ψS : S.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Slab Mo) (ψT : T.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Slab No)
    {F : W.carrier → SurfaceAmbient} {ε c : ℝ}
    (hs : IsSquareMap W (P.toSubmanifold.incl ∘ eM) (Q.toSubmanifold.incl ∘ eN)
      (slabVal ∘ ψS) (slabVal ∘ ψT) F ε c)
    {Pm : SignedSubmanifold ε' 2 SurfaceAmbient}
    (hmemO : ∀ q ∈ openSquare, (q ∈ Pm.carrier ↔ ∃ x, F x = q))
    (hM : SignedSubmanifold.AgreeOn ({q | q.1 < c} ∩ openSquare)
      (normalise Mo).toSubmanifold.cylinder Pm)
    (hN : SignedSubmanifold.AgreeOn ({q | 1 - c < q.1} ∩ openSquare)
      (normalise No).toSubmanifold.cylinder Pm) :
    ∃ (R : Canon.TwoBordism Mo No) (Θ : SurfaceAmbient ≃ₜ SurfaceAmbient) (hΘ : ContDiff ℝ ∞ Θ)
      (hΘ' : ContDiff ℝ ∞ Θ.symm) (S₀ : SignedSubmanifold ε' 2 SurfaceAmbient) (η : ℝ),
      IsSquareSurface W eM eN ψS ψT R (Θ ∘ F) η ∧
      (normaliseSurface R).toSubmanifold = S₀.transport Θ hΘ hΘ' ∧
      SignedSubmanifold.AgreeOn openSquare S₀ Pm ∧ ∀ x, F x ∈ S₀.carrier := by
  obtain ⟨hε, hc, hc4, hcε, hF, hFemb, hFd, fs, ft, fi, fo, hI, hls, hlt, hli, hlo⟩ := id hs
  simp only [comp_apply] at fs ft
  set O : Set SurfaceAmbient := openSquare
  -- the width of the strips
  obtain ⟨aM, haM, -, hagM⟩ := exists_agreeOn_normalise_left Mo
  obtain ⟨aN, haN, -, hagN⟩ := exists_agreeOn_normalise_left No
  set w := min c (min (slabWidth Mo) (slabWidth No))
  have hw : 0 < w := lt_min hc (lt_min (slabWidth_pos Mo) (slabWidth_pos No))
  have hwc : w ≤ c := min_le_left _ _
  have hw4 : w ≤ 1 / 4 := hwc.trans hc4
  have hwM : w ≤ slabWidth Mo := (min_le_right _ _).trans (min_le_left _ _)
  have hwN : w ≤ slabWidth No := (min_le_right _ _).trans (min_le_right _ _)
  have htime : ∀ τ, 0 ≤ τ → τ < c → ∃ t : EuclideanHalfSpace 1,
      t.1 0 < ε ∧ collarProfile (t.1 0) = τ := fun τ h0 hτ => by
    obtain ⟨t, ht⟩ := exists_profile_eq h0 (by linarith)
    exact ⟨t, coord_lt_of_profile_lt hε t (ht ▸ hτ.trans_le hcε), ht⟩
  have hcyl : ∀ (L : Unoriented.BordismB.ClosedManifold 0) (v : ℝ) (_ : v ∈ Icc (0 : ℝ) 1)
      (a : L.carrier) (e : L.carrier → BordismAmbient),
      stripVal e ((cylinderDiffeomorph L).symm (⟨v, ‹_›⟩, a)) = (v, e a) := fun L v hv a e => by
    rw [stripVal, Diffeomorph.apply_symm_apply]
  set U₁ : Set SurfaceAmbient := {q | q.1 < w}
  set U₂ : Set SurfaceAmbient := {q | 1 - w < q.1}
  set U₃ : Set SurfaceAmbient := {q | q.2.1 < w}
  set U₄ : Set SurfaceAmbient := {q | 1 - w < q.2.1}
  have hU₁ : IsOpen U₁ := isOpen_lt continuous_fst continuous_const
  have hU₂ : IsOpen U₂ := isOpen_lt continuous_const continuous_fst
  have hU₃ : IsOpen U₃ := isOpen_lt (continuous_fst.comp continuous_snd) continuous_const
  have hU₄ : IsOpen U₄ := isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  have hO : IsOpen O := (isOpen_Ioo.preimage continuous_fst).inter
    (isOpen_Ioo.preimage (continuous_fst.comp continuous_snd))
  set CM := (normalise Mo).toSubmanifold.cylinder
  set CN := (normalise No).toSubmanifold.cylinder
  -- the points of the strips
  have mem₁ : ∀ q : SurfaceAmbient, 0 ≤ q.1 → q.1 < w → q.2.1 ∈ Icc (0 : ℝ) 1 →
      (q ∈ CM.carrier ↔ ∃ x, F x = q) := fun q h0 hq hτ =>
    hs.mem_cylinder_source h0 (hq.trans_le hwc) hτ
  have mem₂ : ∀ q : SurfaceAmbient, q.1 ≤ 1 → 1 - w < q.1 → q.2.1 ∈ Icc (0 : ℝ) 1 →
      (q ∈ CN.carrier ↔ ∃ x, F x = q) := fun q h1 hq hτ =>
    hs.mem_cylinder_target h1 (lt_of_le_of_lt (by linarith) hq) hτ
  have mem₃ : ∀ q : SurfaceAmbient, 0 ≤ q.2.1 → q.2.1 < w → q.1 ∈ Icc (0 : ℝ) 1 →
      (q ∈ P.sheet.carrier ↔ ∃ x, F x = q) := fun q h0 hq hs => by
    constructor
    · intro h
      obtain ⟨t, ht, htq⟩ := htime q.2.1 h0 (hq.trans_le hwc)
      obtain ⟨a, ha⟩ : ∃ a, eM a = P.toSubmanifold.point q.2.2 h.2.2 := eM.surjective _
      refine ⟨W.inCollar (t, (cylinderDiffeomorph M).symm (⟨q.1, hs⟩, a)), ?_⟩
      rw [fi _ ht, hcyl M q.1 hs a, htq, swapLinear_apply, comp_apply, ha]
      rfl
    · rintro ⟨x, rfl⟩
      obtain ⟨p, hp, rfl⟩ := hli x (hq.trans_le hwc)
      rw [fi p hp]
      exact ⟨trivial, trivial, P.toSubmanifold.incl_mem _⟩
  have mem₄ : ∀ q : SurfaceAmbient, q.2.1 ≤ 1 → 1 - w < q.2.1 → q.1 ∈ Icc (0 : ℝ) 1 →
      (q ∈ Q.sheet.carrier ↔ ∃ x, F x = q) := fun q h1 hq hs => by
    constructor
    · intro h
      obtain ⟨t, ht, htq⟩ := htime (1 - q.2.1) (by linarith) (by linarith)
      obtain ⟨a, ha⟩ : ∃ a, eN a = Q.toSubmanifold.point q.2.2 h.2.2 := eN.surjective _
      refine ⟨W.outCollar (t, (cylinderDiffeomorph N).symm (⟨q.1, hs⟩, a)), ?_⟩
      rw [fo _ ht, hcyl N q.1 hs a, htq, sub_sub_cancel, swapLinear_apply, comp_apply, ha]
      rfl
    · rintro ⟨x, rfl⟩
      obtain ⟨p, hp, rfl⟩ := hlo x (by linarith)
      rw [fo p hp]
      exact ⟨trivial, trivial, Q.toSubmanifold.incl_mem _⟩
  have h15 : SignedSubmanifold.AgreeOn (U₁ ∩ O) CM Pm :=
    hM.mono fun q hq => ⟨(show q.1 < w from hq.1).trans_le hwc, hq.2⟩
  have h25 : SignedSubmanifold.AgreeOn (U₂ ∩ O) CN Pm :=
    hN.mono fun q hq => ⟨show 1 - c < q.1 by linarith [show 1 - w < q.1 from hq.1], hq.2⟩
  -- the corners
  have hcorner : ∀ (Z : BordismPoints ε') (L : SignedSubmanifold ε' 1 (ℝ × BordismAmbient))
      (J : Set ℝ), IsOpen J → SignedSubmanifold.AgreeOn (J ×ˢ univ) L Z.toSubmanifold.cylinder →
      SignedSubmanifold.AgreeOn {q : SurfaceAmbient | q.2.1 ∈ J} L.cylinder Z.sheet :=
    fun Z L J hJ h => (h.cylinder (hJ.prod isOpen_univ)).mono fun q hq => ⟨trivial, hq, trivial⟩
  have h13 : SignedSubmanifold.AgreeOn (U₁ ∩ U₃) CM P.sheet :=
    (hcorner P _ _ isOpen_Iio (agreeOn_slab_left Mo)).mono fun q hq =>
      (show q.2.1 < w from hq.2).trans_le hwM
  have h23 : SignedSubmanifold.AgreeOn (U₂ ∩ U₃) CN P.sheet :=
    (hcorner P _ _ isOpen_Iio (agreeOn_slab_left No)).mono fun q hq =>
      (show q.2.1 < w from hq.2).trans_le hwN
  have h14 : SignedSubmanifold.AgreeOn (U₁ ∩ U₄) CM Q.sheet :=
    (hcorner Q _ _ isOpen_Ioi (agreeOn_slab_right Mo)).mono fun q hq => show 1 - slabWidth Mo <
        q.2.1 by
      linarith [show 1 - w < q.2.1 from hq.2]
  have h24 : SignedSubmanifold.AgreeOn (U₂ ∩ U₄) CN Q.sheet :=
    (hcorner Q _ _ isOpen_Ioi (agreeOn_slab_right No)).mono fun q hq => show 1 - slabWidth No <
        q.2.1 by
      linarith [show 1 - w < q.2.1 from hq.2]
  -- the signs along the sides follow from a corner
  have hside : ∀ (Z : BordismPoints ε') (U : Set SurfaceAmbient) (J : Set ℝ), IsOpen J →
      Convex ℝ J → J ⊆ Ioo 0 1 → U = {q | q.2.1 ∈ J} →
      (∀ q : SurfaceAmbient, q.2.1 ∈ J → q.1 ∈ Icc (0 : ℝ) 1 →
        (q ∈ Z.sheet.carrier ↔ ∃ x, F x = q)) →
      SignedSubmanifold.AgreeOn (U₁ ∩ {q | q.2.1 ∈ J}) CM Z.sheet →
      SignedSubmanifold.AgreeOn (U ∩ O) Z.sheet Pm := by
    rintro Z _ J hJ hJc hJI rfl hm hZ
    refine SignedSubmanifold.agreeOn_of_isPreconnected
      ((hJ.preimage (continuous_fst.comp continuous_snd)).inter hO)
      (fun q hq => (hm q hq.1 (Ioo_subset_Icc_self hq.2.1)).trans (hmemO q hq.2).symm)
      fun q hq hqZ => ?_
    refine ⟨(fun z : ℝ × ℝ => (z.1, z.2, q.2.2)) '' (Ioo 0 1 ×ˢ J), ?_, ?_, ⟨(q.1, q.2.1),
      ⟨hq.2.1, hq.1⟩, rfl⟩, ((w / 2, q.2.1, q.2.2) : SurfaceAmbient), ?_⟩
    · exact (((convex_Ioo (0 : ℝ) 1).prod hJc).isPreconnected).image _
        (by fun_prop : Continuous _).continuousOn
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨hz.2, hz.1, hJI hz.2⟩, trivial, trivial, hqZ.2.2⟩
    · have hw1 : w / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      refine ⟨⟨(w / 2, q.2.1), ⟨hw1, hq.1⟩, rfl⟩, ?_⟩
      obtain ⟨v, a, hv⟩ := Z.sheet.exists_hasSign
        (p := ((w / 2, q.2.1, q.2.2) : SurfaceAmbient)) ⟨trivial, trivial, hqZ.2.2⟩
      have hlt' : ((w / 2, q.2.1, q.2.2) : SurfaceAmbient).1 < w := show w / 2 < w by linarith
      refine ⟨v, a, hv, ((h15 _ ⟨hlt', hw1, hJI hq.1⟩).2 v a).1 ?_⟩
      exact ((hZ _ ⟨hlt', hq.1⟩).2 v a).2 hv
  have h35 : SignedSubmanifold.AgreeOn (U₃ ∩ O) P.sheet Pm :=
    (hside P _ (Ioo 0 w) isOpen_Ioo (convex_Ioo _ _) (Ioo_subset_Ioo le_rfl (by linarith)) rfl
      (fun q hq hs => mem₃ q hq.1.le hq.2 hs)
      (h13.mono fun q hq => ⟨hq.1, hq.2.2⟩)).mono fun q hq => ⟨⟨hq.2.2.1, hq.1⟩, hq.2⟩
  have h45 : SignedSubmanifold.AgreeOn (U₄ ∩ O) Q.sheet Pm :=
    (hside Q _ (Ioo (1 - w) 1) isOpen_Ioo (convex_Ioo _ _) (Ioo_subset_Ioo (by linarith) le_rfl)
      rfl (fun q hq hs => mem₄ q hq.2.le hq.1 hs)
      (h14.mono fun q hq => ⟨hq.1, hq.2.1⟩)).mono fun q hq => ⟨⟨hq.1, hq.2.2.2⟩, hq.2⟩
  -- the glued surface
  let ι := (Bool ⊕ Bool) ⊕ Unit
  let U : ι → Set SurfaceAmbient :=
    Sum.elim (Sum.elim (fun b => cond b U₁ U₂) fun b => cond b U₃ U₄) fun _ => O
  let Ms : ι → SignedSubmanifold ε' 2 SurfaceAmbient :=
    Sum.elim (Sum.elim (fun b => cond b CM CN) fun b => cond b P.sheet Q.sheet) fun _ => Pm
  have sw : ∀ {A B : Set SurfaceAmbient} {M₁ M₂ : SignedSubmanifold ε' 2 SurfaceAmbient},
      SignedSubmanifold.AgreeOn (A ∩ B) M₁ M₂ → SignedSubmanifold.AgreeOn (B ∩ A) M₂ M₁ :=
    fun h => (h.mono fun q hq => ⟨hq.2, hq.1⟩).symm
  have h12 : SignedSubmanifold.AgreeOn (U₁ ∩ U₂) CM CN := fun q hq => absurd
    (show q.1 < w from hq.1) (by linarith [show 1 - w < q.1 from hq.2])
  have h34 : SignedSubmanifold.AgreeOn (U₃ ∩ U₄) P.sheet Q.sheet := fun q hq => absurd
    (show q.2.1 < w from hq.1) (by linarith [show 1 - w < q.2.1 from hq.2])
  obtain ⟨S₀, hS₀, hS₀U⟩ := SignedSubmanifold.exists_glueFamily (U := U) (M := Ms)
    (by
      rintro (((_ | _) | (_ | _)) | _)
      exacts [hU₂, hU₁, hU₄, hU₃, hO]) (by
      rintro (((_ | _) | (_ | _)) | _) (((_ | _) | (_ | _)) | _)
      exacts [SignedSubmanifold.AgreeOn.refl _ _, sw h12, h24, h23, h25,
        h12, SignedSubmanifold.AgreeOn.refl _ _, h14, h13, h15,
        sw h24, sw h14, SignedSubmanifold.AgreeOn.refl _ _, sw h34, h45,
        sw h23, sw h13, h34, SignedSubmanifold.AgreeOn.refl _ _, h35,
        sw h25, sw h15, sw h45, sw h35, SignedSubmanifold.AgreeOn.refl _ _])
  have hA₁ : SignedSubmanifold.AgreeOn U₁ S₀ CM := hS₀ (Sum.inl (Sum.inl true))
  have hA₂ : SignedSubmanifold.AgreeOn U₂ S₀ CN := hS₀ (Sum.inl (Sum.inl false))
  have hA₃ : SignedSubmanifold.AgreeOn U₃ S₀ P.sheet := hS₀ (Sum.inl (Sum.inr true))
  have hA₄ : SignedSubmanifold.AgreeOn U₄ S₀ Q.sheet := hS₀ (Sum.inl (Sum.inr false))
  have hA₅ : SignedSubmanifold.AgreeOn O S₀ Pm := hS₀ (Sum.inr ())
  have hS₀mem : ∀ q : SurfaceAmbient, q.1 ∈ Icc (0 : ℝ) 1 → q.2.1 ∈ Icc (0 : ℝ) 1 →
      (q ∈ S₀.carrier ↔ ∃ x, F x = q) := fun q hs hτ => by
    by_cases h1 : q.1 < w
    · exact (hA₁ q h1).1.trans (mem₁ q hs.1 h1 hτ)
    by_cases h2 : 1 - w < q.1
    · exact (hA₂ q h2).1.trans (mem₂ q hs.2 h2 hτ)
    by_cases h3 : q.2.1 < w
    · exact (hA₃ q h3).1.trans (mem₃ q hτ.1 h3 hs)
    by_cases h4 : 1 - w < q.2.1
    · exact (hA₄ q h4).1.trans (mem₄ q hτ.2 h4 hs)
    have hq : q ∈ O := ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    exact (hA₅ q hq).1.trans (hmemO q hq)
  -- pushing time
  obtain ⟨θ, hθ⟩ := exists_planePush hw hw4 hw hw4
  set Θ := planeProd BordismAmbient θ
  have hΘ : ContDiff ℝ ∞ Θ := contDiff_planeProd hθ.contDiff
  have hΘ' : ContDiff ℝ ∞ Θ.symm := contDiff_planeProd_symm hθ.contDiff_symm
  set Sf := S₀.transport Θ hΘ hΘ'
  have hΘ1 : ∀ q, (Θ q).1 = q.1 := fun q => hθ.fst_eq (q.1, q.2.1)
  have hΘid : ∀ q : SurfaceAmbient, (q.1 ≤ w / 2 ∨ 1 - w / 2 ≤ q.1) ∨
      (q.2.1 ≤ w / 2 ∨ 19 / 20 ≤ q.2.1) → Θ q = q := fun q hq => by
    rw [show Θ q = ((θ (q.1, q.2.1)).1, ((θ (q.1, q.2.1)).2, q.2.2)) from planeProd_apply θ q]
    rcases hq with hq | hq
    · rw [hθ.eq_of_height (q.1, q.2.1) hq]
    · rw [hθ.eq_of_time (q.1, q.2.1) hq]
  have hΘI : ∀ q : SurfaceAmbient, ((Θ q).2.1 ∈ Icc (0 : ℝ) 1 ↔ q.2.1 ∈ Icc (0 : ℝ) 1) ∧
      ((Θ q).2.1 ∈ Ioo (0 : ℝ) 1 ↔ q.2.1 ∈ Ioo (0 : ℝ) 1) := fun q => by
    have h0 : (θ (q.1, 0)).2 = 0 := by rw [hθ.eq_of_time (q.1, 0) (Or.inl (show (0:ℝ) ≤ w / 2 by
        linarith))]
    have h1 : (θ (q.1, 1)).2 = 1 := by rw [hθ.eq_of_time (q.1, 1) (Or.inr (show (19:ℝ) / 20 ≤ 1 by
        norm_num))]
    have hm := hθ.strictMono q.1
    show ((θ (q.1, q.2.1)).2 ∈ _ ↔ _) ∧ ((θ (q.1, q.2.1)).2 ∈ _ ↔ _)
    refine ⟨⟨fun h => ⟨hm.le_iff_le.1 (h0.trans_le h.1), hm.le_iff_le.1 (h.2.trans_eq h1.symm)⟩,
      fun h => ⟨h0.symm.trans_le (hm.monotone h.1), (hm.monotone h.2).trans_eq h1⟩⟩,
      fun h => ⟨hm.lt_iff_lt.1 (h0.trans_lt h.1), hm.lt_iff_lt.1 (h.2.trans_eq h1.symm)⟩,
      fun h => ⟨h0.symm.trans_lt (hm h.1), (hm h.2).trans_eq h1⟩⟩
  have hcong : ∀ (L : SignedSubmanifold ε' 2 SurfaceAmbient) (U : Set SurfaceAmbient), IsOpen U →
      (∀ q ∈ U, Θ q = q) → SignedSubmanifold.AgreeOn U (L.transport Θ hΘ hΘ') L := by
    intro L U hU h
    have h' := SignedSubmanifold.agreeOn_transport_congr Θ hΘ hΘ' L (Homeomorph.refl _)
      contDiff_id contDiff_id hU fun q hq => show Θ.symm q = q from Θ.symm_apply_eq.2 (h q hq).symm
    exact Eq.mp (congrArg (SignedSubmanifold.AgreeOn U (L.transport Θ hΘ hΘ'))
      (L.transport_refl contDiff_id contDiff_id)) h'
  have hb1 : SignedSubmanifold.AgreeOn {q | q.1 < w / 2} Sf CM :=
    (hcong S₀ _ (isOpen_lt continuous_fst continuous_const)
      fun q hq => hΘid q (Or.inl (Or.inl (le_of_lt hq)))).trans
        (hA₁.mono fun q hq => show q.1 < w by linarith [show q.1 < w / 2 from hq])
  have hb2 : SignedSubmanifold.AgreeOn {q | 1 - w / 2 < q.1} Sf CN :=
    (hcong S₀ _ (isOpen_lt continuous_const continuous_fst)
      fun q hq => hΘid q (Or.inl (Or.inr (le_of_lt hq)))).trans
        (hA₂.mono fun q hq => show 1 - w < q.1 by linarith [show 1 - w / 2 < q.1 from hq])
  set a := min (min aM aN) (3 / 4)
  have ha : 1 / 2 < a := lt_min (lt_min haM haN) (by norm_num)
  have hsheet : ∀ Z : BordismPoints ε', Z.sheet.transport Θ hΘ hΘ' = Z.sheet := fun Z =>
    Z.toSubmanifold.transport_planeProd_sheet hθ.contDiff hθ.contDiff_symm hθ.det_pos
  have hb3 : SignedSubmanifold.AgreeOn {q | q.2.1 < a} Sf P.sheet := by
    set D : Set SurfaceAmbient := U₃ ∪ (U₁ ∩ {q | q.2.1 ∈ Iio aM}) ∪ (U₂ ∩ {q | q.2.1 ∈ Iio aN})
    have hD : SignedSubmanifold.AgreeOn D S₀ P.sheet :=
      (hA₃.union ((hA₁.mono inter_subset_left).trans
        ((hcorner P _ _ isOpen_Iio hagM).mono inter_subset_right))).union
        ((hA₂.mono inter_subset_left).trans
          ((hcorner P _ _ isOpen_Iio hagN).mono inter_subset_right))
    have h := hD.transport Θ hΘ hΘ'
    rw [hsheet P] at h
    refine h.mono fun q hq => ?_
    obtain ⟨z, rfl⟩ := Θ.surjective q
    show Θ.symm (Θ z) ∈ D
    rw [Θ.symm_apply_apply]
    by_cases h3 : z.2.1 < w
    · exact Or.inl (Or.inl h3)
    have hq' : (θ (z.1, z.2.1)).2 < a := hq
    have hmin : min z.2.1 (3 / 4) ≤ (θ (z.1, z.2.1)).2 := hθ.min_le (z.1, z.2.1) (not_lt.1 h3)
    have hza : z.2.1 < a := lt_of_not_ge fun h' => absurd hq'
      (not_lt.2 ((le_min h' (min_le_right _ _)).trans hmin))
    by_cases h1 : z.1 < w
    · exact Or.inl (Or.inr ⟨h1, hza.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩)
    by_cases h2 : 1 - w < z.1
    · exact Or.inr ⟨h2, hza.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
    exact absurd hq' (not_lt.2 ((min_le_right _ _).trans
      (hθ.le_of_le (z.1, z.2.1) (not_lt.1 h1) (not_lt.1 h2) (not_lt.1 h3))))
  set b := max (19 / 20) (1 - w)
  have hb : b < 1 := max_lt (by norm_num) (by linarith)
  have hb4 : SignedSubmanifold.AgreeOn {q | b < q.2.1} Sf Q.sheet :=
    (hcong S₀ _ (isOpen_lt continuous_const (continuous_fst.comp continuous_snd))
      fun q hq => hΘid q (Or.inr (Or.inr ((le_max_left _ _).trans (le_of_lt hq))))).trans
        (hA₄.mono fun q hq => (le_max_right _ _).trans_lt (show b < q.2.1 from hq))
  have hSmem : ∀ q, q ∈ Sf.carrier ∩ heightTime ⁻¹' (Icc 0 1 ×ˢ Icc 0 1) ↔
      q ∈ range (Θ ∘ F) := fun q => by
    obtain ⟨z, rfl⟩ := Θ.surjective q
    constructor
    · rintro ⟨h, hs, hτ⟩
      rw [SignedSubmanifold.mem_transport, Θ.symm_apply_apply] at h
      obtain ⟨x, hx⟩ := (hS₀mem z (hΘ1 z ▸ hs) ((hΘI z).1.1 hτ)).1 h
      exact ⟨x, congrArg Θ hx⟩
    · rintro ⟨x, hx⟩
      obtain rfl : F x = z := Θ.injective hx
      refine ⟨?_, show (Θ (F x)).1 ∈ Icc (0 : ℝ) 1 by rw [hΘ1]; exact (hI x).1,
        (hΘI _).1.2 (hI x).2.1⟩
      rw [SignedSubmanifold.mem_transport, Θ.symm_apply_apply]
      exact (hS₀mem _ (hI x).1 (hI x).2.1).2 ⟨x, rfl⟩
  obtain ⟨R, hR⟩ := exists_normaliseSurface_eq Sf (half_pos hw) (by linarith) ha hb hb1 hb2 hb3 hb4
    (by rw [Set.ext hSmem]; exact isCompact_range (Θ.continuous.comp hF.continuous))
  set η := min ε (min (w / 2) (1 / 20))
  have hη : 0 < η := lt_min hε (lt_min (half_pos hw) (by norm_num))
  have hwε : ∀ {t : EuclideanHalfSpace 1}, t.1 0 < η →
      t.1 0 < ε ∧ collarProfile (t.1 0) ≤ w / 2 ∧ collarProfile (t.1 0) ≤ 1 / 20 := fun {t} ht => by
    have h := (div_le_self (Manifold.halfLineCoord_nonneg t)
      (by linarith [Manifold.halfLineCoord_nonneg t,
        show Manifold.halfLineCoord t = t.1 0 from rfl]) :
      collarProfile (t.1 0) ≤ t.1 0).trans ht.le
    exact ⟨ht.trans_le (min_le_left _ _), h.trans ((min_le_right _ _).trans (min_le_left _ _)),
      h.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨R, Θ, hΘ, hΘ', S₀, η, ⟨hη, hΘ.contMDiff.comp hF,
    Θ.injective.comp hFemb.injective, fun x => ?_, ?_, fun p hp => ?_, fun p hp => ?_,
    fun p hp => ?_, fun p hp => ?_, fun x hx => ?_⟩, hR, hA₅,
    fun x => (hS₀mem _ (hI x).1 (hI x).2.1).2 ⟨x, rfl⟩⟩
  · rw [((hΘ.differentiable (by simp) (F x)).hasFDerivAt.hasMFDerivAt.comp x
      (hF.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt).mfderiv]
    intro u v huv
    refine hFd x ?_
    have hc := (hΘ'.differentiable (by simp) (Θ (F x))).hasFDerivAt.comp (F x)
      (hΘ.differentiable (by simp) (F x)).hasFDerivAt
    have hid : HasFDerivAt ((Θ.symm : SurfaceAmbient → SurfaceAmbient) ∘ Θ)
        (ContinuousLinearMap.id ℝ SurfaceAmbient) (F x) := by
      rw [Θ.symm_comp_self]
      exact hasFDerivAt_id _
    have hu := hc.unique hid
    exact (DFunLike.congr_fun hu (id (α := SurfaceAmbient)
      (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, SurfaceAmbient) F x u))).symm.trans ((congrArg
      (fderiv ℝ Θ.symm (Θ (F x))) huv).trans (DFunLike.congr_fun hu (id (α := SurfaceAmbient)
      (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, SurfaceAmbient) F x v))))
  · refine Eq.trans ?_ (show Sf.carrier ∩ heightTime ⁻¹' (Icc 0 1 ×ˢ Icc 0 1) = squareSet R from ?_)
    · exact (Set.ext hSmem).symm
    · rw [squareSet, hR]
      ext q
      exact ⟨fun h => ⟨h.1, h.2.1, h.2.2, trivial⟩, fun h => ⟨h.1, h.2.1, h.2.2.1⟩⟩
  · show Θ (F (W.sourceCollar p)) = _
    rw [fs p (hwε hp).1]
    exact hΘid _ (Or.inl (Or.inl (hwε hp).2.1))
  · show Θ (F (W.targetCollar p)) = _
    rw [ft p (hwε hp).1]
    exact hΘid _ (Or.inl (Or.inr (by linarith [(hwε hp).2.1])))
  · show Θ (F (W.inCollar p)) = _
    rw [fi p (hwε hp).1]
    exact hΘid _ (Or.inr (Or.inl (hwε hp).2.1))
  · show Θ (F (W.outCollar p)) = _
    rw [fo p (hwε hp).1]
    exact hΘid _ (Or.inr (Or.inr (show 19 / 20 ≤ 1 - collarProfile (p.1.1 0) by
      linarith [(hwε hp).2.2])))
  · show (Θ (F x)).1 ∈ _ ∧ (Θ (F x)).2.1 ∈ _
    rw [hΘ1]
    exact ⟨((hI x).2.2 hx).1, (hΘI _).2.2 ((hI x).2.2 hx).2⟩

/-- An embedding with image the square of a 2-bordism, standard on the collars, is a
diffeomorphism onto it which carries collars to collars. -/
theorem exists_diffeomorph_square {Mo No : MooreBordism P Q}
    {eM : M.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ P.toSubmanifold.Space}
    {eN : N.carrier ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ Q.toSubmanifold.Space} {S T : Unoriented.BordismB M N}
    {W : Unoriented.BordismB.TwoBordism S T} {ψS : S.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Slab Mo}
    {ψT : T.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Slab No} {R : Canon.TwoBordism Mo No}
    {F : W.carrier → SurfaceAmbient} {ε : ℝ} (hs : IsSquareSurface W eM eN ψS ψT R F ε) :
    ∃ Φ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ Square R,
      (∀ x, squareVal (Φ x) = F x) ∧ ∃ η : ℝ, 0 < η ∧
        (∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < η →
          Φ (W.sourceCollar p) = squareSourceCollar R (p.1, ψS p.2)) ∧
        (∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < η →
          Φ (W.targetCollar p) = squareTargetCollar R (p.1, ψT p.2)) ∧
        (∀ p : EuclideanHalfSpace 1 × (cylinder M).carrier, p.1.1 0 < η →
          Φ (W.inCollar p) = squareInCollar R (p.1, sideDiffeomorph eM p.2)) ∧
        ∀ p : EuclideanHalfSpace 1 × (cylinder N).carrier, p.1.1 0 < η →
          Φ (W.outCollar p) = squareOutCollar R (p.1, sideDiffeomorph eN p.2) := by
  obtain ⟨hε, hF, hFi, hFd, hrange, fs, ft, fi, fo, hFint⟩ := hs
  set ψ₀ : W.carrier → Square R := fun x => ⟨F x, hrange.le ⟨x, rfl⟩⟩
  have hψs : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) ∞ ψ₀ :=
    isSmoothDomain_squareVal.contMDiff_of_comp hF
  have hψb : Bijective ψ₀ := ⟨fun x y hxy => hFi (congrArg squareVal hxy), fun k => by
    obtain ⟨x, hx⟩ := hrange.ge (squareVal_mem k)
    exact ⟨x, isSmoothDomain_squareVal.injective hx⟩⟩
  set E := Equiv.ofBijective ψ₀ hψb
  obtain ⟨η₀, hη₀, hσ⟩ := (isCollarProfile_square R).exists_eq
  set η := min ε η₀
  have hη : 0 < η := lt_min hε hη₀
  have hφ : ∀ {t : EuclideanHalfSpace 1}, t.1 0 < η →
      t.1 0 < ε ∧ squareProfile R (Manifold.halfLineCoord t) = collarProfile (t.1 0) := fun {t} ht
          =>
    ⟨ht.trans_le (min_le_left _ _), hσ _ (Manifold.halfLineCoord_nonneg t)
      (ht.trans_le (min_le_right _ _))⟩
  have cs : ∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < η →
      ψ₀ (W.sourceCollar p) = squareSourceCollar R (p.1, ψS p.2) := fun p hp => by
    refine isSmoothDomain_squareVal.injective ?_
    show F (W.sourceCollar p) =
      (squareProfile R (Manifold.halfLineCoord p.1), slabVal (ψS p.2))
    rw [fs p (hφ hp).1, (hφ hp).2]
  have ct : ∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < η →
      ψ₀ (W.targetCollar p) = squareTargetCollar R (p.1, ψT p.2) := fun p hp => by
    refine isSmoothDomain_squareVal.injective ?_
    show F (W.targetCollar p) =
      (1 - squareProfile R (Manifold.halfLineCoord p.1), slabVal (ψT p.2))
    rw [ft p (hφ hp).1, (hφ hp).2]
  have ci : ∀ p : EuclideanHalfSpace 1 × (cylinder M).carrier, p.1.1 0 < η →
      ψ₀ (W.inCollar p) = squareInCollar R (p.1, sideDiffeomorph eM p.2) := fun p hp => by
    refine isSmoothDomain_squareVal.injective ?_
    show F (W.inCollar p) = swapLine BordismAmbient
      (squareProfile R (Manifold.halfLineCoord p.1), sideVal P (sideDiffeomorph eM p.2))
    rw [fi p (hφ hp).1, (hφ hp).2, sideVal_sideDiffeomorph]
    rfl
  have co : ∀ p : EuclideanHalfSpace 1 × (cylinder N).carrier, p.1.1 0 < η →
      ψ₀ (W.outCollar p) = squareOutCollar R (p.1, sideDiffeomorph eN p.2) := fun p hp => by
    refine isSmoothDomain_squareVal.injective ?_
    show F (W.outCollar p) = swapLine BordismAmbient (reflectLine (ℝ × BordismAmbient)
      (squareProfile R (Manifold.halfLineCoord p.1), sideVal Q (sideDiffeomorph eN p.2)))
    rw [fo p (hφ hp).1, (hφ hp).2, sideVal_sideDiffeomorph]
    rfl
  -- the inverse is smooth
  have hface : ∀ {A B : Type} [TopologicalSpace A] [ChartedSpace (EuclideanHalfSpace 1) A]
      [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 1) B]
      {f : EuclideanHalfSpace 1 × A → W.carrier} {f' : EuclideanHalfSpace 1 × B → Square R}
      (e : A ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ B),
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) ∞ f →
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) ∞ f' →
      (∀ p : EuclideanHalfSpace 1 × A, p.1.1 0 < η → ψ₀ (f p) = f' (p.1, e p.2)) →
      ∀ p : EuclideanHalfSpace 1 × A, p.1.1 0 < η →
        ContMDiffAt ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) ∞ E.symm (ψ₀ (f p)) := by
    intro A B _ _ _ _ f f' e hf hf' hc p hp
    rw [hc p hp]
    refine contMDiffAt_of_comp (hf' _) (g := fun z => f (z.1, e.symm z.2))
      ((hf.contMDiff.comp (contMDiff_fst.prodMk (e.symm.contMDiff.comp
          contMDiff_snd))).contMDiffAt) ?_
    have ho : ∀ᶠ z : EuclideanHalfSpace 1 × B in 𝓝 (p.1, e p.2), z.1.1 0 < η :=
      (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst)
        continuous_const).eventually_mem hp
    filter_upwards [ho] with z hz
    refine E.symm_apply_eq.2 ?_
    show _ = ψ₀ (f (z.1, e.symm z.2))
    rw [hc _ hz, e.apply_symm_apply]
  have hinv : ∀ x, ContMDiffAt ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) ∞ E.symm (ψ₀ x) := by
    intro x
    rcases ((𝓡∂ 1).prod (𝓡∂ 1)).isInteriorPoint_or_isBoundaryPoint x with hx | hx
    · obtain ⟨hs, hτ⟩ := hFint x hx
      have hkint : ((𝓡∂ 1).prod (𝓡∂ 1)).IsInteriorPoint (ψ₀ x) := by
        refine (((𝓡∂ 1).prod (𝓡∂ 1)).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hk => ?_
        have hk' : ψ₀ x ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary (Square R) := hk
        rw [boundary_square, image_squareSourceCollar_bottom, image_squareTargetCollar_bottom,
          image_squareInCollar_bottom, image_squareOutCollar_bottom] at hk'
        rcases hk' with (hk' | hk') | hk' | hk'
        · exact hs.1.ne' hk'
        · exact hs.2.ne hk'
        · exact hτ.1.ne' hk'
        · exact hτ.2.ne hk'
      have hinj : Injective (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) ψ₀ x) :=
        fun u v huv => hFd x (by
          have hd := mfderiv_comp x (isSmoothDomain_squareVal.contMDiff.mdifferentiableAt (by simp))
            (hψs.mdifferentiableAt (x := x) (by simp))
          exact (DFunLike.congr_fun hd u).trans ((congrArg _ huv).trans
            (DFunLike.congr_fun hd v).symm))
      have hbij : Bijective (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) ψ₀ x) := ⟨hinj,
        (LinearMap.injective_iff_surjective
          (f := (differential ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) ψ₀ x).toLinearMap)).1
            hinj⟩
      exact contMDiffAt_of_comp (Canon.isLocalDiffeomorphAt_of_bijective_mfderiv_of_interior_image
        hx hkint univ_mem hψs.contMDiffOn hbij) contMDiffAt_id
        (Eventually.of_forall fun z => E.symm_apply_apply z)
    · have hx' : x ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary W.carrier := hx
      rw [W.boundary_eq] at hx'
      rcases hx' with (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · exact hface ψS W.isLocalDiffeomorph_sourceCollar (squareSourceCollar_spec R).1 cs p
          (lt_of_eq_of_lt hp hη)
      · exact hface ψT W.isLocalDiffeomorph_targetCollar (squareTargetCollar_spec R).1 ct p
          (lt_of_eq_of_lt hp hη)
      · exact hface (sideDiffeomorph eM) W.isLocalDiffeomorph_inCollar (squareInCollar_spec R).1 ci
            p
          (lt_of_eq_of_lt hp hη)
      · exact hface (sideDiffeomorph eN) W.isLocalDiffeomorph_outCollar (squareOutCollar_spec R).1
          co p (lt_of_eq_of_lt hp hη)
  let Φ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ 1), (𝓡∂ 1).prod (𝓡∂ 1)⟯ Square R :=
    ⟨E, hψs, fun k => by
      have := hinv (E.symm k)
      rwa [show ψ₀ (E.symm k) = k from E.apply_symm_apply k] at this⟩
  exact ⟨Φ, fun x => rfl, η, hη, cs, ct, ci, co⟩

end Bridge.Bord2
