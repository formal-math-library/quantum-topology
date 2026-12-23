/-
Collared two-dimensional bordisms embedded in the square, rel their collars.
-/
import Canon.Bordism.Unoriented.Cylinder
import Canon.Bordism.Unoriented.TwoBordism
import Canon.Bridge.Proofs.Bord2.Geometry.EmbedPoints
import Canon.Bridge.Proofs.Bord2.Geometry.EmbedSlab
import Canon.Lemmas.Bordism.Unoriented.Cylinder
import Canon.Lemmas.Bordism.Unoriented.TwoCollar
import Canon.Lemmas.Bordism.Unoriented.TwoFacesNear
import Canon.Lemmas.Manifold.EmbeddingExtension
import Canon.Lemmas.Manifold.IccCurve

/-!
# Bordisms between bordisms embedded over the square

A bordism between bordisms embedded in the strip embeds in `[0, 1] × ([0, 1] × ℓ²)` so that thin
collars of its four faces are read by the profile of the collars and by the given embeddings of
the faces.

## Main definitions

* `Bridge.Bord2.stripVal e`: the map of a cylinder into the strip given by a map of its points.
* `Bridge.Bord2.IsStripEmbedding S eM eN f`: `f` embeds `S` in the strip, standard near the ends.

## Main results

* `Bridge.Bord2.exists_square_map`: the embedding.
-/

open Set Filter Topology Module Function
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

open BordismB Unoriented.BordismB

/-- The product of two immersions into normed spaces is one. -/
theorem injective_mfderiv_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {A : Type*} [TopologicalSpace A]
    [ChartedSpace H A] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {B : Type*} [TopologicalSpace B]
    [ChartedSpace H' B] {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] {f : A → V} {g : B → V'} {p : A × B}
    (hf : MDifferentiableAt I 𝓘(ℝ, V) f p.1) (hg : MDifferentiableAt J 𝓘(ℝ, V') g p.2)
    (hfi : Injective (mfderiv I 𝓘(ℝ, V) f p.1)) (hgi : Injective (mfderiv J 𝓘(ℝ, V') g p.2)) :
    Injective (mfderiv (I.prod J) 𝓘(ℝ, V × V') (fun z : A × B => (f z.1, g z.2)) p) := by
  have h1 := hf.hasMFDerivAt.comp p (hasMFDerivAt_fst (I := I) (I' := J) (M := A) (M' := B) (x :=
      p))
  have h2 := hg.hasMFDerivAt.comp p (hasMFDerivAt_snd (I := I) (I' := J) (M := A) (M' := B) (x :=
      p))
  have h12 : HasMFDerivAt (I.prod J) 𝓘(ℝ, V × V') (fun z : A × B => (f z.1, g z.2)) p
      (((mfderiv I 𝓘(ℝ, V) f p.1).comp (ContinuousLinearMap.fst ℝ E E')).prod
        ((mfderiv J 𝓘(ℝ, V') g p.2).comp (ContinuousLinearMap.snd ℝ E E'))) :=
    ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
  rw [h12.mfderiv]
  exact fun u v huv =>
    Prod.ext (hfi (congrArg Prod.fst huv)) (hgi (congrArg Prod.snd huv))

/-- The time of a collar, read by a function of nonzero speed, is an immersion of the half line. -/
theorem injective_mfderiv_profile {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hd : ∀ t, deriv f t ≠ 0)
    (t : EuclideanHalfSpace 1) :
    Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ)
      (fun z : EuclideanHalfSpace 1 => f (collarProfile (z.1 0))) t) := by
  rw [(hasMFDerivAt_time t (hf.differentiable (by simp) _).hasDerivAt).mfderiv]
  intro u v huv
  have h := mul_left_cancel₀ (mul_ne_zero (hd _) (one_div_ne_zero (pow_ne_zero 2 (by
    linarith [Manifold.halfLineCoord_nonneg t,
      show Manifold.halfLineCoord t = t.1 0 from rfl])))) huv
  exact WithLp.ofLp_injective 2 (funext fun i => by rw [Subsingleton.elim i 0]; exact h)

variable {M N : Unoriented.BordismB.ClosedManifold 0}

/-- The map of a cylinder into the strip given by a map of its points. -/
def stripVal (e : M.carrier → Canon.BordismAmbient) (c : (cylinder M).carrier) :
    ℝ × Canon.BordismAmbient :=
  (((cylinderDiffeomorph M c).1 : ℝ), e (cylinderDiffeomorph M c).2)

variable {eM : M.carrier → Canon.BordismAmbient} {eN : N.carrier → Canon.BordismAmbient}

/-- The profile of a collar is in `[0, 1 / 2)`. -/
theorem profile_mem (t : EuclideanHalfSpace 1) :
    collarProfile (t.1 0) ∈ Ico (0 : ℝ) (1 / 2) :=
  ⟨collarProfile_nonneg (Manifold.halfLineCoord_nonneg t),
    collarProfile_lt_half (Manifold.halfLineCoord_nonneg t)⟩

/-- The incoming collar of a cylinder in the strip. -/
theorem stripVal_inCollar (p : EuclideanHalfSpace 1 × M.carrier) :
    stripVal eM ((cylinder M).inCollar p) = (collarProfile (p.1.1 0), eM p.2) :=
  Prod.ext (cylinderInCollar_fst p) rfl

/-- The outgoing collar of a cylinder in the strip. -/
theorem stripVal_outCollar (p : EuclideanHalfSpace 1 × M.carrier) :
    stripVal eM ((cylinder M).outCollar p) = (1 - collarProfile (p.1.1 0), eM p.2) :=
  Prod.ext (cylinderOutCollar_fst p) rfl

/-- The map of a cylinder into the strip is injective. -/
theorem injective_stripVal (he : Injective eM) : Injective (stripVal eM) := fun _ _ h =>
  (cylinderDiffeomorph M).injective
    (Prod.ext (Subtype.ext (congrArg Prod.fst h)) (he (congrArg Prod.snd h)))

/-- The map of a cylinder into the strip is smooth. -/
theorem contMDiff_stripVal (he : ContMDiff (𝓡 0) 𝓘(ℝ, Canon.BordismAmbient) ∞ eM) :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ × Canon.BordismAmbient) ∞ (stripVal eM) :=
  ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk_space (he.comp contMDiff_snd)).comp
    (cylinderDiffeomorph M).contMDiff

/-- The map of a cylinder into the strip is an immersion. -/
theorem injective_mfderiv_stripVal (he : ContMDiff (𝓡 0) 𝓘(ℝ, Canon.BordismAmbient) ∞ eM)
    (c : (cylinder M).carrier) :
    Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ × Canon.BordismAmbient) (stripVal eM) c) := by
  set p := cylinderDiffeomorph M c with hp
  set g : Icc (0 : ℝ) 1 × M.carrier → ℝ × Canon.BordismAmbient := fun z => ((z.1 : ℝ), eM z.2)
  have hg : ContMDiff ((𝓡∂ 1).prod (𝓡 0)) 𝓘(ℝ, ℝ × Canon.BordismAmbient) ∞ g :=
    (contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk_space (he.comp contMDiff_snd)
  have hgi : Injective (mfderiv ((𝓡∂ 1).prod (𝓡 0)) 𝓘(ℝ, ℝ × Canon.BordismAmbient) g p) :=
    injective_mfderiv_pair (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := ∞) (by simp))
      (he.mdifferentiableAt (by simp)) (Manifold.injective_mfderiv_subtypeVal_Icc _)
      fun u v _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) u v
  show Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ × Canon.BordismAmbient) (g ∘ cylinderDiffeomorph M) c)
  rw [mfderiv_comp c (hg.mdifferentiableAt (by simp))
    ((cylinderDiffeomorph M).mdifferentiable (by simp) c)]
  exact hgi.comp ((cylinderDiffeomorph M).mfderivToContinuousLinearEquiv (by simp) c).injective

/-- The first coordinate of a point of a cylinder in the strip lies in `[0, 1]`, and it is `0` or
`1` only at the ends. -/
theorem stripVal_fst (c : (cylinder M).carrier) :
    (stripVal eM c).1 ∈ Icc (0 : ℝ) 1 ∧
      ((stripVal eM c).1 = 0 → ∃ a, c = (cylinder M).inCollar (Manifold.halfLineMk 0, a)) ∧
      ((stripVal eM c).1 = 1 → ∃ a, c = (cylinder M).outCollar (Manifold.halfLineMk 0, a)) := by
  refine ⟨(cylinderDiffeomorph M c).1.2,
    fun h => ⟨(cylinderDiffeomorph M c).2, (cylinderDiffeomorph M).injective ?_⟩,
    fun h => ⟨(cylinderDiffeomorph M c).2, (cylinderDiffeomorph M).injective ?_⟩⟩
  · show cylinderDiffeomorph M c = cylinderDiffeomorph M _
    rw [cylinderDiffeomorph_inCollar_zero]
    exact Prod.ext (Subtype.ext h) rfl
  · show cylinderDiffeomorph M c = cylinderDiffeomorph M _
    rw [cylinderDiffeomorph_outCollar_zero]
    exact Prod.ext (Subtype.ext h) rfl

/-- `f` embeds `S` in the strip over `[0, 1]`, with the ends over `0` and `1` and the collars read
by the standard profile near the ends. -/
structure IsStripEmbedding (S : Unoriented.BordismB M N) (eM : M.carrier → Canon.BordismAmbient)
    (eN : N.carrier → Canon.BordismAmbient) (f : S.carrier → ℝ × Canon.BordismAmbient) :
    Prop where
  contMDiff : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ × Canon.BordismAmbient) ∞ f
  injective : Injective f
  injective_mfderiv : ∀ x, Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ × Canon.BordismAmbient) f x)
  mem_Icc : ∀ x, (f x).1 ∈ Icc (0 : ℝ) 1
  eq_zero : ∀ x, (f x).1 = 0 → ∃ a, x = S.inCollar (Manifold.halfLineMk 0, a)
  eq_one : ∀ x, (f x).1 = 1 → ∃ a, x = S.outCollar (Manifold.halfLineMk 0, a)
  exists_collar : ∃ η > 0, (∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < η →
      f (S.inCollar p) = (collarProfile (p.1.1 0), eM p.2)) ∧
    ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < η →
      f (S.outCollar p) = (1 - collarProfile (p.1.1 0), eN p.2)

/-- The exchange of height and time, as a continuous linear equivalence. -/
def swapLinear : (ℝ × ℝ × Canon.BordismAmbient) ≃L[ℝ] ℝ × ℝ × Canon.BordismAmbient :=
  ((ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ Canon.BordismAmbient).symm.trans
    ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).prodCongr
      (ContinuousLinearEquiv.refl ℝ Canon.BordismAmbient))).trans
        (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ Canon.BordismAmbient)

/-- The coordinates exchanged. -/
theorem swapLinear_apply (a b : ℝ) (v : Canon.BordismAmbient) :
    swapLinear (a, b, v) = (b, a, v) :=
  rfl

variable {S T : Unoriented.BordismB M N} {fS : S.carrier → ℝ × Canon.BordismAmbient}
  {fT : T.carrier → ℝ × Canon.BordismAmbient}

/-- `F` embeds `W` over the square: collars shorter than `ε` of the four faces are read by the
profile of the collars and the given embeddings of the faces, and everything less than `c` from
an edge lies on the collar of that edge. -/
structure IsSquareMap (W : TwoBordism S T) (eM : M.carrier → Canon.BordismAmbient)
    (eN : N.carrier → Canon.BordismAmbient) (fS : S.carrier → ℝ × Canon.BordismAmbient)
    (fT : T.carrier → ℝ × Canon.BordismAmbient)
    (F : W.carrier → ℝ × ℝ × Canon.BordismAmbient) (ε c : ℝ) : Prop where
  pos : 0 < ε
  width_pos : 0 < c
  width_le : c ≤ 1 / 4
  width_le_profile : c ≤ collarProfile ε
  contMDiff : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ × Canon.BordismAmbient) ∞ F
  isClosedEmbedding : IsClosedEmbedding F
  injective_mfderiv : ∀ x,
    Injective (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ × Canon.BordismAmbient) F x)
  apply_sourceCollar : ∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε →
    F (W.sourceCollar p) = (collarProfile (p.1.1 0), fS p.2)
  apply_targetCollar : ∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < ε →
    F (W.targetCollar p) = (1 - collarProfile (p.1.1 0), fT p.2)
  apply_inCollar : ∀ p : EuclideanHalfSpace 1 × (cylinder M).carrier, p.1.1 0 < ε →
    F (W.inCollar p) = swapLinear (collarProfile (p.1.1 0), stripVal eM p.2)
  apply_outCollar : ∀ p : EuclideanHalfSpace 1 × (cylinder N).carrier, p.1.1 0 < ε →
    F (W.outCollar p) = swapLinear (1 - collarProfile (p.1.1 0), stripVal eN p.2)
  mem_square : ∀ x, (F x).1 ∈ Icc (0 : ℝ) 1 ∧ (F x).2.1 ∈ Icc (0 : ℝ) 1 ∧
    (((𝓡∂ 1).prod (𝓡∂ 1)).IsInteriorPoint x →
      (F x).1 ∈ Ioo (0 : ℝ) 1 ∧ (F x).2.1 ∈ Ioo (0 : ℝ) 1)
  exists_sourceCollar : ∀ x, (F x).1 < c → ∃ p : EuclideanHalfSpace 1 × S.carrier,
    p.1.1 0 < ε ∧ W.sourceCollar p = x
  exists_targetCollar : ∀ x, 1 - c < (F x).1 → ∃ p : EuclideanHalfSpace 1 × T.carrier,
    p.1.1 0 < ε ∧ W.targetCollar p = x
  exists_inCollar : ∀ x, (F x).2.1 < c → ∃ p : EuclideanHalfSpace 1 × (cylinder M).carrier,
    p.1.1 0 < ε ∧ W.inCollar p = x
  exists_outCollar : ∀ x, 1 - c < (F x).2.1 → ∃ p : EuclideanHalfSpace 1 × (cylinder N).carrier,
    p.1.1 0 < ε ∧ W.outCollar p = x

/-- The boundary of an embedded bordism between bordisms lies over the edges of the square. -/
theorem IsSquareMap.isInteriorPoint {W : TwoBordism S T}
    {F : W.carrier → ℝ × ℝ × Canon.BordismAmbient} {ε c : ℝ}
    (hF : IsSquareMap W eM eN fS fT F ε c) {x : W.carrier} (hs : (F x).1 ∈ Ioo (0 : ℝ) 1)
    (ht : (F x).2.1 ∈ Ioo (0 : ℝ) 1) : ((𝓡∂ 1).prod (𝓡∂ 1)).IsInteriorPoint x := by
  refine (((𝓡∂ 1).prod (𝓡∂ 1)).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun hb => ?_
  have hx' : x ∈ ((𝓡∂ 1).prod (𝓡∂ 1)).boundary W.carrier := hb
  rw [W.boundary_eq] at hx'
  rcases hx' with (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;>
    have hp' : p.1.1 0 = 0 := hp
  · rw [hF.apply_sourceCollar p (lt_of_eq_of_lt hp' hF.pos), hp', collarProfile_zero] at hs
    exact lt_irrefl _ hs.1
  · rw [hF.apply_targetCollar p (lt_of_eq_of_lt hp' hF.pos), hp', collarProfile_zero,
      sub_zero] at hs
    exact lt_irrefl _ hs.2
  · rw [hF.apply_inCollar p (lt_of_eq_of_lt hp' hF.pos), hp', collarProfile_zero] at ht
    exact lt_irrefl _ ht.1
  · rw [hF.apply_outCollar p (lt_of_eq_of_lt hp' hF.pos), hp', collarProfile_zero, sub_zero] at ht
    exact lt_irrefl _ ht.2

/-- A bordism between bordisms embedded in the strip embeds over the square, rel collars. -/
theorem exists_square_map (W : TwoBordism S T)
    (heM : ContMDiff (𝓡 0) 𝓘(ℝ, Canon.BordismAmbient) ∞ eM) (hMi : Injective eM)
    (heN : ContMDiff (𝓡 0) 𝓘(ℝ, Canon.BordismAmbient) ∞ eN) (hNi : Injective eN)
    (hS : IsStripEmbedding S eM eN fS) (hT : IsStripEmbedding T eM eN fT) :
    ∃ (F : W.carrier → ℝ × ℝ × Canon.BordismAmbient) (ε c : ℝ),
      IsSquareMap W eM eN fS fT F ε c := by
  classical
  let φ : EuclideanHalfSpace 1 → ℝ := fun t => collarProfile (t.1 0)
  have hφm : ∀ t, φ t ∈ Ico (0 : ℝ) (1 / 2) := fun t => profile_mem t
  obtain ⟨ηS, hηS, hSin, hSout⟩ := hS.exists_collar
  obtain ⟨ηT, hηT, hTin, hTout⟩ := hT.exists_collar
  obtain ⟨a₁, ha₁, hsi⟩ := W.exists_sourceCollar_inCollar
  obtain ⟨a₂, ha₂, hso⟩ := W.exists_sourceCollar_outCollar
  obtain ⟨a₃, ha₃, hti⟩ := W.exists_targetCollar_inCollar
  obtain ⟨a₄, ha₄, hto⟩ := W.exists_targetCollar_outCollar
  obtain ⟨d₁, hd₁, nsi⟩ := W.exists_of_inCollar_eq_sourceCollar
  obtain ⟨d₂, hd₂, nso⟩ := W.exists_of_outCollar_eq_sourceCollar
  obtain ⟨d₃, hd₃, nti⟩ := W.exists_of_inCollar_eq_targetCollar
  obtain ⟨d₄, hd₄, nto⟩ := W.exists_of_outCollar_eq_targetCollar
  set r := min (min ηS ηT) (min (min (min a₁ a₂) (min a₃ a₄)) (min (min d₁ d₂) (min d₃ d₄)))
    with hr
  have hr0 : 0 < r := lt_min (lt_min hηS hηT) (lt_min (lt_min (lt_min ha₁ ha₂) (lt_min ha₃ ha₄))
    (lt_min (lt_min hd₁ hd₂) (lt_min hd₃ hd₄)))
  simp only [hr] at hr0
  have hle : r ≤ ηS ∧ r ≤ ηT ∧ r ≤ a₁ ∧ r ≤ a₂ ∧ r ≤ a₃ ∧ r ≤ a₄ ∧
      r ≤ d₁ ∧ r ≤ d₂ ∧ r ≤ d₃ ∧ r ≤ d₄ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hr]
  obtain ⟨l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉, l₁₀⟩ := hle
  -- the four thin collars and their places
  let gs : EuclideanHalfSpace 1 × S.carrier → ℝ × ℝ × Canon.BordismAmbient :=
    fun p => (φ p.1, fS p.2)
  let gt : EuclideanHalfSpace 1 × T.carrier → ℝ × ℝ × Canon.BordismAmbient :=
    fun p => (1 - φ p.1, fT p.2)
  let gi : EuclideanHalfSpace 1 × (cylinder M).carrier → ℝ × ℝ × Canon.BordismAmbient :=
    fun p => swapLinear (φ p.1, stripVal eM p.2)
  let go : EuclideanHalfSpace 1 × (cylinder N).carrier → ℝ × ℝ × Canon.BordismAmbient :=
    fun p => swapLinear (1 - φ p.1, stripVal eN p.2)
  have csi : ∀ p q, p.1.1 0 < r → q.1.1 0 < r →
      (W.sourceCollar p = W.inCollar q ↔ gs p = gi q) := by
    rintro ⟨s, x⟩ ⟨t, c⟩ hs ht
    constructor
    · intro h
      obtain ⟨a, rfl, rfl⟩ := nsi s t c x (hs.trans_le l₇) (ht.trans_le l₇) h.symm
      show (φ s, fS (S.inCollar (t, a))) = swapLinear (φ t, stripVal eM ((cylinder M).inCollar (s,
          a)))
      rw [stripVal_inCollar, hSin (t, a) (ht.trans_le l₁)]
      rfl
    · intro h
      have h' : (φ s, fS x) = ((stripVal eM c).1, φ t, (stripVal eM c).2) := h
      set a := (cylinderDiffeomorph M c).2
      have hx : x = S.inCollar (t, a) :=
        hS.injective ((congrArg Prod.snd h').trans (hSin (t, a) (ht.trans_le l₁)).symm)
      have hc : c = (cylinder M).inCollar (s, a) := injective_stripVal hMi
        ((show stripVal eM c = (φ s, eM a) from Prod.ext (congrArg Prod.fst h').symm rfl).trans
          (stripVal_inCollar (eM := eM) (s, a)).symm)
      rw [hx, hc]
      exact hsi s t a (hs.trans_le l₃) (ht.trans_le l₃)
  have cso : ∀ p q, p.1.1 0 < r → q.1.1 0 < r →
      (W.sourceCollar p = W.outCollar q ↔ gs p = go q) := by
    rintro ⟨s, x⟩ ⟨t, c⟩ hs ht
    constructor
    · intro h
      obtain ⟨a, rfl, rfl⟩ := nso s t c x (hs.trans_le l₈) (ht.trans_le l₈) h.symm
      show (φ s, fS (S.outCollar (t, a))) =
        swapLinear (1 - φ t, stripVal eN ((cylinder N).inCollar (s, a)))
      rw [stripVal_inCollar, hSout (t, a) (ht.trans_le l₁)]
      rfl
    · intro h
      have h' : (φ s, fS x) = ((stripVal eN c).1, 1 - φ t, (stripVal eN c).2) := h
      set a := (cylinderDiffeomorph N c).2
      have hx : x = S.outCollar (t, a) :=
        hS.injective ((congrArg Prod.snd h').trans (hSout (t, a) (ht.trans_le l₁)).symm)
      have hc : c = (cylinder N).inCollar (s, a) := injective_stripVal hNi
        ((show stripVal eN c = (φ s, eN a) from Prod.ext (congrArg Prod.fst h').symm rfl).trans
          (stripVal_inCollar (eM := eN) (s, a)).symm)
      rw [hx, hc]
      exact hso s t a (hs.trans_le l₄) (ht.trans_le l₄)
  have cti : ∀ p q, p.1.1 0 < r → q.1.1 0 < r →
      (W.targetCollar p = W.inCollar q ↔ gt p = gi q) := by
    rintro ⟨s, x⟩ ⟨t, c⟩ hs ht
    constructor
    · intro h
      obtain ⟨a, rfl, rfl⟩ := nti s t c x (hs.trans_le l₉) (ht.trans_le l₉) h.symm
      show (1 - φ s, fT (T.inCollar (t, a))) =
        swapLinear (φ t, stripVal eM ((cylinder M).outCollar (s, a)))
      rw [stripVal_outCollar, hTin (t, a) (ht.trans_le l₂)]
      rfl
    · intro h
      have h' : (1 - φ s, fT x) = ((stripVal eM c).1, φ t, (stripVal eM c).2) := h
      set a := (cylinderDiffeomorph M c).2
      have hx : x = T.inCollar (t, a) :=
        hT.injective ((congrArg Prod.snd h').trans (hTin (t, a) (ht.trans_le l₂)).symm)
      have hc : c = (cylinder M).outCollar (s, a) := injective_stripVal hMi
        ((show stripVal eM c = (1 - φ s, eM a) from Prod.ext (congrArg Prod.fst h').symm rfl).trans
          (stripVal_outCollar (eM := eM) (s, a)).symm)
      rw [hx, hc]
      exact hti s t a (hs.trans_le l₅) (ht.trans_le l₅)
  have cto : ∀ p q, p.1.1 0 < r → q.1.1 0 < r →
      (W.targetCollar p = W.outCollar q ↔ gt p = go q) := by
    rintro ⟨s, x⟩ ⟨t, c⟩ hs ht
    constructor
    · intro h
      obtain ⟨a, rfl, rfl⟩ := nto s t c x (hs.trans_le l₁₀) (ht.trans_le l₁₀) h.symm
      show (1 - φ s, fT (T.outCollar (t, a))) =
        swapLinear (1 - φ t, stripVal eN ((cylinder N).outCollar (s, a)))
      rw [stripVal_outCollar, hTout (t, a) (ht.trans_le l₂)]
      rfl
    · intro h
      have h' : (1 - φ s, fT x) = ((stripVal eN c).1, 1 - φ t, (stripVal eN c).2) := h
      set a := (cylinderDiffeomorph N c).2
      have hx : x = T.outCollar (t, a) :=
        hT.injective ((congrArg Prod.snd h').trans (hTout (t, a) (ht.trans_le l₂)).symm)
      have hc : c = (cylinder N).outCollar (s, a) := injective_stripVal hNi
        ((show stripVal eN c = (1 - φ s, eN a) from Prod.ext (congrArg Prod.fst h').symm rfl).trans
          (stripVal_outCollar (eM := eN) (s, a)).symm)
      rw [hx, hc]
      exact hto s t a (hs.trans_le l₆) (ht.trans_le l₆)
  let Dom := (({p : EuclideanHalfSpace 1 × S.carrier // p.1.1 0 < r} ⊕
      {p : EuclideanHalfSpace 1 × T.carrier // p.1.1 0 < r}) ⊕
    ({p : EuclideanHalfSpace 1 × (cylinder M).carrier // p.1.1 0 < r} ⊕
      {p : EuclideanHalfSpace 1 × (cylinder N).carrier // p.1.1 0 < r}))
  let rep : Dom → W.carrier := Sum.elim
    (Sum.elim (fun p => W.sourceCollar p.1) fun p => W.targetCollar p.1)
    (Sum.elim (fun p => W.inCollar p.1) fun p => W.outCollar p.1)
  let val : Dom → ℝ × ℝ × Canon.BordismAmbient := Sum.elim
    (Sum.elim (fun p => gs p.1) fun p => gt p.1) (Sum.elim (fun p => gi p.1) fun p => go p.1)
  have hφ : ∀ s t : EuclideanHalfSpace 1, φ s < 1 - φ t := fun s t => by
    linarith [(hφm s).2, (hφm t).2]
  have hiff : ∀ a b, rep a = rep b ↔ val a = val b := by
    rintro ((⟨p, hp⟩ | ⟨p, hp⟩) | ⟨p, hp⟩ | ⟨p, hp⟩) ((⟨q, hq⟩ | ⟨q, hq⟩) | ⟨q, hq⟩ | ⟨q, hq⟩)
    · refine ⟨fun h => congrArg gs (W.injective_sourceCollar h),
        fun h => congrArg W.sourceCollar ?_⟩
      exact Prod.ext (profile_injective (congrArg Prod.fst h :)) (hS.injective (congrArg Prod.snd h
          :))
    · exact ⟨fun h => (disjoint_left.1 W.disjoint_range_sourceCollar_targetCollar ⟨p, h⟩ ⟨q,
          rfl⟩).elim,
        fun h => absurd (congrArg Prod.fst h :) (hφ p.1 q.1).ne⟩
    · exact csi p q hp hq
    · exact cso p q hp hq
    · exact ⟨fun h => (disjoint_left.1 W.disjoint_range_sourceCollar_targetCollar ⟨q, h.symm⟩ ⟨p,
          rfl⟩).elim,
        fun h => absurd (congrArg Prod.fst h :) (hφ q.1 p.1).ne'⟩
    · refine ⟨fun h => congrArg gt (W.injective_targetCollar h),
        fun h => congrArg W.targetCollar ?_⟩
      exact Prod.ext (profile_injective (sub_right_injective (congrArg Prod.fst h :)))
        (hT.injective (congrArg Prod.snd h :))
    · exact cti p q hp hq
    · exact cto p q hp hq
    · rw [eq_comm, eq_comm (a := val _)]
      exact csi q p hq hp
    · rw [eq_comm, eq_comm (a := val _)]
      exact cti q p hq hp
    · refine ⟨fun h => congrArg gi (W.injective_inCollar h), fun h => congrArg W.inCollar ?_⟩
      have h' := swapLinear.injective h
      exact Prod.ext (profile_injective (congrArg Prod.fst h' :))
        (injective_stripVal hMi (congrArg Prod.snd h' :))
    · exact ⟨fun h => (disjoint_left.1 W.disjoint_range_inCollar_outCollar ⟨p, h⟩ ⟨q, rfl⟩).elim,
        fun h => absurd (congrArg Prod.fst (swapLinear.injective h) :) (hφ p.1 q.1).ne⟩
    · rw [eq_comm, eq_comm (a := val _)]
      exact cso q p hq hp
    · rw [eq_comm, eq_comm (a := val _)]
      exact cto q p hq hp
    · exact ⟨fun h => (disjoint_left.1 W.disjoint_range_inCollar_outCollar ⟨q, h.symm⟩ ⟨p,
          rfl⟩).elim,
        fun h => absurd (congrArg Prod.fst (swapLinear.injective h) :) (hφ q.1 p.1).ne'⟩
    · refine ⟨fun h => congrArg go (W.injective_outCollar h), fun h => congrArg W.outCollar ?_⟩
      have h' := swapLinear.injective h
      exact Prod.ext (profile_injective (sub_right_injective (congrArg Prod.fst h' :)))
        (injective_stripVal hNi (congrArg Prod.snd h' :))
  -- the germ
  set G := extend rep val 0
  have hG : ∀ a, G (rep a) = val a :=
    (show FactorsThrough val rep from fun a b h => (hiff a b).1 h).extend_apply 0
  let thin : ∀ {X : Type}, Set (EuclideanHalfSpace 1 × X) := fun {X} => {p | p.1.1 0 < r}
  set U := range rep
  have hUeq : U = (W.sourceCollar '' thin ∪ W.targetCollar '' thin) ∪
      (W.inCollar '' thin ∪ W.outCollar '' thin) := by
    ext x
    constructor
    · rintro ⟨(⟨q, hq⟩ | ⟨q, hq⟩) | ⟨q, hq⟩ | ⟨q, hq⟩, rfl⟩
      exacts [Or.inl (Or.inl ⟨q, hq, rfl⟩), Or.inl (Or.inr ⟨q, hq, rfl⟩),
        Or.inr (Or.inl ⟨q, hq, rfl⟩), Or.inr (Or.inr ⟨q, hq, rfl⟩)]
    · rintro ((⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      exacts [⟨Sum.inl (Sum.inl ⟨q, hq⟩), rfl⟩, ⟨Sum.inl (Sum.inr ⟨q, hq⟩), rfl⟩,
        ⟨Sum.inr (Sum.inl ⟨q, hq⟩), rfl⟩, ⟨Sum.inr (Sum.inr ⟨q, hq⟩), rfl⟩]
  have hthin : ∀ {X : Type} [TopologicalSpace X],
      IsOpen (thin : Set (EuclideanHalfSpace 1 × X)) := fun {X} _ =>
    isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const
  have hU : IsOpen U := by
    rw [hUeq]
    exact ((W.isOpenEmbedding_sourceCollar.isOpenMap _ hthin).union
      (W.isOpenEmbedding_targetCollar.isOpenMap _ hthin)).union
        ((W.isOpenEmbedding_inCollar.isOpenMap _ hthin).union
          (W.isOpenEmbedding_outCollar.isOpenMap _ hthin))
  have hφs : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ φ := contMDiff_profile
  have hφs' : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ fun t => 1 - φ t := contMDiff_const.sub hφs
  have hφi : ∀ t, Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ) φ t) :=
    injective_mfderiv_profile (f := id) contDiff_id (by simp)
  have hφi' : ∀ t, Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun t => 1 - φ t) t) :=
    injective_mfderiv_profile (f := fun t => 1 - t) (by fun_prop) (by simp)
  have hswap : ∀ {h : EuclideanHalfSpace 1 → ℝ} (_ : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ h)
      (_ : ∀ t, Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ) h t)) {L : Unoriented.BordismB.ClosedManifold 0}
      {e : L.carrier → Canon.BordismAmbient} (_ : ContMDiff (𝓡 0) 𝓘(ℝ, Canon.BordismAmbient) ∞ e)
      (p : EuclideanHalfSpace 1 × (cylinder L).carrier),
      ContMDiffAt ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ × Canon.BordismAmbient) ∞
        (fun q : EuclideanHalfSpace 1 × (cylinder L).carrier => swapLinear (h q.1, stripVal e q.2))
            p ∧
      Injective (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ × Canon.BordismAmbient)
        (fun q : EuclideanHalfSpace 1 × (cylinder L).carrier => swapLinear (h q.1, stripVal e q.2))
            p) := by
    intro h hh hhi L e he p
    have hg : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ × Canon.BordismAmbient) ∞
        fun q : EuclideanHalfSpace 1 × (cylinder L).carrier => (h q.1, stripVal e q.2) :=
      (hh.comp contMDiff_fst).prodMk_space ((contMDiff_stripVal he).comp contMDiff_snd)
    refine ⟨(swapLinear.toContinuousLinearMap.contMDiff.comp hg).contMDiffAt, ?_⟩
    rw [show (fun q : EuclideanHalfSpace 1 × (cylinder L).carrier =>
        swapLinear (h q.1, stripVal e q.2)) = ⇑swapLinear.toContinuousLinearMap ∘
          fun q : EuclideanHalfSpace 1 × (cylinder L).carrier => (h q.1, stripVal e q.2) from rfl,
      ((swapLinear.toContinuousLinearMap.hasMFDerivAt).comp p
      (hg.mdifferentiableAt (x := p) (by simp)).hasMFDerivAt).mfderiv]
    exact swapLinear.injective.comp (injective_mfderiv_pair (hh.mdifferentiableAt (by simp))
      ((contMDiff_stripVal he).mdifferentiableAt (by simp)) (hhi _)
      (injective_mfderiv_stripVal he _))
  have hGU : ∀ x ∈ U, ContMDiffAt ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ × Canon.BordismAmbient) ∞ G x ∧
      Injective (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ × Canon.BordismAmbient) G x) := by
    rintro _ ⟨(⟨p, hp⟩ | ⟨p, hp⟩) | ⟨p, hp⟩ | ⟨p, hp⟩, rfl⟩
    · obtain ⟨h1, h2⟩ := contMDiffAt_and_injective_of_comp (W.isLocalDiffeomorph_sourceCollar p)
        (G := G) (g := gs) (((hφs.comp contMDiff_fst).prodMk_space
          (hS.contMDiff.comp contMDiff_snd)).contMDiffAt)
        ((hthin.eventually_mem hp).mono fun q hq => hG (Sum.inl (Sum.inl ⟨q, hq⟩)))
      exact ⟨h1, h2 (injective_mfderiv_pair (hφs.mdifferentiableAt (by simp))
        (hS.contMDiff.mdifferentiableAt (by simp)) (hφi _) (hS.injective_mfderiv _))⟩
    · obtain ⟨h1, h2⟩ := contMDiffAt_and_injective_of_comp (W.isLocalDiffeomorph_targetCollar p)
        (G := G) (g := gt) (((hφs'.comp contMDiff_fst).prodMk_space
          (hT.contMDiff.comp contMDiff_snd)).contMDiffAt)
        ((hthin.eventually_mem hp).mono fun q hq => hG (Sum.inl (Sum.inr ⟨q, hq⟩)))
      exact ⟨h1, h2 (injective_mfderiv_pair (hφs'.mdifferentiableAt (by simp))
        (hT.contMDiff.mdifferentiableAt (by simp)) (hφi' _) (hT.injective_mfderiv _))⟩
    · obtain ⟨h1, h2⟩ := contMDiffAt_and_injective_of_comp (W.isLocalDiffeomorph_inCollar p)
        (G := G) (g := gi) (hswap hφs hφi heM p).1
        ((hthin.eventually_mem hp).mono fun q hq => hG (Sum.inr (Sum.inl ⟨q, hq⟩)))
      exact ⟨h1, h2 (hswap hφs hφi heM p).2⟩
    · obtain ⟨h1, h2⟩ := contMDiffAt_and_injective_of_comp (W.isLocalDiffeomorph_outCollar p)
        (G := G) (g := go) (hswap hφs' hφi' heN p).1
        ((hthin.eventually_mem hp).mono fun q hq => hG (Sum.inr (Sum.inr ⟨q, hq⟩)))
      exact ⟨h1, h2 (hswap hφs' hφi' heN p).2⟩
  set B := ((𝓡∂ 1).prod (𝓡∂ 1)).boundary W.carrier
  have hb0 : ∀ t : EuclideanHalfSpace 1, φ t = 0 → t = Manifold.halfLineMk 0 := fun t ht =>
    profile_injective (ht.trans (by
      rw [show (Manifold.halfLineMk 0).1 0 = (0 : ℝ) from
        Manifold.halfLineCoord_mk_of_nonneg le_rfl, collarProfile_zero]))
  have h00 : (Manifold.halfLineMk 0).1 0 = (0 : ℝ) := Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have hlt : (Manifold.halfLineMk 0).1 0 < r := h00.trans_lt hr0
  have hBs : ∀ x, W.sourceCollar (Manifold.halfLineMk 0, x) ∈ B := fun x => by
    rw [show B = _ from W.boundary_eq]; exact Or.inl (Or.inl ⟨_, h00, rfl⟩)
  have hBt : ∀ x, W.targetCollar (Manifold.halfLineMk 0, x) ∈ B := fun x => by
    rw [show B = _ from W.boundary_eq]; exact Or.inl (Or.inr ⟨_, h00, rfl⟩)
  have hBi : ∀ x, W.inCollar (Manifold.halfLineMk 0, x) ∈ B := fun x => by
    rw [show B = _ from W.boundary_eq]; exact Or.inr (Or.inl ⟨_, h00, rfl⟩)
  have hBo : ∀ x, W.outCollar (Manifold.halfLineMk 0, x) ∈ B := fun x => by
    rw [show B = _ from W.boundary_eq]; exact Or.inr (Or.inr ⟨_, h00, rfl⟩)
  have hBU : B ⊆ U := by
    rw [show B = _ from W.boundary_eq, hUeq]
    exact union_subset_union
      (union_subset_union (image_mono fun p hp => show p.1.1 0 < r from lt_of_eq_of_lt hp hr0)
        (image_mono fun p hp => show p.1.1 0 < r from lt_of_eq_of_lt hp hr0))
      (union_subset_union (image_mono fun p hp => show p.1.1 0 < r from lt_of_eq_of_lt hp hr0)
        (image_mono fun p hp => show p.1.1 0 < r from lt_of_eq_of_lt hp hr0))
  -- on the thin collars the germ lies in the square, and in its interior off the faces
  have hsquare : ∀ x ∈ U, (G x).1 ∈ Icc (0 : ℝ) 1 ∧ (G x).2.1 ∈ Icc (0 : ℝ) 1 ∧
      (x ∉ B → (G x).1 ∈ Ioo (0 : ℝ) 1 ∧ (G x).2.1 ∈ Ioo (0 : ℝ) 1) := by
    rintro _ ⟨(⟨⟨t, x⟩, hp⟩ | ⟨⟨t, x⟩, hp⟩) | ⟨⟨t, x⟩, hp⟩ | ⟨⟨t, x⟩, hp⟩, rfl⟩ <;> rw [hG]
    · have ht := hφm t
      refine ⟨⟨ht.1, show φ t ≤ 1 by linarith [ht.2]⟩, hS.mem_Icc x, fun hB =>
        ⟨⟨ht.1.lt_of_ne fun h => hB ?_, show φ t < 1 by linarith [ht.2]⟩, (hS.mem_Icc x).1.lt_of_ne
            fun h => hB ?_,
        (hS.mem_Icc x).2.lt_of_ne fun h => hB ?_⟩⟩
      · obtain rfl := hb0 t h.symm
        exact hBs x
      · obtain ⟨a, rfl⟩ := hS.eq_zero x h.symm
        show W.sourceCollar (t, S.inCollar (Manifold.halfLineMk 0, a)) ∈ B
        rw [hsi t _ a (hp.trans_le l₃) (hlt.trans_le l₃)]
        exact hBi _
      · obtain ⟨a, rfl⟩ := hS.eq_one x h
        show W.sourceCollar (t, S.outCollar (Manifold.halfLineMk 0, a)) ∈ B
        rw [hso t _ a (hp.trans_le l₄) (hlt.trans_le l₄)]
        exact hBo _
    · have ht := hφm t
      refine ⟨⟨show 0 ≤ 1 - φ t by linarith [ht.2, ht.1],
        show 1 - φ t ≤ 1 by linarith [ht.1]⟩, hT.mem_Icc x, fun hB =>
        ⟨⟨show 0 < 1 - φ t by linarith [ht.2], sub_lt_self 1 (ht.1.lt_of_ne fun h => hB ?_)⟩,
        (hT.mem_Icc x).1.lt_of_ne fun h => hB ?_,
        (hT.mem_Icc x).2.lt_of_ne fun h => hB ?_⟩⟩
      · obtain rfl := hb0 t h.symm
        exact hBt x
      · obtain ⟨a, rfl⟩ := hT.eq_zero x h.symm
        show W.targetCollar (t, T.inCollar (Manifold.halfLineMk 0, a)) ∈ B
        rw [hti t _ a (hp.trans_le l₅) (hlt.trans_le l₅)]
        exact hBi _
      · obtain ⟨a, rfl⟩ := hT.eq_one x h
        show W.targetCollar (t, T.outCollar (Manifold.halfLineMk 0, a)) ∈ B
        rw [hto t _ a (hp.trans_le l₆) (hlt.trans_le l₆)]
        exact hBo _
    · have ht := hφm t
      obtain ⟨hv, hv0, hv1⟩ := stripVal_fst (eM := eM) x
      refine ⟨hv, ⟨ht.1, show φ t ≤ 1 by linarith [ht.2]⟩, fun hB =>
        ⟨⟨hv.1.lt_of_ne fun h => hB ?_, hv.2.lt_of_ne fun h => hB ?_⟩,
          ht.1.lt_of_ne fun h => hB ?_, show φ t < 1 by linarith [ht.2]⟩⟩
      · obtain ⟨a, rfl⟩ := hv0 h.symm
        show W.inCollar (t, (cylinder M).inCollar (Manifold.halfLineMk 0, a)) ∈ B
        rw [← hsi _ t a (hlt.trans_le l₃) (hp.trans_le l₃)]
        exact hBs _
      · obtain ⟨a, rfl⟩ := hv1 h
        show W.inCollar (t, (cylinder M).outCollar (Manifold.halfLineMk 0, a)) ∈ B
        rw [← hti _ t a (hlt.trans_le l₅) (hp.trans_le l₅)]
        exact hBt _
      · obtain rfl := hb0 t h.symm
        exact hBi x
    · have ht := hφm t
      obtain ⟨hv, hv0, hv1⟩ := stripVal_fst (eM := eN) x
      refine ⟨hv, ⟨show 0 ≤ 1 - φ t by linarith [ht.2], show 1 - φ t ≤ 1 by linarith [ht.1]⟩,
        fun hB => ⟨⟨hv.1.lt_of_ne fun h => hB ?_, hv.2.lt_of_ne fun h => hB ?_⟩,
          show 0 < 1 - φ t by linarith [ht.2], sub_lt_self 1 (ht.1.lt_of_ne fun h => hB ?_)⟩⟩
      · obtain ⟨a, rfl⟩ := hv0 h.symm
        show W.outCollar (t, (cylinder N).inCollar (Manifold.halfLineMk 0, a)) ∈ B
        rw [← hso _ t a (hlt.trans_le l₄) (hp.trans_le l₄)]
        exact hBs _
      · obtain ⟨a, rfl⟩ := hv1 h
        show W.outCollar (t, (cylinder N).outCollar (Manifold.halfLineMk 0, a)) ∈ B
        rw [← hto _ t a (hlt.trans_le l₆) (hp.trans_le l₆)]
        exact hBt _
      · obtain rfl := hb0 t h.symm
        exact hBo x
  set Λ := ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ Canon.BordismAmbient
  set G' : W.carrier → (ℝ × ℝ) × Canon.BordismAmbient := fun x => Λ.symm (G x)
  have hG' : ∀ x ∈ U, ContMDiffAt ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, (ℝ × ℝ) × Canon.BordismAmbient) ∞ G' x ∧
      Injective (mfderiv ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, (ℝ × ℝ) × Canon.BordismAmbient) G' x) := by
    intro x hx
    refine ⟨(Λ.symm.toContinuousLinearMap.contMDiff.contMDiffAt).comp x (hGU x hx).1, ?_⟩
    rw [show G' = ⇑Λ.symm.toContinuousLinearMap ∘ G from rfl,
      ((Λ.symm.toContinuousLinearMap.hasMFDerivAt).comp x
      ((hGU x hx).1.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv]
    exact Λ.symm.injective.comp (hGU x hx).2
  have hinj : InjOn G' U := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
    have h' := Λ.symm.injective h
    rw [hG, hG] at h'
    exact (hiff a b).2 h'
  obtain ⟨F', hF', hF'emb, hF'd, hF'G, hF'C⟩ :=
    Manifold.exists_embedding_eq_nhdsSet (I := (𝓡∂ 1).prod (𝓡∂ 1))
      not_finiteDimensional_bordismAmbient
      (ModelWithCorners.isClosed_boundary (I := (𝓡∂ 1).prod (𝓡∂ 1)) (M := W.carrier) (n := ∞)
        (by simp)) hU hBU (fun x hx => (hG' x hx).1.contMDiffWithinAt) hinj
      (fun x hx => (hG' x hx).2)       ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)) (c :=
          (1 / 2, 1 / 2))
      (by rw [interior_prod_eq, interior_Icc]; norm_num)
      (fun x hx => ⟨(hsquare x hx).1, (hsquare x hx).2.1⟩)
      (fun x hx hxB => by
        rw [interior_prod_eq, interior_Icc]
        exact ⟨((hsquare x hx).2.2 hxB).1, ((hsquare x hx).2.2 hxB).2⟩)
  set F : W.carrier → ℝ × ℝ × Canon.BordismAmbient := fun x => Λ (F' x)
  have hF : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ × Canon.BordismAmbient) ∞ F :=
    Λ.toContinuousLinearMap.contMDiff.comp hF'
  obtain ⟨O, hO, hBO, hFO⟩ := eventually_nhdsSet_iff_exists.1 hF'G
  have hFG : ∀ x ∈ O, F x = G x := fun x hx => by
    show Λ (F' x) = G x
    rw [hFO x hx]
    exact Λ.apply_symm_apply _
  obtain ⟨e₁, he₁, hm₁⟩ := Manifold.exists_forall_halfLineCoord_lt_mem
    (hO.preimage W.continuous_sourceCollar) fun x => hBO (hBs x)
  obtain ⟨e₂, he₂, hm₂⟩ := Manifold.exists_forall_halfLineCoord_lt_mem
    (hO.preimage W.continuous_targetCollar) fun x => hBO (hBt x)
  obtain ⟨e₃, he₃, hm₃⟩ := Manifold.exists_forall_halfLineCoord_lt_mem
    (hO.preimage W.continuous_inCollar) fun x => hBO (hBi x)
  obtain ⟨e₄, he₄, hm₄⟩ := Manifold.exists_forall_halfLineCoord_lt_mem
    (hO.preimage W.continuous_outCollar) fun x => hBO (hBo x)
  set ε := min r (min (min e₁ e₂) (min e₃ e₄))
  have hε : 0 < ε := lt_min hr0 (lt_min (lt_min he₁ he₂) (lt_min he₃ he₄))
  have hεr : ε ≤ r := min_le_left _ _
  have fs : ∀ p : EuclideanHalfSpace 1 × S.carrier, p.1.1 0 < ε → F (W.sourceCollar p) = gs p :=
    fun p hp => (hFG _ (hm₁ p (hp.trans_le ((min_le_right _ _).trans
      ((min_le_left _ _).trans (min_le_left _ _)))))).trans (hG (Sum.inl (Sum.inl ⟨p, hp.trans_le
          hεr⟩)))
  have ft : ∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < ε → F (W.targetCollar p) = gt p :=
    fun p hp => (hFG _ (hm₂ p (hp.trans_le ((min_le_right _ _).trans
      ((min_le_left _ _).trans (min_le_right _ _)))))).trans (hG (Sum.inl (Sum.inr ⟨p, hp.trans_le
          hεr⟩)))
  have fi : ∀ p : EuclideanHalfSpace 1 × (cylinder M).carrier, p.1.1 0 < ε →
      F (W.inCollar p) = gi p :=
    fun p hp => (hFG _ (hm₃ p (hp.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))))).trans (hG (Sum.inr (Sum.inl ⟨p, hp.trans_le
          hεr⟩)))
  have fo : ∀ p : EuclideanHalfSpace 1 × (cylinder N).carrier, p.1.1 0 < ε →
      F (W.outCollar p) = go p :=
    fun p hp => (hFG _ (hm₄ p (hp.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))))).trans (hG (Sum.inr (Sum.inr ⟨p, hp.trans_le
          hεr⟩)))
  have hI : ∀ x, (F x).1 ∈ Icc (0 : ℝ) 1 ∧ (F x).2.1 ∈ Icc (0 : ℝ) 1 ∧
      (x ∉ B → (F x).1 ∈ Ioo (0 : ℝ) 1 ∧ (F x).2.1 ∈ Ioo (0 : ℝ) 1) := fun x => by
    refine ⟨(hF'C x).1.1, (hF'C x).1.2, fun hx => ?_⟩
    have h := (hF'C x).2 hx
    rw [interior_prod_eq, interior_Icc] at h
    exact h
  -- the thin strips of the square lie in the thin collars
  have h0ε : (Manifold.halfLineMk 0).1 0 < ε := h00.trans_lt hε
  have hopen : ∀ {X : Type} [TopologicalSpace X],
      IsOpen {p : EuclideanHalfSpace 1 × X | p.1.1 0 < ε} := fun {X} _ =>
    isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const
  have hzero : ∀ x, ((F x).1 ≤ 0 → x ∈ W.sourceCollar '' {p | p.1.1 0 < ε}) ∧
      (1 - (F x).1 ≤ 0 → x ∈ W.targetCollar '' {p | p.1.1 0 < ε}) ∧
      ((F x).2.1 ≤ 0 → x ∈ W.inCollar '' {p | p.1.1 0 < ε}) ∧
      (1 - (F x).2.1 ≤ 0 → x ∈ W.outCollar '' {p | p.1.1 0 < ε}) := by
    intro x
    by_cases hxB : x ∈ B
    · rw [show B = _ from W.boundary_eq] at hxB
      rcases hxB with (⟨⟨t, y⟩, ht, rfl⟩ | ⟨⟨t, y⟩, ht, rfl⟩) | ⟨⟨t, y⟩, ht, rfl⟩ | ⟨⟨t, y⟩, ht,
          rfl⟩
      · have htε : t.1 0 < ε := lt_of_eq_of_lt ht hε
        rw [fs (t, y) htε]
        refine ⟨fun _ => ⟨_, htε, rfl⟩, fun h => absurd h (by
          linarith [(hφm t).2, show (gs (t, y)).1 = φ t from rfl]), fun h => ?_, fun h => ?_⟩
        · obtain ⟨a, rfl⟩ := hS.eq_zero y (le_antisymm h (hS.mem_Icc y).1)
          exact ⟨(Manifold.halfLineMk 0, (cylinder M).inCollar (t, a)), h0ε,
            (hsi t _ a ((htε.trans_le hεr).trans_le l₃) (hlt.trans_le l₃)).symm⟩
        · obtain ⟨a, rfl⟩ := hS.eq_one y
            (le_antisymm (hS.mem_Icc y).2 (sub_nonpos.1 h))
          exact ⟨(Manifold.halfLineMk 0, (cylinder N).inCollar (t, a)), h0ε,
            (hso t _ a ((htε.trans_le hεr).trans_le l₄) (hlt.trans_le l₄)).symm⟩
      · have htε : t.1 0 < ε := lt_of_eq_of_lt ht hε
        rw [ft (t, y) htε]
        refine ⟨fun h => absurd h (by
          linarith [(hφm t).2, show (gt (t, y)).1 = 1 - φ t from rfl]),
          fun _ => ⟨_, htε, rfl⟩, fun h => ?_, fun h => ?_⟩
        · obtain ⟨a, rfl⟩ := hT.eq_zero y (le_antisymm h (hT.mem_Icc y).1)
          exact ⟨(Manifold.halfLineMk 0, (cylinder M).outCollar (t, a)), h0ε,
            (hti t _ a ((htε.trans_le hεr).trans_le l₅) (hlt.trans_le l₅)).symm⟩
        · obtain ⟨a, rfl⟩ := hT.eq_one y
            (le_antisymm (hT.mem_Icc y).2 (sub_nonpos.1 h))
          exact ⟨(Manifold.halfLineMk 0, (cylinder N).outCollar (t, a)), h0ε,
            (hto t _ a ((htε.trans_le hεr).trans_le l₆) (hlt.trans_le l₆)).symm⟩
      · have htε : t.1 0 < ε := lt_of_eq_of_lt ht hε
        obtain ⟨hv, hv0, hv1⟩ := stripVal_fst (eM := eM) y
        rw [fi (t, y) htε]
        refine ⟨fun h => ?_, fun h => ?_, fun _ => ⟨_, htε, rfl⟩, fun h => absurd h (by
          linarith [(hφm t).2, show (gi (t, y)).2.1 = φ t from rfl])⟩
        · obtain ⟨a, rfl⟩ := hv0 (le_antisymm h hv.1)
          exact ⟨(Manifold.halfLineMk 0, S.inCollar (t, a)), h0ε,
            hsi _ t a (hlt.trans_le l₃) ((htε.trans_le hεr).trans_le l₃)⟩
        · obtain ⟨a, rfl⟩ := hv1 (le_antisymm hv.2 (sub_nonpos.1 h))
          exact ⟨(Manifold.halfLineMk 0, T.inCollar (t, a)), h0ε,
            hti _ t a (hlt.trans_le l₅) ((htε.trans_le hεr).trans_le l₅)⟩
      · have htε : t.1 0 < ε := lt_of_eq_of_lt ht hε
        obtain ⟨hv, hv0, hv1⟩ := stripVal_fst (eM := eN) y
        rw [fo (t, y) htε]
        refine ⟨fun h => ?_, fun h => ?_, fun h => absurd h (by
          linarith [(hφm t).2, show (go (t, y)).2.1 = 1 - φ t from rfl]),
          fun _ => ⟨_, htε, rfl⟩⟩
        · obtain ⟨a, rfl⟩ := hv0 (le_antisymm h hv.1)
          exact ⟨(Manifold.halfLineMk 0, S.outCollar (t, a)), h0ε,
            hso _ t a (hlt.trans_le l₄) ((htε.trans_le hεr).trans_le l₄)⟩
        · obtain ⟨a, rfl⟩ := hv1 (le_antisymm hv.2 (sub_nonpos.1 h))
          exact ⟨(Manifold.halfLineMk 0, T.outCollar (t, a)), h0ε,
            hto _ t a (hlt.trans_le l₆) ((htε.trans_le hεr).trans_le l₆)⟩
    · have h := (hI x).2.2 hxB
      exact ⟨fun h' => absurd h' (not_le.2 h.1.1), fun h' => absurd h' (not_le.2 (sub_pos.2 h.1.2)),
        fun h' => absurd h' (not_le.2 h.2.1), fun h' => absurd h' (not_le.2 (sub_pos.2 h.2.2))⟩
  obtain ⟨c₁, hc₁, hs₁⟩ := exists_pos_forall_lt_mem hF.continuous.fst
    (W.isOpenEmbedding_sourceCollar.isOpenMap _ hopen) fun x => (hzero x).1
  obtain ⟨c₂, hc₂, hs₂⟩ := exists_pos_forall_lt_mem (continuous_const.sub hF.continuous.fst)
    (W.isOpenEmbedding_targetCollar.isOpenMap _ hopen) fun x => (hzero x).2.1
  obtain ⟨c₃, hc₃, hs₃⟩ := exists_pos_forall_lt_mem hF.continuous.snd.fst
    (W.isOpenEmbedding_inCollar.isOpenMap _ hopen) fun x => (hzero x).2.2.1
  obtain ⟨c₄, hc₄, hs₄⟩ := exists_pos_forall_lt_mem (continuous_const.sub hF.continuous.snd.fst)
    (W.isOpenEmbedding_outCollar.isOpenMap _ hopen) fun x => (hzero x).2.2.2
  set c := min (min (min c₁ c₂) (min c₃ c₄)) (min (1 / 4) (collarProfile ε))
  have hφε : 0 < collarProfile ε := by rw [collarProfile]; positivity
  refine ⟨F, ε, c, hε,
    lt_min (lt_min (lt_min hc₁ hc₂) (lt_min hc₃ hc₄)) (lt_min (by norm_num) hφε),
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _),
    hF, Λ.toHomeomorph.isClosedEmbedding.comp hF'emb, fun x => ?_, fs, ft, fi, fo,
    fun x => ⟨(hI x).1, (hI x).2.1, fun hx => (hI x).2.2 fun hB =>
      (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint x).1 hB hx⟩,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [show F = ⇑Λ.toContinuousLinearMap ∘ F' from rfl,
      ((Λ.toContinuousLinearMap.hasMFDerivAt).comp x
      (hF'.mdifferentiableAt (x := x) (by simp)).hasMFDerivAt).mfderiv]
    exact Λ.injective.comp (hF'd x)
  · exact hs₁ x (hx.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  · exact hs₂ x (show 1 - (F x).1 < c₂ from lt_of_lt_of_le (by linarith)
      ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  · exact hs₃ x (hx.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  · exact hs₄ x (show 1 - (F x).2.1 < c₄ from lt_of_lt_of_le (by linarith)
      ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))

end Bridge.Bord2
