/-
Tangles through the cylinder framed by one field outside it.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorCut
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.ThroughBands
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.ThroughField

/-!
# Tangles through the cylinder

A filling, the cylinder over a surface with banded points and a test are glued.  There is one
field and one set of framed points outside the cylinder such that, for every tangle which runs
through the cylinder and every field along it which is the given one near the ends, the union is
swept out by bands whose link is framed by these points and by the field along the tangle.

## Main definitions

* `GilmerMasbaum.IsThroughSystem`: bands which run through the cylinder.
* `GilmerMasbaum.FramesThrough`: the field and the points which frame tangles.

## Main results

* `GilmerMasbaum.exists_framesThrough`.
-/

noncomputable section

open Set Function Filter Module Bundle BordismB Manifold
open scoped Manifold ContDiff Topology

namespace GilmerMasbaum

open Canon.Skein (IsPositiveEmbedding)
open Canon.Skein.LineKink (Space)
open Canon.Skein.BoxAlgebra (IsFieldAlong IsTransverseField flatPt coreSet isFieldAlong_of_flat)
open _root_.Skein (productEnd seamStrip endGerm)
open _root_.Skein.KRel (coreDom)

variable {S : ExtendedSurface} (P : WRT.BandedPoints S)

/-- The cables run backwards are smooth and immersed. -/
theorem cable_neg (Q : WRT.BandedPoints S) :
    (∀ l, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun t => Q.cable l (-t)) (Icc (-1) 1)) ∧
      ∀ l, ∀ t ∈ Icc (-1 : ℝ) 1,
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (fun t => Q.cable l (-t)) (Icc (-1) 1) t ≠ 0 := by
  have hneg : MapsTo (fun t : ℝ => -t) (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) := fun t ht =>
    ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
  refine ⟨fun l => (Q.contMDiffOn_cable l).comp contDiff_neg.contMDiff.contMDiffOn hneg,
    fun l t ht hz => ?_⟩
  have hn : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) (Icc (-1) 1) t
      (-ContinuousLinearMap.id ℝ ℝ) :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 (hasFDerivAt_id t).neg.hasFDerivWithinAt
  have hc := (((Q.contMDiffOn_cable l (-t) (hneg ht)).mdifferentiableWithinAt
    (by simp)).hasMFDerivWithinAt.comp t hn hneg).mfderivWithin
    ((uniqueDiffOn_Icc (by norm_num)).uniqueMDiffOn t ht)
  obtain ⟨A, hA⟩ : ∃ A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2),
      A = mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (Q.cable l) (Icc (-1) 1) (-t) := ⟨_, rfl⟩
  have h1 : A (-(1 : ℝ)) = 0 := by
    subst hA
    exact congrArg (fun B : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => B 1) (hc.symm.trans hz)
  refine Q.mfderivWithin_cable_ne_zero l (-t) (hneg ht) ?_
  rw [map_neg, neg_eq_zero] at h1
  subst hA
  exact ContinuousLinearMap.ext_ring h1

/-- An injective derivative of a map of the plane has independent columns. -/
theorem linearIndependent_fderiv_pair {f : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    (hf : Injective (fderiv ℝ f p)) :
    LinearIndependent ℝ ![fderiv ℝ f p (1, 0), fderiv ℝ f p (0, 1)] := by
  rw [LinearIndependent.pair_iff]
  intro u v huv
  have e : fderiv ℝ f p (u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ))) = 0 := by
    rw [map_add, map_smul, map_smul, huv]
  have := hf (e.trans (map_zero _).symm)
  simpa using this

/-- The bands `b` and `a` of the cylinder *run through* from the strands of `P`, at the incoming
end, to those of `Q`: these are their framed points, and they run straight at unit speed there. -/
structure IsThroughSystem (P Q : WRT.BandedPoints S) {n m : ℕ}
    (b : Fin n → ℝ × ℝ → (cylinder S.surface).carrier)
    (a : Fin m → ℝ × ℝ → (cylinder S.surface).carrier) : Prop where
  /-- The bands are a relative framed link between the strands. -/
  param : Skein.IsRelLinkParam (𝓡∂ (2 + 1)) univ
    (Fin.append (fun j t => (cylinder S.surface).outCollar (halfLineMk 0, Q.cable j t))
      fun j t => (cylinder S.surface).inCollar (halfLineMk 0, P.cable j (-t))) b a
  /-- Near the ends the bands are products. -/
  ends : ∃ δ : ℝ, 0 < δ ∧ ∀ j e, ∀ s ∈ Icc (0 : ℝ) δ,
    (∀ i, (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) =
          (cylinder S.surface).outCollar (halfLineMk 0, Q.cable i t)) →
      ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (s, t) =
        productEnd (cylinder S.surface).outCollar (Q.cable i) 1 (s, t)) ∧
    ∀ i, (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) =
          (cylinder S.surface).inCollar (halfLineMk 0, P.cable i (-t))) →
      ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (s, t) =
        productEnd (cylinder S.surface).inCollar (fun t => P.cable i (-t)) 1 (s, t)

/-- The middle lines of bands and rectangles. -/
def middleLines {M : Type*} {n m : ℕ} (b : Fin n → ℝ × ℝ → M) (a : Fin m → ℝ × ℝ → M) : Set M :=
  {z | ∃ j s, b j (s, 0) = z} ∪ {z | ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, a j (s, 0) = z}

/-- The framed points `O` and the field `V` of a gluing `X` of a filling, the cylinder and a test
*frame the tangles through the cylinder*: a tangle which runs through it, with a field along it
which is `V` off a compact set in the interior, makes with the other two tangles a framed link, that
of the points `O` and the field along the middle lines.  In the windows of the coordinates `φ` at
the banded points the field is upright, and it is one along all flat bands there. -/
structure FramesThrough {P : WRT.BandedPoints S} (θ : Fin P.count → ℝ → ℝ)
    (φ : Fin P.count → Space → (cylinder S.surface).carrier) {c c' : Fin P.count → ℕ}
    (F : WRT.PointFilling (P.recolour c')) (t : WRT.PointFilling.Test (P.recolour c))
    {WZ : ExtendedBordismB F.1.1 S} (j₁ : F.2.1.toBordismB.carrier → WZ.toBordismB.carrier)
    (j₂ : (cylinder S.surface).carrier → WZ.toBordismB.carrier)
    {X : ExtendedBordismB F.1.1 t.1.1} (g₁ : WZ.toBordismB.carrier → X.toBordismB.carrier)
    (g₂ : t.2.1.toBordismB.carrier → X.toBordismB.carrier)
    (Ψ : (cylinder S.surface).carrier → X.toBordismB.toOther.carrier)
    (O : Set (TangentBundle (Canon.collarModel 2) X.toBordismB.toOther.carrier))
    (V : X.toBordismB.toOther.carrier → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    Prop where
  /-- The framed points lie outside the cylinder. -/
  outside : ∀ z ∈ TotalSpace.proj '' O, ∀ w, (𝓡∂ (2 + 1)).IsInteriorPoint w → z ≠ Ψ w
  /-- The field is upright in the windows. -/
  upright : ∀ i, ∀ z ∈ Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Icc (-(43 / 2) : ℝ) (43 / 2),
    V (Ψ (φ i (flatPt z))) =
      mfderiv (𝓡 3) (Canon.collarModel 2) (Ψ ∘ φ i) (flatPt z) Canon.Skein.vertical
  /-- The field is one along flat bands. -/
  flat : ∀ i {f : ℝ × ℝ → ℝ × ℝ} {σ : ℝ}, (f (σ, 0)).1 ∈ Ioo (3 / 2 : ℝ) (9 / 2) →
    (f (σ, 0)).2 ∈ Ioo (-24 : ℝ) 24 → (|(f (σ, 0)).2| ≤ 43 / 2 ∨
      f (σ, 0) ∈ strandLines (c i) (Icc (-24) (-21)) ∪ strandLines (c' i) (Icc 21 24)) →
    ContDiffAt ℝ ∞ f (σ, 0) → Injective (fderiv ℝ f (σ, 0)) →
    IsFieldAlong (Canon.collarModel 2) (fun q => Ψ (pictureChart P (θ i) i (f q))) σ V
  /-- Tangles with a field along them make framed links. -/
  exists_link : ∀ {n m : ℕ} {b : Fin n → ℝ × ℝ → (cylinder S.surface).carrier}
    {a : Fin m → ℝ × ℝ → (cylinder S.surface).carrier},
    IsThroughSystem (P.recolour c') (P.recolour c) b a →
    ∀ {K : Set (cylinder S.surface).carrier}
      {V' : X.toBordismB.toOther.carrier →
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)},
    IsCompact K → (∀ x ∈ K, (𝓡∂ (2 + 1)).IsInteriorPoint x) → (∀ z, z ∉ Ψ '' K → V' z = V z) →
    (∀ j σ, IsFieldAlong (Canon.collarModel 2) (fun q => Ψ (b j q)) σ V') →
    (∀ j, ∀ σ ∈ Ioo (0 : ℝ) 1, IsFieldAlong (Canon.collarModel 2) (fun q => Ψ (a j q)) σ V') →
    ∃ L : Canon.FramedLink (Canon.collarModel 2) X.toBordismB.toOther.carrier,
      WRT.IsSwept X L (g₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' (Skein.bandSet b ∪ Skein.arcSet a)) ∪
        g₂ '' t.2.2.1) ∧
      L.support = O ∪ (fun z => (⟨z, V' z⟩ :
        TangentBundle (Canon.collarModel 2) X.toBordismB.toOther.carrier)) ''
          (Ψ '' middleLines b a)

/-- **Tangles through the cylinder framed by one field.** -/
theorem exists_framesThrough {θ : Fin P.count → ℝ → ℝ} (hθ : ∀ i, IsPictureLevels (θ i) 1)
    {φ : Fin P.count → Space → (cylinder S.surface).carrier}
    (hφ : ∀ i, IsPositiveEmbedding (cylinder S.surface).toOther.orientation
      ((cylinder S.surface).toOtherDiffeomorph ∘ φ i))
    (hφd : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j)))
    (hφI : ∀ i p, (𝓡∂ (2 + 1)).IsInteriorPoint (φ i p))
    (hflat : ∀ i, ∀ z ∈ Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Icc (-22 : ℝ) 22,
      φ i (flatPt z) = pictureChart P (θ i) i z)
    (c c' : Fin P.count → ℕ) (F : WRT.PointFilling (P.recolour c'))
    (t : WRT.PointFilling.Test (P.recolour c)) (WZ : ExtendedBordismB F.1.1 S)
    {j₁ : F.2.1.toBordismB.carrier → WZ.toBordismB.carrier}
    {j₂ : (cylinder S.surface).carrier → WZ.toBordismB.carrier}
    {X : ExtendedBordismB F.1.1 t.1.1} {g₁ : WZ.toBordismB.carrier → X.toBordismB.carrier}
    {g₂ : t.2.1.toBordismB.carrier → X.toBordismB.carrier}
    (hj : F.2.1.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)
      WZ j₁ j₂) (hg : WZ.IsGluing t.2.1 X g₁ g₂) :
    ∃ O V, FramesThrough θ φ F t j₁ j₂ g₁ g₂ (X.toBordismB.toOtherDiffeomorph ∘ g₁ ∘ j₂) O V := by
  classical
  set Ψ : (cylinder S.surface).carrier → X.toBordismB.toOther.carrier :=
    X.toBordismB.toOtherDiffeomorph ∘ g₁ ∘ j₂
  have h := hj.1
  have h' := hg.1
  have hηi : ∀ (c : Fin P.count → ℕ) l l', ∀ u ∈ Icc (-1 : ℝ) 1, ∀ u' ∈ Icc (-1 : ℝ) 1,
      (P.recolour c).cable l u = (P.recolour c).cable l' u' → l = l' ∧ u = u' :=
    fun c _ _ _ hu _ hu' => WRT.BandedPoints.cable_eq_cable hu hu'
  have hneg : ∀ u ∈ Icc (-1 : ℝ) 1, -u ∈ Icc (-1 : ℝ) 1 := fun u hu =>
    ⟨neg_le_neg hu.2, neg_le.1 hu.1⟩
  -- the outer links
  obtain ⟨⟨-, n₁, m₁, b₁, a₁₀, hp₁₀, hL₁⟩, ε₁, hε₁, hprF⟩ := F.2.2.2
  obtain ⟨a₁, δ₁, hδ₁, -, hp₁, hs₁, hend₁, hpr₁⟩ := hp₁₀.exists_productEnds
    (isCollarMap_outCollar (W := F.2.1.toBordismB)) (P.recolour c').contMDiffOn_cable
    (P.recolour c').mfderivWithin_cable_ne_zero (hηi c') hε₁ (hL₁ ▸ hprF) one_pos
  obtain ⟨⟨-, n₃, m₃, b₃, a₃₀, hp₃₀, hL₃⟩, ε₃, hε₃, hprT⟩ := t.2.2.2
  obtain ⟨hη₃, hη₃'⟩ := cable_neg (P.recolour c)
  obtain ⟨a₃, δ₃, hδ₃, -, hp₃, hs₃, hend₃, hpr₃⟩ := hp₃₀.comp_neg.exists_productEnds
    (isCollarMap_inCollar (W := t.2.1.toBordismB)) hη₃ hη₃'
    (fun l l' u hu u' hu' e => (hηi c l l' _ (hneg u hu) _ (hneg u' hu') e).imp id fun e =>
      neg_injective e)
    hε₃ (by
      rw [_root_.Skein.arcSet_reverse, ← hL₃]
      exact fun q hq => (hprT q hq).trans ⟨fun ⟨l, u, hu, e⟩ => ⟨l, -u, hneg u hu, by simpa using
        e⟩,
        fun ⟨l, u, hu, e⟩ => ⟨l, -u, hneg u hu, e⟩⟩) one_pos
  have hpr₁' : ∀ j e l, (∀ u ∈ Icc (-1 : ℝ) 1, endGerm (a₁ j) e (0, u) =
      F.2.1.toBordismB.outCollar (halfLineMk 0, (P.recolour c').cable l u)) →
      ∀ s ∈ Icc (0 : ℝ) (min δ₁ δ₃), ∀ u ∈ Icc (-1 : ℝ) 1, endGerm (a₁ j) e (s, u) =
        productEnd F.2.1.toBordismB.outCollar ((P.recolour c').cable l) 1 (s, u) :=
    fun j e l hl s hs => hpr₁ j e l (fun u hu => (hend₁ j e u hu).symm.trans (hl u hu)) s
      ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
  have hpr₃' : ∀ j e l, (∀ u ∈ Icc (-1 : ℝ) 1, endGerm (a₃ j) e (0, u) =
      t.2.1.toBordismB.inCollar (halfLineMk 0, (P.recolour c).cable l (-u))) →
      ∀ s ∈ Icc (0 : ℝ) (min δ₁ δ₃), ∀ u ∈ Icc (-1 : ℝ) 1, endGerm (a₃ j) e (s, u) =
        productEnd t.2.1.toBordismB.inCollar (fun u => (P.recolour c).cable l (-u)) 1 (s, u) :=
    fun j e l hl s hs => hpr₃ j e l (fun u hu => (hend₃ j e u hu).symm.trans (hl u hu)) s
      ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
  obtain ⟨W, hW, hWwin, hF, hT, hS₁, hS₂, hWli⟩ := exists_throughField P h h' hθ one_pos
    (lt_min hδ₁ hδ₃) c c' hp₁ hpr₁' hp₃ hpr₃' hφ hφd hφI hflat
  -- the field in the other part of the library
  obtain ⟨hAC, hAB, hBC⟩ := middle_not_mem h h'
  set To := X.toBordismB.toOtherDiffeomorph with hTo
  have hToi : ∀ x, Injective (mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) To x) :=
    X.toBordismB.injective_mfderiv_toOtherDiffeomorph
  let V : X.toBordismB.toOther.carrier →
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
    fun z => mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) To (To.symm z) (W (To.symm z))
  have hV : ∀ x, V (To x) = mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) To x (W x) := fun x =>
    congrArg (fun y => (mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) To y (W y) :
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))) (To.symm_apply_apply x)
  have hmid : ∀ w, (𝓡∂ (2 + 1)).IsInteriorPoint w →
      (∀ u, To (g₁ (j₁ u)) ≠ Ψ w) ∧ ∀ v, To (g₂ v) ≠ Ψ w := fun w hw =>
    ⟨fun u e => (hAB w u (To.injective e)).1 hw, fun v e => (hBC w v (To.injective e).symm).1 hw⟩
  have hmap : ∀ {r : ℝ × ℝ → X.toBordismB.carrier} {σ : ℝ},
      IsFieldAlong (𝓡∂ (2 + 1)) r σ W →
        IsFieldAlong (Canon.collarModel 2) (fun q => To (r q)) σ V := fun hr =>
    hr.map To.contMDiff (hToi _) (Eventually.of_forall fun s => hV _)
  refine ⟨(fun z => (⟨z, V z⟩ :
      TangentBundle (Canon.collarModel 2) X.toBordismB.toOther.carrier)) '' (To ''
        (g₁ '' (j₁ '' middleLines b₁ a₁) ∪ g₂ '' middleLines b₃ a₃)), V, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨_, ⟨_, ⟨_, ⟨_, ⟨u, -, rfl⟩, rfl⟩ | ⟨v, -, rfl⟩, rfl⟩, rfl⟩, rfl⟩ w hw
    exacts [(hmid w hw).1 u, (hmid w hw).2 v]
  · intro i z hz
    show V (To (g₁ (j₂ (φ i (flatPt z))))) = _
    rw [hV, hWwin i z hz]
    exact (congrArg (fun A : Space →L[ℝ] _ => A Canon.Skein.vertical) (mfderiv_comp (flatPt z)
      ((To.contMDiff _).mdifferentiableAt (by simp))
      (((isPositiveEmbedding_through h h' (hφ i) (hφI i)).1.2.1 _).mdifferentiableAt
        (by simp)))).symm
  · intro i f σ h1 hv hS hf hfi
    refine hmap (r := fun q => g₁ (j₂ (pictureChart P (θ i) i (f q)))) ?_
    refine isFieldAlong_of_flat (Γ := fun q => g₁ (j₂ (pictureChart P (θ i) i q)))
      (Eventually.of_forall fun q => rfl) hf (linearIndependent_fderiv_pair hfi)
      (((h'.contMDiff_left.comp h.contMDiff_right) _).comp _
        (pictureChart_immersed (P := P) (hθ i) i h1 hv).1) hW ?_
    refine hWli i _ h1 ?_
    rcases hS with hle | ⟨hlev, r, hr⟩ | ⟨hlev, r, hr⟩
    · exact Or.inl (abs_le.1 hle)
    · rcases hlev.2.lt_or_eq with hlt | heq
      · exact Or.inr (Or.inr ⟨⟨hv.1, hlt⟩, r, hr⟩)
      · exact Or.inl (by rw [heq]; norm_num)
    · rcases hlev.1.lt_or_eq with hlt | heq
      · exact Or.inr (Or.inl ⟨⟨hlt, hv.2⟩, r, hr⟩)
      · exact Or.inl (by rw [← heq]; norm_num)
  intro n' l' b' a' hsys K V' hK hKint hV' hb' ha'
  -- the bands
  obtain ⟨δ', hδ', hpr'⟩ := hsys.ends
  obtain ⟨n, cc, hcc, hbset, hccore, hfield⟩ := WRT.BandedPoints.exists_throughBands
    (P.recolour c') (P.recolour c) h h' one_pos
    (lt_min (lt_min hδ₁ hδ₃) hδ') hp₁
    (fun j e l hl s hs => hpr₁' j e l hl s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩) hsys.param
    (fun j e s hs => hpr' j e s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩) hp₃
    (fun j e l hl s hs => hpr₃' j e l hl s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩)
  have hKc : IsClosed (Ψ '' K) := (hK.image
    (To.continuous.comp (h'.continuous_left.comp h.continuous_right))).isClosed
  -- outside the cylinder
  have hoff : ∀ {r : ℝ × ℝ → X.toBordismB.carrier} {σ : ℝ},
      IsFieldAlong (𝓡∂ (2 + 1)) r σ W → To (r (σ, 0)) ∉ Ψ '' K →
      IsFieldAlong (Canon.collarModel 2) (fun q => To (r q)) σ V' := by
    intro r σ hr hσ
    refine (hmap hr).congr ?_
    have hcont : ContinuousAt (fun s : ℝ => To (r (s, 0))) σ :=
      To.continuous.continuousAt.comp (ContinuousAt.comp (g := r) hr.piece_smooth.continuousAt
        ((continuous_id.prodMk continuous_const).continuousAt))
    filter_upwards [hcont.preimage_mem_nhds (hKc.isOpen_compl.mem_nhds hσ)] with s hs
    exact hV' _ hs
  have hTV : IsTransverseField (M := X.toBordismB.toOther.carrier) (Canon.collarModel 2) cc V' := by
    refine hfield V' (fun j σ => ?_) (fun j σ hσ => ?_) hb' ha'
      (fun j σ => ?_) (fun j σ hσ => ?_) (fun l => ?_) (fun l => ?_)
    · exact hoff (hF (.inl j) σ (by simp [coreDom]))
        fun ⟨x, hx, e⟩ => (hmid x (hKint x hx)).1 _ e.symm
    · exact hoff (hF (.inr j) σ (by simpa [coreDom] using hσ))
        fun ⟨x, hx, e⟩ => (hmid x (hKint x hx)).1 _ e.symm
    · exact hoff (hT (.inl j) σ (by simp [coreDom]))
        fun ⟨x, hx, e⟩ => (hmid x (hKint x hx)).2 _ e.symm
    · exact hoff (hT (.inr j) σ (by simpa [coreDom] using hσ))
        fun ⟨x, hx, e⟩ => (hmid x (hKint x hx)).2 _ e.symm
    · refine hoff (hS₁ l) fun hm => ?_
      obtain ⟨x, hx, e⟩ := hm
      have e₀ : seamStrip (bicollar F.2.1.toBordismB (cylinder S.surface) j₁ j₂)
          ((P.recolour c').cable l) 1 (0, 0) =
            j₁ (F.2.1.toBordismB.outCollar (halfLineMk (-0), (P.recolour c').cable l 0)) := by
        simp only [seamStrip, mul_zero]
        exact IsGluing.bicollar_of_nonpos le_rfl _
      exact (hmid x (hKint x hx)).1 _ ((congrArg (fun z => To (g₁ z)) e₀.symm).trans e.symm)
    · refine hoff (hS₂ l) fun hm => ?_
      obtain ⟨x, hx, e⟩ := hm
      have e₀ : seamStrip (bicollar WZ.toBordismB t.2.1.toBordismB g₁ g₂)
          ((P.recolour c).cable l) 1 (0, 0) =
            g₂ (t.2.1.toBordismB.inCollar (halfLineMk 0, (P.recolour c).cable l 0)) := by
        simp only [seamStrip, mul_zero]
        exact h'.bicollar_of_nonneg le_rfl _
      exact (hmid x (hKint x hx)).2 _ ((congrArg To e₀.symm).trans e.symm)
  -- the link
  obtain ⟨L, hLi, hLs⟩ := hTV.exists_fieldLink (X.toBordismB.isBandFamily_toOther hcc).isBandGerm
  refine ⟨L, ⟨n, cc, hcc, ?_, hLi⟩, ?_⟩
  · rw [hbset, hs₁, ← hL₁, hs₃, _root_.Skein.arcSet_reverse, ← hL₃]
  · have hVV : ∀ z ∈ To '' (g₁ '' (j₁ '' middleLines b₁ a₁) ∪ g₂ '' middleLines b₃ a₃),
        V' z = V z := by
      rintro _ ⟨_, ⟨_, ⟨u, -, rfl⟩, rfl⟩ | ⟨v, -, rfl⟩, rfl⟩
      · exact hV' _ fun ⟨y, hy, e⟩ => (hmid y (hKint y hy)).1 _ e.symm
      · exact hV' _ fun ⟨y, hy, e⟩ => (hmid y (hKint y hy)).2 _ e.symm
    rw [hLs, show coreSet (M := X.toBordismB.toOther.carrier) cc = To '' coreSet cc from
      (image_id _).symm, hccore]
    have e : To '' (g₁ '' (j₁ '' middleLines b₁ a₁ ∪ j₂ '' middleLines b' a') ∪
        g₂ '' middleLines b₃ a₃) = To '' (g₁ '' (j₁ '' middleLines b₁ a₁) ∪
          g₂ '' middleLines b₃ a₃) ∪ Ψ '' middleLines b' a' := by
      rw [image_union g₁, union_right_comm, image_union, ← image_comp g₁ j₂, ← image_comp To]
    refine (congrArg _ e).trans ?_
    rw [image_union]
    exact congrArg₂ _ (image_congr fun z hz => congrArg (TotalSpace.mk z) (hVV z hz)) rfl

end GilmerMasbaum

end
