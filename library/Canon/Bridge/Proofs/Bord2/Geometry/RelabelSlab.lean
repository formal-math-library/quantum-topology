/-
The maps of slabs given by relabellings of Moore bordisms.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.Glue
import Canon.Bridge.Proofs.Bord2.Geometry.RelabelCell
import Canon.Lemmas.Bordism.Oriented.Companions
import Canon.Other.Proofs.TQFT.Extended.Relabelling

/-!
# Relabellings as maps of slabs over tight morphisms

A bijection of signed points is a diffeomorphism of the manifolds of points, for signs in `ℤˣ` a
tight morphism of oriented manifolds.  A relabelling of Moore bordisms keeps time, so after
normalisation it is a map of slabs, which lies over the bijections at the two ends; it does not
depend on the normaliser.

## Main definitions

* `Bridge.Bord2.repTight e`: the tight morphism of a bijection of signed points.
* `Bridge.Bord2.slabHom M`: the slab as a 1-morphism.
* `Bridge.Bord2.relabelSlab φ`: the map of slabs of a relabelling.

## Main results

* `Bridge.Bord2.slabVal_relabelSlab`: its values, through any normaliser.
* `Bridge.Bord2.isCellMap_relabelSlab`: it lies over the bijections at the ends.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

open Canon SignedSubmanifold MooreBordism BordismB Oriented Oriented.CobBicat

section Points

variable {ε : Type} [InvolutiveNeg ε] {X X' : BordismPoints ε}

/-- The bijection of the points as a diffeomorphism. -/
def repDiffeo (e : X.DiffeoRep X') :
    X.toSubmanifold.Space ≃ₘ^∞⟮𝓡 0, 𝓡 0⟯ X'.toSubmanifold.Space :=
  domainDiffeomorph (isSmoothDomain_incl X.toSubmanifold) X.toSubmanifold.incl_mem
    (isSmoothDomain_incl X'.toSubmanifold) X'.toSubmanifold.incl_mem
    e.isSignedMap_toFun.2.1 e.isSignedMap_invFun.2.1
    (fun p => ⟨X'.toSubmanifold.point _ (e.isSignedMap_toFun.1 (X.toSubmanifold.incl_mem p)), rfl⟩)
    (fun p => ⟨X.toSubmanifold.point _ (e.isSignedMap_invFun.1 (X'.toSubmanifold.incl_mem p)), rfl⟩)
    e.left_inv e.right_inv

/-- The diffeomorphism is the bijection on the ambient space. -/
theorem incl_repDiffeo (e : X.DiffeoRep X') (p : X.toSubmanifold.Space) :
    X'.toSubmanifold.incl (repDiffeo e p) = e.toFun (X.toSubmanifold.incl p) :=
  domainDiffeomorph_apply _ _ _ _ _ _ _ _ _ _ p

end Points

section Slabs

variable {ε : Type} [InvolutiveNeg ε] {X X' Y Y' : BordismPoints ε} {M : MooreBordism X Y}
  {N : MooreBordism X' Y'}

/-- Read back through a normaliser, a point of the slab lies on the curve. -/
theorem lineMap_symm_slabVal_mem {r : ℝ} {E : ℝ → ℝ} (hE : IsNormaliser r E)
    (hr : M.length + 1 ≤ r) (k : Slab M) :
    (hE.lineMap BordismAmbient).symm (slabVal k) ∈ M.toSubmanifold.carrier := by
  have h := (slabVal_mem k).1
  rw [normalise_eq M hE hr, mem_transport] at h
  exact h

/-- A relabelling read through a normaliser keeps the time. -/
theorem relabelMap_slabVal (φ : M.Relabelling N) {r : ℝ} {E : ℝ → ℝ} (hE : IsNormaliser r E)
    (hr : M.length + 1 ≤ r) (k : Slab M) :
    relabelMap φ hE (slabVal k) =
      ((slabVal k).1, (φ.toFun (hE.homeo.symm (slabVal k).1, (slabVal k).2)).2) :=
  Prod.ext ((congrArg hE.homeo (φ.fst_toFun _ (lineMap_symm_slabVal_mem hE hr k))).trans
    (hE.homeo.apply_symm_apply _)) rfl

/-- Near the source a relabelling read through a normaliser is the bijection of the sources, near
the target that of the targets. -/
theorem exists_relabelMap_collar (φ : M.Relabelling N) {r : ℝ} {E : ℝ → ℝ}
    (hE : IsNormaliser r E) (hr : M.length + 1 ≤ r) : ∃ m > 0, ∀ k : Slab M,
      ((slabVal k).1 < m →
        relabelMap φ hE (slabVal k) = ((slabVal k).1, φ.source.toFun (slabVal k).2)) ∧
      (1 - m < (slabVal k).1 →
        relabelMap φ hE (slabVal k) = ((slabVal k).1, φ.target.toFun (slabVal k).2)) := by
  obtain ⟨δ₀, hδ₀, hcol⟩ := φ.exists_collar
  set δ := min δ₀ 1
  have hδ : 0 < δ ∧ δ ≤ δ₀ ∧ δ ≤ 1 := ⟨lt_min hδ₀ one_pos, min_le_left _ _, min_le_right _ _⟩
  have hL := M.length_nonneg
  refine ⟨min (Real.sigmoid δ) (1 - Real.sigmoid (M.length - δ)),
    lt_min (Real.sigmoid_pos _) (sub_pos.2 (Real.sigmoid_lt_one _)), fun k => ?_⟩
  have hk := lineMap_symm_slabVal_mem hE hr k
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [relabelMap_slabVal φ hE hr]
  · have hs : hE.homeo.symm (slabVal k).1 < δ :=
      (hE.symm_lt_iff ⟨by linarith [hδ.1], by linarith [hδ.2.2]⟩).2
        (h.trans_le (min_le_left _ _))
    exact congrArg (fun q => ((slabVal k).1, Prod.snd q))
      ((hcol _ hk).1 (hs.trans_le hδ.2.1))
  · have hs : M.length - δ < hE.homeo.symm (slabVal k).1 :=
      (hE.lt_symm_iff ⟨by linarith [hδ.2.2], by linarith [hδ.1]⟩).2
        (by linarith [min_le_right (Real.sigmoid δ) (1 - Real.sigmoid (M.length - δ))])
    exact congrArg (fun q => ((slabVal k).1, Prod.snd q))
      ((hcol _ hk).2 (show M.length - δ₀ < hE.homeo.symm (slabVal k).1 by linarith [hδ.2.1]))

/-- A relabelling read through two normalisers agrees on the slab. -/
theorem relabelMap_congr (φ : M.Relabelling N) {r r' : ℝ} {E F : ℝ → ℝ} (hE : IsNormaliser r E)
    (hF : IsNormaliser r' F) (hr : M.length + 1 ≤ r) (hr' : M.length + 1 ≤ r') (k : Slab M) :
    relabelMap φ hE (slabVal k) = relabelMap φ hF (slabVal k) := by
  obtain ⟨δ₀, hδ₀, hcol⟩ := φ.exists_collar
  set δ := min δ₀ 1
  have hδ : 0 < δ ∧ δ ≤ δ₀ ∧ δ ≤ 1 := ⟨lt_min hδ₀ one_pos, min_le_left _ _, min_le_right _ _⟩
  have hL := M.length_nonneg
  have hk := lineMap_symm_slabVal_mem hE hr k
  have hk' := lineMap_symm_slabVal_mem hF hr' k
  rw [relabelMap_slabVal φ hE hr, relabelMap_slabVal φ hF hr']
  refine congrArg (fun q => ((slabVal k).1, q)) ?_
  set t := (slabVal k).1
  set s₁ := M.length + δ with hs₁
  have m₀ : ∀ {ρ : ℝ}, M.length + 1 ≤ ρ → (0 : ℝ) ∈ Icc (-ρ) ρ ∧ s₁ ∈ Icc (-ρ) ρ := fun h =>
    ⟨⟨by linarith, by linarith⟩, by linarith [hδ.1], by linarith [hδ.2.2]⟩
  rcases le_or_gt t (Real.sigmoid 0) with h | h
  · have e : ∀ {ρ : ℝ} {G : ℝ → ℝ} (hG : IsNormaliser ρ G), M.length + 1 ≤ ρ →
        hG.homeo.symm t < δ := fun {ρ G} hG hρ =>
      (hG.symm_lt_iff ⟨by linarith [hδ.1], by linarith [hδ.2.2]⟩).2
        (h.trans_lt (Real.sigmoid_strictMono hδ.1))
    exact (congrArg Prod.snd ((hcol _ hk).1 ((e hE hr).trans_le hδ.2.1))).trans
      (congrArg Prod.snd ((hcol _ hk').1 ((e hF hr').trans_le hδ.2.1))).symm
  rcases lt_or_ge t (Real.sigmoid s₁) with h' | h'
  · rw [hE.symm_eq_symm hF (m₀ hr).1 (m₀ hr).2 (m₀ hr').1 (m₀ hr').2 ⟨h, h'⟩]
  · have e : ∀ {ρ : ℝ} {G : ℝ → ℝ} (hG : IsNormaliser ρ G), M.length + 1 ≤ ρ →
        M.length - δ₀ < hG.homeo.symm t := fun {ρ G} hG hρ => by
      have := (hG.lt_symm_iff (s := M.length) ⟨by linarith, by linarith⟩).2
        ((Real.sigmoid_strictMono (by linarith [hδ.1] : M.length < s₁)).trans_le h')
      linarith
    exact (congrArg Prod.snd ((hcol _ hk).2 (e hE hr))).trans
      (congrArg Prod.snd ((hcol _ hk').2 (e hF hr'))).symm

/-- A relabelling read through a normaliser is a map of the normalised bordisms. -/
theorem isSignedMap_relabelMap (φ : M.Relabelling N) {r : ℝ} {E : ℝ → ℝ} (hE : IsNormaliser r E)
    (hr : M.length + 1 ≤ r) :
    IsSignedMap (relabelMap φ hE) (normalise M).toSubmanifold (normalise N).toSubmanifold := by
  rw [normalise_eq M hE hr, normalise_eq N hE ((congrArg (· + 1) φ.length_eq).ge.trans hr)]
  exact φ.isSignedMap_toFun.conj _ _ _

/-- A relabelling gives a diffeomorphism of slabs, read through every normaliser as the relabelling,
which carries the collars over the bijections at the ends. -/
theorem exists_relabelDiffeo (φ : M.Relabelling N) :
    ∃ Φ : Slab M ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Slab N,
      (∀ (k : Slab M) {r : ℝ} {E : ℝ → ℝ} (hE : IsNormaliser r E), M.length + 1 ≤ r →
        slabVal (Φ k) = relabelMap φ hE (slabVal k)) ∧
      ∃ η > 0, (∀ p, p.1.1 0 < η →
          Φ (slabInCollar M p) = slabInCollar N (p.1, repDiffeo φ.source p.2)) ∧
        ∀ p, p.1.1 0 < η →
          Φ (slabOutCollar M p) = slabOutCollar N (p.1, repDiffeo φ.target p.2) := by
  obtain ⟨E, hE⟩ := exists_isNormaliser (M.length + 1)
  have hlN : N.length + 1 ≤ M.length + 1 := (congrArg (· + 1) φ.length_eq).ge
  set el := hE.lineMap BordismAmbient
  have hM := normalise_eq M hE le_rfl
  have hN := normalise_eq N hE hlN
  have hf := isSignedMap_relabelMap φ hE le_rfl
  have hg : IsSignedMap (el ∘ φ.invFun ∘ el.symm) (normalise N).toSubmanifold
      (normalise M).toSubmanifold :=
    isSignedMap_relabelMap φ.symm hE hlN
  have hto : ∀ k : Slab M, (el ∘ φ.toFun ∘ el.symm) (slabVal k) ∈ range (slabVal (M := N)) :=
    fun k => by
    rw [range_slabVal]
    refine ⟨hf.1 (slabVal_mem k).1, ?_, trivial⟩
    show (relabelMap φ hE (slabVal k)).1 ∈ Icc (0 : ℝ) 1
    rw [relabelMap_slabVal φ hE le_rfl]
    exact (slabVal_mem k).2.1
  have hfrom : ∀ k : Slab N, (el ∘ φ.invFun ∘ el.symm) (slabVal k) ∈ range (slabVal (M := M)) :=
    fun k => by
    rw [range_slabVal]
    refine ⟨hg.1 (slabVal_mem k).1, ?_, trivial⟩
    show (relabelMap φ.symm hE (slabVal k)).1 ∈ Icc (0 : ℝ) 1
    rw [relabelMap_slabVal φ.symm hE hlN]
    exact (slabVal_mem k).2.1
  set Φ : Slab M ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Slab N :=
    domainDiffeomorph isSmoothDomain_slabVal (fun k => (slabVal_mem k).1) isSmoothDomain_slabVal
      (fun k => (slabVal_mem k).1) hf.2.1 hg.2.1 hto hfrom
      (fun q hq => by
        rw [hM, mem_transport] at hq
        show el (φ.invFun (el.symm (el (φ.toFun (el.symm q))))) = q
        rw [el.symm_apply_apply, φ.left_inv hq]
        exact el.apply_symm_apply q)
      fun q hq => by
        rw [hN, mem_transport] at hq
        show el (φ.toFun (el.symm (el (φ.invFun (el.symm q))))) = q
        rw [el.symm_apply_apply, φ.right_inv hq]
        exact el.apply_symm_apply q
  have hΦ : ∀ k : Slab M, slabVal (Φ k) = relabelMap φ hE (slabVal k) := fun k =>
    domainDiffeomorph_apply _ _ _ _ _ _ _ _ _ _ k
  obtain ⟨m, hm, hcol⟩ := exists_relabelMap_collar φ hE le_rfl
  obtain ⟨η₁, hη₁, h₁⟩ := (isCollarProfile_slab M).exists_lt hm
  obtain ⟨η₂, hη₂, h₂⟩ := (isCollarProfile_slab N).exists_lt hm
  have hσ : ∀ r : EuclideanHalfSpace 1, r.1 0 < min η₁ η₂ →
      slabProfile M (halfLineCoord r) = slabProfile N (halfLineCoord r) ∧
        slabProfile M (halfLineCoord r) < m := fun r hr => by
    have e₁ := h₁ _ (halfLineCoord_nonneg r) (hr.trans_le (min_le_left _ _))
    have e₂ := h₂ _ (halfLineCoord_nonneg r) (hr.trans_le (min_le_right _ _))
    exact ⟨e₁.1.trans e₂.1.symm, e₁.2⟩
  refine ⟨Φ, fun k r F hF hr => (hΦ k).trans (relabelMap_congr φ hE hF le_rfl hr k),
    min η₁ η₂, lt_min hη₁ hη₂, fun p hp => ?_, fun p hp => ?_⟩ <;>
    refine isSmoothDomain_slabVal.injective ((hΦ _).trans ?_)
  · refine ((hcol (slabInCollar M p)).1 (hσ p.1 hp).2).trans ?_
    show (slabProfile M _, φ.source.toFun (X.toSubmanifold.incl p.2)) =
      (slabProfile N _, X'.toSubmanifold.incl (repDiffeo φ.source p.2))
    rw [(hσ p.1 hp).1, incl_repDiffeo]
  · refine ((hcol (slabOutCollar M p)).2 ?_).trans ?_
    · show 1 - m < 1 - slabProfile M (halfLineCoord p.1)
      linarith [(hσ p.1 hp).2]
    show (1 - slabProfile M _, φ.target.toFun (Y.toSubmanifold.incl p.2)) =
      (1 - slabProfile N _, Y'.toSubmanifold.incl (repDiffeo φ.target p.2))
    rw [(hσ p.1 hp).1, incl_repDiffeo]

/-- The map of slabs of a relabelling. -/
def relabelSlab (φ : M.Relabelling N) : Slab M → Slab N :=
  (exists_relabelDiffeo φ).choose

/-- The values of the map of slabs of a relabelling, through any normaliser. -/
theorem slabVal_relabelSlab (φ : M.Relabelling N) (k : Slab M) {r : ℝ} {E : ℝ → ℝ}
    (hE : IsNormaliser r E) (hr : M.length + 1 ≤ r) :
    slabVal (relabelSlab φ k) = relabelMap φ hE (slabVal k) :=
  (exists_relabelDiffeo φ).choose_spec.1 k hE hr

end Slabs

variable {X X' Y Y' : BordismPoints ℤˣ}

/-- The bijection of signed points as a tight morphism. -/
def repTight (e : X.DiffeoRep X') :
    Tight (CobBicat.of (orientedPoints X)) (CobBicat.of (orientedPoints X')) :=
  ⟨repDiffeo e, (Manifold.Orientation.preserves_ofOther_iff _ _ _).2
    (e.isSignedMap_toFun.isOrientationPreserving fun p => (incl_repDiffeo e p).symm)⟩

/-- Two bijections with the same values have the same tight morphism. -/
theorem repTight_congr {e e' : X.DiffeoRep X'}
    (h : EqOn e.toFun e'.toFun X.toSubmanifold.carrier) : repTight e = repTight e' :=
  ClosedOrientedManifold.OrientedDiffeo.ext fun p => X'.toSubmanifold.incl_injective
    ((incl_repDiffeo e p).trans
      ((h (X.toSubmanifold.incl_mem p)).trans (incl_repDiffeo e' p).symm))

/-- The tight morphism of the identity. -/
theorem repTight_refl (X : BordismPoints ℤˣ) :
    repTight (BordismPoints.DiffeoRep.refl X) = Tight.refl _ :=
  ClosedOrientedManifold.OrientedDiffeo.ext fun p => X.toSubmanifold.incl_injective
    (incl_repDiffeo (BordismPoints.DiffeoRep.refl X) p)

/-- The slab of a Moore bordism, as a 1-morphism. -/
abbrev slabHom (M : MooreBordism X Y) :
    CobBicat.of (orientedPoints X) ⟶ CobBicat.of (orientedPoints Y) :=
  orientedSlab M

variable {M : MooreBordism X Y} {N : MooreBordism X' Y'}

/-- The map of slabs lies over the bijections at the ends. -/
theorem isCellMap_relabelSlab (φ : M.Relabelling N) :
    IsCellMap (f := orientedSlab M) (g := orientedSlab N) (repTight φ.source) (repTight φ.target)
      (relabelSlab φ) := by
  obtain ⟨E, hE⟩ := exists_isNormaliser (M.length + 1)
  set Φ := (exists_relabelDiffeo φ).choose
  obtain ⟨η, hη, hi, ho⟩ := (exists_relabelDiffeo φ).choose_spec.2
  exact ⟨Φ, fun _ => rfl, preserves_comap_domainMap contMDiff_slabPoint
    bijective_mfderiv_slabPoint contMDiff_slabPoint bijective_mfderiv_slabPoint Φ.contMDiff
    (isSignedMap_relabelMap φ hE le_rfl) (fun k => slabVal_relabelSlab φ k hE le_rfl),
    η, hη, hi, ho⟩

end Bridge.Bord2
