/-
Tests for isotopies of isomorphisms of world sheets.
-/
import Canon.DefectTQFT.FRS.Isotopy
import Canon.DefectTQFT.FRS.Symmetry.Sanity
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutSheet.Maps
import Canon.Lemmas.DefectTQFT.FRS.FlatSquares
import Mathlib.Topology.Separation.Connected

/-!
# Tests for isotopic isomorphisms

Being isotopic is an equivalence.  Isotopic isomorphisms are homotopic and permute the bulk
insertions alike, so the half turn that exchanges the two insertions of the round sphere is not
isotopic to the identity.  The half turn of the disc without insertions is.
-/

noncomputable section

universe w v u

namespace DefectTQFT.FRS.IsotopySanity

open CategoryTheory MonoidalCategory MonObj Set SymmetrySanity
open MonotoneInterpolation (switch switch_of_le switch_of_ge contDiff_switch)
open scoped ContDiff Manifold Topology

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X Y : WorldSheet k A} {f g h : WorldSheet.Iso X Y}

theorem isIsotopic_refl (f : WorldSheet.Iso X Y) : f.IsIsotopic f :=
  ⟨fun _ => f, rfl, rfl, f.toDiffeomorph.contMDiff.comp contMDiff_snd⟩

theorem isIsotopic_symm (hfg : f.IsIsotopic g) : g.IsIsotopic f := by
  obtain ⟨F, h0, h1, hF⟩ := hfg
  refine ⟨fun t => F (1 - t), by simpa using h1, by simpa using h0, ?_⟩
  exact hF.comp ((((contDiff_const.sub contDiff_id).contMDiff).comp contMDiff_fst).prodMk
    contMDiff_snd)

theorem isIsotopic_trans (hfg : f.IsIsotopic g) (hgh : g.IsIsotopic h) : f.IsIsotopic h := by
  obtain ⟨F, hF0, hF1, hF⟩ := hfg
  obtain ⟨G, hG0, hG1, hG⟩ := hgh
  have h13 : (0 : ℝ) < 1 / 3 := by norm_num
  have h23 : (2 / 3 : ℝ) < 1 := by norm_num
  set K : ℝ → WorldSheet.Iso X Y :=
    fun t => if t ≤ 1 / 2 then F (switch 0 (1 / 3) t) else G (switch (2 / 3) 1 t) with hK
  have hleft : ∀ t < 2 / 3, K t = F (switch 0 (1 / 3) t) := fun t ht => by
    by_cases h' : t ≤ 1 / 2
    · exact if_pos h'
    · simp only [hK, if_neg h', switch_of_le h23 ht.le, hG0,
        switch_of_ge h13 (by linarith [not_le.1 h'] : (1 / 3 : ℝ) ≤ t), hF1]
  have hright : ∀ t, 1 / 3 < t → K t = G (switch (2 / 3) 1 t) := fun t ht => by
    by_cases h' : t ≤ 1 / 2
    · simp only [hK, if_pos h', switch_of_ge h13 ht.le, hF1,
        switch_of_le h23 (by linarith : t ≤ 2 / 3), hG0]
    · exact if_neg h'
  refine ⟨K, ?_, ?_, fun p => ?_⟩
  · rw [hleft 0 (by norm_num), switch_of_le h13 le_rfl, hF0]
  · rw [hright 1 (by norm_num), switch_of_ge h23 le_rfl, hG1]
  · rcases lt_or_ge p.1 (1 / 2) with hp | hp
    · refine ((hF.comp (((contDiff_switch 0 (1 / 3)).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd)) p).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually_lt_const
        (show p.1 < 2 / 3 by linarith)] with q hq
      simp only [Function.comp_apply, hleft _ hq]
    · refine ((hG.comp (((contDiff_switch (2 / 3) 1).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd)) p).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.eventually_const_lt
        (show 1 / 3 < p.1 by linarith)] with q hq
      simp only [Function.comp_apply, hright _ hq]

/-- Isotopic isomorphisms are homotopic as maps of the surfaces. -/
theorem homotopic (hfg : f.IsIsotopic g) :
    (f.toDiffeomorph.toHomeomorph : C(X.carrier, Y.carrier)).Homotopic
      g.toDiffeomorph.toHomeomorph := by
  obtain ⟨F, rfl, rfl, hF⟩ := hfg
  exact ⟨⟨⟨fun p => (F p.1).toDiffeomorph p.2, hF.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩,
    fun _ => rfl, fun _ => rfl⟩⟩

/-- Isotopic isomorphisms permute the bulk insertions in the same way. -/
theorem bulkEquiv_eq (hfg : f.IsIsotopic g) (b : X.Bulk) : f.bulkEquiv b = g.bulkEquiv b := by
  obtain ⟨F, rfl, rfl, hF⟩ := hfg
  set c : ℝ → Y.carrier := fun t => (F t).toDiffeomorph (X.bulkPt b) with hc
  have hcc : Continuous c := hF.continuous.comp (continuous_id.prodMk continuous_const)
  have hsub : range c ⊆ range Y.bulkPt := range_subset_iff.2 fun t =>
    ⟨_, ((F t).map_bulkPt b).symm⟩
  have hone : (range c).Subsingleton := not_nontrivial_iff.1 fun hn =>
    IsPreconnected.infinite_of_nontrivial (isPreconnected_range hcc) hn
      ((finite_range _).subset hsub)
  refine Y.bulkPt_injective ?_
  rw [← (F 0).map_bulkPt b, ← (F 1).map_bulkPt b]
  exact hone (mem_range_self 0) (mem_range_self 1)

/-- The round sphere with two equal insertions has isomorphisms that are not isotopic, for
instance the half turn that exchanges the insertions and the identity. -/
theorem exists_not_isIsotopic (U : FGModuleCat ℚ)
    (φ : bulkFields ℚ (𝟙_ (FGModuleCat ℚ)) U U) :
    ∃ f g : WorldSheet.Iso (RoundSheets.spherePair (fun _ => φ.1) fun _ => φ.2)
        (RoundSheets.spherePair (fun _ => φ.1) fun _ => φ.2),
      ¬ f.IsIsotopic g := by
  obtain ⟨f, hf, -⟩ := exists_iso_exchanging U φ
  exact ⟨f, idIso _, fun hi => Bool.false_ne_true ((hf true).symm.trans (bulkEquiv_eq hi true))⟩

section Disc

open DefectTQFT.FlatDisc

/-- The rotation of the plane through an angle. -/
def rotate (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos t * p.1 - Real.sin t * p.2, Real.sin t * p.1 + Real.cos t * p.2)

theorem rotate_mem {p : ℝ × ℝ} (t : ℝ) (hp : p ∈ disc) : rotate t p ∈ disc := by
  have h : (rotate t p).1 ^ 2 + (rotate t p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
    simp only [rotate]
    linear_combination (p.1 ^ 2 + p.2 ^ 2) * Real.sin_sq_add_cos_sq t
  exact h.trans_le hp

theorem rotate_rotate (s t : ℝ) (p : ℝ × ℝ) : rotate s (rotate t p) = rotate (s + t) p := by
  ext <;> simp only [rotate, Real.cos_add, Real.sin_add] <;> ring

theorem rotate_zero (p : ℝ × ℝ) : rotate 0 p = p := by simp [rotate]

theorem contDiff_rotate : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => rotate q.1 q.2 :=
  (((Real.contDiff_cos.comp contDiff_fst).mul (contDiff_fst.comp contDiff_snd)).sub
    ((Real.contDiff_sin.comp contDiff_fst).mul (contDiff_snd.comp contDiff_snd))).prodMk
    (((Real.contDiff_sin.comp contDiff_fst).mul (contDiff_fst.comp contDiff_snd)).add
    ((Real.contDiff_cos.comp contDiff_fst).mul (contDiff_snd.comp contDiff_snd)))

/-- The rotation of the flat disc through an angle. -/
def discRotate (t : ℝ) (x : Carrier) : Carrier :=
  flatPt (rotate t (flatCoord x))

theorem flatCoord_discRotate (t : ℝ) (x : Carrier) :
    flatCoord (discRotate t x) = rotate t (flatCoord x) :=
  flatCoord_flatPt (rotate_mem t (flatCoord_mem x))

theorem contMDiff_discRotate :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun q : ℝ × Carrier => discRotate q.1 q.2 := by
  have h : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ × (ℝ × ℝ)) ∞
      fun q : ℝ × Carrier => (q.1, flatCoord q.2) :=
    contMDiff_fst.prodMk_space (contMDiff_flatCoord.comp contMDiff_snd)
  have h1 : ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : ℝ × (ℝ × ℝ) => rotate q.1 q.2 :=
    contDiff_rotate.contMDiff
  have h2 := h1.comp h
  exact contMDiffOn_flatPt.comp_contMDiff h2 fun q => rotate_mem q.1 (flatCoord_mem q.2)

theorem contMDiff_discRotate_at (t : ℝ) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (discRotate t) := by
  have h : ContMDiff (𝓡∂ 2) (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ∞ fun x : Carrier => (t, x) :=
    contMDiff_const.prodMk contMDiff_id
  have h2 := contMDiff_discRotate.comp h
  exact h2

/-- A rotation as a diffeomorphism. -/
def discTurn (t : ℝ) : Carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Carrier where
  toFun := discRotate t
  invFun := discRotate (-t)
  left_inv x := flatCoord_injective (by
    rw [flatCoord_discRotate, flatCoord_discRotate, rotate_rotate, neg_add_cancel, rotate_zero])
  right_inv x := flatCoord_injective (by
    rw [flatCoord_discRotate, flatCoord_discRotate, rotate_rotate, add_neg_cancel, rotate_zero])
  contMDiff_toFun := contMDiff_discRotate_at t
  contMDiff_invFun := contMDiff_discRotate_at (-t)

theorem flatDeriv_discRotate (t : ℝ) (x : Carrier) (v : TangentSpace (𝓡∂ 2) x) :
    flatDeriv (mfderiv (𝓡∂ 2) (𝓡∂ 2) (discRotate t) x v) = rotate t (flatDeriv v) := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := LinearMap.toContinuousLinearMap
    { toFun := rotate t
      map_add' := fun p q => by ext <;> simp [rotate] <;> ring
      map_smul' := fun c p => by ext <;> simp [rotate] <;> ring }
  have hf := contMDiff_flatCoord
  have h1 := ((hf.mdifferentiable (by simp) (discRotate t x)).hasMFDerivAt).comp x
    (((contMDiff_discRotate_at t).mdifferentiable (by simp) x).hasMFDerivAt)
  rw [show flatCoord ∘ discRotate t = L ∘ flatCoord from funext (flatCoord_discRotate t)] at h1
  have h2 := L.hasFDerivAt.hasMFDerivAt.comp x ((hf.mdifferentiable (by simp) x).hasMFDerivAt)
  exact congrArg (fun M : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ => M v)
    (h1.mfderiv.symm.trans h2.mfderiv)

theorem preserves_discRotate (t : ℝ) :
    BordismB.planarDisc.orientation.Preserves BordismB.planarDisc.orientation (discRotate t) :=
  fun x => by
  obtain ⟨L, hL, -⟩ := BordismB.preserves_planarDiscVal x
  have hsurj : ∀ p, ∃ v : TangentSpace (𝓡∂ 2) x, flatDeriv v = p := fun p =>
    ⟨L.symm (toComplex p), by rw [flatDeriv_eq, ← hL]; exact
      (congrArg ofComplex (L.apply_symm_apply (toComplex p))).trans (ofComplex_toComplex p)⟩
  obtain ⟨u, hu⟩ := hsurj (0, 1)
  obtain ⟨v, hv⟩ := hsurj (1, 0)
  refine preservesAt_of_isPositivePair
    ((FlatDisc.isPositivePair_iff u v).2 (by rw [hu, hv]; norm_num))
    ((FlatDisc.isPositivePair_iff _ _).2 ?_)
  rw [flatDeriv_discRotate, flatDeriv_discRotate, hu, hv]
  simp only [rotate]
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- A rotation is an isomorphism of the disc without insertions. -/
def rotationIso (M : Mod C A) (t : ℝ) :
    WorldSheet.Iso (bareSheet (k := k) M) (bareSheet (k := k) M) where
  toDiffeomorph := discTurn t
  preserves := preserves_discRotate t
  bulkEquiv := Equiv.refl _
  map_bulkPt b := b.elim
  map_bulkVec b := b.elim
  bulkLeft_eq b := b.elim
  bulkRight_eq b := b.elim
  bulkField_eq b := b.elim
  bdryEquiv := Equiv.refl _
  map_bdryPt b := b.elim
  map_bdryVec b := b.elim
  bdryColour_eq b := b.elim
  bdrySource_eq b := b.elim
  bdryTarget_eq b := b.elim
  bdryField_eq b := b.elim
  segmentLabel_eq _ _ _ := rfl

/-- The half turn of the disc without insertions is isotopic to the trivial rotation, which moves
nothing, without being it. -/
theorem exists_isIsotopic_ne (M : Mod C A) :
    ∃ f g : WorldSheet.Iso (bareSheet (k := k) M) (bareSheet (k := k) M),
      f.IsIsotopic g ∧ f.toDiffeomorph ≠ g.toDiffeomorph := by
  have hm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × Carrier => Real.pi * q.1 :=
    ((contDiff_const.mul contDiff_id).contMDiff (f := fun x : ℝ => Real.pi * x)).comp contMDiff_fst
  have hF := contMDiff_discRotate.comp (hm.prodMk contMDiff_snd)
  refine ⟨rotationIso M 0, rotationIso M Real.pi,
    ⟨fun t => rotationIso M (Real.pi * t), by simp, by simp, hF⟩, fun h => ?_⟩
  have h0 : flatCoord (discRotate 0 (flatPt (1, 0))) =
      flatCoord (discRotate Real.pi (flatPt (1, 0))) :=
    congrArg (fun e : Carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Carrier => flatCoord (e (flatPt (1, 0)))) h
  rw [flatCoord_discRotate, flatCoord_discRotate, flatCoord_flatPt (by simp [disc])] at h0
  simp [rotate] at h0
  norm_num at h0

end Disc

end DefectTQFT.FRS.IsotopySanity

end
