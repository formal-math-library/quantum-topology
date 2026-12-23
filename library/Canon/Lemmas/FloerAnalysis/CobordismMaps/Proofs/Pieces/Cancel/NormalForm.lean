/-
The normal form of a birth in a product piece.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.Cancel.LevelIso
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.Cancel.Straighten
import Canon.Lemmas.Manifold.IsotopyAlongPath
import Mathlib.Analysis.Convex.Contractible

/-!
# The normal form of a birth in a product piece

A birth inserted in the coordinate of the interval of a product cobordism is, up to an
isomorphism of pieces over the identity below, a birth in a product chart away from the base
point with the vertical arc: the slices are straightened, then moved by an isotopy below the
birth which takes the base point out of the ball and by one above which closes its track.

## Main results

* `FloerAnalysis.Cancel.exists_isIso_birthHeight`: the normal form.
-/

open scoped Manifold ContDiff unitInterval
open Set Function Metric Manifold HandleCalculus.BirthModel

noncomputable section

namespace FloerAnalysis.Cancel

section Height

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Slice M] [IsManifold (𝓡 3) ∞ M]
  {e : OpenPartialHomeomorph M Slice} {j : ℕ} {a c t : ℝ}

omit [ChartedSpace Slice M] [IsManifold (𝓡 3) ∞ M] in
/-- Outside the window of the birth the height is the coordinate of the interval. -/
theorem birthHeight_of_le_abs (ha : 0 < a) (x : M) (ht : 45000 * a ≤ |t - c|) :
    birthHeight e j a c t x = t := by
  rw [birthHeight]
  split_ifs with hx
  · set s : Fin 3 → ℝ := Canon.morseSign j
    have hs : ∀ i, s i ^ 2 = 1 := HandleCalculus.morseSign_sq j
    have h45 : 45000 ≤ |(t - c) / a| := by rwa [abs_div, abs_of_pos ha, le_div_iff₀ ha]
    have h46 : 46 ≤ ‖boxPoint s ((t - c) / a) (e x)‖ := not_lt.1 fun h => by
      have := (abs_flat_lt hs h).1
      rw [flat_boxPoint] at this
      linarith
    rw [height_zero_eq_flat _ (by nlinarith), flat_boxPoint]
    field_simp
    ring
  · rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- A diffeomorphism carries the birth in the chart to that in the carried chart. -/
theorem birthHeight_transEquiv (B : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (x : M) :
    birthHeight (B.symm.toHomeomorph.toOpenPartialHomeomorph.trans e) j a c t (B x) =
      birthHeight e j a c t x := by
  have hmem : B x ∈ (B.symm.toHomeomorph.toOpenPartialHomeomorph.trans e).source ↔ x ∈ e.source :=
    ⟨fun h => B.symm_apply_apply x ▸ h.2, fun h => ⟨mem_univ _, by
      show B.symm (B x) ∈ e.source
      rwa [B.symm_apply_apply]⟩⟩
  rw [birthHeight, birthHeight]
  by_cases hx : x ∈ e.source
  · rw [if_pos (hmem.2 hx), if_pos hx]
    show a * height _ 0 (boxPoint _ _ (e (B.symm (B x)))) + c = _
    rw [B.symm_apply_apply]
  · rw [if_neg (mt hmem.1 hx), if_neg hx]

end Height

variable {X : BasedThreeManifold}

/-- A compact proper part of a connected three-manifold leaves a point outside. -/
theorem exists_notMem_core (e : OpenPartialHomeomorph X.carrier Slice) (he : e.target = ball 0 47) :
    ∃ p, p ∉ e.symm '' closedBall 0 46 := by
  obtain ⟨q, hq⟩ := exists_norm_eq Slice (show (0 : ℝ) ≤ 93 / 2 by norm_num)
  have hq47 : q ∈ e.target := he ▸ mem_ball_zero_iff.2 (by linarith)
  refine ⟨e.symm q, ?_⟩
  rintro ⟨q', hq', h⟩
  have hq'47 : q' ∈ e.target := he ▸ mem_ball_zero_iff.2
    ((mem_closedBall_zero_iff.1 hq').trans_lt (by norm_num))
  rw [e.symm.injOn hq'47 hq47 h, mem_closedBall_zero_iff, hq] at hq'
  norm_num at hq'

/-- A path followed along an isotopy whose track of the end is the path backwards is
null-homotopic. -/
theorem homotopic_refl_of_closing {M : Type*} [TopologicalSpace M] {x z : M} {χ : ℝ → M → M}
    (hχ : Continuous fun q : ℝ × M => χ q.1 q.2) (hχ0 : ∀ y, χ 0 y = y) (γ : Path x z)
    (δ : Path z x) (hδ : ∀ t : I, δ t = χ t z) (hδγ : δ.Homotopic γ.symm) {ρ : I → ℝ}
    (hρ : Continuous ρ) (hρ0 : ρ 0 = 0) (hρ1 : ρ 1 = 1)
    (ℓ : Path x x) (hℓ : ∀ t, ℓ t = χ (ρ t) (γ t)) : ℓ.Homotopic (Path.refl x) := by
  -- the loop and the two halves are the images of two paths of the square
  let G : C(ℝ × ℝ, M) := ⟨fun q => χ q.1 (γ.extend q.2),
    hχ.comp (continuous_fst.prodMk (γ.continuous_extend.comp continuous_snd))⟩
  let p₀ : Path ((0 : ℝ), (0 : ℝ)) (1, 1) :=
    { toFun := fun t => (ρ t, (t : ℝ))
      continuous_toFun := hρ.prodMk continuous_subtype_val
      source' := Prod.ext hρ0 rfl
      target' := Prod.ext hρ1 rfl }
  let pγ : Path ((0 : ℝ), (0 : ℝ)) (0, 1) :=
    { toFun := fun t => (0, (t : ℝ))
      continuous_toFun := continuous_const.prodMk continuous_subtype_val
      source' := rfl
      target' := rfl }
  let pχ : Path ((0 : ℝ), (1 : ℝ)) (1, 1) :=
    { toFun := fun t => ((t : ℝ), 1)
      continuous_toFun := continuous_subtype_val.prodMk continuous_const
      source' := rfl
      target' := rfl }
  have h₀ : G (0, 0) = x := (hχ0 _).trans γ.extend_zero
  have h₁ : G (1, 1) = x := by
    show χ ((1 : I) : ℝ) (γ.extend 1) = x
    rw [γ.extend_one, ← hδ]
    exact δ.target
  have hsq := ((SimplyConnectedSpace.paths_homotopic p₀ (pγ.trans pχ)).map G).pathCast
    h₀.symm h₁.symm
  have e₀ : (p₀.map G.continuous).cast h₀.symm h₁.symm = ℓ :=
    Path.ext (funext fun t => ((hℓ t).trans (congrArg _ (γ.extend_apply t.2).symm)).symm)
  have hγ' : ∀ r : I, G (pγ r) = γ r := fun r => (hχ0 _).trans (γ.extend_apply r.2)
  have hχ' : ∀ r : I, G (pχ r) = δ r := fun r =>
    (congrArg (χ r) γ.extend_one).trans (hδ r).symm
  have e₁ : ((pγ.trans pχ).map G.continuous).cast h₀.symm h₁.symm = γ.trans δ :=
    Path.ext (funext fun t => by
      simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
      split_ifs
      · exact hγ' _
      · exact hχ' _)
  rw [e₀, e₁] at hsq
  exact hsq.trans (((Path.Homotopic.refl γ).hcomp hδγ).trans (Path.Homotopic.trans_symm γ))

/-- **Closing the track of the base point.**  An isotopy at rest below `l` is followed by one
below `l` ending at a diffeomorphism which takes `p` to the base point and one above `u` after
which the base point has run through a null-homotopic loop. -/
theorem exists_closingIsotopy {Φ : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier}
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × X.carrier => Φ q.1 q.2)
    (hΦ' : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × X.carrier => (Φ q.1).symm q.2)
    {l u : ℝ} (hlow : 0 < l) (hlu : l ≤ u) (hhigh : u < 1)
    (hΦlow : ∀ t x, t ≤ l → Φ t x = x) (p : X.carrier) :
    ∃ (B : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier) (Λ : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier)
      (ℓ : Path X.basepoint X.basepoint),
      B p = X.basepoint ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × X.carrier => Λ q.1 q.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × X.carrier => (Λ q.1).symm q.2) ∧
      (∀ t x, t < l / 2 → Λ t x = x) ∧ Λ 1 X.basepoint = X.basepoint ∧
      (∀ t : I, ℓ t = Λ t X.basepoint) ∧ ℓ.Homotopic (Path.refl X.basepoint) ∧
      ∀ t x, l ≤ t → t ≤ u → Λ t x = B ((Φ t).symm x) := by
  have hΦ0 : ∀ x, Φ 0 x = x := fun x => hΦlow 0 x hlow.le
  -- the base point is pushed out of the ball below the birth
  have : LocallyPathConnectedSpace X.carrier :=
    ChartedSpace.locallyPathConnectedSpace Slice X.carrier
  have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨B, hB, hB', -, hB0, -, δB, hδB, -⟩ :=
    exists_isotopy_track_homotopic X.orientation (PathConnectedSpace.somePath p X.basepoint)
  set lam : ℝ → ℝ := fun t => Real.smoothTransition (2 * t / l - 1)
  have hlams : ContDiff ℝ ∞ lam := Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const)
  have hlam0 : ∀ t, t ≤ l / 2 → lam t = 0 := fun t ht => by
    refine Real.smoothTransition.zero_of_nonpos ?_
    rw [sub_nonpos, div_le_one hlow]
    linarith
  have hlam1 : ∀ t, l ≤ t → lam t = 1 := fun t ht => by
    refine Real.smoothTransition.one_of_one_le ?_
    rw [le_sub_iff_add_le, le_div_iff₀ hlow]
    linarith
  -- the track of the base point, closed above the birth
  let γ : Path X.basepoint (B 1 ((Φ 1).symm X.basepoint)) :=
    { toFun := fun t => B (lam t) ((Φ t).symm X.basepoint)
      continuous_toFun := hB.continuous.comp ((hlams.continuous.comp continuous_subtype_val).prodMk
        (hΦ'.continuous.comp (continuous_subtype_val.prodMk continuous_const)))
      source' := by
        show B (lam 0) ((Φ 0).symm X.basepoint) = X.basepoint
        rw [hlam0 0 (by linarith), hB0]
        exact (Φ 0).injective (((Φ 0).apply_symm_apply _).trans (hΦ0 _).symm)
      target' := by
        show B (lam 1) ((Φ 1).symm X.basepoint) = _
        rw [hlam1 1 (by linarith)] }
  obtain ⟨χ, hχ, hχ', -, hχ0, -, δχ, hδχ, hδχγ⟩ :=
    exists_isotopy_track_homotopic X.orientation γ.symm
  set ρ : ℝ → ℝ := fun t =>
    Real.smoothTransition ((t - u) / (1 - u))
  have hρs : ContDiff ℝ ∞ ρ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hρ0 : ∀ t, t ≤ u → ρ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hρ1 : ρ 1 = 1 := Real.smoothTransition.one_of_one_le (by
    rw [div_self (by linarith)])
  obtain ⟨Λ, hΛapp, hΛsymm⟩ : ∃ Λ : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier,
      (∀ t x, Λ t x = χ (ρ t) (B (lam t) ((Φ t).symm x))) ∧
        ∀ t x, (Λ t).symm x = Φ t ((B (lam t)).symm ((χ (ρ t)).symm x)) :=
    ⟨fun t => ((Φ t).symm.trans (B (lam t))).trans (χ (ρ t)), fun _ _ => rfl, fun _ _ => rfl⟩
  have hρm : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun q : ℝ × X.carrier => ρ q.1 :=
    hρs.contMDiff.comp contMDiff_fst
  have hlamm : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun q : ℝ × X.carrier => lam q.1 :=
    hlams.contMDiff.comp contMDiff_fst
  have hΛs : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × X.carrier => Λ q.1 q.2 := by
    simp only [hΛapp]
    exact hχ.comp (hρm.prodMk (hB.comp (hlamm.prodMk hΦ')))
  have hΛs' : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : ℝ × X.carrier => (Λ q.1).symm q.2 := by
    simp only [hΛsymm]
    exact hΦ.comp (contMDiff_fst.prodMk
      (hB'.comp (hlamm.prodMk (hχ'.comp (hρm.prodMk contMDiff_snd)))))
  have hΛlow : ∀ t x, t < l / 2 → Λ t x = x := fun t x ht => by
    rw [hΛapp, hρ0 t (by linarith), hχ0, hlam0 t ht.le, hB0]
    exact (Φ t).injective (((Φ t).apply_symm_apply _).trans (hΦlow _ _ (by linarith)).symm)
  have hΛ1 : Λ 1 X.basepoint = X.basepoint := by
    rw [hΛapp, hρ1, hlam1 1 (by linarith)]
    exact (hδχ 1).symm.trans δχ.target
  let ℓ : Path X.basepoint X.basepoint :=
    { toFun := fun t => Λ t X.basepoint
      continuous_toFun := hΛs.continuous.comp (continuous_subtype_val.prodMk continuous_const)
      source' := hΛlow _ _ (by show (0 : ℝ) < _; linarith)
      target' := hΛ1 }
  have hnull : ℓ.Homotopic (Path.refl X.basepoint) :=
    homotopic_refl_of_closing (χ := fun t x => χ t x) hχ.continuous hχ0 γ δχ hδχ hδχγ
      (hρs.continuous.comp continuous_subtype_val)
      (hρ0 0 (by linarith)) hρ1 ℓ fun t => hΛapp t X.basepoint
  refine ⟨B 1, Λ, ℓ, (hδB 1).symm.trans δB.target, hΛs, hΛs', hΛlow, hΛ1, fun _ => rfl, hnull,
    fun t x h₁ h₂ => ?_⟩
  rw [hΛapp, hρ0 t h₂, hχ0, hlam1 t h₁]

/-- **The normal form of a birth in a product piece.**  It is, over the identity below and a
based diffeomorphism over which the product piece itself is isomorphic, a birth in a product
chart off the base point. -/
theorem exists_isIso_birthHeight {f g : (BasedCobordism.product X).bordism.carrier → ℝ} {j : ℕ}
    (hf : ∀ p : Icc (0 : ℝ) 1 × X.carrier, f p = p.1)
    (hb : Piece.IsBirth (BasedCobordism.product X) f g j) :
    ∃ (e : OpenPartialHomeomorph X.carrier Slice) (a c : ℝ) (d : BasedDiffeomorphism X X),
      j ≤ 3 ∧ 0 < a ∧ 0 < c - 45000 * a ∧ c + 45000 * a < 1 ∧ e.target = ball 0 47 ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ e e.source ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ e.symm e.target ∧
      X.basepoint ∉ e.symm '' closedBall 0 46 ∧
      Piece.IsIso (⟨BasedCobordism.product X, g⟩ : Piece X X)
        ⟨BasedCobordism.product X, fun p : Icc (0 : ℝ) 1 × X.carrier =>
          birthHeight e j a c p.1 p.2⟩ (BasedDiffeomorphism.id X) d ∧
      Piece.IsIso (⟨BasedCobordism.product X, f⟩ : Piece X X)
        ⟨BasedCobordism.product X, f⟩ (BasedDiffeomorphism.id X) d := by
  obtain ⟨a, c, ψ₀, hj, ha, hint, hψ₀, hψ₀', hball, hfl, hhe, hout⟩ := hb
  set C := BordismB.cylinderDiffeomorph X.toClosedOrientedManifold
  let ψ : OpenPartialHomeomorph (Icc (0 : ℝ) 1 × X.carrier) (Space 3) :=
    C.symm.toHomeomorph.toOpenPartialHomeomorph.trans ψ₀
  have hψ : ContMDiffOn ((𝓡∂ 1).prod (𝓡 3)) (𝓡 4) ∞ ψ ψ.source :=
    hψ₀.comp C.symm.contMDiff.contMDiffOn fun p hp => hp.2
  have hψ' : ContMDiffOn (𝓡 4) ((𝓡∂ 1).prod (𝓡 3)) ∞ ψ.symm ψ.target :=
    C.contMDiff.comp_contMDiffOn (hψ₀'.mono fun q hq => hq.1)
  have htarget : closedBall 0 128 ⊆ ψ.target := fun q hq =>
    ⟨hball hq, mem_univ _⟩
  have hsrc : ∀ p ∈ ψ.source, (p.1 : ℝ) ∈ Ioo (0 : ℝ) 1 := fun p hp => by
    have hi := hint hp.2
    refine ⟨lt_of_le_of_ne p.1.2.1 fun h => ?_, lt_of_le_of_ne p.1.2.2 fun h => ?_⟩
    · refine ((𝓡∂ 4).disjoint_interior_boundary).le_bot ⟨hi, ?_⟩
      refine (Set.ext_iff.1 (BordismB.cylinder X.toClosedOrientedManifold).boundary_eq p).2
        (Or.inl ((Set.ext_iff.1
          (BordismB.cylinderHeight_preimage_zero X.toClosedOrientedManifold) p).1 ?_))
      exact (BordismB.cylinderHeight_symm_apply X.toClosedOrientedManifold p.1 p.2).trans h.symm
    · refine ((𝓡∂ 4).disjoint_interior_boundary).le_bot ⟨hi, ?_⟩
      refine (Set.ext_iff.1 (BordismB.cylinder X.toClosedOrientedManifold).boundary_eq p).2
        (Or.inr ((Set.ext_iff.1
          (BordismB.cylinderHeight_preimage_one X.toClosedOrientedManifold) p).1 ?_))
      exact (BordismB.cylinderHeight_symm_apply X.toClosedOrientedManifold p.1 p.2).trans h
  obtain ⟨e, Φ, hΦ, hΦ', hΦ0, hΦlow, hΦhigh, hlow, hhigh, het, hes, hes', hg⟩ :=
    exists_straight_birth (g := fun p => g (C.symm p)) ha hsrc hψ hψ' htarget
      (fun p hp => (hf p).symm.trans (hfl _ hp.2)) (fun p hp => hhe _ hp.2)
      (fun p hp => (hout _ fun h => hp ⟨mem_univ _, h⟩).trans (hf p))
  obtain ⟨p, hp⟩ := exists_notMem_core e het
  obtain ⟨B, Λ, ℓ, hBp, hΛs, hΛs', hΛlow, hΛ1, hℓ, hnull, hmid⟩ :=
    exists_closingIsotopy hΦ hΦ' hlow (by linarith) hhigh hΦlow p
  let e' := B.symm.toHomeomorph.toOpenPartialHomeomorph.trans e
  have hbase : X.basepoint ∉ e'.symm '' closedBall 0 46 := by
    rintro ⟨q, hq, h⟩
    refine hp ⟨q, hq, B.injective ?_⟩
    exact (show B (e.symm q) = X.basepoint from h).trans hBp.symm
  obtain ⟨d, hd⟩ := exists_basedDiffeomorphism_of_isotopy hΛs
    (fun x => hΛlow _ x (by linarith)) hΛ1
  have hmove : ∀ (t : ℝ) (x : X.carrier),
      birthHeight e' j a c t (Λ t x) = birthHeight e j a c t ((Φ t).symm x) := fun t x => by
    by_cases ht : 45000 * a ≤ |t - c|
    · rw [birthHeight_of_le_abs ha _ ht, birthHeight_of_le_abs ha _ ht]
    · obtain ⟨h₁, h₂⟩ := abs_lt.1 (not_le.1 ht)
      rw [hmid t x (by linarith) (by linarith)]
      exact birthHeight_transEquiv _ _
  refine ⟨e', a, c, d, hj, ha, hlow, hhigh, ?_, ?_, ?_, hbase,
    exists_levelIso hΛs hΛs' (half_pos hlow) hΛlow hℓ hnull hd g _ fun t x => ?_,
    exists_levelIso hΛs hΛs' (half_pos hlow) hΛlow hℓ hnull hd f f fun t x => ?_⟩
  · simp [e', het]
  · exact hes.comp B.symm.contMDiff.contMDiffOn fun x hx => hx.2
  · exact B.contMDiff.comp_contMDiffOn (hes'.mono fun q hq => hq.1)
  · exact (hmove _ _).trans (hg t x).symm
  · exact (hf (t, Λ t x)).trans (hf (t, x)).symm

end FloerAnalysis.Cancel
