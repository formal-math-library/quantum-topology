/-
The levels of a path of heights are followed by isotopies relative to the boundary.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.Reparam
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LevelFamily
import Canon.Lemmas.Manifold.Morse
import Canon.Lemmas.Manifold.MorseInvariance
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily

/-!
# Following the levels of a path of heights

Along a smooth path of heights `H t` of a based cobordism a closed set of values in the open unit
interval which are never critical is followed by a smooth family of diffeomorphisms `ψ t`, fixed
at the two ends: `H t ∘ ψ t` has the levels and the sides of `H 0` at these values.  Hence the
piece `H 1` is isomorphic to one with the levels of `H 0`, and on each part of `H 0` between two
such levels the functions of the path, read through the family, form a homotopy in any class
which contains the indices there.  For ordered heights the values are `1/3` and `2/3`, and the
three parts have their homotopies in the three classes.

## Main definitions

* `FloerAnalysis.Piece.IsFollowing`: a family of diffeomorphisms which follows the values.

## Main results

* `FloerAnalysis.Piece.exists_isFollowing`, `exists_isFollowing_of_isOrdered`: existence.
* `FloerAnalysis.Piece.IsFollowing.isIso`: the isomorphism at the end of the path.
* `FloerAnalysis.Piece.IsFollowing.exists_isCut`: a cut at a followed value.
* `FloerAnalysis.Piece.IsFollowing.exists_areHomotopicIn`: the homotopy on a part between two
  levels; `exists_areHomotopicIn_low`, `exists_areHomotopicIn_middle`,
  `exists_areHomotopicIn_high`: on the three parts of ordered heights.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold

noncomputable section

namespace FloerAnalysis

namespace Piece

variable {X X' Y Y' : BasedThreeManifold}

/-- The boundary points of a height have the values zero and one. -/
theorem IsHeight.isInteriorPoint_of_mem_Ioo {P : Piece X X'} (h : P.IsHeight)
    {x : P.cob.bordism.carrier} (hx : P.fn x ∈ Ioo (0 : ℝ) 1) : (𝓡∂ 4).IsInteriorPoint x := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  have hb' : x ∈ (𝓡∂ 4).boundary P.cob.bordism.carrier := hb
  rw [P.cob.bordism.boundary_eq, BordismB.image_inCollar_zero,
    BordismB.image_outCollar_zero] at hb'
  rcases hb' with h0 | h1
  · exact hx.1.ne' ((h.eq_zero_iff x).2 h0)
  · exact hx.2.ne ((h.eq_one_iff x).2 h1)

/-- A critical value of a height is neither zero nor one. -/
theorem IsHeight.mem_Ioo_of_isCriticalPoint {P : Piece X X'} (h : P.IsHeight)
    {x : P.cob.bordism.carrier} (hx : IsCriticalPoint (𝓡∂ 4) P.fn x) :
    P.fn x ∈ Ioo (0 : ℝ) 1 := by
  have hni := ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint x).1 (h.isInteriorPoint x hx)
  constructor
  · refine lt_of_le_of_ne (h.mem_Icc x).1 fun e => hni ?_
    obtain ⟨y, rfl⟩ := (h.eq_zero_iff x).1 e.symm
    show P.cob.bordism.inEnd y ∈ (𝓡∂ 4).boundary _
    rw [P.cob.bordism.boundary_eq]
    exact .inl ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
  · refine lt_of_le_of_ne (h.mem_Icc x).2 fun e => hni ?_
    obtain ⟨y, rfl⟩ := (h.eq_one_iff x).1 e
    show P.cob.bordism.outEnd y ∈ (𝓡∂ 4).boundary _
    rw [P.cob.bordism.boundary_eq]
    exact .inr ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩

/-- An ordered height has neither `1/3` nor `2/3` as a critical value. -/
theorem IsOrdered.not_mem_of_isCriticalPoint {P : Piece X X'} (h : P.IsOrdered)
    {x : P.cob.bordism.carrier} (hx : IsCriticalPoint (𝓡∂ 4) P.fn x) :
    P.fn x ∉ ({1 / 3, 2 / 3} : Set ℝ) := by
  obtain ⟨hl, hm, hh⟩ := h.2 x hx
  intro hc
  simp only [mem_insert_iff, mem_singleton_iff] at hc
  rcases (show morseIndexB (𝓡∂ 4) P.fn x ≤ 1 ∨ morseIndexB (𝓡∂ 4) P.fn x = 2 ∨
      3 ≤ morseIndexB (𝓡∂ 4) P.fn x by omega) with e | e | e
  · rcases hc with hc | hc <;> linarith [hl e]
  · rcases hc with hc | hc <;> linarith [hm e]
  · rcases hc with hc | hc <;> linarith [hh e]

/-- The family `ψ` follows the values in `C` along the path `H`: it starts at the identity, fixes
the two ends and carries the levels and the sides of `H 0` at these values to those of `H t`. -/
structure IsFollowing (W : BasedCobordism X X') (H : ℝ → W.bordism.carrier → ℝ) (C : Set ℝ)
    (ψ : ℝ → W.bordism.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W.bordism.carrier) : Prop where
  /-- The family is smooth. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞
    (fun q : ℝ × W.bordism.carrier => ψ q.1 q.2)
  /-- It starts at the identity. -/
  apply_zero : ∀ x, ψ 0 x = x
  /-- It fixes a neighbourhood of the boundary. -/
  exists_fixed : ∃ V, IsOpen V ∧ (𝓡∂ 4).boundary W.bordism.carrier ⊆ V ∧
    ∀ t, ∀ x ∈ V, ψ t x = x
  /-- It follows the values. -/
  follows : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c ∈ C, ∀ x, (H t (ψ t x) = c ↔ H 0 x = c) ∧
    (H t (ψ t x) ≤ c ↔ H 0 x ≤ c) ∧ (c ≤ H t (ψ t x) ↔ c ≤ H 0 x)

variable {W : BasedCobordism X X'} {H : ℝ → W.bordism.carrier → ℝ} {C : Set ℝ}

/-- **Following the levels.**  A closed set of values in the open unit interval which are never
critical along a smooth path of heights is followed by a family of diffeomorphisms. -/
theorem exists_isFollowing
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, ℝ) ∞ (uncurry H))
    (hh : ∀ t ∈ Icc (0 : ℝ) 1, Piece.IsHeight ⟨W, H t⟩) (hC : IsClosed C)
    (hC01 : C ⊆ Ioo 0 1)
    (hcrit : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, IsCriticalPoint (𝓡∂ 4) (H t) x → H t x ∉ C) :
    ∃ ψ, IsFollowing W H C ψ := by
  obtain ⟨ψ, h1, h2, h3, h4⟩ := exists_diffeomorph_family_keeping_levels hH hC
    (fun t ht x hx => (hh t ht).isInteriorPoint_of_mem_Ioo (hC01 hx))
    (fun t ht x hx e => hcrit t ht x
      ⟨((hh t ht).contMDiff x).mdifferentiableAt (by simp), e⟩ hx)
  exact ⟨ψ, h1, h2, h3, h4⟩

/-- Along a path of ordered heights the values `1/3` and `2/3` are followed. -/
theorem exists_isFollowing_of_isOrdered
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, ℝ) ∞ (uncurry H))
    (ho : ∀ t ∈ Icc (0 : ℝ) 1, Piece.IsOrdered ⟨W, H t⟩) :
    ∃ ψ, IsFollowing W H {1 / 3, 2 / 3} ψ :=
  exists_isFollowing hH (fun t ht => (ho t ht).1) (Set.toFinite _).isClosed
    (by rintro c (rfl | rfl) <;> norm_num) fun t ht _ hx => (ho t ht).not_mem_of_isCriticalPoint hx

namespace IsFollowing

variable {ψ : ℝ → W.bordism.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W.bordism.carrier}
  (hψ : IsFollowing W H C ψ)
include hψ

/-- Boundary points stay. -/
theorem apply_of_isBoundary (t : ℝ) {x : W.bordism.carrier}
    (hx : x ∈ (𝓡∂ 4).boundary W.bordism.carrier) : ψ t x = x :=
  let ⟨_, _, hV, hfix⟩ := hψ.exists_fixed
  hfix t x (hV hx)

/-- The incoming end stays. -/
theorem apply_inEnd (t : ℝ) (x : X.carrier) :
    ψ t (W.bordism.inEnd x) = W.bordism.inEnd x :=
  hψ.apply_of_isBoundary t
    (W.bordism.boundary_eq ▸ .inl ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩)

/-- The outgoing end stays. -/
theorem apply_outEnd (t : ℝ) (y : X'.carrier) :
    ψ t (W.bordism.outEnd y) = W.bordism.outEnd y :=
  hψ.apply_of_isBoundary t
    (W.bordism.boundary_eq ▸ .inr ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩)

/-- The diffeomorphisms preserve the orientation. -/
theorem preserves (t : ℝ) : W.bordism.orientation.Preserves W.bordism.orientation (ψ t) :=
  W.bordism.orientation.preserves_of_diffeomorph_family ψ hψ.contMDiff
    (Diffeomorph.ext hψ.apply_zero) t

/-- Moving back the function along the family gives an isomorphic piece, over based
diffeomorphisms of the ends which are the identity. -/
theorem isIso (t : ℝ) (f : W.bordism.carrier → ℝ) {d : BasedDiffeomorphism X X}
    {d' : BasedDiffeomorphism X' X'} (hd : ∀ x, d x = x) (hd' : ∀ y, d' y = y) :
    Piece.IsIso ⟨W, f ∘ ψ t⟩ ⟨W, f⟩ d d' := by
  refine ⟨ψ t, hψ.preserves t, fun x => ?_, fun y => ?_, fun _ => rfl, ⟨?_⟩⟩
  · rw [hd]
    exact hψ.apply_inEnd t x
  · rw [hd']
    exact hψ.apply_outEnd t y
  · refine
      { toFun := fun p => ψ ((1 - (p.1 : ℝ)) * t) (W.arc p.2)
        continuous_toFun := ?_
        map_zero_left := fun u => ?_
        map_one_left := fun u => ?_
        prop' := fun s u hu => ?_ }
    · exact hψ.contMDiff.continuous.comp (((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).mul continuous_const).prodMk
          (W.arc.continuous.comp continuous_snd))
    · show ψ ((1 - ((0 : unitInterval) : ℝ)) * t) (W.arc u) = ψ t (W.arc u)
      simp
    · show ψ ((1 - ((1 : unitInterval) : ℝ)) * t) (W.arc u) = W.arc u
      simp [hψ.apply_zero]
    · show ψ ((1 - (s : ℝ)) * t) (W.arc u) = ψ t (W.arc u)
      rcases hu with rfl | hu
      · rw [W.arc.source, hψ.apply_inEnd, hψ.apply_inEnd]
      · rw [mem_singleton_iff.1 hu, W.arc.target, hψ.apply_outEnd, hψ.apply_outEnd]

/-- **The homotopy on a part between two levels.**  If `j` embeds a piece onto the part of `H 0`
between two of the values, with an increasing change `φ` of the value, then the functions of the
path read through the family and `φ` form a homotopy in every class containing the indices of
their critical points in that part. -/
theorem exists_areHomotopicIn
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, ℝ) ∞ (uncurry H))
    (hh : ∀ t ∈ Icc (0 : ℝ) 1, Piece.IsHeight ⟨W, H t⟩)
    (hcrit : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, IsCriticalPoint (𝓡∂ 4) (H t) x → H t x ∉ C)
    {Q : Piece Y Y'} (hQ : Q.IsHeight) {j : Q.cob.bordism.carrier → W.bordism.carrier}
    (hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j)
    (hjd : ∀ x, Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) j x)) {a b : ℝ}
    (ha : a ∈ C ∨ a = 0) (hb : b ∈ C ∨ b = 1) (hrange : range j = {x | H 0 x ∈ Icc a b})
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφd : ∀ t, 0 < deriv φ t) (h0 : φ 0 = a) (h1 : φ 1 = b)
    (hfn : ∀ x, H 0 (j x) = φ (Q.fn x)) {s : Set ℕ}
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, IsCriticalPoint (𝓡∂ 4) (H t) y → H t y ∈ Ioo a b →
      morseIndexB (𝓡∂ 4) (H t) y ∈ s) :
    ∃ g, AreHomotopicIn Q.cob s Q.fn g ∧ ∀ x, H 1 (ψ 1 (j x)) = φ (g x) := by
  have hm : StrictMono φ := strictMono_of_deriv_pos hφd
  -- the value is between the levels, and at a level only at the corresponding end
  have hval : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H t (ψ t (j x)) ∈ Icc a b ∧
      (H t (ψ t (j x)) = a ↔ Q.fn x = 0) ∧ (H t (ψ t (j x)) = b ↔ Q.fn x = 1) := by
    intro t ht x
    have hx : H 0 (j x) ∈ Icc a b := hrange.subset (mem_range_self x)
    have e0 : Q.fn x = 0 ↔ H 0 (j x) = a := by rw [hfn, ← h0, hm.injective.eq_iff]
    have e1 : Q.fn x = 1 ↔ H 0 (j x) = b := by rw [hfn, ← h1, hm.injective.eq_iff]
    have hend : ∀ c ∈ ({0, 1} : Set ℝ), H t (ψ t (j x)) = c ↔ H 0 (j x) = c := by
      have h00 := (hh 0 (left_mem_Icc.2 zero_le_one))
      have htt := hh t ht
      rintro c (rfl | rfl)
      · rw [show H t _ = 0 ↔ _ from htt.eq_zero_iff _, show H 0 _ = 0 ↔ _ from h00.eq_zero_iff _]
        exact ⟨fun ⟨y, hy⟩ => ⟨y, (ψ t).injective ((hψ.apply_inEnd t y).trans hy)⟩,
          fun ⟨y, hy⟩ => ⟨y, by rw [← hy, hψ.apply_inEnd]⟩⟩
      · rw [show H t _ = 1 ↔ _ from htt.eq_one_iff _, show H 0 _ = 1 ↔ _ from h00.eq_one_iff _]
        exact ⟨fun ⟨y, hy⟩ => ⟨y, (ψ t).injective ((hψ.apply_outEnd t y).trans hy)⟩,
          fun ⟨y, hy⟩ => ⟨y, by rw [← hy, hψ.apply_outEnd]⟩⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rcases ha with ha | rfl
      · exact (hψ.follows t ht a ha _).2.2.2 hx.1
      · exact ((hh t ht).mem_Icc _).1
    · rcases hb with hb | rfl
      · exact (hψ.follows t ht b hb _).2.1.2 hx.2
      · exact ((hh t ht).mem_Icc _).2
    · rw [e0]
      rcases ha with ha | rfl
      · exact (hψ.follows t ht a ha _).1
      · exact hend 0 (by simp)
    · rw [e1]
      rcases hb with hb | rfl
      · exact (hψ.follows t ht b hb _).1
      · exact hend 1 (by simp)
  have hIcc : Icc a b ⊆ range φ := by
    rw [← h0, ← h1]
    exact intermediate_value_univ 0 1 hφ.continuous
  let τ : ℝ → ℝ := Real.smoothTransition
  have hτ : ∀ t, τ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  let K : ℝ → Q.cob.bordism.carrier → ℝ := fun t x => H (τ t) (ψ (τ t) (j x))
  let G : ℝ → Q.cob.bordism.carrier → ℝ := fun t x => invFun φ (K t x)
  have hφG : ∀ t x, φ (G t x) = K t x := fun t x =>
    invFun_eq (hIcc (hval (τ t) (hτ t) x).1)
  have hK : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, ℝ) ∞ (uncurry K) := by
    have hτc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × Q.cob.bordism.carrier => τ q.1) :=
      Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
    exact hH.comp (hτc.prodMk (hψ.contMDiff.comp (hτc.prodMk (hj.comp contMDiff_snd))))
  have hGs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, ℝ) ∞ (uncurry G) := fun q =>
    ((MonotoneInterpolation.contDiffAt_invFun hφ hφd
      (hIcc (hval (τ q.1) (hτ q.1) q.2).1)).contMDiffAt).comp q (hK q)
  have hG0 : G 0 = Q.fn := funext fun x => by
    show invFun φ (H (τ 0) (ψ (τ 0) (j x))) = Q.fn x
    rw [show τ 0 = 0 from Real.smoothTransition.zero, hψ.apply_zero, hfn]
    exact leftInverse_invFun hm.injective _
  have hG1 : ∀ x, H 1 (ψ 1 (j x)) = φ (G 1 x) := fun x => by
    rw [hφG]
    show _ = H (τ 1) (ψ (τ 1) (j x))
    rw [show τ 1 = 1 from Real.smoothTransition.one]
  refine ⟨G 1, ⟨G, hGs, hG0, rfl, fun t _ => ?_⟩, hG1⟩
  set r := τ t
  have hr : r ∈ Icc (0 : ℝ) 1 := hτ t
  have hGt : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ (G t) :=
    hGs.comp (contMDiff_const.prodMk contMDiff_id)
  have hφat : ∀ x, ContDiffAt ℝ 2 φ (G t x) := fun x =>
    hφ.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)
  have hG2 : ∀ x, ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, ℝ) 2 (G t) x := fun x =>
    (hGt x).of_le (WithTop.coe_le_coe.2 le_top)
  have hpost : φ ∘ G t = H r ∘ (ψ r ∘ j) := funext (hφG t)
  have hbij : ∀ x, Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (ψ r ∘ j) x) := by
    intro x
    rw [mfderiv_comp x ((ψ r).mdifferentiable (by simp) _) ((hj x).mdifferentiableAt (by simp))]
    refine (((ψ r).isLocalDiffeomorph (j x)).mfderivToContinuousLinearEquiv
      (by simp)).bijective.comp ⟨hjd x, ?_⟩
    exact (LinearMap.injective_iff_surjective
      (f := ((show EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv (𝓡∂ 4) (𝓡∂ 4) j x) : _ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)))).1 (hjd x)
  -- a critical point lies over one of the path, strictly between the levels
  have hcr : ∀ x, IsCriticalPoint (𝓡∂ 4) (G t) x →
      IsCriticalPoint (𝓡∂ 4) (H r) (ψ r (j x)) ∧ H r (ψ r (j x)) ∈ Ioo a b := by
    intro x hx
    have hd : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, ℝ) (H r) (ψ r (j x)) :=
      ((hh r hr).contMDiff _).mdifferentiableAt (by simp)
    have hjx : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) (ψ r ∘ j) x :=
      ((ψ r).mdifferentiable (by simp) _).comp x ((hj x).mdifferentiableAt (by simp))
    have hc := (isCriticalPoint_postcomp_iff ((hG2 x).mdifferentiableAt (by norm_num))
      ((hφat x).differentiableAt (by norm_num)) (hφd _).ne').2 hx
    rw [hpost] at hc
    have hc' : IsCriticalPoint (𝓡∂ 4) (H r) (ψ r (j x)) := by
      refine ⟨hd, ContinuousLinearMap.ext fun w => ?_⟩
      obtain ⟨v, rfl⟩ := (hbij x).2 w
      have e := hc.2
      rw [mfderiv_comp x hd hjx] at e
      exact DFunLike.congr_fun e v
    have h01 : H r (ψ r (j x)) ∈ Ioo (0 : ℝ) 1 := (hh r hr).mem_Ioo_of_isCriticalPoint hc'
    refine ⟨hc', lt_of_le_of_ne (hval r hr x).1.1 fun e => ?_,
      lt_of_le_of_ne (hval r hr x).1.2 fun e => ?_⟩
    · rcases ha with ha | rfl
      · exact hcrit r hr _ hc' (e ▸ ha)
      · exact h01.1.ne e
    · rcases hb with hb | rfl
      · exact hcrit r hr _ hc' (e.symm ▸ hb)
      · exact h01.2.ne e
  have hint : ∀ x, IsCriticalPoint (𝓡∂ 4) (G t) x → (𝓡∂ 4).IsInteriorPoint x := fun x hx => by
    refine hQ.isInteriorPoint_of_mem_Ioo ⟨lt_of_le_of_ne (hQ.mem_Icc x).1 fun e => ?_,
      lt_of_le_of_ne (hQ.mem_Icc x).2 fun e => ?_⟩
    · exact (hcr x hx).2.1.ne' ((hval r hr x).2.1.2 e.symm)
    · exact (hcr x hx).2.2.ne ((hval r hr x).2.2.2 e)
  have hloc : ∀ x, IsCriticalPoint (𝓡∂ 4) (G t) x →
      IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ (ψ r ∘ j) x := fun x hx =>
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) (hint x hx)
      (Eventually.of_forall fun y => ((ψ r).contMDiff _).comp y (hj y)) (hbij x)
  refine ⟨{ contMDiff := hGt, mem_Icc := fun x => ?_, eq_zero_iff := fun x => ?_,
            eq_one_iff := fun x => ?_, isInteriorPoint := hint,
            nondegenerate := fun x hx => ?_ }, fun x hx => ?_⟩
  · constructor
    · rw [← hm.le_iff_le, h0, hφG]
      exact (hval r hr x).1.1
    · rw [← hm.le_iff_le, h1, hφG]
      exact (hval r hr x).1.2
  · show G t x = 0 ↔ _
    rw [← hm.injective.eq_iff, h0, hφG]
    exact (hval r hr x).2.1.trans (hQ.eq_zero_iff x)
  · show G t x = 1 ↔ _
    rw [← hm.injective.eq_iff, h1, hφG]
    exact (hval r hr x).2.2.trans (hQ.eq_one_iff x)
  · have hn : IsNondegenerateCriticalPointB (𝓡∂ 4) (H r) ((ψ r ∘ j) x) :=
      (hh r hr).nondegenerate _ (hcr x hx).1
    rw [← isNondegenerateCriticalPoint_comp_iff_of_isLocalDiffeomorphAt (hloc x hx)
      (Eventually.of_forall fun y => (hh r hr).contMDiff y) (hint x hx)
      ((hh r hr).isInteriorPoint _ (hcr x hx).1), ← hpost] at hn
    exact (isNondegenerateCriticalPointB_postcomp_iff (hG2 x) (hφat x) (hφd _).ne').1 hn
  · show morseIndexB (𝓡∂ 4) (G t) x ∈ s
    rw [← morseIndexB_postcomp (hG2 x) (hφat x) (hφd _) hx, hpost,
      morseIndex_comp_of_isLocalDiffeomorphAt (hloc x hx) ((hh r hr).contMDiff _) (hcr x hx).1
        (hint x hx) ((hh r hr).isInteriorPoint _ (hcr x hx).1)]
    exact hs r hr _ (hcr x hx).1 (hcr x hx).2

/-- **The cut at a followed value.**  A cut of `H 0` at one of the values is a cut of `H 1` read
through the family, into parts homotopic to the old ones in all classes which contain the indices
of the path on the two sides. -/
theorem exists_isCut {Z : BasedThreeManifold}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, ℝ) ∞ (uncurry H))
    (hh : ∀ t ∈ Icc (0 : ℝ) 1, Piece.IsHeight ⟨W, H t⟩)
    (hcrit : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, IsCriticalPoint (𝓡∂ 4) (H t) x → H t x ∉ C)
    {v : ℝ} (hv : v ∈ C) {Q₁ : Piece X Z} {Q₂ : Piece Z X'}
    (hcut : Piece.IsCut ⟨W, H 0⟩ Q₁ Q₂ v) (hQ₁ : Q₁.IsHeight) (hQ₂ : Q₂.IsHeight) {s₁ s₂ : Set ℕ}
    (hs₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, IsCriticalPoint (𝓡∂ 4) (H t) y → H t y < v →
      morseIndexB (𝓡∂ 4) (H t) y ∈ s₁)
    (hs₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, IsCriticalPoint (𝓡∂ 4) (H t) y → v < H t y →
      morseIndexB (𝓡∂ 4) (H t) y ∈ s₂) :
    ∃ g₁ g₂, AreHomotopicIn Q₁.cob s₁ Q₁.fn g₁ ∧ AreHomotopicIn Q₂.cob s₂ Q₂.fn g₂ ∧
      Piece.IsCut ⟨W, H 1 ∘ ψ 1⟩ ⟨Q₁.cob, g₁⟩ ⟨Q₂.cob, g₂⟩ v := by
  obtain ⟨j₁, j₂, φ₁, φ₂, a, b, hj₁, hj₂, ho, hr, hends, ⟨hφ₁, hφ₁d, hf₁⟩, ⟨hφ₂, hφ₂d, hf₂⟩,
    hab⟩ := hcut
  have h00 := hh 0 (left_mem_Icc.2 zero_le_one)
  have hseam : H 0 (j₁ (Q₁.cob.bordism.outEnd Z.basepoint)) = v := by
    refine le_antisymm (hr.1.subset (mem_range_self _)) ?_
    rw [hends.2.2]
    exact hr.2.subset (mem_range_self _)
  have e₀ : φ₁ 0 = 0 := by
    have e := hf₁ (Q₁.cob.bordism.inEnd X.basepoint)
    rw [hends.1, (hQ₁.eq_zero_iff _).2 (mem_range_self _)] at e
    exact e.symm.trans ((h00.eq_zero_iff _).2 (mem_range_self _))
  have e₁ : φ₁ 1 = v := by
    rw [← (hQ₁.eq_one_iff _).2 (mem_range_self Z.basepoint), ← hf₁]
    exact hseam
  have e₂ : φ₂ 0 = v := by
    rw [← (hQ₂.eq_zero_iff _).2 (mem_range_self Z.basepoint), ← hf₂, ← hends.2.2]
    exact hseam
  have e₃ : φ₂ 1 = 1 := by
    have e := hf₂ (Q₂.cob.bordism.outEnd X'.basepoint)
    rw [hends.2.1, (hQ₂.eq_one_iff _).2 (mem_range_self _)] at e
    exact e.symm.trans ((h00.eq_one_iff _).2 (mem_range_self _))
  obtain ⟨g₁, hg₁, hv₁⟩ := hψ.exists_areHomotopicIn hH hh hcrit hQ₁ hj₁.1 hj₁.2.2 (.inr rfl)
    (.inl hv) (hr.1.trans (Set.ext fun x => ⟨fun h => ⟨(h00.mem_Icc x).1, h⟩, fun h => h.2⟩))
    hφ₁ hφ₁d e₀ e₁ hf₁ fun t ht y hy hy' => hs₁ t ht y hy hy'.2
  obtain ⟨g₂, hg₂, hv₂⟩ := hψ.exists_areHomotopicIn hH hh hcrit hQ₂ hj₂.1 hj₂.2.2 (.inl hv)
    (.inr rfl) (hr.2.trans (Set.ext fun x => ⟨fun h => ⟨h, (h00.mem_Icc x).2⟩, fun h => h.1⟩))
    hφ₂ hφ₂d e₂ e₃ hf₂ fun t ht y hy hy' => hs₂ t ht y hy hy'.1
  refine ⟨g₁, g₂, hg₁, hg₂, j₁, j₂, φ₁, φ₂, a, b, hj₁, hj₂, ho, ⟨?_, ?_⟩, hends,
    ⟨hφ₁, hφ₁d, hv₁⟩, ⟨hφ₂, hφ₂d, hv₂⟩, hab⟩
  · exact hr.1.trans (Set.ext fun x => (hψ.follows 1 (right_mem_Icc.2 zero_le_one) v hv x).2.1.symm)
  · exact hr.2.trans (Set.ext fun x => (hψ.follows 1 (right_mem_Icc.2 zero_le_one) v hv x).2.2.symm)

end IsFollowing

section Ordered

variable {ψ : ℝ → W.bordism.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W.bordism.carrier}
  (hψ : IsFollowing W H {1 / 3, 2 / 3} ψ)
  (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, ℝ) ∞ (uncurry H))
  (ho : ∀ t ∈ Icc (0 : ℝ) 1, Piece.IsOrdered ⟨W, H t⟩) {Q : Piece Y Y'} (hQ : Q.IsHeight)
  {j : Q.cob.bordism.carrier → W.bordism.carrier} (hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j)
  (hjd : ∀ x, Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) j x)) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
  (hφd : ∀ t, 0 < deriv φ t) (hfn : ∀ x, H 0 (j x) = φ (Q.fn x))
include hψ hH ho hQ hj hjd hφ hφd hfn

/-- On the low part the homotopy is in the first class. -/
theorem exists_areHomotopicIn_low (h0 : φ 0 = 0) (h1 : φ 1 = 1 / 3)
    (hrange : range j = {x | H 0 x ≤ 1 / 3}) :
    ∃ g, AreHomotopicIn Q.cob (block 0) Q.fn g ∧ ∀ x, H 1 (ψ 1 (j x)) = φ (g x) := by
  refine hψ.exists_areHomotopicIn hH (fun t ht => (ho t ht).1)
    (fun t ht _ hx => (ho t ht).not_mem_of_isCriticalPoint hx) hQ hj hjd (.inr rfl)
    (.inl (by simp)) ?_ hφ hφd h0 h1 hfn fun t ht y hy hv => ?_
  · rw [hrange]
    ext x
    exact ⟨fun h => ⟨((ho 0 (left_mem_Icc.2 zero_le_one)).1.mem_Icc x).1, h⟩, fun h => h.2⟩
  · obtain ⟨hl, hm, hh⟩ := (ho t ht).2 y hy
    have hv' : H t y < 1 / 3 := hv.2
    have : morseIndexB (𝓡∂ 4) (H t) y ≤ 1 := by
      by_contra h
      rcases (show morseIndexB (𝓡∂ 4) (H t) y = 2 ∨ 3 ≤ morseIndexB (𝓡∂ 4) (H t) y by omega)
        with e | e
      · linarith [(hm e).1]
      · linarith [hh e]
    simp only [block, Matrix.cons_val_zero, mem_insert_iff, mem_singleton_iff]
    omega

/-- On the middle part the homotopy is in the second class. -/
theorem exists_areHomotopicIn_middle (h0 : φ 0 = 1 / 3) (h1 : φ 1 = 2 / 3)
    (hrange : range j = {x | H 0 x ∈ Icc (1 / 3) (2 / 3)}) :
    ∃ g, AreHomotopicIn Q.cob (block 1) Q.fn g ∧ ∀ x, H 1 (ψ 1 (j x)) = φ (g x) := by
  refine hψ.exists_areHomotopicIn hH (fun t ht => (ho t ht).1)
    (fun t ht _ hx => (ho t ht).not_mem_of_isCriticalPoint hx) hQ hj hjd
    (.inl (by simp)) (.inl (by simp)) hrange hφ hφd h0 h1 hfn fun t ht y hy hv => ?_
  obtain ⟨hl, -, hh⟩ := (ho t ht).2 y hy
  show morseIndexB (𝓡∂ 4) (H t) y = 2
  by_contra h
  rcases (show morseIndexB (𝓡∂ 4) (H t) y ≤ 1 ∨ 3 ≤ morseIndexB (𝓡∂ 4) (H t) y by omega)
    with e | e
  · linarith [hl e, hv.1]
  · linarith [hh e, hv.2]

/-- On the high part the homotopy is in the third class. -/
theorem exists_areHomotopicIn_high (h0 : φ 0 = 2 / 3) (h1 : φ 1 = 1)
    (hrange : range j = {x | 2 / 3 ≤ H 0 x}) :
    ∃ g, AreHomotopicIn Q.cob (block 2) Q.fn g ∧ ∀ x, H 1 (ψ 1 (j x)) = φ (g x) := by
  refine hψ.exists_areHomotopicIn hH (fun t ht => (ho t ht).1)
    (fun t ht _ hx => (ho t ht).not_mem_of_isCriticalPoint hx) hQ hj hjd
    (.inl (by simp)) (.inr rfl) ?_ hφ hφd h0 h1 hfn fun t ht y hy hv => ?_
  · rw [hrange]
    ext x
    exact ⟨fun h => ⟨h, ((ho 0 (left_mem_Icc.2 zero_le_one)).1.mem_Icc x).2⟩, fun h => h.1⟩
  · obtain ⟨hl, hm, -⟩ := (ho t ht).2 y hy
    have h3 : 3 ≤ morseIndexB (𝓡∂ 4) (H t) y := by
      by_contra h
      rcases (show morseIndexB (𝓡∂ 4) (H t) y ≤ 1 ∨ morseIndexB (𝓡∂ 4) (H t) y = 2 by omega)
        with e | e
      · linarith [hl e, hv.1]
      · linarith [(hm e).2, hv.1]
    have := morseIndex_le_finrank (I := 𝓡∂ 4) (H t) y
    rw [finrank_euclideanSpace_fin] at this
    show morseIndexB (𝓡∂ 4) (H t) y ∈ ({3, 4} : Set ℕ)
    simp only [mem_insert_iff, mem_singleton_iff]
    omega

end Ordered

end Piece

end FloerAnalysis
