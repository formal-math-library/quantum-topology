/-
Homeomorphisms of bordisms become piecewise linear on the open walls.
-/
import Canon.Lemmas.DefectTQFT.Bord.Frontier
import Canon.Lemmas.DefectTQFT.Bord.Lines
import Canon.Lemmas.DefectTQFT.Bord.WallChart
import Canon.Lemmas.DefectTQFT.Gray.PLPush
import Canon.Lemmas.PL.Proofs.PlaneApproximation.Grid
import Canon.Lemmas.Topology.ProductIsotopy

/-!
# Homeomorphisms on the open walls

Near a point of an open wall a bordism of dimension three is the product of a line and a plane, the
wall, and a homeomorphism that keeps the labels is there an embedding of planes.  A small motion of
the plane makes it piecewise linear; it extends to the bordism, slowed down away from the wall.
Finitely many charts are treated one after the other, with motions so small that the later charts
stay charts.

## Main definition

* `DefectTQFT.StratifiedComplex.IsWallChart`: piecewise linear charts in which the walls are a
  plane.

## Main results

* `DecompositionSpace.exists_isotopy_of_planeMotion`: motions of a plane in space.
* `DefectTQFT.DefectBordism.exists_isotopy_isPLOn_walls`: homeomorphisms become piecewise linear on
  the open walls.
-/

open Set DecompositionSpace Topology Filter Metric
open scoped unitInterval

namespace DecompositionSpace

/-- **Motions of a plane in space**: in a chart to the product of the line and a plane, a motion of
the plane with small support extends to an isotopy of the space that keeps the first coordinate. -/
theorem exists_isotopy_of_planeMotion {X : Type*} [TopologicalSpace X] [T2Space X]
    (φ : OpenPartialHomeomorph X (ℝ × ℂ)) {V : Set ℂ} {τ : I → ℂ → ℂ}
    (hτ : Jordan.IsPlaneMotion V τ) {O : Set X} (hO : IsOpen O)
    (hV : ∀ z ∈ V, (0, z) ∈ φ.target ∧ φ.symm (0, z) ∈ O) :
    ∃ (B : Set X) (T : SupportedIsotopy X B), IsCompact B ∧ B ⊆ φ.source ∩ O ∧
      (∀ t, ∀ x ∈ φ.source, (φ (T.slice t x)).1 = (φ x).1) ∧
      ∀ t, ∀ x ∈ φ.source, (φ x).1 = 0 → φ (T.slice t x) = (0, τ t (φ x).2) := by
  obtain ⟨S, hSV, hS, hSτ⟩ := hτ.exists_support
  obtain ⟨u, v, hu, -, h0u, hSv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
    hS (φ.isOpen_inter_preimage_symm hO) fun p ⟨h1, h2⟩ => by
      rw [show p = (0, p.2) from Prod.ext h1 rfl]
      exact hV p.2 (hSV h2)
  obtain ⟨δ, hδ, hδu⟩ := nhds_basis_closedBall.mem_iff.1 (hu.mem_nhds (h0u rfl))
  let ρ (r : ℝ) : I := projIcc 0 1 zero_le_one (1 - |r| / δ)
  have hρ : Continuous ρ := continuous_projIcc.comp (by fun_prop)
  let F (s : I) (p : ℝ × ℂ) : ℝ × ℂ := (p.1, τ (s * ρ p.1) p.2)
  have hF : Continuous fun p : I × (ℝ × ℂ) => F p.1 p.2 := by
    refine continuous_snd.fst.prodMk (hτ.continuous.comp (Continuous.prodMk ?_ continuous_snd.snd))
    exact continuous_fst.mul (hρ.comp continuous_snd.fst)
  have hFK (s : I) : ∀ p ∉ closedBall (0 : ℝ) δ ×ˢ S, F s p = p := fun p hp =>
    Prod.ext rfl (by
      show τ (s * ρ p.1) p.2 = p.2
      by_cases h : p.1 ∈ closedBall (0 : ℝ) δ
      · exact hSτ _ _ fun h' => hp ⟨h, h'⟩
      · rw [mem_closedBall_zero_iff, Real.norm_eq_abs, not_le] at h
        have h0 : ρ p.1 = 0 := projIcc_of_le_left _ (sub_nonpos.2 ((one_le_div hδ).2 h.le))
        rw [h0, mul_zero, hτ.zero])
  have hb (s : I) : Function.Bijective (F s) := by
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      rw [h1] at h2
      exact Prod.ext h1 ((hτ.bijective _).1 h2)
    · obtain ⟨z, hz⟩ := (hτ.bijective (s * ρ q.1)).2 q.2
      exact ⟨(q.1, z), Prod.ext rfl hz⟩
  have h0 (p : ℝ × ℂ) : F 0 p = p := Prod.ext rfl (by
    show τ (0 * ρ p.1) p.2 = p.2
    rw [zero_mul, hτ.zero])
  have hK : IsCompact (closedBall (0 : ℝ) δ ×ˢ S) := (isCompact_closedBall (0 : ℝ) δ).prod hS
  have hKt : closedBall (0 : ℝ) δ ×ˢ S ⊆ φ.target ∩ φ.symm ⁻¹' O := fun p hp =>
    huv ⟨hδu hp.1, hSv hp.2⟩
  have hsub := φ.open_target.isOpenEmbedding_subtypeVal
  have hKr : closedBall (0 : ℝ) δ ×ˢ S ⊆ range (Subtype.val : φ.target → ℝ × ℂ) := fun p hp =>
    Subtype.range_val ▸ (hKt hp).1
  obtain ⟨Φ, hΦ⟩ := exists_supportedIsotopy_of_isCompact hK hF hb h0 hFK
  obtain ⟨Φ', hΦ'⟩ := Φ.exists_restriction hsub hKr
  obtain ⟨T, hT⟩ := Φ'.exists_extension φ.symm.isOpenEmbedding_restrict
    (hsub.isInducing.isCompact_preimage' hK hKr)
  have hTφ (t) (x) (hx : x ∈ φ.source) : φ (T.slice t x) = F t (φ x) := by
    have h : T.slice t x = φ.symm (Φ'.slice t ⟨φ x, φ.map_source hx⟩ : ℝ × ℂ) :=
      (congrArg (T.slice t) (φ.left_inv hx).symm).trans (hT t ⟨φ x, φ.map_source hx⟩)
    rw [h, φ.right_inv (Subtype.prop _), hΦ', hΦ]
  refine ⟨_, T, (hsub.isInducing.isCompact_preimage' hK hKr).image
    φ.symm.isOpenEmbedding_restrict.continuous, ?_, fun t x hx => ?_, fun t x hx hx0 => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨φ.map_target p.2, (hKt hp).2⟩
  · rw [hTφ t x hx]
  · rw [hTφ t x hx]
    have h1 : ρ 0 = 1 := projIcc_of_right_le _ (by simp)
    refine Prod.ext hx0 ?_
    show τ (t * ρ (φ x).1) (φ x).2 = _
    rw [hx0, h1, mul_one]

end DecompositionSpace

namespace DefectTQFT.StratifiedComplex

universe u

section Sets

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c}

/-- The walls of a complex with the frontier condition are closed. -/
theorem isClosed_walls (hP : P.Frontier) : IsClosed P.walls := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  have hU : ∀ᶠ y : P.Space in 𝓝 x, ∀ v ∈ P.support x.1, y.1 v ≠ 0 :=
    (Finset.eventually_all _).2 fun v hv =>
      ((continuous_apply v).comp continuous_subtype_val).continuousAt.eventually_ne
        ((ne_zero_iff_mem_support x v).2 hv)
  filter_upwards [hU] with y hy hyw
  obtain ⟨z, hz, hzn⟩ := hyw
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (mem_faces.1 x.2.2.2.1)
  refine hx ⟨w, hw, fun h => hzn ?_⟩
  rcases hP hz (fun v hv => (ne_zero_iff_mem_support y v).1 (hy v hv)) hw with h' | h'
  · rw [← h', h]
  · exact absurd (h ▸ h') (Fin.le_last _).not_gt

/-- Near a point of a closed set where a map is piecewise linear on the set it is so at all
points. -/
theorem isOpen_isPLOnAt (g : P.Space → Q.Space) {A : Set P.Space} (hA : IsClosed A) :
    IsOpen {x | IsPLOnAt g A x} := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  by_cases hxA : x ∈ A
  · obtain ⟨G, hG⟩ := (isPLOnAt_iff hxA).1 hx
    filter_upwards [eventually_eventually_nhds.2 hG] with y hy hyA
    exact (isPLOnAt_iff hyA).2 ⟨G, hy⟩ hyA
  · filter_upwards [hA.isOpen_compl.mem_nhds hxA] with y hy hyA
    exact absurd hyA hy

end Sets

variable {L : Fin 4 → Type u} {c : ℕ} {P Q : StratifiedComplex L c}

/-- A piecewise linear chart in which the walls are a plane and the regions its two sides. -/
structure IsWallChart (φ : OpenPartialHomeomorph P.Space (ℝ × ℂ)) : Prop where
  mem_walls_iff : ∀ w ∈ φ.source, w ∈ P.walls ↔ (φ w).1 = 0
  labelAt_eq : ∀ w ∈ φ.source, ∀ w' ∈ φ.source,
    SignType.sign (φ w).1 = SignType.sign (φ w').1 → P.labelAt w = P.labelAt w'
  isPL : ∀ w ∈ φ.source, PL.IsAffineSelectionAt Subtype.val φ w
  isPL_symm : ∀ z ∈ φ.target, PL.IsAffineSelectionAt id (fun z => (φ.symm z).1) z

variable {φ : OpenPartialHomeomorph P.Space (ℝ × ℂ)} {φ' : OpenPartialHomeomorph Q.Space (ℝ × ℂ)}

/-- A map that is piecewise linear on the walls is so as a map of planes, read in charts. -/
theorem IsWallChart.isAffineSelectionAt (hφ : IsWallChart φ) (hφ' : IsWallChart φ')
    {g : P.Space → Q.Space} (hg : Continuous g) {z : ℂ} (hz : (0, z) ∈ φ.target)
    (hgz : g (φ.symm (0, z)) ∈ φ'.source) (h : IsPLOnAt g P.walls (φ.symm (0, z))) :
    PL.IsAffineSelectionAt id (fun z => (φ' (g (φ.symm (0, z)))).2) z := by
  classical
  have hin : Continuous fun z : ℂ => ((0 : ℝ), z) := by fun_prop
  have hm : ContinuousAt (fun z => φ.symm (0, z)) z :=
    (φ.continuousAt_symm hz).comp hin.continuousAt
  have hw {z : ℂ} (hz : (0, z) ∈ φ.target) : φ.symm (0, z) ∈ P.walls :=
    (hφ.mem_walls_iff _ (φ.map_target hz)).2 (by rw [φ.right_inv hz])
  obtain ⟨G, hG⟩ := (isPLOnAt_iff (hw hz)).1 h
  obtain ⟨u, hu, A, hA⟩ := hφ.isPL_symm _ hz
  have h1 : PL.IsAffineSelectionAt id (fun z => (g (φ.symm (0, z))).1) z := by
    refine ⟨_, inter_mem (inter_mem (hm.eventually hG) (hin.continuousAt.preimage_mem_nhds hu))
      (hin.continuousAt.preimage_mem_nhds (φ.open_target.mem_nhds hz)),
      Finset.image₂ (fun f a => f.comp (a.comp (LinearMap.inr ℝ ℝ ℂ).toAffineMap)) G A,
      fun y ⟨⟨hy1, hy2⟩, hy3⟩ => ?_⟩
    obtain ⟨f, hf, hyf⟩ := hy1 (hw hy3)
    obtain ⟨a, ha, hya⟩ := hA _ hy2
    exact ⟨_, Finset.mem_image₂_of_mem hf ha, hyf.trans (congrArg f hya)⟩
  exact isAffineSelectionAt_affine_comp (PL.IsAffineSelectionAt.comp (hφ'.isPL _ hgz)
    (f' := fun z => g (φ.symm (0, z))) h1 (hg.continuousAt.comp hm))
    (LinearMap.snd ℝ ℝ ℂ).toAffineMap

/-- A map of planes that is piecewise linear gives one of the walls that is so. -/
theorem IsWallChart.isPLOnAt (hφ : IsWallChart φ) (hφ' : IsWallChart φ') {f : P.Space → Q.Space}
    {k : ℂ → ℂ} {x : P.Space} (hx : x ∈ φ.source) (hk : PL.IsAffineSelectionAt id k (φ x).2)
    (hkc : ContinuousAt k (φ x).2) (hkx : (0, k (φ x).2) ∈ φ'.target)
    (hf : ∀ᶠ y in 𝓝 x, y ∈ P.walls → f y = φ'.symm (0, k (φ y).2)) : IsPLOnAt f P.walls x := by
  have h1 : PL.IsAffineSelectionAt Subtype.val (fun y => (φ y).2) x :=
    isAffineSelectionAt_affine_comp (hφ.isPL x hx) (LinearMap.snd ℝ ℝ ℂ).toAffineMap
  have hc1 : ContinuousAt (fun y => (φ y).2) x := (φ.continuousAt hx).snd
  have h2 : PL.IsAffineSelectionAt Subtype.val (fun y => k (φ y).2) x :=
    PL.IsAffineSelectionAt.comp hk (f' := fun y => (φ y).2) h1 hc1
  have h3 : PL.IsAffineSelectionAt Subtype.val (fun y => ((0 : ℝ), k (φ y).2)) x :=
    isAffineSelectionAt_affine_comp h2 (LinearMap.inr ℝ ℝ ℂ).toAffineMap
  obtain ⟨u, hu, B, hB⟩ : PL.IsAffineSelectionAt Subtype.val
      (fun y => (φ'.symm (0, k (φ y).2)).1) x :=
    PL.IsAffineSelectionAt.comp (hφ'.isPL_symm _ hkx) (f' := fun y => ((0 : ℝ), k (φ y).2)) h3
      (continuousAt_const.prodMk (hkc.comp (f := fun y => (φ y).2) hc1))
  exact IsPLOnAt.congr (fun _ => ⟨_, continuous_subtype_val.continuousAt.preimage_mem_nhds hu, B,
    fun y hy => hB y.1 hy⟩) hf

/-- Homeomorphisms that keep the labels keep the walls. -/
theorem mem_walls_iff_of_labelAt_eq {x : P.Space} {y : Q.Space} (h : Q.labelAt y = P.labelAt x) :
    y ∈ Q.walls ↔ x ∈ P.walls := by
  simp only [walls, mem_ofPred_eq, h]

/-- **One chart**: let `g` be piecewise linear on the walls at the points of the closed set `K`.  A
small motion that keeps the labels and rests near `K` makes it so at the points of a compact part
`C` of the walls in a chart. -/
theorem exists_isotopy_chart (hφ : IsWallChart φ) (hφ' : IsWallChart φ') (g : P.Space ≃ₜ Q.Space)
    (hg : ∀ x, Q.labelAt (g x) = P.labelAt x) {K C : Set P.Space} (hK : IsClosed K)
    (hKg : ∀ x ∈ K, IsPLOnAt g P.walls x) (hC : IsCompact C) (hCw : C ⊆ P.walls)
    (hCφ : C ⊆ φ.source) (hCφ' : MapsTo g C φ'.source) {N : Set (P.Space × P.Space)}
    (hN : IsOpen N) (hd : ∀ x ∈ P.walls, (x, x) ∈ N) :
    ∃ T : SupportedIsotopy P.Space Kᶜ, (∀ t x, P.labelAt (T.slice t x) = P.labelAt x) ∧
      (∀ x ∈ P.walls, (x, T.slice 1 x) ∈ N) ∧
      ∀ x ∈ K ∪ C, IsPLOnAt (fun x => g (T.slice 1 x)) P.walls x := by
  have hin : Continuous fun z : ℂ => ((0 : ℝ), z) := by fun_prop
  let m (z : ℂ) : P.Space := φ.symm (0, z)
  let V₀ : Set ℂ := {z | (0, z) ∈ φ.target ∧ g (m z) ∈ φ'.source}
  have hV₀ : IsOpen V₀ :=
    (φ.isOpen_inter_preimage_symm (φ'.open_source.preimage g.continuous)).preimage hin
  have hm {z} (hz : z ∈ V₀) : ContinuousAt m z :=
    (φ.continuousAt_symm hz.1).comp hin.continuousAt
  have hmw {z} (hz : z ∈ V₀) : m z ∈ P.walls :=
    (hφ.mem_walls_iff _ (φ.map_target hz.1)).2 (by rw [φ.right_inv hz.1])
  have hφ0 {x} (hx : x ∈ φ.source) (hxw : x ∈ P.walls) : (0, (φ x).2) = φ x :=
    Prod.ext ((hφ.mem_walls_iff x hx).1 hxw).symm rfl
  have hmx {x} (hx : x ∈ φ.source) (hxw : x ∈ P.walls) : m (φ x).2 = x :=
    (congrArg φ.symm (hφ0 hx hxw)).trans (φ.left_inv hx)
  have hV₀x {x} (hx : x ∈ φ.source) (hxw : x ∈ P.walls) (hxg : g x ∈ φ'.source) :
      (φ x).2 ∈ V₀ := ⟨hφ0 hx hxw ▸ φ.map_source hx, (hmx hx hxw).symm ▸ hxg⟩
  have hCc : IsCompact ((fun x => (φ x).2) '' C) :=
    hC.image_of_continuousOn (φ.continuousOn.mono hCφ).snd
  obtain ⟨V, hV, hCV, hVV₀, hVc⟩ := exists_open_between_and_isCompact_closure hCc hV₀
    (image_subset_iff.2 fun x hx => hV₀x (hCφ hx) (hCw hx) (hCφ' hx))
  let h (z : ℂ) : ℂ := (φ' (g (m z))).2
  have hh {z} (hz : z ∈ V₀) : φ' (g (m z)) = (0, h z) :=
    Prod.ext ((hφ'.mem_walls_iff _ hz.2).1 ((mem_walls_iff_of_labelAt_eq (hg _)).2 (hmw hz))) rfl
  have hhc {z} (hz : z ∈ V₀) : ContinuousAt h z :=
    ((φ'.continuousAt hz.2).comp (f := fun z => g (m z))
      (g.continuous.continuousAt.comp (hm hz))).snd
  have hV' {z} (hz : z ∈ V) : z ∈ V₀ := hVV₀ (subset_closure hz)
  have hhi : InjOn h V := fun z hz w hw hzw => by
    have h1 := φ'.injOn (hV' hz).2 (hV' hw).2 ((hh (hV' hz)).trans (hzw ▸ (hh (hV' hw)).symm))
    exact congrArg Prod.snd (φ.symm.injOn (hV' hz).1 (hV' hw).1 (g.injective h1))
  have hKh : ∀ z ∈ closure (V₀ ∩ m ⁻¹' K) ∩ V, PL.IsAffineSelectionAt id h z := fun z hz =>
    hφ.isAffineSelectionAt hφ' g.continuous (hV' hz.2).1 (hV' hz.2).2 (hKg _ (hK.closure_subset
      ((hm (hV' hz.2)).continuousWithinAt.mem_closure hz.1 fun w hw => hw.2)))
  obtain ⟨ε, hε, hεN⟩ : ∃ ε > 0, ∀ z ∈ closure V, ∀ w, dist w z < ε → (m z, m w) ∈ N := by
    have hdc : IsCompact ((fun z => (z, z)) '' closure V) := hVc.image (by fun_prop)
    obtain ⟨ε, hε, h⟩ := hdc.exists_thickening_subset_open
      (t := interior {p | (m p.1, m p.2) ∈ N}) isOpen_interior (by
        rintro _ ⟨z, hz, rfl⟩
        have hz := hVV₀ hz
        exact mem_interior_iff_mem_nhds.2 ((((hm hz).comp' continuousAt_fst).prodMk
          ((hm hz).comp' continuousAt_snd)).preimage_mem_nhds (hN.mem_nhds (hd _ (hmw hz)))))
    refine ⟨ε, hε, fun z hz w hw => ?_⟩
    have hzw : (z, w) ∈ thickening ε ((fun z => (z, z)) '' closure V) :=
      mem_thickening_iff.2 ⟨(z, z), mem_image_of_mem _ hz, by
        rw [Prod.dist_eq, dist_self]
        exact max_lt hε hw⟩
    have h' : (z, w) ∈ {p : ℂ × ℂ | (m p.1, m p.2) ∈ N} := interior_subset (h hzw)
    exact h'
  obtain ⟨τ, hτ, hτε, hτC⟩ := PL.exists_small_motion hV
    (fun z hz => (hhc (hV' hz)).continuousWithinAt) hhi isClosed_closure hKh hCc hCV hε
  obtain ⟨B, T, hB, hBs, hT1, hT2⟩ := exists_isotopy_of_planeMotion φ hτ
    (hK.isOpen_compl.inter (φ'.open_source.preimage g.continuous)) fun z hz =>
      ⟨(hV' hz.1).1, fun hzK => hz.2 (subset_closure ⟨hV' hz.1, hzK⟩), (hV' hz.1).2⟩
  have hTs {x} (hx : x ∈ φ.source) : T.slice 1 x ∈ φ.source :=
    T.slice_mem (fun x hx => (hBs hx).1) 1 hx
  have hTm {x} (hx : x ∈ φ.source) (hxw : x ∈ P.walls) : m (τ 1 (φ x).2) = T.slice 1 x := by
    rw [← φ.left_inv (hTs hx), hT2 1 x hx ((hφ.mem_walls_iff x hx).1 hxw)]
  refine ⟨Manifold3.SmoothUniqueness.supportedIsotopyMono T fun x hx => (hBs hx).2.1,
    fun t x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · show P.labelAt (T.slice t x) = P.labelAt x
    by_cases hx : x ∈ φ.source
    · exact hφ.labelAt_eq _ (T.slice_mem (fun x hx => (hBs hx).1) t hx) _ hx (by rw [hT1 t x hx])
    · rw [T.slice_of_notMem t fun h => hx (hBs h).1]
  · show (x, T.slice 1 x) ∈ N
    by_cases hxφ : x ∈ φ.source
    · rw [← hTm hxφ hx]
      by_cases hz : (φ x).2 ∈ V
      · have h := hεN _ (subset_closure hz) _ (hτε 1 (φ x).2)
        rwa [hmx hxφ hx] at h
      · obtain ⟨S, hSV, -, hS⟩ := hτ.exists_support
        rw [hS 1 _ fun h => hz (hSV h).1, hmx hxφ hx]
        exact hd x hx
    · rw [T.slice_of_notMem 1 fun h => hxφ (hBs h).1]
      exact hd x hx
  · show IsPLOnAt (fun x => g (T.slice 1 x)) P.walls x
    rcases hx with hx | hx
    · refine (hKg x hx).congr ?_
      filter_upwards [hB.isClosed.isOpen_compl.mem_nhds fun h => (hBs h).2.1 hx] with y hy _
      rw [T.slice_of_notMem 1 hy]
    · have hU {y} (hy : y ∈ φ.source ∩ g ⁻¹' φ'.source) (hyw : y ∈ P.walls) :
          τ 1 (φ y).2 ∈ V₀ := by
        have h := T.slice_mem (U := φ.source ∩ g ⁻¹' φ'.source)
          (fun x hx => ⟨(hBs hx).1, (hBs hx).2.2⟩) 1 hy
        refine ⟨?_, (hTm hy.1 hyw).symm ▸ h.2⟩
        rw [← hT2 1 y hy.1 ((hφ.mem_walls_iff y hy.1).1 hyw)]
        exact φ.map_source h.1
      have hx' := hU ⟨hCφ hx, hCφ' hx⟩ (hCw hx)
      have hτ1 : Continuous (τ 1) := hτ.continuous.comp (Continuous.prodMk_right 1)
      refine hφ.isPLOnAt hφ' (k := h ∘ τ 1) (hCφ hx) (hτC _ (mem_image_of_mem _ hx))
        ((hhc hx').comp hτ1.continuousAt) (hh hx' ▸ φ'.map_source hx'.2) ?_
      filter_upwards [(φ.open_source.inter (φ'.open_source.preimage g.continuous)).mem_nhds
        ⟨hCφ hx, hCφ' hx⟩] with y hy hyw
      rw [← hTm hy.1 hyw, Function.comp_apply, ← hh (hU hy hyw), φ'.left_inv (hU hy hyw).2]

end DefectTQFT.StratifiedComplex

namespace DefectTQFT.DefectBordism

open StratifiedComplex

universe u

variable {D : DefectData.{u} 3} {M N : DefectObj D}

/-- **Open walls**: let `g` be piecewise linear on the walls near the points of the closed set `A`,
which contains the lines, the points and the ends.  Then a motion of the source that keeps the
strata and rests near `A` makes `g` piecewise linear on all walls. -/
theorem exists_isotopy_isPLOn_walls (W W' : DefectBordism M N)
    (g : W.complex.Space ≃ₜ W'.complex.Space)
    (hg : ∀ x, W'.complex.labelAt (g x) = W.complex.labelAt x) {A : Set W.complex.Space}
    (hA : IsClosed A) (hgA : ∀ x ∈ A, IsPLOnAt g W.complex.walls x)
    (hwall : ∀ x ∈ W.complex.walls, x ∉ A → (∃ y, W.complex.labelAt x = some ⟨2, y⟩) ∧
      (∃ v ∈ W.complex.support x.1, v ∉ W.endVertices) ∧
      ∃ v ∈ W'.complex.support (g x).1, v ∉ W'.endVertices) :
    ∃ (V : Set W.complex.Space) (T : SupportedIsotopy W.complex.Space Vᶜ), IsOpen V ∧ A ⊆ V ∧
      (∀ t x, W.complex.labelAt (T.slice t x) = W.complex.labelAt x) ∧
      IsPLOn (fun x => g (T.slice 1 x)) W.complex.walls := by
  classical
  have hw := isClosed_walls W.frontier
  obtain ⟨V, hV, hAV, hVg⟩ := normal_exists_closure_subset hA (isOpen_isPLOnAt g hw) hgA
  have hch : ∀ x ∈ W.complex.walls \ V, ∃ (φ : OpenPartialHomeomorph W.complex.Space (ℝ × ℂ))
      (φ' : OpenPartialHomeomorph W'.complex.Space (ℝ × ℂ)) (C : Set W.complex.Space),
      IsWallChart φ ∧ IsWallChart φ' ∧ IsCompact C ∧ C ∈ 𝓝 x ∧ C ⊆ φ.source ∧
        MapsTo g C φ'.source := fun x ⟨hxw, hxV⟩ => by
    obtain ⟨⟨y, hy⟩, hv, hv'⟩ := hwall x hxw fun h => hxV (hAV h)
    obtain ⟨φ, hx, h1, h2, h3, h4⟩ := W.exists_wallChart hy hv
    obtain ⟨φ', hx', h1', h2', h3', h4'⟩ := W'.exists_wallChart ((hg x).trans hy) hv'
    obtain ⟨C, hC, hCs, hCc⟩ := local_compact_nhds
      ((φ.open_source.inter (φ'.open_source.preimage g.continuous)).mem_nhds ⟨hx, hx'⟩)
    exact ⟨φ, φ', C, ⟨h1, h2, h3, h4⟩, ⟨h1', h2', h3', h4'⟩, hCc, hC, fun y hy => (hCs hy).1,
      fun y hy => (hCs hy).2⟩
  choose φ φ' C hφ hφ' hCc hC hCφ hCφ' using hch
  obtain ⟨t, ht⟩ := (hw.sdiff hV).isCompact.elim_nhds_subcover' C hC
  let N₀ : Set (W.complex.Space × W.complex.Space) :=
    {p | ∀ x ∈ t, p.1 ∈ C x x.2 → g p.2 ∈ (φ' x x.2).source}
  have hN₀ : IsOpen N₀ := by
    have : N₀ = ⋂ x ∈ t, (Prod.fst ⁻¹' (C x x.2)ᶜ ∪ Prod.snd ⁻¹' (g ⁻¹' (φ' x x.2).source)) := by
      ext p
      simp [N₀, imp_iff_not_or]
    rw [this]
    exact isOpen_biInter_finset fun x _ =>
      ((hCc x x.2).isClosed.isOpen_compl.preimage continuous_fst).union
        (((φ' x x.2).open_source.preimage g.continuous).preimage continuous_snd)
  have key (u : Finset ↥(W.complex.walls \ V)) (hu : u ⊆ t) :
      ∃ T : SupportedIsotopy W.complex.Space (closure V)ᶜ,
        (∀ t x, W.complex.labelAt (T.slice t x) = W.complex.labelAt x) ∧
        (∀ x ∈ W.complex.walls, (x, T.slice 1 x) ∈ N₀) ∧
        ∀ x ∈ closure V ∪ ⋃ y ∈ u, C y y.2 ∩ W.complex.walls,
          IsPLOnAt (fun x => g (T.slice 1 x)) W.complex.walls x := by
    induction u using Finset.induction_on with
    | empty => exact ⟨.refl, fun _ _ => rfl, fun x _ y _ hx => hCφ' y y.2 hx, fun x hx => hVg
        (hx.resolve_right (by simp))⟩
    | insert a u _ ih =>
      obtain ⟨T, hTl, hTN, hT⟩ := ih ((Finset.subset_insert a u).trans hu)
      obtain ⟨T', hTl', hTN', hT'⟩ := exists_isotopy_chart (hφ a a.2) (hφ' a a.2)
        ((T.slice 1).trans g) (fun x => (hg _).trans (hTl 1 x)) (isClosed_closure.union
          (u.finite_toSet.isClosed_biUnion fun y _ => (hCc y y.2).isClosed.inter hw)) hT
        ((hCc a a.2).inter_right hw) inter_subset_right (inter_subset_left.trans (hCφ a a.2))
        (fun x hx => hTN x hx.2 a (hu (Finset.mem_insert_self a u)) hx.1)
        (N := {p | (p.1, T.slice 1 p.2) ∈ N₀})
        (hN₀.preimage (continuous_fst.prodMk ((T.slice 1).continuous.comp continuous_snd))) hTN
      let S := (Manifold3.SmoothUniqueness.supportedIsotopyMono T'
        (compl_subset_compl.2 subset_union_left)).trans T
      have hS (r x) : S.slice r x = T.slice r (T'.slice r x) := SupportedIsotopy.trans_slice _ _ _ _
      refine ⟨S, fun r x => ?_, fun x hx => ?_, fun x hx => ?_⟩
      · rw [hS, hTl, hTl']
      · rw [hS]
        exact hTN' x hx
      · simp only [hS]
        refine hT' x ?_
        rw [Finset.set_biUnion_insert] at hx
        rcases hx with hx | hx | hx
        exacts [.inl (.inl hx), .inr hx, .inl (.inr hx)]
  obtain ⟨T, hTl, -, hT⟩ := key t subset_rfl
  refine ⟨V, Manifold3.SmoothUniqueness.supportedIsotopyMono T
    (compl_subset_compl.2 subset_closure), hV, hAV, hTl, fun x => hT x ?_ x.2⟩
  by_cases hx : x.1 ∈ V
  · exact .inl (subset_closure hx)
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht ⟨x.2, hx⟩)
    exact .inr (mem_iUnion₂.2 ⟨y, hy, hxy, x.2⟩)

end DefectTQFT.DefectBordism
