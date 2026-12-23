import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.MappingClass
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandNormalForm
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.SystemLinks
import Canon.Other.Proofs.Lemmas.Skein.CurveIsotopy
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.Crossing
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveMap

/-!
# Handles generate the diffeomorphisms of a surface

A connected surface is cut along a system of disjoint curves `a i` that does not separate it, each
with a dual curve `b i`. A class of diffeomorphisms closed under composition and inversion that
holds the isotopies, the diffeomorphisms supported off the system, the twists along bands about
`a i` and `b i`, and moves carrying `b i` to every other dual of `a i`, holds every
orientation-preserving diffeomorphism with compact support.

The system is carried to its image along a chain of systems, each differing from the next by an
isotopy or by one crossing. Twists about `a i` and `b i` then correct the senses of the curves,
and after an isotopy the remaining map fixes a neighbourhood of the system.

## Main definitions

* `CobordismLow.HasCompactSupportIn U φ`: `φ` moves no point outside a compact part of `U`.

## Main results

* `CobordismLow.mem_of_handle_moves`.
-/

noncomputable section

open Set Function Filter Relation
open scoped Manifold ContDiff Topology

namespace CobordismLow

open Canon

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- `φ` moves no point outside a compact subset of `U`. -/
def HasCompactSupportIn (U : Set F) (φ : F → F) : Prop :=
  ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ x ∉ K, φ x = x

variable (o : ManifoldOrientation (𝓡 2) F) (G : (F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) → Prop)

/-- An orientation-preserving diffeomorphism of the class `G` with compact support, as a map. -/
def IsMove (T : F → F) : Prop :=
  ∃ φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, ⇑φ = T ∧ G φ ∧ IsOrientationPreserving o o φ ∧
    HasCompactSupportIn univ φ

variable {o G}

omit [T2Space F] in
/-- Composites of moves are moves. -/
theorem IsMove.comp (htrans : ∀ φ ψ, G φ → G ψ → G (φ.trans ψ)) {S T : F → F}
    (hS : IsMove o G S) (hT : IsMove o G T) : IsMove o G (S ∘ T) := by
  obtain ⟨φ, rfl, hφ, hφo, K, hK, -, hφK⟩ := hS
  obtain ⟨ψ, rfl, hψ, hψo, L, hL, -, hψL⟩ := hT
  refine ⟨ψ.trans φ, rfl, htrans _ _ hψ hφ, ?_, K ∪ L, hK.union hL, subset_univ _, fun x hx ↦ ?_⟩
  · exact hφo.comp hψo (φ.mdifferentiable (by simp)) (ψ.mdifferentiable (by simp))
  · rw [mem_union, not_or] at hx
    change φ (ψ x) = x
    rw [hψL x hx.2, hφK x hx.1]

omit [T2Space F] in
/-- The inverse of a move is one. -/
theorem IsMove.symm (hsymm : ∀ φ, G φ → G φ.symm) {φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F}
    (h : IsMove o G φ) : IsMove o G φ.symm := by
  obtain ⟨ψ, hψ, hG, ho, K, hK, hKU, hψK⟩ := h
  obtain rfl : ψ = φ := Diffeomorph.ext (congrFun hψ)
  have : IsManifold (𝓡 2) 1 F := IsManifold.of_le (n := ∞) (by simp)
  refine ⟨ψ.symm, rfl, hsymm _ hG, ho.symm_diffeomorph, K, hK, hKU, fun x hx ↦ ?_⟩
  conv_lhs => rw [← hψK x hx]
  exact ψ.symm_apply_apply x

omit [T2Space F] in
/-- The end of an isotopy with compact support is a move. -/
theorem IsMove.of_isotopy (hiso : ∀ φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, IsCompactlyIsotopicToId (𝓡 2) φ → G φ)
    {h : F → F} (hh : IsCompactlyIsotopicToId (𝓡 2) h) : IsMove o G h := by
  have ho := hh.isOrientationPreserving (o := o)
  have hh' := hh
  obtain ⟨Φ, -, -, -, rfl, K, hK, hΦK⟩ := hh
  exact ⟨Φ 1, rfl, hiso _ hh', ho, K, hK, subset_univ _, hΦK 1⟩

/-- The twist along a band is a move, if the class holds it. -/
theorem IsMove.of_twist {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) (n : ℤ)
    (hG : ∀ φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, ⇑φ = Band.twist e n → G φ) :
    IsMove o G (Band.twist e n) := by
  let φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F :=
    ⟨(Band.twistHomeomorph he n).toEquiv, Band.contMDiff_twist he n, Band.contMDiff_twist he (-n)⟩
  refine ⟨φ, rfl, hG φ rfl, Band.isOrientationPreserving_twist o he n,
    e '' (Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)),
    (isCompact_Icc.prod isCompact_Icc).image he.contMDiff.continuous, subset_univ _, fun x hx ↦ ?_⟩
  change Band.twist e n x = x
  by_cases hxe : x ∈ range e
  · obtain ⟨q, rfl⟩ := hxe
    refine Band.twist_apply_of_notMem_Icc he n fun hq ↦ hx ?_
    exact ⟨(Int.fract q.1, q.2), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hq⟩,
      he.apply_fract q.1 q.2⟩
  · exact Band.twist_of_notMem hxe n

omit [T2Space F] in
/-- If the twists about a curve are moves, so are those about its image under a move. -/
theorem IsMove.twist_of_image (htrans : ∀ φ ψ, G φ → G ψ → G (φ.trans ψ))
    (hsymm : ∀ φ, G φ → G φ.symm) {s : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F} (hs : IsMove o G s) {A : Set F}
    (hA : ∀ (n : ℤ) e, IsAnnularBand (𝓡 2) e → range (fun x ↦ e (x, 0)) = A →
      IsMove o G (Band.twist e n))
    (n : ℤ) {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    (hcore : range (fun x ↦ e (x, 0)) = s '' A) : IsMove o G (Band.twist e n) := by
  have he' : IsAnnularBand (𝓡 2) (s.symm ∘ e) := he.diffeomorph_comp s.symm
  have hse : s ∘ s.symm ∘ e = e := funext fun q ↦ s.apply_symm_apply _
  have hcore' : range (fun x ↦ (s.symm ∘ e) (x, 0)) = A := by
    change range (s.symm ∘ fun x ↦ e (x, 0)) = A
    rw [range_comp, hcore, image_image]
    simp
  have heq : Band.twist e n = s ∘ Band.twist (s.symm ∘ e) n ∘ s.symm := funext fun x ↦ by
    have h := Band.comp_twist (φ := ⇑s) (show Bijective ⇑s from s.bijective) he'
      (by rw [hse]; exact he) n (s.symm x)
    rw [hse, s.apply_symm_apply] at h
    exact h.symm
  rw [heq]
  exact hs.comp htrans ((hA n _ he' hcore').comp htrans (hs.symm hsymm))

/-- Two curves crossing once are carried to one another with their senses by a move fixing the
complement of an open set around them, if the twists about both are moves. -/
theorem exists_isMove_sameSense (htrans : ∀ φ ψ, G φ → G ψ → G (φ.trans ψ))
    (hiso : ∀ φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, IsCompactlyIsotopicToId (𝓡 2) φ → G φ) {U : Set F}
    (hU : IsOpen U) {c d : SimpleClosedCurve (𝓡 2) F} (hc : c.range ⊆ U) (hd : d.range ⊆ U)
    (ht : c.IsTransverse d) (h1 : (c.range ∩ d.range).ncard = 1)
    (htw : ∀ (n : ℤ) e, IsAnnularBand (𝓡 2) e →
      (range (fun x ↦ e (x, 0)) = c.range ∨ range (fun x ↦ e (x, 0)) = d.range) →
      IsMove o G (Band.twist e n)) :
    ∃ T, (IsMove o G T ∧ EqOn T id Uᶜ) ∧ SameSense (T ∘ c.toFun) d.toFun :=
  exists_sameSense_of_crossing o hU hc hd ht h1 (fun T ↦ IsMove o G T ∧ EqOn T id Uᶜ)
    (fun _ hh ↦ ⟨.of_isotopy hiso hh.isCompactlyIsotopicToId, fun _ hx ↦ hh.apply_of_notMem hx⟩)
    (fun n e he heU hcore ↦ ⟨htw n e he hcore,
      fun x hx ↦ Band.twist_of_notMem (fun h ↦ hx (heU h)) n⟩)
    fun _ _ hS hT ↦ ⟨hS.1.comp htrans hT.1,
      fun x hx ↦ by simp [hT.2 hx, hS.2 hx]⟩

omit [IsManifold (𝓡 2) ∞ F] in
/-- Disjoint curves have disjoint open neighbourhoods. -/
theorem exists_disjoint_nhds {ι : Type*} [Finite ι] {a : ι → SimpleClosedCurve (𝓡 2) F}
    (ha : Pairwise fun i j ↦ Disjoint (a i).range (a j).range) :
    ∃ W : ι → Set F, (∀ i, IsOpen (W i)) ∧ (∀ i, (a i).range ⊆ W i) ∧
      Pairwise fun i j ↦ Disjoint (W i) (W j) := by
  have hsep : ∀ i j, ∃ U V : Set F, IsOpen U ∧ IsOpen V ∧ (a i).range ⊆ U ∧ (a j).range ⊆ V ∧
      (i ≠ j → Disjoint U V) := fun i j ↦ by
    rcases eq_or_ne i j with h | h
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
        fun h' ↦ absurd h h'⟩
    · obtain ⟨U, V, hU, hV, hiU, hjV, hUV⟩ :=
        SeparatedNhds.of_isCompact_isCompact (a i).isCompact_range (a j).isCompact_range (ha h)
      exact ⟨U, V, hU, hV, hiU, hjV, fun _ ↦ hUV⟩
  choose U V hU hV hiU hjV hUV using hsep
  refine ⟨fun i ↦ ⋂ j, U i j ∩ V j i, fun i ↦ isOpen_iInter_of_finite fun j ↦ (hU i j).inter
    (hV j i), fun i ↦ subset_iInter fun j ↦ subset_inter (hiU i j) (hjV j i), fun i j hij ↦ ?_⟩
  exact (hUV i j hij).mono ((iInter_subset _ j).trans inter_subset_left)
    ((iInter_subset _ i).trans inter_subset_right)

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A linear map of the second coordinate which preserves an orientation of the plane is
positive. -/
theorem pos_of_preservesOrientation_prodMap {p : Orientation ℝ (ℝ × ℝ)
    (Fin (Module.finrank ℝ (ℝ × ℝ)))} {τ : ℝ}
    (h : PreservesOrientation ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (τ • LinearMap.id)) p p) :
    0 < τ := by
  have hdet := (preservesOrientation_self_iff_det_pos _ _).1 h
  rwa [LinearMap.det_prodMap, LinearMap.det_id, LinearMap.det_smul, LinearMap.det_id,
    Module.finrank_self, pow_one, mul_one, one_mul] at hdet

omit [T2Space F] in
/-- An orientation-preserving map carrying the line `s = 0` of a band to itself by the identity
keeps the two sides of the band. -/
theorem eq_one_of_linear_in_band {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e) {φ : F → F}
    (hφ : IsOrientationPreserving o o φ) (hφd : MDifferentiable (𝓡 2) (𝓡 2) φ) {τ : ℝ}
    (hτ : τ = 1 ∨ τ = -1) {ε : ℝ} (hε : 0 < ε)
    (hlin : ∀ q : ℝ × ℝ, |q.2| < ε → φ (e q) = e (q.1, τ * q.2)) : τ = 1 := by
  have : IsManifold (𝓡 2) 1 F := IsManifold.of_le (n := ∞) (by simp)
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 e := he.contMDiff.of_le (by simp)
  have hoe := o.isOrientationPreserving_comap e hsm he.bijective_mfderiv
  have hed : MDifferentiable 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e := he.contMDiff.mdifferentiable (by simp)
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.id ℝ ℝ).prodMap (τ • ContinuousLinearMap.id ℝ ℝ)
  have hL0 : L 0 = 0 := map_zero L
  have hev : φ ∘ e =ᶠ[𝓝 0] e ∘ L := by
    filter_upwards [(isOpen_lt continuous_snd.abs continuous_const).mem_nhds
      (show |(0 : ℝ × ℝ).2| < ε by simpa using hε)] with q hq
    simp [L, hlin q hq, Prod.map]
  have h1 := hφ.comp hoe hφd hed 0
  rw [show differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (φ ∘ e) 0 =
      differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (e ∘ L) 0 from hev.mfderiv_eq,
    show (φ ∘ e) 0 = e 0 by rw [hev.self_of_nhds, comp_apply, hL0],
    show differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (e ∘ L) 0 =
      (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e 0).comp L by
      change mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (e ∘ L) 0 = _
      rw [mfderiv_comp 0 (hed _) L.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv,
        L.fderiv, hL0]
      rfl] at h1
  have h2 := pos_of_preservesOrientation_prodMap (τ := τ)
    ((hoe 0).of_comp_left h1)
  rcases hτ with h | h
  · exact h
  · linarith

/-- A map which keeps each curve of a system with its sense is, after an isotopy near the system,
the identity near it. -/
theorem exists_isotopy_fixing_system {g : ℕ} {a : Fin g → SimpleClosedCurve (𝓡 2) F}
    (ha : Pairwise fun i j ↦ Disjoint (a i).range (a j).range) {χ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F}
    (hχ : IsOrientationPreserving o o χ) (hsense : ∀ i, SameSense (χ ∘ (a i).toFun) (a i).toFun) :
    ∃ k : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, IsCompactlyIsotopicToId (𝓡 2) k ∧
      ∃ S, IsOpen S ∧ (⋃ i, (a i).range) ⊆ S ∧ EqOn (k ∘ χ) id S := by
  obtain ⟨W, hWo, haW, hWd⟩ := exists_disjoint_nhds ha
  choose e he hcore heW using fun i ↦ (a i).exists_band_subset o (hWo i) (haW i)
  have hopen : ∀ i, IsOpen (range (e i)) := fun i ↦ (Band.isOpenMap_band (he i)).isOpen_range
  set V := ⋃ i, range (e i) with hVdef
  have hVo : IsOpen V := isOpen_iUnion hopen
  have hχcore : ∀ i, range (fun x ↦ (χ ∘ e i) (x, 0)) = range fun x ↦ e i (x, 0) := fun i ↦ by
    simp only [comp_apply, hcore]
    exact (hsense i).range_eq
  have hdisj : Pairwise fun i j ↦
      Disjoint (range fun x : ℝ ↦ e i (x, 0)) (range fun x : ℝ ↦ e j (x, 0)) := fun i j hij ↦ by
    change Disjoint _ _
    simp only [hcore]
    exact ha hij
  obtain ⟨k, hk, ε, hε, hlin⟩ := exists_isIsotopicToIdIn_linear
    (fun i ↦ (he i).diffeomorph_comp χ) he hχcore hdisj hVo
    fun i x ↦ mem_iUnion.2 ⟨i, (x, 0), rfl⟩
  obtain ⟨k', rfl⟩ := hk.exists_diffeomorph
  have hfix : ∀ i (q : ℝ × ℝ), |q.2| < ε → k' (χ (e i q)) = e i q := fun i ↦ by
    obtain ⟨σ, τ, -, hτ, h⟩ := hlin i
    -- the isotopy stays in the band, so the sense along the core is kept
    have hσ : σ = 1 := by
      obtain ⟨u, hu, hu1, hue⟩ := hsense i
      obtain ⟨Φ, hΦ, -, hΦ0, hΦ1, K, -, hKV, hΦK⟩ := hk
      have hpV : ∀ t, ∀ y ∈ V, Φ t y ∈ V := fun t y hy ↦ by
        by_contra hn
        have heq : Φ t (Φ t y) = Φ t y := hΦK t _ fun hmem ↦ hn (hKV hmem)
        exact hn ((show Φ t y = y from (Φ t).injective heq).symm ▸ hy)
      have hstart : ∀ x, χ (e i (x, 0)) = e i (u x, 0) := fun x ↦ by
        rw [hcore, hcore]
        exact hue x
      refine eq_one_of_homotopy_in_band (he i)
        (Φ := fun p ↦ Φ p.1 (χ (e i (p.2, 0))))
        (hΦ.continuous.comp (continuous_fst.prodMk (χ.continuous.comp
          ((he i).contMDiff.continuous.comp (continuous_snd.prodMk continuous_const)))))
        (fun t x ↦ by simp only [(he i).periodic]) (fun ⟨t, x⟩ ↦ ?_) hu hu1
        (fun x ↦ by simp only [hΦ0, hstart]) (fun x ↦ ?_)
      · let c : ℝ → F := fun s ↦ Φ s (χ (e i (x, 0)))
        have hc : Continuous c := hΦ.continuous.comp (continuous_id.prodMk continuous_const)
        have hsub : range c ⊆ range (e i) := by
          refine (isPreconnected_range hc).subset_left_of_subset_union (hopen i)
            (isOpen_iUnion fun j : {j // j ≠ i} ↦ hopen j)
            (disjoint_iUnion_right.2 fun j ↦ (hWd j.2.symm).mono (heW i) (heW j)) ?_
            ⟨c 0, ⟨0, rfl⟩, (u x, 0), by simp only [c, hΦ0, hstart]⟩
          rintro - ⟨s, rfl⟩
          obtain ⟨j, hj⟩ := mem_iUnion.1 (hpV s (χ (e i (x, 0)))
            (mem_iUnion.2 ⟨i, (u x, 0), (hstart x).symm⟩))
          rcases eq_or_ne j i with rfl | hne
          · exact .inl hj
          · exact .inr (mem_iUnion.2 ⟨⟨j, hne⟩, hj⟩)
        exact hsub ⟨t, rfl⟩
      · have := h (x, 0) (by simpa using hε)
        simpa [hΦ1] using this
    subst hσ
    simp only [one_mul] at h
    have hk' : IsOrientationPreserving o o (k' ∘ χ) :=
      hk.isCompactlyIsotopicToId.isOrientationPreserving.comp hχ
        (k'.mdifferentiable (by simp)) (χ.mdifferentiable (by simp))
    obtain rfl := eq_one_of_linear_in_band (he i) hk'
      ((k'.mdifferentiable (by simp)).comp (χ.mdifferentiable (by simp))) hτ hε h
    exact fun q hq ↦ by simpa using h q hq
  refine ⟨k', hk.isCompactlyIsotopicToId, ⋃ i, e i '' {q | |q.2| < ε}, isOpen_iUnion fun i ↦
    Band.isOpenMap_band (he i) _ (isOpen_lt continuous_snd.abs continuous_const), ?_, ?_⟩
  · refine iUnion_subset fun i ↦ ?_
    rintro - ⟨t, rfl⟩
    exact mem_iUnion.2 ⟨i, (t, 0), by simpa using hε, hcore i t⟩
  · rintro x hx
    obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hx
    exact hfix i q hq

/-- The complement of the curves of a system other than the curve `i`. -/
def avoidOthers {g : ℕ} (a : Fin g → SimpleClosedCurve (𝓡 2) F) (i : Fin g) : Set F :=
  (⋃ j : {j // j ≠ i}, (a j).range)ᶜ

omit [IsManifold (𝓡 2) ∞ F] in
/-- The complement of the other curves of a system is open. -/
theorem isOpen_avoidOthers {g : ℕ} (a : Fin g → SimpleClosedCurve (𝓡 2) F) (i : Fin g) :
    IsOpen (avoidOthers a i) :=
  (isClosed_iUnion_of_finite fun j : {j // j ≠ i} ↦ (a j).isCompact_range.isClosed).isOpen_compl

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A curve disjoint from the other curves of a system avoids them. -/
theorem range_subset_avoidOthers {g : ℕ} {a : Fin g → SimpleClosedCurve (𝓡 2) F} {i : Fin g}
    {c : SimpleClosedCurve (𝓡 2) F} (hc : ∀ j, j ≠ i → Disjoint (a j).range c.range) :
    c.range ⊆ avoidOthers a i :=
  subset_compl_iff_disjoint_right.2 (disjoint_iUnion_right.2 fun j ↦ (hc j j.2).symm)

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A map fixing the other curves of a system fixes each of them pointwise. -/
theorem apply_of_eqOn_avoidOthers {g : ℕ} {a : Fin g → SimpleClosedCurve (𝓡 2) F} {i j : Fin g}
    {T : F → F} (hT : EqOn T id (avoidOthers a i)ᶜ) (hji : j ≠ i) (t : ℝ) : T (a j t) = a j t :=
  hT (by simpa [avoidOthers] using ⟨j, hji, t, rfl⟩)

/-- If a move carries a system to one of two linked systems, a move carries it to the other, when
the twists about the system and its duals are moves and moves carry the duals to all others. -/
theorem exists_isMove_of_link {g : ℕ} {a b : Fin g → SimpleClosedCurve (𝓡 2) F}
    (ha : IsSystemIn univ a) (htrans : ∀ φ ψ, G φ → G ψ → G (φ.trans ψ))
    (hsymm : ∀ φ, G φ → G φ.symm)
    (hiso : ∀ φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, IsCompactlyIsotopicToId (𝓡 2) φ → G φ)
    (htw : ∀ i (n : ℤ) e, IsAnnularBand (𝓡 2) e →
      (range (fun x ↦ e (x, 0)) = (a i).range ∨ range (fun x ↦ e (x, 0)) = (b i).range) →
      IsMove o G (Band.twist e n))
    (harc : ∀ i (c : SimpleClosedCurve (𝓡 2) F), (a i).IsTransverse c →
      ((a i).range ∩ c.range).ncard = 1 → (∀ j, j ≠ i → Disjoint (a j).range c.range) →
      ∃ s : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, G s ∧ IsOrientationPreserving o o s ∧
        HasCompactSupportIn univ s ∧ s '' (b i).range = c.range)
    {x y : Fin g → SimpleClosedCurve (𝓡 2) F} (hxy : IsSystemLink univ x y)
    (h : ∃ φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, IsMove o G φ ∧ ∀ i, φ '' (a i).range = (x i).range) :
    ∃ φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, IsMove o G φ ∧ ∀ i, φ '' (a i).range = (y i).range := by
  obtain ⟨hx, hy, hlink⟩ := hxy
  obtain ⟨φ, hφ, hφa⟩ := h
  rcases hlink with ⟨h, hh, him⟩ | ⟨i, ht, h1, hrest⟩
  · have hm := (IsMove.of_isotopy (o := o) hiso hh.isCompactlyIsotopicToId).comp htrans hφ
    obtain ⟨ψ, hψ, -⟩ := id hm
    refine ⟨ψ, hψ ▸ hm, fun i ↦ ?_⟩
    rw [hψ, image_comp, hφa, him]
  · have hinj : Injective ⇑φ.symm := φ.symm.injective
    set c := (y i).mapDiffeomorph φ.symm with hcdef
    have hback : ∀ j, φ.symm '' (x j).range = (a j).range := fun j ↦ by
      rw [← hφa j, image_image]
      simp
    have hc : c.range = φ.symm '' (y i).range := SimpleClosedCurve.range_mapDiffeomorph _ _
    have hac : (a i).IsTransverse c :=
      (ht.mapDiffeomorph φ.symm).of_range_eq
        (by rw [SimpleClosedCurve.range_mapDiffeomorph, hback]) rfl
    have hac1 : ((a i).range ∩ c.range).ncard = 1 := by
      rw [← hback, hc, ← image_inter hinj, ncard_image_of_injective _ hinj, h1]
    have hjc : ∀ j, j ≠ i → Disjoint (a j).range c.range := fun j hj ↦ by
      rw [← hback, hc, hrest j hj, disjoint_image_iff hinj]
      exact hy.disjoint hj
    obtain ⟨s, hs, hso, hsc, hsb⟩ := harc i c hac hac1 hjc
    obtain ⟨T, ⟨hT, hTU⟩, hTs⟩ := exists_isMove_sameSense (o := o) htrans hiso
      (isOpen_avoidOthers a i) (range_subset_avoidOthers fun j hj ↦ ha.disjoint hj)
      (range_subset_avoidOthers hjc) hac hac1
      fun n e he hcore ↦ hcore.elim (fun h ↦ htw i n e he (.inl h))
        fun h ↦ IsMove.twist_of_image htrans hsymm ⟨s, rfl, hs, hso, hsc⟩
          (fun n e he h ↦ htw i n e he (.inr h)) n he (h.trans hsb.symm)
    have hm := hφ.comp htrans hT
    obtain ⟨ψ, hψ, -⟩ := id hm
    refine ⟨ψ, hψ ▸ hm, fun j ↦ ?_⟩
    rw [hψ, image_comp]
    rcases eq_or_ne j i with rfl | hji
    · have : T '' (a j).range = c.range := by
        rw [SimpleClosedCurve.range, ← range_comp]
        exact hTs.range_eq
      rw [this, hc, image_image]
      simp
    · have : T '' (a j).range = (a j).range := by
        rw [SimpleClosedCurve.range, ← range_comp]
        exact congrArg Set.range (funext (apply_of_eqOn_avoidOthers hTU hji))
      rw [this, hφa j, hrest j hji]

/-- Each curve of a system is reversed by a move fixing the others, if the twists about it and a
dual are moves. -/
theorem exists_isMove_reverse {g : ℕ} {a : Fin g → SimpleClosedCurve (𝓡 2) F}
    (ha : IsSystemIn univ a) (htrans : ∀ φ ψ, G φ → G ψ → G (φ.trans ψ))
    (hiso : ∀ φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, IsCompactlyIsotopicToId (𝓡 2) φ → G φ) (i : Fin g)
    {c : SimpleClosedCurve (𝓡 2) F} (hac : (a i).IsTransverse c)
    (hac1 : ((a i).range ∩ c.range).ncard = 1) (hjc : ∀ j, j ≠ i → Disjoint (a j).range c.range)
    (htw : ∀ (n : ℤ) e, IsAnnularBand (𝓡 2) e →
      (range (fun x ↦ e (x, 0)) = (a i).range ∨ range (fun x ↦ e (x, 0)) = c.range) →
      IsMove o G (Band.twist e n)) :
    ∃ R, IsMove o G R ∧ EqOn R id (avoidOthers a i)ᶜ ∧
      SameSense (R ∘ (a i).toFun) fun t ↦ a i (-t) := by
  have hU := isOpen_avoidOthers a i
  have haU : (a i).range ⊆ avoidOthers a i := range_subset_avoidOthers fun j hj ↦ ha.disjoint hj
  have hneg : SimpleClosedCurve.IsParameterChange fun t : ℝ ↦ -t :=
    ⟨contDiff_neg, fun t ↦ by simp, ⟨-1, .inr rfl, fun t ↦ by push_cast; ring⟩⟩
  set a' := (a i).reparam _ hneg
  have ha' : a'.range = (a i).range := (a i).range_reparam hneg
  obtain ⟨T, ⟨hT, hTU⟩, hTs⟩ := exists_isMove_sameSense (o := o) htrans hiso hU haU
    (range_subset_avoidOthers hjc) hac hac1 htw
  obtain ⟨S, ⟨hS, hSU⟩, hSs⟩ := exists_isMove_sameSense (o := o) htrans hiso hU
    (range_subset_avoidOthers hjc) (ha' ▸ haU) (hac.symm.of_range_eq rfl ha')
    (by rw [ha', inter_comm, hac1]) fun n e he h ↦ htw n e he (ha' ▸ h.symm)
  exact ⟨S ∘ T, hS.comp htrans hT, fun x hx ↦ by simp [hTU hx, hSU hx],
    (hTs.map S).trans hSs⟩

/-- A move carrying a system to its image corrects to one carrying it there with the senses, if
each curve is reversed by a move fixing the others. -/
theorem exists_isMove_sameSense_system {g : ℕ} {a : Fin g → SimpleClosedCurve (𝓡 2) F}
    (htrans : ∀ φ ψ, G φ → G ψ → G (φ.trans ψ)) (f : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F)
    {φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F} (hφ : IsMove o G φ) (hφa : ∀ i, φ '' (a i).range = f '' (a i).range)
    (hflip : ∀ i, ∃ R, IsMove o G R ∧ EqOn R id (avoidOthers a i)ᶜ ∧
      SameSense (R ∘ (a i).toFun) fun t ↦ a i (-t)) :
    ∃ ψ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, IsMove o G ψ ∧
      (∀ i, ψ '' (a i).range = f '' (a i).range) ∧
      ∀ i ∈ Finset.univ, SameSense (ψ ∘ (a i).toFun) (f ∘ (a i).toFun) := by
  generalize (Finset.univ : Finset (Fin g)) = s
  induction s using Finset.induction with
  | empty => exact ⟨φ, hφ, hφa, by simp⟩
  | insert i s hi ih =>
    obtain ⟨ψ, hψ, hψa, hψs⟩ := ih
    have hr : ((a i).mapDiffeomorph ψ).range = ((a i).mapDiffeomorph f).range := by
      rw [SimpleClosedCurve.range_mapDiffeomorph, SimpleClosedCurve.range_mapDiffeomorph, hψa]
    obtain ⟨u, d, hue, hus, hd, hu1⟩ := exists_change_of_range_eq hr
    rcases hd with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · refine ⟨ψ, hψ, hψa, Finset.forall_mem_insert _ _ _ |>.2 ⟨?_, hψs⟩⟩
      exact ⟨u, hus.continuous, hu1, fun t ↦ (hue t).symm⟩
    · obtain ⟨R, hR, hRU, hRs⟩ := hflip i
      have hm := hψ.comp htrans hR
      obtain ⟨χ, hχ, -⟩ := id hm
      refine ⟨χ, hχ ▸ hm, fun j ↦ ?_, Finset.forall_mem_insert _ _ _ |>.2 ⟨?_, fun j hj ↦ ?_⟩⟩
      · rw [hχ, image_comp]
        rcases eq_or_ne j i with rfl | hji
        · rw [SimpleClosedCurve.range, ← range_comp, hRs.range_eq]
          rw [show (fun t ↦ a j (-t)) = (a j).toFun ∘ Neg.neg from rfl,
            neg_surjective.range_comp]
          exact hψa j
        · rw [← hψa j, SimpleClosedCurve.range, ← range_comp]
          exact congrArg (fun γ ↦ ψ '' Set.range γ) (funext (apply_of_eqOn_avoidOthers hRU hji))
      · rw [hχ]
        refine (hRs.map ψ).trans ⟨fun t ↦ u (-t), hus.continuous.comp continuous_neg,
          fun t ↦ ?_, fun t ↦ (hue (-t)).symm⟩
        have := hu1 (-t - 1)
        rw [sub_add_cancel] at this
        change u (-(t + 1)) = u (-t) + 1
        rw [neg_add, ← sub_eq_add_neg]
        linarith
      · have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
        rw [hχ, Function.comp_assoc,
          show R ∘ (a j).toFun = (a j).toFun from funext (apply_of_eqOn_avoidOthers hRU hji)]
        exact hψs j hj

/-- Every orientation-preserving diffeomorphism with compact support belongs to a class closed
under composition and inversion that holds isotopies, the maps supported off a non-separating
system of curves, the twists about the system and a system of duals, and moves of these duals to
all others. -/
theorem mem_of_handle_moves [PreconnectedSpace F] {g : ℕ}
    {a b : Fin g → SimpleClosedCurve (𝓡 2) F} (ha : IsSystemIn univ a)
    (hab : ∀ i, (a i).IsTransverse (b i)) (hab1 : ∀ i, ((a i).range ∩ (b i).range).ncard = 1)
    (hba : ∀ i j, j ≠ i → Disjoint (a j).range (b i).range)
    (htrans : ∀ φ ψ, G φ → G ψ → G (φ.trans ψ)) (hsymm : ∀ φ, G φ → G φ.symm)
    (hiso : ∀ φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, IsCompactlyIsotopicToId (𝓡 2) φ → G φ)
    (hsupp : ∀ φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, IsOrientationPreserving o o φ →
      HasCompactSupportIn (⋃ i, (a i).range)ᶜ φ → G φ)
    (htwist : ∀ (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) (n : ℤ) (e : ℝ × ℝ → F) (i : Fin g),
      IsAnnularBand (𝓡 2) e →
      (range (fun x ↦ e (x, 0)) = (a i).range ∨ range (fun x ↦ e (x, 0)) = (b i).range) →
      ⇑φ = Band.twist e n → G φ)
    (harc : ∀ i (c : SimpleClosedCurve (𝓡 2) F), (a i).IsTransverse c →
      ((a i).range ∩ c.range).ncard = 1 → (∀ j, j ≠ i → Disjoint (a j).range c.range) →
      ∃ s : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, G s ∧ IsOrientationPreserving o o s ∧
        HasCompactSupportIn univ s ∧ s '' (b i).range = c.range)
    {f : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F} (hf : IsOrientationPreserving o o f)
    (hfc : HasCompactSupportIn univ f) : G f := by
  have htw : ∀ i (n : ℤ) e, IsAnnularBand (𝓡 2) e →
      (range (fun x ↦ e (x, 0)) = (a i).range ∨ range (fun x ↦ e (x, 0)) = (b i).range) →
      IsMove o G (Band.twist e n) := fun i n e he hc ↦
    .of_twist he n fun φ hφ ↦ htwist φ n e i he hc hφ
  have hfa : IsSystemIn univ fun i ↦ (a i).mapDiffeomorph f := by
    have hinj : Injective ⇑f := f.injective
    have hsurj : Surjective ⇑f := f.surjective
    refine ⟨fun i ↦ subset_univ _, fun i j hij ↦ ?_, ?_⟩
    · change Disjoint _ _
      rw [SimpleClosedCurve.range_mapDiffeomorph, SimpleClosedCurve.range_mapDiffeomorph,
        disjoint_image_iff hinj]
      exact ha.disjoint hij
    · simp only [SimpleClosedCurve.range_mapDiffeomorph]
      rw [← image_iUnion, ← image_univ_of_surjective hsurj, ← image_sdiff hinj]
      exact ha.isPreconnected.image f f.continuous.continuousOn
  -- a move carrying the system to its image
  obtain ⟨φ, hφ, hφa⟩ : ∃ φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, IsMove o G φ ∧
      ∀ i, φ '' (a i).range = ((fun j ↦ (a j).mapDiffeomorph f) i).range := by
    have hchain := reflTransGen_isSystemLink o isOpen_univ isPreconnected_univ ha hfa
    generalize (fun j ↦ (a j).mapDiffeomorph f) = z at hchain ⊢
    induction hchain with
    | refl =>
      exact ⟨Diffeomorph.refl (𝓡 2) F ∞,
        IsMove.of_isotopy hiso (IsIsotopicToIdIn.id (U := univ)).isCompactlyIsotopicToId,
        fun i ↦ image_id _⟩
    | tail _ hlink ih => exact exists_isMove_of_link ha htrans hsymm hiso htw harc hlink ih
  -- a move carrying the system to its image with the senses
  obtain ⟨ψ, hψ, -, hψs⟩ := exists_isMove_sameSense_system htrans f hφ
    (fun i ↦ (hφa i).trans (SimpleClosedCurve.range_mapDiffeomorph _ _))
    fun i ↦ exists_isMove_reverse ha htrans hiso i (hab i) (hab1 i) (hba i) (htw i)
  have hψ' := hψ.symm hsymm
  obtain ⟨ψi, hψi, -, hψio, L, hL, -, hψL⟩ := id hψ'
  obtain rfl : ψi = ψ.symm := Diffeomorph.ext (congrFun hψi)
  -- the rest fixes a neighbourhood of the system after an isotopy
  set χ := f.trans ψ.symm with hχdef
  have hχo : IsOrientationPreserving o o χ :=
    hψio.comp hf (ψ.symm.mdifferentiable (by simp)) (f.mdifferentiable (by simp))
  obtain ⟨K, hK, -, hfK⟩ := hfc
  obtain ⟨k, hk, S, hS, haS, hfix⟩ := exists_isotopy_fixing_system ha.disjoint hχo fun i ↦ by
    refine SameSense.symm (γ := a i) (δ := (a i).mapDiffeomorph χ) ?_
    obtain ⟨u, hu, hu1, hue⟩ := hψs i (Finset.mem_univ i)
    exact ⟨u, hu, hu1, fun t ↦ by
      rw [SimpleClosedCurve.mapDiffeomorph_apply, ← ψ.symm_apply_apply (a i t)]
      exact congrArg ψ.symm (hue t)⟩
  have hko := hk.isOrientationPreserving (o := o)
  have hkm : IsMove o G k := .of_isotopy hiso hk
  obtain ⟨k₁, hk₁, -, -, N, hN, -, hkN⟩ := id hkm
  obtain rfl : k₁ = k := Diffeomorph.ext (congrFun hk₁)
  have hrest : IsMove o G (χ.trans k₁) := by
    have hKL : HasCompactSupportIn (⋃ i, (a i).range)ᶜ (χ.trans k₁) := by
      refine ⟨(K ∪ L ∪ N) \ S, ((hK.union hL).union hN).diff hS,
        fun x hx ↦ fun h ↦ hx.2 (haS h), fun x hx ↦ ?_⟩
      by_cases hxS : x ∈ S
      · exact hfix hxS
      · obtain ⟨⟨hxK, hxL⟩, hxN⟩ : (x ∉ K ∧ x ∉ L) ∧ x ∉ N := by
          simpa [hxS, not_or] using hx
        change k₁ (ψ.symm (f x)) = x
        rw [hfK x hxK, hψL x hxL, hkN x hxN]
    have ho' : IsOrientationPreserving o o (χ.trans k₁) :=
      hko.comp hχo (k₁.mdifferentiable (by simp)) (χ.mdifferentiable (by simp))
    exact ⟨_, rfl, hsupp _ ho' hKL, ho',
      let ⟨M, hM, _, h⟩ := hKL; ⟨M, hM, subset_univ _, h⟩⟩
  obtain ⟨θ, hθ, hGθ, -⟩ := hψ.comp htrans ((hkm.symm hsymm).comp htrans hrest)
  have hfθ : θ = f := Diffeomorph.ext fun x ↦ by
    rw [hθ]
    simp [hχdef]
  exact hfθ ▸ hGθ

end CobordismLow
