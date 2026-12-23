/-
Homeomorphisms of the standard surfaces that fix the rim and the based loops are isotopic to the
identity relative to the rim.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.DiscComplementIsotopy
import Canon.Lemmas.FiniteTypeFoundations.Topology.PresentsUnique
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurfaceLoopsFix
import Canon.Lemmas.Surface.HomotopicallyAperiodic.CatMap
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.FinitePoints

/-!
# Mapping classes of the standard surfaces are told apart by the based loops

`F_g` is the complement of an open disc in the closed surface of genus `g`, a smooth disc after a
homeomorphism.  A homeomorphism fixing the rim extends by the identity of the disc, and the
theorem of Dehn, Nielsen and Baer relative to the disc applies.

Route: the genus zero case is Alexander's trick `exists_isotopy_square`; for positive genus the
disc theorem `Surface.exists_homeomorph_discs` makes the disc smooth,
`SurfaceLoops.eq_id_of_fix_alphaLoop_betaLoop` gives the action on the fundamental group, and
`exists_isotopy_rel_disc` the isotopy.

## Main results

* `FiniteTypeFoundations.exists_isotopy_rim`
-/

open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval
open FundamentalGroup

noncomputable section

namespace FiniteTypeFoundations

open Canon.HandlebodyProfile (Surface)

/-- A point of `F_g` is on the rim exactly when it is not planar. -/
theorem rim_iff_not_isPlanarAt {g : ℕ} (x : standardSurface g) :
    max |(x : Space) 0| |(x : Space) 1| = 1 ↔ ¬ Surface.IsPlanarAt x := by
  have h := (boundary_standardSurface g).symm.trans
    (isOfType_standardSurface g).topManifold_boundary_eq_setOf_not_isPlanarAt
  exact Set.ext_iff.1 h x

/-- A map of the complement of an open disc fixing its edge, extended by the identity of the
disc. -/
theorem exists_extend_id {X : Type*} [TopologicalSpace X] [T2Space X] {e : ℂ → X}
    (he : IsOpenEmbedding e) (k : C(↥(e '' ball 0 1)ᶜ, ↥(e '' ball 0 1)ᶜ))
    (hk : ∀ y : ↥(e '' ball 0 1)ᶜ, (y : X) ∈ e '' sphere 0 1 → k y = y) :
    ∃ φ : C(X, X), (∀ y : ↥(e '' ball 0 1)ᶜ, φ y = k y) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, φ (e z) = e z := by
  classical
  have hC : IsClosed (e '' ball 0 1)ᶜ := (he.isOpenMap _ isOpen_ball).isClosed_compl
  have hB : IsClosed (e '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image he.continuous).isClosed
  let φ : X → X := fun y => if h : y ∈ (e '' ball 0 1)ᶜ then (k ⟨y, h⟩ : X) else y
  have hφ : ∀ y (h : y ∈ (e '' ball 0 1)ᶜ), φ y = k ⟨y, h⟩ := fun y h => dif_pos h
  have hfix : ∀ z ∈ closedBall (0 : ℂ) 1, φ (e z) = e z := fun z hz => by
    by_cases h : e z ∈ (e '' ball 0 1)ᶜ
    · rw [hφ _ h, hk ⟨e z, h⟩ ⟨z, ?_, rfl⟩]
      rw [mem_sphere]
      exact le_antisymm hz (not_lt.1 fun hlt => h ⟨z, hlt, rfl⟩)
    · exact dif_neg h
  refine ⟨⟨φ, ?_⟩, fun y => hφ y y.2, hfix⟩
  refine continuousOn_univ.1 (((ContinuousOn.union_of_isClosed ?_ ?_ hC hB)).mono ?_)
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp k.continuous).congr fun y => ?_
    exact (hφ y y.2).symm
  · exact continuousOn_id.congr fun y ⟨z, hz, hzy⟩ => by rw [← hzy]; exact hfix z hz
  · intro y _
    by_cases h : y ∈ e '' ball 0 1
    · exact Or.inr (image_mono ball_subset_closedBall h)
    · exact Or.inl h

/-- The standard surface of positive genus as the complement of a smooth disc in the closed
surface, its rim going to the edge of the disc. -/
theorem exists_homeomorph_disc_compl (g : ℕ) :
    ∃ e : ℂ → Surface g, IsOpenEmbedding e ∧ ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ e ∧
      (∀ z, Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z)) ∧
      ∃ ψ : standardSurface g ≃ₜ ↥(e '' ball 0 1)ᶜ, ∀ x : standardSurface g,
        max |(x : Space) 0| |(x : Space) 1| = 1 ↔ (ψ x : Surface g) ∈ e '' sphere 0 1 := by
  obtain ⟨d⟩ := Surface.nonempty_homeomorph_closedModel_standard g
  have hX := Surface.isOfType_of_homeomorph_standard d
  have := hX.t2Space
  obtain ⟨p⟩ : Nonempty (Surface g) := hX.connectedSpace.toNonempty
  obtain ⟨c, hc, hce, -, -⟩ := Canon.exists_modelSpace_embedding_subset
    (E := EuclideanSpace ℝ (Fin 2)) (M := Surface g) isOpen_univ (mem_univ p)
  let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  have he : IsOpenEmbedding (c ∘ L) := hce.comp L.toHomeomorph.isOpenEmbedding
  have hLd : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ L := L.toDiffeomorph.isLocalDiffeomorph
  have hloc : ∀ z, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (c ∘ L) z := fun z =>
    (hLd z).comp (g := c) (hg := hc (L z))
  refine ⟨c ∘ L, he, hc.contMDiff.comp L.contDiff.contMDiff, fun z => ?_, ?_⟩
  · rw [← (hloc z).mfderivToContinuousLinearEquiv_coe (by simp)]
    exact ((hloc z).mfderivToContinuousLinearEquiv (by simp)).bijective
  obtain ⟨D, P, hD, hdisj, -, hP, ⟨f⟩⟩ := isOfType_standardSurface g
  obtain rfl := Finset.card_eq_zero.1 hP
  have hMS : ∀ y : Surface.standard g, Surface.IsPlanarAt y := Surface.StandardModel.exists_chart g
  have := (Surface.isOfType_of_homeomorph_standard
    (Homeomorph.refl (Surface.standard g))).connectedSpace
  let D' : Fin 1 → EuclideanSpace ℝ (Fin 2) → Surface.standard g := fun _ => d ∘ c
  obtain ⟨h, hh, -⟩ := Surface.exists_homeomorph_discs hMS hD (D' := D') (fun _ => d.isOpenEmbedding.comp hce)
    hdisj (fun i j hij => absurd (Subsingleton.elim i j) hij) (P := ∅) (P' := ∅)
    (fun _ => by simp) (fun _ => by simp) rfl
  have himage : ∀ s : Set (EuclideanSpace ℝ (Fin 2)), c '' s =
      (c ∘ L) '' (L.symm '' s) := fun s => by
    rw [← image_comp]; exact image_congr fun x _ => by simp
  have hball : c '' ball 0 1 = (c ∘ L) '' ball 0 1 := by
    rw [himage]; congr 1
    exact (Complex.orthonormalBasisOneI.repr.symm.image_ball 0 1).trans (by rw [map_zero])
  have hsphere : c '' sphere 0 1 = (c ∘ L) '' sphere 0 1 := by
    rw [himage]; congr 1
    exact (Complex.orthonormalBasisOneI.repr.symm.image_sphere 0 1).trans (by rw [map_zero])
  have hset : h '' (((⋃ j, D j '' ball 0 1) ∪
      (↑(∅ : Finset (Surface.standard g)) : Set (Surface.standard g))))ᶜ =
      d '' ((c ∘ L) '' ball 0 1)ᶜ := by
    rw [Finset.coe_empty, union_empty, image_compl_eq h.bijective, image_iUnion,
      image_compl_eq d.bijective, ← hball, ← image_comp]
    congr 1
    exact (iUnion_congr hh).trans (iUnion_const (d ∘ c '' ball 0 1))
  let ψ : standardSurface g ≃ₜ ↥((c ∘ L) '' ball 0 1)ᶜ :=
    f.trans ((h.image _).trans ((Homeomorph.setCongr hset).trans (d.image _).symm))
  refine ⟨ψ, fun x => ?_⟩
  have hM : ∀ y : Surface g, Surface.IsPlanarAt y := fun y => by
    rw [← Surface.isPlanarAt_homeomorph_iff d]
    exact hMS _
  have e1 : ((⋃ _j : Fin 1, c '' ball 0 1) ∪ (∅ : Set (Surface g)))ᶜ =
      ((c ∘ L) '' ball 0 1)ᶜ := by rw [iUnion_const, union_empty, hball]
  rw [rim_iff_not_isPlanarAt, ← Surface.isPlanarAt_homeomorph_iff
      (ψ.trans (Homeomorph.setCongr e1.symm)),
    Surface.not_isPlanarAt_compl_discs_iff (fun _ => c) (∅ : Set (Surface g)) hM
      (fun _ => hce.continuous) finite_empty, iUnion_const, hsphere]
  rfl

/-- The rim-fixing homeomorphisms of positive genus. -/
theorem exists_isotopy_rim_of_pos {g : ℕ} (hg : 1 ≤ g) (h : standardSurface g ≃ₜ standardSurface g)
    (hrim : ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 → h x = x)
    (hloops : ∀ a ∈ SurfaceLoops.loopClasses g,
      mapOfEq (h : C(standardSurface g, standardSurface g))
        (hrim (surfaceBasepoint g) (by simp [surfaceBasepoint])) a = a) :
    ∃ W : C(I × standardSurface g, standardSurface g), (∀ x, W (0, x) = x) ∧
      (∀ x, W (1, x) = h x) ∧ (∀ s, Bijective fun x => W (s, x)) ∧
      ∀ s (x : standardSurface g), max |(x : Space) 0| |(x : Space) 1| = 1 → W (s, x) = x := by
  obtain ⟨e, he, hsm, hbij, ψ, hψ⟩ := exists_homeomorph_disc_compl g
  obtain ⟨d⟩ := Surface.nonempty_homeomorph_closedModel_standard g
  have := (Surface.isOfType_of_homeomorph_standard d).t2Space
  have hK : ∀ (f : standardSurface g ≃ₜ standardSurface g),
      (∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 → f x = x) →
      ∃ φ : C(Surface g, Surface g),
        (∀ y : ↥(e '' ball 0 1)ᶜ, φ y = ψ (f (ψ.symm y))) ∧
        ∀ z ∈ closedBall (0 : ℂ) 1, φ (e z) = e z := fun f hf =>
    exists_extend_id he ⟨fun y => ψ (f (ψ.symm y)), by fun_prop⟩ fun y hy => by
      show ψ (f (ψ.symm y)) = y
      rw [hf _ ((hψ _).2 (by rwa [ψ.apply_symm_apply])), ψ.apply_symm_apply]
  have hrim' : ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 → h.symm x = x :=
    fun x hx => (h.symm_apply_eq).2 (hrim x hx).symm
  obtain ⟨φ, hφ, hφfix⟩ := hK h hrim
  obtain ⟨φ', hφ', hφfix'⟩ := hK h.symm hrim'
  have hinv : ∀ (a b : C(Surface g, Surface g)) (f : standardSurface g ≃ₜ standardSurface g),
      (∀ y : ↥(e '' ball 0 1)ᶜ, a y = ψ (f (ψ.symm y))) →
      (∀ y : ↥(e '' ball 0 1)ᶜ, b y = ψ (f.symm (ψ.symm y))) →
      (∀ z ∈ closedBall (0 : ℂ) 1, a (e z) = e z) →
      (∀ z ∈ closedBall (0 : ℂ) 1, b (e z) = e z) → ∀ y, b (a y) = y := by
    intro a b f ha hb haf hbf y
    by_cases hy : y ∈ e '' ball 0 1
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [haf z (ball_subset_closedBall hz), hbf z (ball_subset_closedBall hz)]
    · rw [ha ⟨y, hy⟩, hb, ψ.symm_apply_apply, f.symm_apply_apply, ψ.apply_symm_apply]
  let Φ : Surface g ≃ₜ Surface g :=
    { toFun := φ, invFun := φ',
      left_inv := hinv φ φ' h hφ hφ' hφfix hφfix',
      right_inv := hinv φ' φ h.symm hφ' (by simpa using hφ) hφfix' hφfix,
      continuous_toFun := φ.continuous, continuous_invFun := φ'.continuous }
  have he1 : e 1 ∈ (e '' ball 0 1)ᶜ := by
    rintro ⟨z, hz, hz1⟩
    rw [he.injective hz1] at hz
    simp at hz
  set x₀ : ↥(e '' ball 0 1)ᶜ := ⟨e 1, he1⟩
  have hb : max |(ψ.symm x₀ : Space) 0| |(ψ.symm x₀ : Space) 1| = 1 :=
    (hψ _).2 (by rw [ψ.apply_symm_apply]; exact ⟨1, by simp, rfl⟩)
  -- the rim is connected, so the action at its point is trivial too
  obtain ⟨γ, -, hγ, -⟩ := (isOfType_standardSurface g).exists_boundaryCircle
    (x := surfaceBasepoint g) (by rw [boundary_standardSurface]; simp [surfaceBasepoint])
  rw [boundary_standardSurface] at hγ
  obtain ⟨z, hz⟩ : surfaceBasepoint g ∈ range γ := by rw [hγ]; simp [surfaceBasepoint]
  obtain ⟨z', hz'⟩ : ψ.symm x₀ ∈ range γ := by rw [hγ]; exact hb
  let p : Path (surfaceBasepoint g) (ψ.symm x₀) :=
    ((PathConnectedSpace.somePath z z').map γ.continuous).cast hz.symm hz'.symm
  have hfixb : ∀ a, mapOfEq (h : C(standardSurface g, standardSurface g)) (hrim _ hb) a = a :=
    mapOfEq_eq_id_of_fixed_path _ _ _ p
      (fun t => hrim _ (hγ.subset ⟨(PathConnectedSpace.somePath z z') t, rfl⟩))
      (DFunLike.congr_fun (SurfaceLoops.eq_id_of_fix_alphaLoop_betaLoop hloops))
  let ψc : C(standardSurface g, ↥(e '' ball 0 1)ᶜ) := ⟨ψ, ψ.continuous⟩
  let ψi : C(↥(e '' ball 0 1)ᶜ, standardSurface g) := ⟨ψ.symm, ψ.symm.continuous⟩
  let k := ψc.comp ((h : C(standardSurface g, standardSurface g)).comp ψi)
  have hkx : k x₀ = x₀ := by
    show ψ (h (ψ.symm x₀)) = x₀
    rw [hrim _ hb, ψ.apply_symm_apply]
  have hπ : ∀ a, mapOfEq k hkx a = a := fun a => by
    rw [mapOfEq_comp_apply ψc ((h : C(standardSurface g, standardSurface g)).comp ψi) k
      (fun _ => rfl) (hrim _ hb) (ψ.apply_symm_apply x₀) hkx,
      mapOfEq_comp_apply (h : C(standardSurface g, standardSurface g)) ψi _ (fun _ => rfl) rfl
        (hrim _ hb) (hrim _ hb), hfixb,
      ← mapOfEq_comp_apply ψc ψi (ContinuousMap.id _) (fun y => (ψ.apply_symm_apply y).symm) rfl
        (ψ.apply_symm_apply x₀) rfl]
    induction a using Quotient.inductionOn with
    | _ l => exact mapOfEq_fromPath_mk (ContinuousMap.id _) rfl l
  obtain ⟨W, hW0, hW1, hWb, hWfix⟩ := exists_isotopy_rel_disc hg he.injective hsm hbij he Φ
    hφfix x₀ rfl k (fun y => (hφ y).symm) hkx hπ
  have hmem : ∀ s (y : ↥(e '' ball 0 1)ᶜ), W (s, y) ∈ (e '' ball 0 1)ᶜ := fun s y =>
    apply_notMem_of_fixed (D := e '' ball 0 1) (f := fun x => W (s, x)) (hWb s).1
      (fun x ⟨z, hz, hzx⟩ => by rw [← hzx]; exact hWfix s z (ball_subset_closedBall hz)) y.2
  refine ⟨⟨fun q => ψ.symm ⟨W (q.1, ψ q.2), hmem q.1 (ψ q.2)⟩, by fun_prop⟩, fun x => ?_,
    fun x => ?_, fun s => ⟨fun x y hxy => ?_, fun x => ?_⟩, fun s x hx => ?_⟩
  · exact (Homeomorph.symm_apply_eq ψ).2 (Subtype.ext (hW0 _))
  · refine (Homeomorph.symm_apply_eq ψ).2 (Subtype.ext ((hW1 _).trans ((hφ _).trans ?_)))
    rw [ψ.symm_apply_apply]
  · exact ψ.injective (Subtype.ext ((hWb s).1
      (congrArg Subtype.val (ψ.symm.injective hxy))))
  · obtain ⟨y, hy⟩ := (hWb s).2 (ψ x)
    have hy' : y ∈ (e '' ball 0 1)ᶜ := fun ⟨z, hzb, hzy⟩ => by
      have hfix := hWfix s z (ball_subset_closedBall hzb)
      rw [hzy] at hfix
      exact (ψ x).2 ⟨z, hzb, hzy.trans (hfix.symm.trans hy)⟩
    refine ⟨ψ.symm ⟨y, hy'⟩, ?_⟩
    refine (Homeomorph.symm_apply_eq ψ).2 (Subtype.ext ?_)
    show W (s, (ψ (ψ.symm ⟨y, hy'⟩) : Surface g)) = ψ x
    rw [ψ.apply_symm_apply]
    exact hy
  · obtain ⟨z, hzs, hzy⟩ := (hψ x).1 hx
    refine (Homeomorph.symm_apply_eq ψ).2 (Subtype.ext ?_)
    show W (s, (ψ x : Surface g)) = ψ x
    rw [← hzy]
    exact hWfix s z (sphere_subset_closedBall hzs)

/-- **The based loops tell mapping classes of `F_g` apart.**  A homeomorphism of `F_g` fixing the
rim and, up to homotopy, the loops `αᵢ`, `βᵢ` is isotopic to the identity relative to the rim. -/
theorem exists_isotopy_rim {g : ℕ} (h : standardSurface g ≃ₜ standardSurface g)
    (hrim : ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 → h x = x)
    (hloops : ∀ a ∈ SurfaceLoops.loopClasses g,
      mapOfEq (h : C(standardSurface g, standardSurface g))
        (hrim (surfaceBasepoint g) (by simp [surfaceBasepoint])) a = a) :
    ∃ W : C(I × standardSurface g, standardSurface g), (∀ x, W (0, x) = x) ∧
      (∀ x, W (1, x) = h x) ∧ (∀ s, Bijective fun x => W (s, x)) ∧
      ∀ s (x : standardSurface g), max |(x : Space) 0| |(x : Space) 1| = 1 → W (s, x) = x := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  swap
  · exact exists_isotopy_rim_of_pos hg h hrim hloops
  obtain ⟨Ψ, hΨ⟩ := exists_isotopy_square
  obtain ⟨hΨ0, hΨrim, hΨinv⟩ := hΨ h hrim
  have hrim' : ∀ x : standardSurface 0, max |(x : Space) 0| |(x : Space) 1| = 1 → h.symm x = x :=
    fun x hx => (h.symm_apply_eq).2 (hrim x hx).symm
  refine ⟨⟨fun q => Ψ h hrim (q.2, σ q.1), by fun_prop⟩, fun x => ?_, fun x => ?_, fun s => ?_,
    fun s x hx => hΨrim x _ hx⟩
  · show Ψ h hrim (x, σ 0) = x
    rw [unitInterval.symm_zero]; exact (hΨ0 x).2
  · show Ψ h hrim (x, σ 1) = h x
    rw [unitInterval.symm_one]; exact (hΨ0 x).1
  · exact Function.bijective_iff_has_inverse.2 ⟨fun y => Ψ h.symm hrim' (y, σ s),
      fun x => hΨinv hrim' x _, fun y => (hΨ h.symm hrim').2.2 hrim y _⟩

end FiniteTypeFoundations

end
