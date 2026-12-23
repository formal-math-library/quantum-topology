/-
Tests for the deformations of the data of a skein-valued count.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Deformation
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.Manifold.EmbeddedFactor
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.FibreMotion
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Lagrangian
import Canon.Lemmas.FurtherProofs.SkeinCount.BareSum
import Canon.Lemmas.FurtherProofs.SkeinCount.BentStructure
import Canon.Lemmas.FurtherProofs.SkeinCount.ConormalEnd
import Canon.Lemmas.FurtherProofs.SkeinCount.ConormalIsometry
import Canon.Lemmas.FurtherProofs.SkeinCount.DiscArea
import Canon.Lemmas.FurtherProofs.SkeinCount.DiscMaps
import Canon.Lemmas.FurtherProofs.SkeinCount.ExactPair
import Canon.Lemmas.FurtherProofs.SkeinCount.FlatClosedPart
import Canon.Lemmas.FurtherProofs.SkeinCount.FlatFamilies
import Canon.Lemmas.FurtherProofs.SkeinCount.KnotBrane
import Canon.Lemmas.FurtherProofs.SkeinCount.TurnedConormal

/-!
# Tests for deformations
-/

noncomputable section

namespace SkeinCount.DeformationSanity

open AlgebraicTopology Filter Metric Set
open scoped Manifold ContDiff

section PositiveClasses

open Canon.Models.CayleyDisc (Surface continuous_val mem_boundary_iff val)
open SkeinsOnBranes.Disc (contMDiff_val)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : SymplecticForm 𝓘(ℝ, E) X} {L : Set X}
  {A B : relativeHomology ℤ (univ : Set X) L (subset_univ L) 2}

/-- Sums of positive classes are positive. -/
theorem add_mem_positiveClasses (hA : A ∈ positiveClasses σ L) (hB : B ∈ positiveClasses σ L) :
    A + B ∈ positiveClasses σ L := by
  obtain ⟨u, hu, huA, h⟩ := hA
  obtain ⟨v, hv, hvB, h'⟩ := hB
  exact ⟨u.sum v, hu.sumElim hv, huA.sumElim hvB, (add_pos h h').trans_eq
    (integral_pullback_sumElim
      (StatementNotions.CurveArea.isSmoothForm_and_extDeriv_eq_zero σ).1 hu hv).symm⟩

/-- **Holomorphic curves** have positive classes unless they are empty. -/
theorem mem_positiveClasses_of_isHolomorphic
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J)
    (hc : ∀ x v w, σ.toFun x ![J x v, J x w] = σ.toFun x ![v, w]) {u : BareMap L}
    (hu : u.IsHolomorphic fun _ => J) [Nonempty u.carrier] (hA : HasClass L u.toFun A) :
    A ∈ positiveClasses σ L :=
  ⟨u, hu.1, hA, integral_pos_of_isHolomorphic hJ ht hc (ε := 0) (by norm_num) (fun _ x v => by
    simpa using ((σ.toFun x).map_coord_zero 0 rfl).le) hu (Classical.arbitrary _)⟩

/-- **An exact Lagrangian** has no positive classes. -/
theorem positiveClasses_eq_empty {θ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hθ : Manifold.IsSmoothForm 𝓘(ℝ, E) θ) (hσ : σ.toFun = Manifold.extDeriv 𝓘(ℝ, E) θ)
    (hL : VanishesOn θ L) : positiveClasses σ L = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨u, hu, _, h⟩ => h.ne' <| by
    rw [hσ]
    exact integral_pullback_extDeriv_eq_zero _ hθ hL hu u.mapsTo_boundary

/-- **Any curve decides.**  In the resolved conifold, with boundary on a Lagrangian solid torus, a
class is positive when the area of one of its curves, or equally of each, is positive. -/
theorem mem_positiveClasses_iff [FiniteDimensional ℝ E] {e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ∞ e)
    (hr : range e = ConifoldTransition.resolvedConifold)
    {i : thickening Homfly.Annulus.region → X} (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    (h0 : Manifold.pullback (𝓡 3) 𝓘(ℝ, E) i σ.toFun = 0) {u : BareMap (range i)}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun) {A} (hA : HasClass (range i) u.toFun A) :
    A ∈ positiveClasses σ (range i) ↔
      0 < Manifold.integral (𝓡∂ 2) (BorderedRiemannSurface.orientation u.carrier)
        (Manifold.pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, E) u.toFun σ.toFun) := by
  obtain ⟨a, ha⟩ := exists_area_conifold σ he hr hi h0
  refine ⟨fun ⟨v, hv, hvA, h⟩ => ?_, fun h => ⟨u, hu, hA, h⟩⟩
  rwa [ha _ _ _ hu hA, ← ha _ _ _ hv hvA]

/-- **Areas in the plane.**  With boundary on the unit circle, the positive classes are the positive
multiples of the class of the disc. -/
theorem zsmul_mem_positiveClasses_iff {D} (hD : HasClass (sphere (0 : ℂ) 1) val D) {n : ℤ} :
    n • D ∈ positiveClasses Manifold.FlatKahlerPlane.symplectic (sphere (0 : ℂ) 1) ↔ 0 < n := by
  obtain ⟨a, ha, hpos⟩ := exists_area_plane
  refine ⟨fun ⟨u, hu, hA, h⟩ => ?_, fun h => ?_⟩
  · rw [ha _ _ _ hu hA, map_zsmul, zsmul_eq_mul] at h
    exact_mod_cast pos_of_mul_pos_left h (hpos D hD).le
  · let u : BareMap (sphere (0 : ℂ) 1) :=
      { carrier := Surface
        toFun := val
        continuous_toFun := continuous_val
        mapsTo_boundary := fun p hp => mem_sphere_zero_iff_norm.2 ((mem_boundary_iff p).1 hp)
        isBare := fun p => by
          obtain ⟨q, hq⟩ := DiscMaps.exists_val_ne (val p)
          exact ⟨q, PreconnectedSpace.connectedComponent_eq_univ p ▸ mem_univ q, hq⟩ }
    have h1 : D ∈ positiveClasses Manifold.FlatKahlerPlane.symplectic (sphere (0 : ℂ) 1) :=
      ⟨u, contMDiff_val, hD, area_disc_pos⟩
    induction n, h using Int.leInduction with
    | base => rwa [zero_add, one_zsmul]
    | succ n _ ih => exact add_one_zsmul D n ▸ add_mem_positiveClasses ih h1

end PositiveClasses

section KnotDeformation

open ConifoldTransition ConifoldProduct FurtherProofs.OoguriVafa

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
    ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ} {L : Set X}
  {σ : SymplecticForm 𝓘(ℝ, E) X}

/-- **A smooth isotopy of framed knots** underlies each deformation, and one parametrisation of `L`
gives their Lagrangians at all times. -/
theorem exists_isotopy {e : ℝ → X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (h : IsKnotDeformation (E := E) η e L) :
    ∃ (γ w : ℝ → ℝ → EuclideanSpace ℝ (Fin 4)) (j : thickening Homfly.Annulus.region → X),
      ContDiff ℝ ∞ (fun q : ℝ × ℝ => (γ q.1 q.2, w q.1 q.2)) ∧ range j = L ∧
        ∀ s, IsKnotLagrangian η (γ s) (w s) fun m => e s (j m) := by
  obtain ⟨he, -, γ, δ, C, F, j, hF, hd, hj, hL⟩ := h
  obtain ⟨σ, hσ⟩ := he 0
  have hf (v : ℂ) : ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 0 (q.2, v) :=
    hF.comp (contDiff_fst.prodMk (contDiff_const.prodMk (contDiff_snd.prodMk contDiff_const)))
  have h0 (s t : ℝ) : (F s 0 (t, 0)).1 = γ s t := by
    obtain ⟨c, -, h⟩ := (hd s).isShiftedConormal.exists_frame
    obtain ⟨T, N, N', -, -, -, h⟩ := h t
    rw [h]
  refine ⟨γ, fun s t => (F s 0 (t, 1)).2 - (F s 0 (t, 0)).2, j, ?_, hL, fun s =>
    ⟨hσ.isKahlerForm, hσ.isAsymptoticToConeForm, δ, C, F s, hd s,
      fun t => ⟨1, 0, one_pos, by simp⟩, hj s⟩⟩
  simp only [← h0]
  exact (hf 0).fst.prodMk ((hf 1).snd.sub (hf 0).snd)

/-- `L` avoids the zero section at all times. -/
theorem mem_of_isKnotDeformation {e : ℝ → X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (h : IsKnotDeformation (E := E) η e L) (s : ℝ) {x : X} (hx : x ∈ L) :
    e s x ∈ resolvedConifold \ zeroSection := by
  obtain ⟨γ, w, j, -, rfl, h'⟩ := exists_isotopy h
  obtain ⟨m, rfl⟩ := hx
  exact (h' s).mem m

/-- **The pairs of the manifold and `L` are deformed**: `L` is a closed submanifold, a solid torus,
and the forms of the conifold vanish on it at all times. -/
theorem exists_isSmoothEmbedding [FiniteDimensional ℝ E]
    {e : ℝ → X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (h : IsKnotDeformation (E := E) η e L) :
    IsClosed L ∧ ∃ i : thickening Homfly.Annulus.region → X, range i = L ∧
      Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i ∧
        ∀ s, ∀ σ : SymplecticForm 𝓘(ℝ, E) X, IsResolvedConifold η (e s) σ →
          Manifold.pullback (𝓡 3) 𝓘(ℝ, E) i σ.toFun = 0 := by
  obtain ⟨γ, w, i, -, rfl, h'⟩ := exists_isotopy h
  have h1 (s : ℝ) (σ : SymplecticForm 𝓘(ℝ, E) X) (hσ : IsResolvedConifold η (e s) σ) :=
    FurtherProofs.OoguriVafa.isSmoothEmbedding_of_isKnotLagrangian hσ (h' s)
  obtain ⟨σ, hσ⟩ := h.1 0
  exact ⟨(h1 0 σ hσ).2.1, i, rfl, (h1 0 σ hσ).1, fun s σ hσ => (h1 s σ hσ).2.2⟩

/-- **The conifold moves by an isotopy**: the embeddings differ by diffeomorphisms that depend
smoothly on the time. -/
theorem exists_diffeomorph [FiniteDimensional ℝ E]
    {e : ℝ → X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (h : IsKnotDeformation (E := E) η e L) :
    ∃ φ : ℝ → X ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ X,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun q : ℝ × X => φ q.1 q.2) ∧
        ∀ s x, e s x = e 0 (φ s x) := by
  obtain ⟨he, hs, -⟩ := h
  choose σ hσ using he
  have hr (s t : ℝ) (x : X) : ∃ y, e t y = e s x := by
    have h1 : e s x ∈ range (e t) := by
      rw [(hσ t).range_eq, ← (hσ s).range_eq]
      exact mem_range_self x
    exact h1
  choose f hf using hr
  have hi (s) := (hσ s).isSmoothEmbedding
  have : T2Space X := (hi 0).isEmbedding.t2Space
  have hff (s t : ℝ) (x : X) : f t s (f s t x) = x :=
    (hi s).isEmbedding.injective (by rw [hf, hf])
  have hfs (s t : ℝ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (f s t) :=
    Manifold.contMDiff_of_comp_embedding (hi t).contMDiff (hi t).isEmbedding
      (fun p => (hi t).isImmersion.injective_mfderiv (by simp) p) (by
        simp only [hf]
        exact (hi s).contMDiff)
  refine ⟨fun s => ⟨⟨f s 0, f 0 s, hff s 0, hff 0 s⟩, hfs s 0, hfs 0 s⟩, ?_,
    fun s x => (hf s 0 x).symm⟩
  exact Manifold.contMDiff_of_comp_embedding (hi 0).contMDiff (hi 0).isEmbedding
    (fun p => (hi 0).isImmersion.injective_mfderiv (by simp) p) (by
      show ContMDiff _ _ _ fun q : ℝ × X => e 0 (f q.1 0 q.2)
      simp only [hf]
      exact hs)

/-- **Translations of the fibres** of the conifold that take a point of `L` to the zero section are
no deformation of Lagrangians of knots, though each of them is a diffeomorphism. -/
theorem not_isKnotDeformation_translation {e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} {x : X}
    (hx : x ∈ L) : ¬ IsKnotDeformation (E := E) η
      (fun s y => moveFibre (fun q => q - s • (readQuaternion (e x)).2) (e y)) L := fun h => by
  have h1 := mem_of_isKnotDeformation h 1 hx
  exact h1.2 ((mem_zeroSection_iff h1.1).2 (by simp [moveFibre, readQuaternion_joinQuaternion]))

/-- **An embedding that does not move** gives a deformation when `L` is the Lagrangian of a framed
knot. -/
theorem isKnotDeformation_const_iff {e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (he : IsResolvedConifold η e σ) : IsKnotDeformation (E := E) η (fun _ => e) L ↔
      ∃ (γ w : ℝ → EuclideanSpace ℝ (Fin 4)) (j : thickening Homfly.Annulus.region → X),
        IsKnotLagrangian η γ w (fun m => e (j m)) ∧ range j = L := by
  constructor
  · intro h
    obtain ⟨γ, w, j, -, hj, h⟩ := exists_isotopy h
    exact ⟨γ 0, w 0, j, h 0, hj⟩
  · rintro ⟨γ, w, j, ⟨-, -, δ, C, F, h, -, hi⟩, hj⟩
    exact ⟨fun _ => ⟨σ, he⟩, he.isSmoothEmbedding.contMDiff.comp contMDiff_snd, fun _ => γ, δ, C,
      fun _ => F, j, h.contDiff.comp contDiff_snd, fun _ => h, fun _ => hi, hj⟩

/-- The phases act on the resolved conifold with its standard form. -/
theorem isResolvedConifold_phase {k : ℝ} {e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (he : IsResolvedConifold (ResolvedConifoldTest.standardForm k) e σ) (c : Fin 2 → Circle) :
    IsResolvedConifold (ResolvedConifoldTest.standardForm k) (fun x => phase c (e x)) σ where
  isKahlerForm := he.isKahlerForm
  isAsymptoticToConeForm := he.isAsymptoticToConeForm
  isSmoothEmbedding := he.isSmoothEmbedding.diffeomorph_comp (phase c).toDiffeomorph
  range_eq := by
    have h (c : Fin 2 → Circle) {x} (hx : x ∈ resolvedConifold) : phase c x ∈ resolvedConifold := by
      rw [mem_resolvedConifold_iff] at hx
      rw [phase_apply, mem_resolvedConifold_iff]
      refine ⟨hx.1, fun j => ⟨?_, ?_⟩⟩
      · linear_combination (c j : ℂ) * (hx.2 j).1
      · linear_combination (c j : ℂ) * (hx.2 j).2
    rw [show (fun x => phase c (e x)) = phase c ∘ e from rfl, range_comp, he.range_eq]
    exact subset_antisymm (image_subset_iff.2 fun x => h c)
      fun x hx => ⟨_, h c⁻¹ hx, by simp [phase_apply]⟩
  form_apply x v w := by
    have h := ((phase c).hasFDerivAt.hasMFDerivAt.comp x
      (he.isSmoothEmbedding.contMDiff.mdifferentiable (by simp) x).hasMFDerivAt).mfderiv
    rw [show (fun x => phase c (e x)) = phase c ∘ e from rfl, h, he.form_apply]
    exact (standardForm_phase c k _ _ _).symm

/-- **The Lagrangian of a knot that turns with the sphere** is deformed. -/
theorem isKnotDeformation_rotate {k : ℝ} {e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (he : IsResolvedConifold (ResolvedConifoldTest.standardForm k) e σ)
    {γ w : ℝ → EuclideanSpace ℝ (Fin 4)} {j : thickening Homfly.Annulus.region → X}
    (h : IsKnotLagrangian (ResolvedConifoldTest.standardForm k) γ w fun m => e (j m)) :
    IsKnotDeformation (E := E) (ResolvedConifoldTest.standardForm k)
      (fun s x => phase ![Circle.exp s, Circle.exp (-s)] (e x)) (range j) := by
  obtain ⟨-, -, δ, C, F, h, -, hi⟩ := h
  refine ⟨fun s => ⟨σ, isResolvedConifold_phase he _⟩, ?_, fun s t => rotate s (γ t), δ, C,
    fun s u x => covectorMap (rotate s) (F u x), j, ?_, fun s => h.isometry (det_rotate_pos s)
      (conifoldDiscrepancy_covectorMap _ (conifoldMap_rotate s) (standardForm_phase _ k)),
    fun s x => by rw [conifoldMap_rotate, hi], rfl⟩
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ × (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) ∞
        fun q : ℝ × X => (q.1, e q.2) :=
      contMDiff_fst.prodMk_space (he.isSmoothEmbedding.contMDiff.comp contMDiff_snd)
    have h2 := contDiff_phase_exp.contMDiff.comp h1
    exact h2
  · have h1 := contDiff_covectorMap_rotate.comp
      (contDiff_fst.prodMk (h.contDiff.comp (contDiff_snd (E := ℝ))))
    exact h1

/-- Each framed knot of three-space has such a deformation. -/
theorem exists_isKnotDeformation [FiniteDimensional ℝ E] {k : ℝ}
    {e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (he : IsResolvedConifold (ResolvedConifoldTest.standardForm k) e σ)
    (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ i : thickening Homfly.Annulus.region → X,
      IsKnotLagrangian (ResolvedConifoldTest.standardForm k) (fun t => spherePoint (K.toFun 0 t))
        (fun t => fderiv ℝ spherePoint (K.toFun 0 t) (K.framing 0 t)) (e ∘ i) ∧
      IsKnotDeformation (E := E) (ResolvedConifoldTest.standardForm k)
        (fun s x => phase ![Circle.exp s, Circle.exp (-s)] (e x)) (range i) := by
  obtain ⟨i, hi, -⟩ :=
    exists_isKnotLagrangian (ResolvedConifoldTest.standardForm_isAsymptotic k) he K
  exact ⟨i, hi, isKnotDeformation_rotate he hi⟩

end KnotDeformation

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {M : Type} [TopologicalSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {i : M → X} {o : Manifold.Orientation (𝓡 3) M} {p₀ : Manifold.OrientedFrameBundle o}
  {𝔰 : Manifold.SpinStructureB o p₀}

/-- Brane data that do not move are a deformation. -/
theorem isDeformation_const {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (B : Brane J i 𝔰) : IsDeformation (J := fun _ => J) fun _ => B := by
  refine ⟨B.chain.isAlmostComplexStructure.contMDiff.comp contMDiff_snd,
    B.chain.isFourChain.contMDiff_field.comp contMDiff_snd, fun _ => .refl _ _ _,
    fun _ => Manifold.Orientation.Preserves.id _, ?_, ?_⟩
  · exact B.chain.isFourChain.contMDiff.comp contMDiff_snd
  · exact isProperMap_id.prodMap B.chain.isFourChain.isProperMap

/-- In a deformation the four-chains sweep out a closed set of times and points. -/
theorem isClosed_of_isDeformation
    {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {B : ∀ s, Brane (J s) i 𝔰} (hB : IsDeformation B) :
    IsClosed {q : ℝ × X | q.2 ∈ range (B q.1).chain.toFun} := by
  obtain ⟨-, -, φ, -, -, h⟩ := hB
  convert h.isClosedMap.isClosed_range using 1
  ext ⟨s, x⟩
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨(s, (φ s).symm w), Prod.ext rfl (by simpa using hw)⟩
  · rintro ⟨⟨t, w⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨_, rfl⟩

end General

section FlatBranes

open SkeinCount.Flat
open SkeinCount.BentStructure (bent raisedBump)
open SkeinsOnBranes.Flat (boundaryParam complexStructure real Chain)

variable {p₀ : Manifold.OrientedFrameBundle (Manifold.Orientation.euclidean 3)}
  {𝔰 : Manifold.SpinStructureB (Manifold.Orientation.euclidean 3) p₀}

/-- Flat branes with smoothly varying fields, and with profiles that tend to infinity locally
uniformly, are a deformation. -/
theorem isDeformation_brane {a b : ℝ → ℝ → ℝ} {c : ℝ → ℝ} (h : ∀ s, IsProfile (a s) (b s))
    (hc : ∀ s, 0 < c s) (ha : ContDiff ℝ ∞ fun q : ℝ × ℝ => a q.1 q.2)
    (hb : ContDiff ℝ ∞ fun q : ℝ × ℝ => b q.1 q.2) (hc' : ContDiff ℝ ∞ c)
    (H : ∀ R, ∃ T, ∀ s, |s| ≤ R → ∀ t, 0 ≤ t → |a s t| ≤ R → |b s t| ≤ R → t ≤ T) :
    IsDeformation fun s => brane (h s) (hc s) 𝔰 :=
  ⟨(isDeformation_const (brane (h 0) (hc 0) 𝔰)).1, contMDiff_field_iff.2 hc', fun _ => .refl _ _ _,
    fun _ => Manifold.Orientation.Preserves.id _, contMDiff_chainMap_family ha hb,
    isProperMap_chainMap ha.continuous hb.continuous H⟩

/-- **A field that grows and chains that bend** are a deformation. -/
theorem isDeformation_bend :
    IsDeformation fun s : ℝ => brane (isProfile_bend s) (Real.exp_pos s) 𝔰 :=
  isDeformation_brane isProfile_bend Real.exp_pos (by fun_prop) contDiff_snd Real.contDiff_exp
    fun R => ⟨R, fun _ _ t _ _ h => (le_abs_self t).trans h⟩

/-- A field whose length has a corner is no deformation. -/
theorem not_isDeformation_field :
    ¬ IsDeformation fun s : ℝ => brane isProfile_id (by positivity : 0 < 1 + |s|) 𝔰 := by
  rintro ⟨-, h, -⟩
  have h1 := ((contMDiff_field_iff (g := fun s => 1 + |s|)).1 h).differentiable (by simp) 0
  exact not_differentiableAt_abs_zero (by simpa using h1)

/-- Chains that bend with a corner are no deformation. -/
theorem not_isDeformation_corner :
    ¬ IsDeformation fun s : ℝ => brane (isProfile_bend |s|) one_pos 𝔰 := fun ⟨_, _, φ, _, h, _⟩ =>
  false_of_corner (φ := fun s => φ s) (φ 0).surjective h

/-- **Chains that come back from infinity** are no deformation, though each of them is closed. -/
theorem not_isDeformation_return :
    ¬ IsDeformation fun s : ℝ => brane (isProfile_return s) one_pos 𝔰 := fun h =>
  not_isClosed_return (isClosed_of_isDeformation h)

/-- **The orientation of a part without boundary is constant in a deformation.** -/
theorem not_isDeformation_closedBrane : ¬ IsDeformation fun s : ℝ =>
    closedBrane 𝔰 (if s ≤ 0 then partOrientation else -partOrientation) := by
  rintro ⟨-, -, φ, hφo, hφ, -⟩
  exact false_of_reverses (φ := φ)
    (p := fun s => if s ≤ 0 then partOrientation else -partOrientation) (by simp) (by simp) hφo hφ

/-- On `ℝ³` the structure is not bent. -/
theorem bent_real (c : ℝ) (m : EuclideanSpace ℝ (Fin 3)) :
    bent (c * raisedBump (real m)) = complexStructure (real m) := by
  have h : raisedBump (real m) = 0 := raisedBump.zero_of_le_dist <| le_of_lt <| not_le.1 fun h =>
    BentStructure.disjoint_range_real.le_bot ⟨h, mem_range_self m⟩
  rw [h, mul_zero, BentStructure.bent_zero]
  rfl

/-- The flat brane for the complex structure of `ℂ³` that is bent by `c` near `(2i, 0, 0)`. -/
def bentBrane (𝔰 : Manifold.SpinStructureB (Manifold.Orientation.euclidean 3) p₀) {c : ℝ}
    (hc : |c| ≤ 1) : Brane (fun x => bent (c * raisedBump x)) real 𝔰 :=
  have h := isFourChain isProfile_id one_pos
  have hs : ContDiff ℝ ∞ fun x => c * raisedBump x := contDiff_const.mul raisedBump.contDiff
  have ht := BentStructure.isTamed_bent hs fun x => by
    rw [abs_mul, abs_of_nonneg (raisedBump.nonneg (x := x))]
    exact mul_le_one₀ hc raisedBump.nonneg raisedBump.le_one
  { brane isProfile_id one_pos 𝔰 with
    chain :=
      { h with
        isAlmostComplexStructure := ht.toIsAlmostComplexStructure
        exists_isLagrangianEmbedding := ⟨_, ht, SkeinsOnBranes.Flat.isLagrangian⟩
        carrier := Chain
        orientation := SkeinsOnBranes.Flat.chainOrientation
        toFun := chainMap 0 id
        edge := boundaryParam
        exists_ray := by
          have h1 : ∀ v : ∀ m : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) m,
              turnedField (fun x => bent (c * raisedBump x)) real v =
                turnedField complexStructure real v := fun v => funext fun m =>
            congrArg (· (mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) real m (v m))) (bent_real c m)
          rw [h1]
          exact h.exists_ray } }

/-- A family of bent structures is smooth when the bending is. -/
theorem contMDiff_bent_iff {g : ℝ → ℝ} :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℂ))
      (𝓘(ℝ, Fin 3 → ℂ).prod 𝓘(ℝ, (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ)) ∞
      (fun q : ℝ × (Fin 3 → ℂ) => Bundle.TotalSpace.mk' (E := fun x : Fin 3 → ℂ =>
        TangentSpace 𝓘(ℝ, Fin 3 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 3 → ℂ) x)
          ((Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ) q.2 (bent (g q.1 * raisedBump q.2))) ↔ ContDiff ℝ ∞ g := by
  have h (p : ℝ × (Fin 3 → ℂ)) : (fun q : ℝ × (Fin 3 → ℂ) =>
      (trivializationAt ((Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ) (fun x : Fin 3 → ℂ =>
        TangentSpace 𝓘(ℝ, Fin 3 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 3 → ℂ) x) p.2
          ⟨q.2, bent (g q.1 * raisedBump q.2)⟩).2) = fun q => bent (g q.1 * raisedBump q.2) := by
    funext q
    ext v
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      TangentBundle.continuousLinearMapAt_model_space, TangentBundle.symmL_model_space]
    rfl
  constructor
  · intro hg
    let a := DiscMaps.axis (2 * Complex.I)
    obtain ⟨F, hF⟩ : ∃ F : ℝ × (Fin 3 → ℂ) → (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ,
      F = fun q => bent (g q.1 * raisedBump q.2) := ⟨_, rfl⟩
    have h1 (s : ℝ) : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℂ))
        𝓘(ℝ, (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ) ∞ F (s, a) :=
      (Bundle.contMDiffAt_totalSpace.1 (hg (s, a))).2.congr_of_eventuallyEq
        (.of_eq (hF.trans (h (s, a)).symm))
    have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ) ∞ fun s : ℝ => F (s, a) :=
      fun s => (h1 s).comp s (contMDiffAt_id.prodMk contMDiffAt_const)
    have h3 : ContDiff ℝ ∞ fun s : ℝ => (F (s, a) (DiscMaps.axis 1) 1).re :=
      Complex.reCLM.contDiff.comp (contDiff_pi.1 (h2.contDiff.clm_apply contDiff_const) 1)
    have h4 : raisedBump a = 1 := raisedBump.one_of_mem_closedBall
      (mem_closedBall_self raisedBump.rIn_pos.le)
    convert h3 using 2 with s
    have h5 : F (s, a) = bent (g s) := (congrFun hF _).trans
      (congrArg bent ((congrArg (g s * ·) h4).trans (mul_one _)))
    rw [h5, BentStructure.bent_axis]
    simp [DiscMaps.axis]
  · intro hg p
    rw [Bundle.contMDiffAt_totalSpace]
    have h1 : ContDiff ℝ ∞ bent := contDiff_const.add (contDiff_id.smul contDiff_const)
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 3 → ℂ)) 𝓘(ℝ, (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ) ∞
        fun q : ℝ × (Fin 3 → ℂ) => bent (g q.1 * raisedBump q.2) :=
      h1.contMDiff.comp ((hg.contMDiff.comp contMDiff_fst).mul
        (raisedBump.contDiff.contMDiff.comp contMDiff_snd))
    exact ⟨contMDiffAt_snd, (h2 p).congr_of_eventuallyEq (.of_eq (h p))⟩

/-- **Structures that bend smoothly** are a deformation. -/
theorem isDeformation_bentBrane {g : ℝ → ℝ} (hg : ∀ s, |g s| ≤ 1) (h : ContDiff ℝ ∞ g) :
    IsDeformation fun s => bentBrane 𝔰 (hg s) :=
  ⟨contMDiff_bent_iff.2 h, (isDeformation_const (brane isProfile_id one_pos 𝔰)).2⟩

/-- **Structures that bend with a corner** are no deformation, whatever the other data are. -/
theorem not_isDeformation_structure
    (B : ∀ s : ℝ, Brane (fun x => bent (min |s| 1 * raisedBump x)) real 𝔰) : ¬ IsDeformation B := by
  rintro ⟨h, -⟩
  have h1 := (contMDiff_bent_iff (g := fun s => min |s| 1).1 h).differentiable (by simp) 0
  refine not_differentiableAt_abs_zero (h1.congr_of_eventuallyEq ?_)
  filter_upwards [ball_mem_nhds (0 : ℝ) one_pos] with s hs
  exact (min_eq_left (by simpa using (mem_ball.1 hs).le)).symm

end FlatBranes

end SkeinCount.DeformationSanity

end
