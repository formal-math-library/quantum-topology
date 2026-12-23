/-
The map from the tangent bundle of a bounding four-manifold to the collapsed bundle.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.BundleMap
import Canon.Lemmas.ComparisonTheorems.FramingNumber.CollapsedBundleExists

/-!
# The map of the tangent bundle to the collapsed bundle

The bundle over `W/M` to which the tangent bundle of `W` descends is determined by the framing of
`M`, and continuous vector fields with constant coordinates along `M` are sections of it.

## Main results

* `ComparisonTheorems.FramingNumber.CollapsedTangentBundle.exists_iso`: uniqueness.
* `ComparisonTheorems.FramingNumber.CollapsedTangentBundle.exists_section`: sections descend.
* `ComparisonTheorems.FramingNumber.CollapsedTangentBundle.exists_basis_collapsePoint`: the frame at the
  base point.
-/

open Bundle Module Set Manifold KTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComparisonTheorems.FramingNumber

open BundleMap in
/-- A family of vectors of a vector bundle is continuous as soon as its base points and its images
under a map of vector bundles are. -/
theorem BundleMap.continuousAt_fiberEquiv_symm
    {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [FiniteDimensional 𝕜 F] {E : B → Type} [∀ b, AddCommGroup (E b)] [∀ b, Module 𝕜 (E b)]
    [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    [VectorBundle 𝕜 F E] {B' : Type} [TopologicalSpace B'] {F' : Type} [NormedAddCommGroup F']
    [NormedSpace 𝕜 F'] {E' : B' → Type} [∀ b, AddCommGroup (E' b)] [∀ b, Module 𝕜 (E' b)]
    [∀ b, TopologicalSpace (E' b)] [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E']
    [VectorBundle 𝕜 F' E'] (Φ : BundleMap 𝕜 F E F' E') {Z : Type*} [TopologicalSpace Z] {z₀ : Z}
    {b : Z → B} (hb : ContinuousAt b z₀) {s : ∀ z, E' (Φ.baseMap (b z))}
    (hs : ContinuousAt (fun z => TotalSpace.mk' F' (Φ.baseMap (b z)) (s z)) z₀) :
    ContinuousAt (fun z => TotalSpace.mk' F (b z) ((Φ.fiberEquiv (b z)).symm (s z))) z₀ := by
  refine (FiberBundle.continuousAt_totalSpace F _).2 ⟨hb, ?_⟩
  have h₁ := ((FiberBundle.continuousAt_totalSpace F' _).1 hs)
  have h₂ := ContinuousAt.comp (f := b) (continuousAt_inverse_inCoordinates Φ (b z₀)) hb
  refine (h₂.clm_apply h₁.2).congr_of_eventuallyEq ?_
  filter_upwards [hb ((trivializationAt F E (b z₀)).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F E (b z₀))),
    h₁.1 ((trivializationAt F' E' (Φ.baseMap (b z₀))).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F' E' (Φ.baseMap (b z₀))))] with z hz hz'
  rw [← inverse_inCoordinates_total Φ (b z₀) ⟨b z, (Φ.fiberEquiv (b z)).symm (s z)⟩ hz hz']
  have h : total Φ ⟨b z, (Φ.fiberEquiv (b z)).symm (s z)⟩ = ⟨Φ.baseMap (b z), s z⟩ :=
    congrArg (TotalSpace.mk _) ((Φ.fiberEquiv (b z)).apply_symm_apply (s z))
  rw [h]
  rfl

section Collapse

variable {X : Type} [TopologicalSpace X] {A : Set X}

/-- A function on the collapsed space is continuous on an open set exactly when it is so on the
space. -/
theorem continuousOn_collapse_iff {α : Type*} [TopologicalSpace α] {O : Set (Collapse X A)}
    (hO : IsOpen O) {f : Collapse X A → α} :
    ContinuousOn f O ↔ ContinuousOn (fun x => f (collapseIncl A x)) (collapseIncl A ⁻¹' O) := by
  rw [continuousOn_open_iff hO, continuousOn_open_iff (isOpen_collapse_iff.1 hO)]
  exact forall₂_congr fun t ht => isOpen_collapse_iff

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {F : Type} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F] {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {G : Type} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G]
  {E E' : Collapse X A → Type} [∀ b, AddCommGroup (E b)] [∀ b, Module 𝕜 (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace G E)] [FiberBundle G E]
  [VectorBundle 𝕜 G E] [∀ b, AddCommGroup (E' b)] [∀ b, Module 𝕜 (E' b)]
  [∀ b, TopologicalSpace (E' b)] [TopologicalSpace (TotalSpace G E')] [FiberBundle G E']
  [VectorBundle 𝕜 G E']

/-- A family of linear maps between the fibres of two bundles over the collapsed space is continuous
when its composition with a map onto the first from a bundle over the space is. -/
theorem continuous_collapse_total (φ : ∀ x, V x ≃ₗ[𝕜] E (collapseIncl A x))
    (hφ : Continuous fun p : TotalSpace F V =>
      TotalSpace.mk' G (collapseIncl A p.proj) (φ p.proj p.2)) (h : ∀ b, E b →ₗ[𝕜] E' b)
    (hh : Continuous fun p : TotalSpace F V =>
      TotalSpace.mk' G (collapseIncl A p.proj) (h _ (φ p.proj p.2))) :
    Continuous fun p : TotalSpace G E => TotalSpace.mk' G p.proj (h p.proj p.2) := by
  let Φ : BundleMap 𝕜 F V G E := ⟨collapseIncl A, φ, hφ⟩
  refine continuous_iff_continuousAt.2 fun p₀ => (FiberBundle.continuousAt_totalSpace G _).2
    ⟨(FiberBundle.continuous_proj G E).continuousAt, ?_⟩
  let t := trivializationAt G E p₀.proj
  let t' := trivializationAt G E' p₀.proj
  let N : Collapse X A → G →L[𝕜] G := fun b => LinearMap.toContinuousLinearMap
    ((t'.linearMapAt 𝕜 b).comp ((h b).comp (t.symmₗ 𝕜 b)))
  have hO : IsOpen (t.baseSet ∩ t'.baseSet) := t.open_baseSet.inter t'.open_baseSet
  have hN : ContinuousOn N (t.baseSet ∩ t'.baseSet) := by
    refine continuousOn_clm_apply.2 fun v => (continuousOn_collapse_iff hO).2 fun x hx =>
      ContinuousAt.continuousWithinAt ?_
    have h₁ : ContinuousAt (fun z => TotalSpace.mk' G (collapseIncl A z)
        (t.symm (collapseIncl A z) v)) x :=
      ContinuousAt.comp (f := fun z => (collapseIncl A z, v)) (x := x)
        (t.continuousOn_symm.continuousAt
          ((t.open_baseSet.prod isOpen_univ).mem_nhds ⟨hx.1, mem_univ v⟩)) (by fun_prop)
    have h₂ := hh.continuousAt.comp
      (BundleMap.continuousAt_fiberEquiv_symm Φ (b := fun z => z) continuousAt_id h₁)
    have h₃ := (ContinuousAt.comp (f := fun z => TotalSpace.mk' G (collapseIncl A z)
      (h _ (φ z ((φ z).symm (t.symm (collapseIncl A z) v))))) (x := x)
      (t'.continuousAt (t'.mem_source.2 hx.2)) h₂).snd
    refine h₃.congr ?_
    filter_upwards [(collapseIncl A).continuous.continuousAt (hO.mem_nhds hx)] with z hz
    change _ = t'.linearMapAt 𝕜 _ (h _ (t.symmₗ 𝕜 _ v))
    rw [t'.coe_linearMapAt_of_mem hz.2, t.symmₗ_apply hz.1]
    exact congrArg (fun w => (t' ⟨_, h _ w⟩).2) ((φ z).apply_symm_apply _)
  have hp : p₀.proj ∈ t.baseSet ∩ t'.baseSet :=
    ⟨mem_baseSet_trivializationAt G E _, mem_baseSet_trivializationAt G E' _⟩
  have hproj := (FiberBundle.continuous_proj G E).continuousAt (x := p₀)
  refine ((ContinuousAt.comp (g := N) (hN.continuousAt (hO.mem_nhds hp)) hproj).clm_apply
    (t.continuousAt (t.mem_source.2 hp.1)).snd).congr ?_
  filter_upwards [hproj (hO.mem_nhds hp)] with q hq
  change t'.linearMapAt 𝕜 _ (h _ (t.symmₗ 𝕜 _ (t q).2)) = _
  rw [t'.coe_linearMapAt_of_mem hq.2, t.symmₗ_apply hq.1, t.symm_proj_apply q hq.1]

end Collapse

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {W : BordismB.Bounding (𝓡 3) M o}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- In the frame at a boundary point a vector is the combination of the outward normal and the
vectors of the framing. -/
theorem collarFrameEquiv_zero (p : M) (v : EuclideanSpace ℝ (Fin 4)) :
    collarFrameEquiv W τ (W.collar (halfLineMk 0, p)) v = ∑ i, v i • boundaryFrame W τ p i := by
  rw [collarFrameEquiv_apply W τ (mem_range_self _)]
  exact Finset.sum_congr rfl fun i _ => by rw [collarVectorField_collar]; rfl

/-- The vectors of the frame at a boundary point. -/
theorem boundaryFrame_eq (p : M) (i : Fin 4) :
    boundaryFrame W τ p i = collarFrameEquiv W τ _ (EuclideanSpace.single i 1) := by
  rw [collarFrameEquiv_zero, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-- Every boundary point is a point of the collar of coordinate zero. -/
theorem exists_collar_zero {x : W.carrier} (hx : x ∈ boundingCorners.boundary W.carrier) :
    ∃ p : M, W.collar (halfLineMk 0, p) = x := by
  rw [W.boundary_eq] at hx
  obtain ⟨⟨t, p⟩, ht, rfl⟩ := hx
  refine ⟨p, congrArg (fun s => W.collar (s, p)) ?_⟩
  rw [← halfLineMk_coord t]
  exact congrArg halfLineMk ht.symm

namespace CollapsedTangentBundle

variable (X : CollapsedTangentBundle W τ)

/-- The map from the tangent bundle. -/
def bundleMap : BundleMap ℝ BoundingModel (TangentSpace boundingCorners : W.carrier → Type)
    (EuclideanSpace ℝ (Fin 4)) X.E where
  baseMap := collapse W
  fiberEquiv := X.fiberEquiv
  continuous_toFun := X.continuous_fiberEquiv

/-- The isomorphism of a tangent space onto the fibre over a given point of the collapsed space. -/
def fiberAt {x : W.carrier} {b : CollapsedSpace W} (h : collapse W x = b) :
    TangentSpace boundingCorners x ≃ₗ[ℝ] X.E b :=
  h ▸ X.fiberEquiv x

/-- The isomorphism onto the fibre over a given point, in the total space. -/
theorem mk_fiberAt {x : W.carrier} {b : CollapsedSpace W} (h : collapse W x = b)
    (v : TangentSpace boundingCorners x) :
    TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) b (X.fiberAt h v) =
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) (collapse W x) (X.fiberEquiv x v) := by
  subst h
  rfl

/-- The image of a vector of the frame in the fibre over the base point does not depend on the
boundary point. -/
theorem fiberAt_boundaryFrame {b : CollapsedSpace W} {p q : M}
    (hp : collapse W (W.collar (halfLineMk 0, p)) = b)
    (hq : collapse W (W.collar (halfLineMk 0, q)) = b) (i : Fin 4) :
    X.fiberAt hp (boundaryFrame W τ p i) = X.fiberAt hq (boundaryFrame W τ q i) :=
  TotalSpace.mk_inj.1 ((X.mk_fiberAt hp _).trans
    ((X.fiberEquiv_boundaryFrame p q i).trans (X.mk_fiberAt hq _).symm))

/-- The image in the fibre over the base point of a vector with given coordinates in the frame does
not depend on the boundary point. -/
theorem fiberAt_collarFrameEquiv {b : CollapsedSpace W} {p q : M}
    (hp : collapse W (W.collar (halfLineMk 0, p)) = b)
    (hq : collapse W (W.collar (halfLineMk 0, q)) = b) (v : EuclideanSpace ℝ (Fin 4)) :
    X.fiberAt hp (collarFrameEquiv W τ _ v) = X.fiberAt hq (collarFrameEquiv W τ _ v) := by
  rw [collarFrameEquiv_zero, collarFrameEquiv_zero, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, X.fiberAt_boundaryFrame hp hq]

/-- The isomorphism of a tangent space onto a fibre carries the orientation of the manifold to that
of the collapsed bundle. -/
theorem map_fiberAt_orientation {x : W.carrier} {b : CollapsedSpace W} (h : collapse W x = b) :
    _root_.Orientation.reindex ℝ _ (finCongr (by simp))
      (_root_.Orientation.map (Fin (finrank ℝ BoundingModel)) (X.fiberAt h)
        (W.orientation.toFun x)) = X.orientation.orientation b := by
  subst h
  exact X.map_orientation x

/-- Uniqueness of the collapsed bundle on the fibres. -/
theorem exists_fiber_equiv (Y : CollapsedTangentBundle W τ) (b : CollapsedSpace W) :
    ∃ h : X.E b ≃ₗ[ℝ] Y.E b,
      _root_.Orientation.map _ h (X.orientation.orientation b) = Y.orientation.orientation b ∧
      ∀ (x : W.carrier) (hx : collapse W x = b) (v : TangentSpace boundingCorners x),
        h (X.fiberAt hx v) = Y.fiberAt hx v := by
  by_cases hb : ∃ x, collapse W x = b
  · obtain ⟨x, hx⟩ := hb
    refine ⟨(X.fiberAt hx).symm.trans (Y.fiberAt hx), ?_, fun y hy v => ?_⟩
    · rw [← X.map_fiberAt_orientation hx, ← Y.map_fiberAt_orientation hx, reindex_map_orientation,
        reindex_map_orientation, _root_.Manifold.Orientation.map_trans_apply,
        ← _root_.Orientation.map_symm, Equiv.symm_apply_apply]
    · rcases collapseIncl_eq_iff.1 (hx.trans hy.symm) with rfl | ⟨hxA, hyA⟩
      · exact congrArg (Y.fiberAt hy) ((X.fiberAt hy).symm_apply_apply v)
      · obtain ⟨p, rfl⟩ := exists_collar_zero hxA
        obtain ⟨q, rfl⟩ := exists_collar_zero hyA
        obtain ⟨u, rfl⟩ := (collarFrameEquiv W τ _).surjective v
        rw [← X.fiberAt_collarFrameEquiv hx, ← Y.fiberAt_collarFrameEquiv hx]
        exact congrArg (Y.fiberAt hx) ((X.fiberAt hx).symm_apply_apply _)
  · obtain ⟨e, he, hbe, β, hβ⟩ := X.orientation.exists_trivialization b
    obtain ⟨e', he', hbe', β', hβ'⟩ := Y.orientation.exists_trivialization b
    refine ⟨((e.linearEquivAt ℝ b hbe).trans (β.equiv β' (Equiv.refl _))).trans
      (e'.linearEquivAt ℝ b hbe').symm, ?_, fun x hx => absurd ⟨x, hx⟩ hb⟩
    rw [_root_.Manifold.Orientation.map_trans_apply, _root_.Manifold.Orientation.map_trans_apply,
      hβ, ← _root_.Orientation.map_symm, Equiv.symm_apply_eq, hβ', ← Basis.orientation_map]
    congr 1
    exact Basis.eq_of_apply_eq fun i => by simp

/-- **Uniqueness of the collapsed bundle.**  Any two bundles to which the tangent bundle descends
are isomorphic by an isomorphism that respects the orientations and the maps from the tangent
bundle. -/
theorem exists_iso (Y : CollapsedTangentBundle W τ) :
    ∃ h : ∀ b, X.E b ≃ₗ[ℝ] Y.E b,
      (Continuous fun p : TotalSpace (EuclideanSpace ℝ (Fin 4)) X.E =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) p.proj (h p.proj p.2)) ∧
      (Continuous fun p : TotalSpace (EuclideanSpace ℝ (Fin 4)) Y.E =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) p.proj ((h p.proj).symm p.2)) ∧
      (∀ b, _root_.Orientation.map _ (h b) (X.orientation.orientation b) =
        Y.orientation.orientation b) ∧
      ∀ (x : W.carrier) (v : TangentSpace boundingCorners x),
        h _ (X.fiberEquiv x v) = Y.fiberEquiv x v := by
  choose h ho h' using X.exists_fiber_equiv Y
  have hX : ∀ (x : W.carrier) (v : TangentSpace boundingCorners x),
      h _ (X.fiberEquiv x v) = Y.fiberEquiv x v := fun x => h' _ x rfl
  refine ⟨h, ?_, ?_, ho, hX⟩
  · refine continuous_collapse_total X.fiberEquiv X.continuous_fiberEquiv (fun b => h b)
      (Y.continuous_fiberEquiv.congr fun p => ?_)
    exact congrArg (TotalSpace.mk' _ _) (hX p.proj p.2).symm
  · refine continuous_collapse_total Y.fiberEquiv Y.continuous_fiberEquiv (fun b => (h b).symm)
      (X.continuous_fiberEquiv.congr fun p => ?_)
    exact congrArg (TotalSpace.mk' _ _) ((LinearEquiv.eq_symm_apply _).2 (hX p.proj p.2))

/-- **Sections descend.**  A continuous vector field of the manifold that has constant coordinates
in the frame along the boundary descends to a continuous section of the collapsed bundle. -/
theorem exists_section {s : ∀ x : W.carrier, TangentSpace boundingCorners x}
    (hs : Continuous fun x => (TotalSpace.mk' BoundingModel x (s x) :
      TangentBundle boundingCorners W.carrier)) (a : Fin 4 → ℝ)
    (ha : ∀ p : M, s (W.collar (halfLineMk 0, p)) = ∑ i, a i • boundaryFrame W τ p i) :
    ∃ σ : ∀ b, X.E b, (Continuous fun b => TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) b (σ b)) ∧
      ∀ x, σ (collapse W x) = X.fiberEquiv x (s x) := by
  have h : ∀ b : CollapsedSpace W, ∃ w : X.E b, ∀ x (hx : collapse W x = b),
      X.fiberAt hx (s x) = w := by
    intro b
    by_cases hb : ∃ x, collapse W x = b
    · obtain ⟨x, hx⟩ := hb
      refine ⟨X.fiberAt hx (s x), fun y hy => ?_⟩
      rcases collapseIncl_eq_iff.1 (hx.trans hy.symm) with rfl | ⟨hxA, hyA⟩
      · rfl
      · obtain ⟨p, rfl⟩ := exists_collar_zero hxA
        obtain ⟨q, rfl⟩ := exists_collar_zero hyA
        rw [ha, ha]
        have h := X.fiberAt_collarFrameEquiv hy hx (WithLp.toLp 2 a)
        rwa [collarFrameEquiv_zero, collarFrameEquiv_zero] at h
    · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hb⟩
  choose σ hσ using h
  have hσ' : ∀ x, σ (collapse W x) = X.fiberEquiv x (s x) := fun x => (hσ _ x rfl).symm
  refine ⟨σ, ?_, hσ'⟩
  have h := (X.continuous_fiberEquiv.comp hs).congr fun x =>
    congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) (collapse W x)) (hσ' x).symm
  exact continuousOn_univ.1 ((continuousOn_collapse_iff isOpen_univ).2 h.continuousOn)

/-- **The frame at the base point.**  A positive framing of the boundary gives a positive basis
of the fibre of the collapsed bundle over the base point: the common image of the frames formed by
the outward normal and the framing. -/
theorem exists_basis_collapsePoint (hτ : IsFraming o τ) :
    ∃ β : Basis (Fin 4) ℝ (X.E (collapsePoint _)),
      (β.reindex (finCongr (by simp))).orientation = X.orientation.orientation (collapsePoint _) ∧
      ∀ (p : M) (i : Fin 4),
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) _ (X.fiberEquiv _ (boundaryFrame W τ p i)) =
          TotalSpace.mk' (EuclideanSpace ℝ (Fin 4)) (collapsePoint _) (β i) := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨p₀⟩⟩
  · obtain ⟨e, he, hbe, β, hβ⟩ := X.orientation.exists_trivialization (collapsePoint _)
    refine ⟨(β.map (e.linearEquivAt ℝ _ hbe).symm).reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))), ?_, fun p => hM.elim p⟩
    refine Eq.trans (b := (β.map (e.linearEquivAt ℝ _ hbe).symm).orientation) ?_ ?_
    · congr 1
      exact Basis.eq_of_apply_eq fun i => by simp
    · rw [Basis.orientation_map, ← hβ _ hbe, ← _root_.Orientation.map_symm,
        Equiv.symm_apply_apply]
  · have h : ∀ p : M, collapse W (W.collar (halfLineMk 0, p)) = collapsePoint _ := fun p =>
      collapseIncl_of_mem (collar_zero_mem_boundary W p)
    have ho : _root_.Orientation.map (Fin (finrank ℝ BoundingModel)) (collarFrameEquiv W τ _)
        fourBasis.orientation = W.orientation.toFun (W.collar (halfLineMk 0, p₀)) :=
      (congrArg (fun e => _root_.Orientation.map (Fin (finrank ℝ BoundingModel)) e
        fourBasis.orientation) (collarFrameEquiv_collar W τ _)).trans
          (map_collar_orientation W τ hτ _)
    refine ⟨(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
      ((collarFrameEquiv W τ _).trans (X.fiberAt (h p₀))), ?_, fun p i => ?_⟩
    · rw [← X.map_fiberAt_orientation (h p₀), ← ho, ← _root_.Manifold.Orientation.map_trans_apply,
        ← Basis.orientation_map, ← Basis.orientation_reindex]
      congr 1
      exact Basis.eq_of_apply_eq fun i => by simp [fourBasis]
    · rw [← X.mk_fiberAt (h p), X.fiberAt_boundaryFrame (h p) (h p₀), boundaryFrame_eq]
      simp

end CollapsedTangentBundle

end ComparisonTheorems.FramingNumber
