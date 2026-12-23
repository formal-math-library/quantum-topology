/-
Structures for the universal bundle of orientations are orientations.
-/
import Canon.AlgebraicTopology.TQFT.Extended.CobordismHypothesis
import Canon.Bordism.Higher.CobordismCategory
import Canon.Lemmas.Bordism.Higher.OrientationStructures.Isomorphisms
import Canon.Lemmas.Bordism.Higher.OrientationStructures.RankZero
import Canon.Lemmas.Bordism.Higher.OrientationStructures.StableTangent
import Canon.Lemmas.Topology.VectorBundleHomeomorph

/-!
# Structures for the universal bundle of orientations are orientations

Let `E` be the universal bundle of orientations in dimension `n`, and let `M` be a manifold of
dimension at most `n`, which may have corners. An `(X, E)`-structure on `M` gives an orientation of
`M`, and the structures that give a chosen orientation form a space with trivial homotopy groups.
So, up to contractible ambiguity, giving a structure is choosing an orientation.

## Main definitions and results

* `HigherBord.IsOrientationBundle.existsUnique_orientation`: a structure gives one orientation.
* `HigherBord.IsOrientationBundle.structureOrientation`: this orientation.
* `HigherBord.IsOrientationBundle.structureOrientation_eq`: it does not change in families.
* `HigherBord.IsOrientationBundle.exists_structures_closedBall`: families over a sphere of
  structures with a given orientation extend to the ball.
* `HigherBord.IsOrientationBundle.structureOrientation_surjective`: every orientation arises.
-/

open Bundle Metric Module Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace HigherBord

variable {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- The universal bundle of orientations has a universal orientation: it is continuous, for `n ≥ 1`
the space of its oriented frames has trivial homotopy groups, and for `n = 0` it takes both values
once. -/
theorem IsOrientationBundle.exists_orientation (h : IsOrientationBundle n E) :
    ∃ u : ∀ x, Orientation ℝ (E x) (Fin (finrank ℝ (E x))),
      IsContinuousOrientation (EuclideanSpace ℝ (Fin n)) u ∧
      (n ≠ 0 → Nonempty (OrientedFrame (EuclideanSpace ℝ (Fin n)) (euclideanOrientation n) u) ∧
        ∀ (k : ℕ) (T : OrientedFrame (EuclideanSpace ℝ (Fin n)) (euclideanOrientation n) u),
          Subsingleton (HomotopyGroup.Pi k _ T)) ∧
      (n = 0 → ∃ β : X ≃ Orientation ℝ (EuclideanSpace ℝ (Fin n))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))),
          ∀ x (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] E x), Orientation.congr T (β x) = u x) := by
  rcases eq_or_ne n 0 with rfl | hn
  · obtain ⟨_, hX⟩ := h.1 rfl
    obtain ⟨u, β, hu, hβ⟩ := exists_orientation_of_card_eq_two (E := E) hX
    exact ⟨u, hu, fun h0 => (h0 rfl).elim, fun _ => ⟨β, hβ⟩⟩
  · have : NeZero n := ⟨hn⟩
    obtain ⟨Q, _, _, pr, φ, hφ⟩ := h.2 hn
    obtain ⟨u, hu, hT, hπ⟩ := exists_universalOrientation hφ (euclideanOrientation n)
    refine ⟨u, fun x => ?_, fun _ => ⟨hT, hπ⟩, fun h0 => (hn h0).elim⟩
    obtain ⟨U, S, hU, hx, hSu, hS⟩ := hu x
    exact ⟨_, U, S, hU, hx, fun b _ => hSu b, hS⟩

/-- A universal orientation of the universal bundle. -/
def IsOrientationBundle.orientation (h : IsOrientationBundle n E) (x : X) :
    Orientation ℝ (E x) (Fin (finrank ℝ (E x))) :=
  h.exists_orientation.choose x

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E₀ H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsRankVectorBundle n E]

variable (n I M) in
/-- The tangent bundle of a manifold, stabilised to rank `n` by a trivial bundle. -/
abbrev StableTangentBundle : Type _ :=
  TotalSpace (E₀ × EuclideanSpace ℝ (Fin (n - finrank ℝ E₀)))
    ((TangentSpace I : M → Type _) ×ᵇ Trivial M (EuclideanSpace ℝ (Fin (n - finrank ℝ E₀))))

/-- The map of total spaces of a structure. -/
def structureMap (s : Manifold.XStructure n E I M) (ξ : StableTangentBundle n I M) :
    TotalSpace (EuclideanSpace ℝ (Fin n)) E :=
  ⟨s.toFun ξ.proj, s.fiberEquiv ξ.proj ξ.2⟩

omit [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] in
/-- The map of total spaces of a structure is continuous. -/
theorem continuous_structureMap (s : Manifold.XStructure n E I M) :
    Continuous (structureMap s) :=
  (Pullback.continuous_lift (EuclideanSpace ℝ (Fin n)) E s.toFun).comp s.continuous_toFun_total

omit [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] in
/-- A structure is determined by its map of total spaces. -/
theorem structureMap_injective :
    Function.Injective (structureMap : Manifold.XStructure n E I M → _) := by
  rintro ⟨f, L, hL, hL'⟩ ⟨g, K, hK, hK'⟩ h
  obtain rfl : f = g := ContinuousMap.ext fun x =>
    congrArg TotalSpace.proj (congrFun h ⟨x, (0, 0)⟩)
  obtain rfl : L = K := funext fun x => LinearEquiv.ext fun v => TotalSpace.mk_inj.1
    (congrFun h ⟨x, v⟩)
  rfl

/-- A continuous family of isomorphisms of the stabilised tangent spaces with fibres of `E` is a
structure. -/
def structureOfIsomorphisms [FiniteDimensional ℝ E₀] (f : M → X)
    (L : ∀ x, (TangentSpace I x × EuclideanSpace ℝ (Fin (n - finrank ℝ E₀))) ≃ₗ[ℝ] E (f x))
    (hL : Continuous fun ξ : StableTangentBundle n I M =>
      (⟨f ξ.proj, L ξ.proj ξ.2⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) :
    Manifold.XStructure n E I M :=
  have hf : Continuous f := (FiberBundle.isQuotientMap_proj
    (E₀ × EuclideanSpace ℝ (Fin (n - finrank ℝ E₀)))
    ((TangentSpace I : M → Type _) ×ᵇ Trivial M _)).continuous_iff.2
      ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin n)) E).comp hL)
  let f' : C(M, X) := ⟨f, hf⟩
  have hL' : Continuous fun ξ : StableTangentBundle n I M =>
      (⟨ξ.proj, L ξ.proj ξ.2⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) (⇑f' *ᵖ E)) :=
    (inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin n)) E f').continuous_iff.2
      ((FiberBundle.continuous_proj _ _).prodMk hL)
  { toFun := f'
    fiberEquiv := L
    continuous_toFun_total := hL'
    continuous_invFun_total := by
      refine (isHomeomorph_of_bijective_linear (E₂ := ⇑f' *ᵖ E) (fun x => (L x).toLinearMap)
        (fun x => (L x).bijective) hL').isEmbedding.isInducing.continuous_iff.2
          (continuous_id.congr fun q => ?_)
      exact congrArg (TotalSpace.mk q.proj) ((L q.proj).apply_symm_apply q.2).symm }

variable [FiniteDimensional ℝ E₀]

/-- **A structure gives exactly one orientation of the manifold**: the isomorphisms of the structure
carry it to the orientation of the universal bundle. -/
theorem IsOrientationBundle.existsUnique_orientation (h : IsOrientationBundle n E)
    (s : Manifold.XStructure n E I M) : ∃! o : Manifold.Orientation I M, ∀ x,
      Orientation.congr (s.fiberEquiv x) (stableOrientation _ o.toFun x) =
        h.orientation (s.toFun x) := by
  obtain ⟨o, ho, huniq⟩ := existsUnique_stableOrientation_eq _
    (h.exists_orientation.choose_spec.1.pullback (continuous_structureMap s))
  refine ⟨o, fun x => ?_, fun o' ho' => huniq o' (funext fun x => ?_)⟩
  · rw [ho]
    exact Orientation.congr_apply_symm_apply _ _
  · rw [← Orientation.congr_symm, Equiv.eq_symm_apply]
    exact ho' x

/-- The orientation of a manifold given by a structure. -/
def IsOrientationBundle.structureOrientation (h : IsOrientationBundle n E)
    (s : Manifold.XStructure n E I M) : Manifold.Orientation I M :=
  (h.existsUnique_orientation s).choose

/-- The isomorphisms of a structure carry its orientation to that of the universal bundle. -/
theorem IsOrientationBundle.structureOrientation_eq_iff (h : IsOrientationBundle n E)
    (s : Manifold.XStructure n E I M) (o : Manifold.Orientation I M) :
    h.structureOrientation s = o ↔ ∀ x,
      Orientation.congr (s.fiberEquiv x) (stableOrientation _ o.toFun x) =
        h.orientation (s.toFun x) := by
  refine ⟨?_, fun ho => ((h.existsUnique_orientation s).choose_spec.2 o ho).symm⟩
  rintro rfl
  exact (h.existsUnique_orientation s).choose_spec.1

/-- Structures that are joined by a continuous family give the same orientation. -/
theorem IsOrientationBundle.structureOrientation_eq (h : IsOrientationBundle n E) {A : Type*}
    [TopologicalSpace A] [PreconnectedSpace A] {s : A → Manifold.XStructure n E I M}
    (hs : Continuous fun z : A × StableTangentBundle n I M => structureMap (s z.1) z.2) (a b : A) :
    h.structureOrientation (s a) = h.structureOrientation (s b) := by
  refine (h.structureOrientation_eq_iff _ _).2 fun x => ?_
  have hc : ∀ v, Continuous fun c => structureMap (s c) ⟨x, v⟩ := fun v =>
    hs.comp (continuous_id.prodMk continuous_const)
  have h1 := h.exists_orientation.choose_spec.1.isClopen_setOf_congr_eq
    (F := E₀ × EuclideanSpace ℝ (Fin (n - finrank ℝ E₀)))
    (x := fun c => (s c).toFun x) (T := fun c => (s c).fiberEquiv x) hc
    (stableOrientation _ (h.structureOrientation (s b)).toFun x)
  exact (h1.eq_univ ⟨b, (h.structureOrientation_eq_iff _ _).1 rfl x⟩).ge (mem_univ a)

/-- **The structures with a given orientation form a space with trivial homotopy groups**: families
over a sphere extend to the ball. The empty sphere gives the existence of a structure, the sphere
with two points a path between two structures. -/
theorem IsOrientationBundle.exists_structures_closedBall [T2Space M] [SigmaCompactSpace M]
    (h : IsOrientationBundle n E) (hn : finrank ℝ E₀ ≤ n) (o : Manifold.Orientation I M) {k : ℕ}
    {s : sphere (0 : EuclideanSpace ℝ (Fin k)) 1 → Manifold.XStructure n E I M}
    (hs : Continuous fun z : sphere (0 : EuclideanSpace ℝ (Fin k)) 1 × StableTangentBundle n I M =>
      structureMap (s z.1) z.2)
    (hso : ∀ a, h.structureOrientation (s a) = o) :
    ∃ t : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 → Manifold.XStructure n E I M,
      Continuous (fun z : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 × StableTangentBundle n I M =>
        structureMap (t z.1) z.2) ∧
      (∀ a, h.structureOrientation (t a) = o) ∧
      ∀ a : sphere (0 : EuclideanSpace ℝ (Fin k)) 1, t ⟨a, sphere_subset_closedBall a.2⟩ = s a := by
  have hw := isContinuousOrientation_stableOrientation (n - finrank ℝ E₀) o
  have hF : finrank ℝ (EuclideanSpace ℝ (Fin n)) =
      finrank ℝ (E₀ × EuclideanSpace ℝ (Fin (n - finrank ℝ E₀))) := by
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    omega
  rcases eq_or_ne n 0 with rfl | h0
  · obtain ⟨_, -⟩ := h.1 rfl
    obtain ⟨β, hβ⟩ := h.exists_orientation.choose_spec.2.2 rfl
    have : Subsingleton (E₀ × EuclideanSpace ℝ (Fin (0 - finrank ℝ E₀))) :=
      finrank_zero_iff.1 (hF.symm.trans finrank_euclideanSpace_fin)
    obtain ⟨f, L, hL, hLo, huniq⟩ := exists_isomorphism_of_rank_zero hw hβ
    refine ⟨fun _ => structureOfIsomorphisms f L hL, hL.comp continuous_snd, fun a =>
      (h.structureOrientation_eq_iff _ _).2 hLo, fun a => structureMap_injective (funext fun ξ =>
        huniq ξ.proj _ ((s a).fiberEquiv ξ.proj) ?_ ξ.2)⟩
    exact (h.structureOrientation_eq_iff _ _).1 (hso a) ξ.proj
  · have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
    obtain ⟨hT, hπ⟩ := h.exists_orientation.choose_spec.2.1 h0
    let e : E₀ ≃L[ℝ] (Fin (finrank ℝ E₀) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
    obtain ⟨f, L, hL, hLo, hfL⟩ := exists_isomorphisms_closedBall (ι := e ∘ I)
      (r := I.symm ∘ e.symm) (e.continuous.comp I.continuous)
      (I.continuous_symm.comp e.symm.continuous)
      (fun x => by simp) (fun x : M => ⟨chartAt H x, mem_chart_source H x⟩)
      (hw.hasOrientedFrames hF (by rwa [finrank_euclideanSpace_fin])) hπ
      (f := fun a x => (s a).toFun x) (L := fun a x => (s a).fiberEquiv x) hs
      fun a => (h.structureOrientation_eq_iff _ _).1 (hso a)
    refine ⟨fun a => structureOfIsomorphisms (f a) (L a) (hL.comp (continuous_const.prodMk
      continuous_id)), hL, fun a => (h.structureOrientation_eq_iff _ _).2 (hLo a), fun a =>
        structureMap_injective (funext fun ξ => hfL a ξ.proj ξ.2)⟩

/-- **Every orientation is given by a structure.** -/
theorem IsOrientationBundle.structureOrientation_surjective [T2Space M] [SigmaCompactSpace M]
    (h : IsOrientationBundle n E) (hn : finrank ℝ E₀ ≤ n) :
    Function.Surjective (h.structureOrientation : Manifold.XStructure n E I M → _) := fun o => by
  have : IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
    ⟨fun a => ne_zero_of_mem_unit_sphere a (Subsingleton.elim _ _)⟩
  obtain ⟨t, -, ht, -⟩ := h.exists_structures_closedBall hn o (k := 0) (s := isEmptyElim)
    (continuous_iff_continuousAt.2 fun z => isEmptyElim z.1) isEmptyElim
  exact ⟨_, ht ⟨0, mem_closedBall_self zero_le_one⟩⟩

end HigherBord
