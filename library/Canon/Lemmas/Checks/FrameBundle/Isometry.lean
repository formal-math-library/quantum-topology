import Canon.Lemmas.Checks.FrameBundle.StructureGroup
import Canon.Lemmas.Topology.VectorBundleSum

/-!
# Vector bundles with the same frames

A map from the total space of a principal bundle to the orthonormal frames of a vector bundle
determines the vector bundle: if the same principal bundle maps to the frames of two bundles,
equivariantly along the same homomorphism, then the two bundles are isometric.

## Main statements

* `Checks.FrameBundle.exists_isometry`: the isometry, over any continuous map of the bases.
-/

open Bundle Topology

namespace Checks.FrameBundle

variable {G P X X' : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace P] [MulAction G P]
  [TopologicalSpace X] [TopologicalSpace X'] {n : ℕ} {E : X → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {E' : X' → Type*} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]

omit [TopologicalSpace X] in
/-- A frame over a given point. -/
theorem exists_eq_mk (q : OrthonormalFrameB n E) {x : X} (h : q.proj = x) :
    ∃ b : OrthonormalBasis (Fin n) ℝ (E x), q = .mk x b := by
  subst h
  exact ⟨q.basis, rfl⟩

variable [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E']
  {χ : G →* Matrix.orthogonalGroup (Fin n) ℝ} {pr : P → X} {e : X → X'}
  {φ : P → OrthonormalFrameB n E} {ψ : P → OrthonormalFrameB n E'}

/-- A map of total spaces that carries the combinations of the frames `φ p` to those of the frames
`ψ p` is continuous. -/
theorem continuous_of_frames (hpr : IsPrincipalBundle G pr) (hφ : Continuous φ) (hψ : Continuous ψ)
    (hproj : ∀ p, (φ p).proj = pr p)
    (Θ : TotalSpace (EuclideanSpace ℝ (Fin n)) E → TotalSpace (EuclideanSpace ℝ (Fin n)) E')
    (hΘ : ∀ p (a : Fin n → ℝ), Θ ⟨(φ p).proj, ∑ i, a i • (φ p).basis i⟩ =
      ⟨(ψ p).proj, ∑ i, a i • (ψ p).basis i⟩) : Continuous Θ := by
  refine continuous_iff_continuousAt.2 fun v₀ => ?_
  obtain ⟨t, hx, -⟩ := hpr v₀.proj
  let V := {v : TotalSpace (EuclideanSpace ℝ (Fin n)) E | v.proj ∈ t.baseSet}
  have hV : IsOpen V :=
    t.open_baseSet.preimage (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin n)) E)
  refine ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.2 ?_) (hV.mem_nhds hx)
  obtain ⟨g₀⟩ : Nonempty G := inferInstance
  let s : V → P := fun v => t.toOpenPartialHomeomorph.symm (v.1.proj, g₀)
  have hmem : ∀ v : V, (v.1.proj, g₀) ∈ t.target := fun v => t.mem_target.2 v.2
  have hs : Continuous s := t.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
    (((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin n)) E).comp
      continuous_subtype_val).prodMk continuous_const) hmem
  have hsv : ∀ v : V, (φ (s v)).proj = v.1.proj := fun v =>
    (hproj _).trans (t.proj_symm_apply (hmem v))
  refine Continuous.congr (continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin n)) (E := E')
    Finset.univ (f := fun v : V => (ψ (s v)).proj)
    (OrthonormalFrameB.continuous_proj.comp (hψ.comp hs))
    (c := fun i v => inner ℝ (cast (congrArg E (hsv v)) ((φ (s v)).basis i)) v.1.2)
    (v := fun i v => (ψ (s v)).basis i)
    (fun i _ => OrthonormalFrameB.continuous_inner_basis (hφ.comp hs) continuous_subtype_val hsv i)
    fun i _ => (OrthonormalFrameB.continuous_basis_apply i).comp (hψ.comp hs)) fun v => ?_
  exact ((hΘ (s v) _).symm.trans
    (congrArg Θ (OrthonormalFrameB.mk_sum_inner_smul_basis (φ (s v)) v.1 (hsv v))))

/-- **Vector bundles with the same frames are isometric.** Let `φ` and `ψ` be maps from a principal
bundle to the orthonormal frames of two vector bundles, equivariant along one homomorphism and
over the identity and a continuous map `e` of the bases. Then there are isometries of the fibres
over `e`, continuous on the total space, that carry the frame `φ p` to the frame `ψ p`. -/
theorem exists_isometry (hpr : IsPrincipalBundle G pr) (hφ : Continuous φ) (hψ : Continuous ψ)
    (hφpr : ∀ p, (φ p).proj = pr p) (hψpr : ∀ p, (ψ p).proj = e (pr p))
    (hφχ : ∀ (g : G) p, φ (g • p) = χ g • φ p) (hψχ : ∀ (g : G) p, ψ (g • p) = χ g • ψ p) :
    ∃ T : ∀ x, E x ≃ₗᵢ[ℝ] E' (e x),
      Continuous (fun v : TotalSpace (EuclideanSpace ℝ (Fin n)) E =>
        (⟨e v.proj, T v.proj v.2⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E')) ∧
      ∀ p i, (⟨e (φ p).proj, T _ ((φ p).basis i)⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E') =
        ⟨(ψ p).proj, (ψ p).basis i⟩ := by
  choose s hs using hpr.surjective
  choose c hc using fun x => exists_eq_mk (φ (s x)) ((hφpr _).trans (hs x))
  choose c' hc' using fun x => exists_eq_mk (ψ (s x)) ((hψpr _).trans (congrArg e (hs x)))
  let T : ∀ x, E x ≃ₗᵢ[ℝ] E' (e x) := fun x => (c x).equiv (c' x) (Equiv.refl _)
  have key : ∀ p, ∃ (b : OrthonormalBasis (Fin n) ℝ (E (pr p)))
      (b' : OrthonormalBasis (Fin n) ℝ (E' (e (pr p)))),
      φ p = .mk _ b ∧ ψ p = .mk _ b' ∧ ∀ i, T (pr p) (b i) = b' i := by
    intro p
    obtain ⟨g, hg⟩ := hpr.exists_smul_eq (hs (pr p))
    refine ⟨rotateBasis (χ g) (c _), rotateBasis (χ g) (c' _), ?_, ?_, fun i => ?_⟩
    · exact ((congrArg φ hg).symm.trans (hφχ g _)).trans (congrArg (χ g • ·) (hc (pr p)))
    · exact ((congrArg ψ hg).symm.trans (hψχ g _)).trans (congrArg (χ g • ·) (hc' (pr p)))
    · rw [rotateBasis_apply, rotateBasis_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul]
      exact congrArg _ (OrthonormalBasis.equiv_apply_basis _ _ _ j)
  refine ⟨T, continuous_of_frames hpr hφ hψ hφpr _ fun p a => ?_, fun p i => ?_⟩
  · obtain ⟨b, b', h, h', hT⟩ := key p
    rw [h, h']
    refine congrArg (TotalSpace.mk (e (pr p))) ?_
    change T (pr p) (∑ i, a i • b i) = ∑ i, a i • b' i
    simp only [map_sum, map_smul, hT]
  · obtain ⟨b, b', h, h', hT⟩ := key p
    rw [h, h']
    exact congrArg (TotalSpace.mk (e (pr p))) (hT i)

end Checks.FrameBundle
