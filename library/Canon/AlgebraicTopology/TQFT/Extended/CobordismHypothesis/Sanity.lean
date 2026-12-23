import Canon.AlgebraicTopology.TQFT.Extended.CobordismHypothesis
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Canon.Topology.OrthonormalFrameBundle.Action
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.VectorBundle.Riemannian

/-!
# Tests for `Bundle.HasRank`, `Bundle.IsRankVectorBundle`, `Manifold.XStructure`,
`Bundle.OrthonormalFrame` and `Bundle.sphereSplitting`

`Bundle.OrthonormalFrame`: its frames are those of `Bundle.OrthonormalFrameB`, with the same
topology; over one point they are a torsor of the isometries of `ℝⁿ`; there is one exactly where
the fibre has dimension `n`. `Bundle.sphereSplitting`: it sends `(w, t)` to `w + t • v`, is
orthogonal, and for a vector bundle with inner product is a homeomorphism `ζ₀ ⊕ ℝ ≃ p^*ζ`.

`Bundle.HasRank`: the trivial plane bundle over the circle has rank `2`; rank `n` means that every
fibre is linearly isomorphic to `ℝⁿ`; a Mathlib vector bundle with model fibre `ℝⁿ` has rank `n`;
the tangent spaces of a manifold modelled on `E` have rank `dim E`; the rank is unique over a
nonempty base; `ℝ¹` has not rank `2`, `ℝ²` has not rank `1`, and a family of
infinite-dimensional fibres has no rank at all.

`Manifold.XStructure`: the standard stable framing of a finite-dimensional normed space `E` over
any continuous map `E → X` (trivial `ζ`), with Lurie's instance `ℝ → S¹`, `t ↦ e^{it}`, `n = 2`;
a manifold carrying an `(X, ζ)`-structure at a point is finite-dimensional of dimension at most
`n`, so the plane has no `(pt, ℝ¹)`-structure; the bundle isomorphism is a homeomorphism of total
spaces; an `(X, ζ)`-structure exists exactly when some continuous `f` has a fibrewise linear
homeomorphism `TM ⊕ ℝ^{n-m} ≃ f^*ζ` over `M`; the empty manifold carries one for every `n`.
-/

namespace Bundle.HasRankSanity

open Bundle Module

/-- Example. The trivial plane bundle over the circle has rank `2`. -/
theorem hasRank_two_trivial_circle :
    HasRank 2 (Trivial Circle (EuclideanSpace ℝ (Fin 2))) :=
  inferInstance

/-- Property. A family has rank `n` exactly when every fibre is linearly isomorphic to `ℝⁿ`. -/
theorem hasRank_iff_nonempty_linearEquiv {X : Type*} (n : ℕ) (V : X → Type*)
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] :
    HasRank n V ↔ ∀ x, Nonempty (V x ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
  constructor
  · intro h x
    have := h.finiteDimensional x
    exact ⟨LinearEquiv.ofFinrankEq _ _ (by rw [h.finrank_eq x, finrank_euclideanSpace_fin])⟩
  · intro h
    refine ⟨fun x => ?_, fun x => ?_⟩
    · obtain ⟨e⟩ := h x
      exact e.symm.finiteDimensional
    · obtain ⟨e⟩ := h x
      rw [e.finrank_eq, finrank_euclideanSpace_fin]

/-- Property. Over a nonempty base the rank is unique. -/
theorem eq_of_hasRank {X : Type*} [Nonempty X] (n m : ℕ) (V : X → Type*)
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] (hn : HasRank n V) (hm : HasRank m V) :
    n = m := by
  obtain ⟨x⟩ := ‹Nonempty X›
  rw [← hn.finrank_eq x, hm.finrank_eq x]

/-- Property. A real vector bundle in Mathlib's sense with model fibre `ℝⁿ` has rank `n`: the
rank of the source's bundles `ζ` is recovered. -/
theorem hasRank_of_vectorBundle {X : Type*} [TopologicalSpace X] (n : ℕ) (V : X → Type*)
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) V)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) V] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) V] :
    HasRank n V :=
  (hasRank_iff_nonempty_linearEquiv n V).2 fun x =>
    ⟨((trivializationAt (EuclideanSpace ℝ (Fin n)) V x).continuousLinearEquivAt ℝ x
      (FiberBundle.mem_baseSet_trivializationAt' x)).toLinearEquiv⟩

/-- Value. The tangent spaces of a manifold modelled on a finite-dimensional `E` form a family of
rank `dim E`. -/
theorem hasRank_tangentSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :
    HasRank (finrank ℝ E) (TangentSpace I : M → Type _) :=
  ⟨fun _ => inferInstanceAs (FiniteDimensional ℝ E), fun _ => rfl⟩

/-- Non-example. The trivial line bundle over a point has not rank `2`. -/
theorem not_hasRank_two_trivial_line :
    ¬ HasRank 2 (Trivial Unit (EuclideanSpace ℝ (Fin 1))) := fun h => by
  have h1 : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 2 := h.finrank_eq ()
  rw [finrank_euclideanSpace_fin] at h1
  omega

/-- Non-example. The trivial plane bundle over a point has not rank `1`. -/
theorem not_hasRank_one_trivial_plane :
    ¬ HasRank 1 (Trivial Unit (EuclideanSpace ℝ (Fin 2))) := fun h => by
  have h1 : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 := h.finrank_eq ()
  rw [finrank_euclideanSpace_fin] at h1
  omega

/-- Non-example. A family with an infinite-dimensional fibre has no rank, not even the value `0`
that `Module.finrank` gives it. -/
theorem not_hasRank_finsupp (n : ℕ) : ¬ HasRank n fun _ : Unit => ℕ →₀ ℝ := fun h => by
  have hfin : FiniteDimensional ℝ (ℕ →₀ ℝ) := h.finiteDimensional ()
  have hlt := Module.rank_lt_aleph0 ℝ (ℕ →₀ ℝ)
  rw [rank_finsupp_self', Cardinal.mk_nat] at hlt
  exact lt_irrefl _ hlt

/-- Property. A real vector bundle in Mathlib's sense with model fibre `ℝⁿ` is a real vector
bundle of rank `n`: the source's bundles `ζ` are among those allowed. -/
theorem isRealVectorBundle_of_vectorBundle {X : Type*} [TopologicalSpace X] (n : ℕ)
    (V : X → Type*) [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) V)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) V] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) V] :
    IsRankVectorBundle n V :=
  { hasRank_of_vectorBundle n V with
    exists_trivialization := fun x =>
      ⟨trivializationAt (EuclideanSpace ℝ (Fin n)) V x,
        FiberBundle.mem_baseSet_trivializationAt' x, inferInstance⟩ }

/-- Non-example. A family of lines over a point whose total space has the discrete topology has
rank `1` but is not a real vector bundle: no neighbourhood is homeomorphic to a product with the
line. -/
theorem not_isRealVectorBundle_discrete
    [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 1))
      (fun _ : Unit => EuclideanSpace ℝ (Fin 1)))]
    [DiscreteTopology (TotalSpace (EuclideanSpace ℝ (Fin 1))
      (fun _ : Unit => EuclideanSpace ℝ (Fin 1)))] :
    ¬ IsRankVectorBundle 1 (fun _ : Unit => EuclideanSpace ℝ (Fin 1)) := by
  intro h
  obtain ⟨e, hx, -⟩ := h.exists_trivialization ()
  let v₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hopen : IsOpen (e.toFun '' (e.source ∩ {z | (e z).2 = v₀})) :=
    e.toOpenPartialHomeomorph.isOpen_image_of_subset_source (isOpen_discrete _)
      Set.inter_subset_left
  have himg : e.toFun '' (e.source ∩ {z | (e z).2 = v₀}) = {((), v₀)} := by
    ext ⟨u, w⟩
    constructor
    · rintro ⟨z, ⟨-, hz⟩, heq⟩
      exact Prod.ext rfl ((congrArg Prod.snd heq).symm.trans hz)
    · intro hm
      obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (Set.mem_singleton_iff.1 hm)
      have ht : ((u, v₀) : Unit × EuclideanSpace ℝ (Fin 1)) ∈ e.target :=
        e.mem_target.2 hx
      exact ⟨e.toOpenPartialHomeomorph.symm (u, v₀),
        ⟨e.toOpenPartialHomeomorph.map_target ht,
          congrArg Prod.snd (e.toOpenPartialHomeomorph.right_inv ht)⟩,
        e.toOpenPartialHomeomorph.right_inv ht⟩
  rw [himg] at hopen
  have h1 : IsOpen ({v₀} : Set (EuclideanSpace ℝ (Fin 1))) := by
    have := hopen.preimage (Continuous.prodMk_right ())
    convert this using 1
    ext w
    simp
  exact not_isOpen_singleton v₀ h1

/-- Non-example. Linearity of the trivializations matters: a line over a point, topologised
through the exchange of `0` and a unit vector, is homeomorphic to the line over the point but is
not a real vector bundle, as no linear bijection to `ℝ` is continuous for that topology. -/
theorem not_isRankVectorBundle_swapped :
    letI : TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 1))
        (fun _ : Unit => EuclideanSpace ℝ (Fin 1))) :=
      .induced (fun p => ((), Equiv.swap (0 : EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace.single 0 1) p.2)) inferInstance
    ¬ IsRankVectorBundle 1 (fun _ : Unit => EuclideanSpace ℝ (Fin 1)) := by
  let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let σ := Equiv.swap (0 : EuclideanSpace ℝ (Fin 1)) u
  let τ : TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 1))
      (fun _ : Unit => EuclideanSpace ℝ (Fin 1))) :=
    .induced (fun p => ((), σ p.2)) inferInstance
  intro h
  obtain ⟨e, he, hlin⟩ := h.exists_trivialization ()
  have hsrc : ∀ p, p ∈ e.source := fun p => e.mem_source.2 he
  let L : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    IsLinearMap.mk' (fun v => (e ⟨(), v⟩).2) (hlin.linear () he)
  have hinj : Function.Injective L := fun v w hvw => by
    have h1 : e ⟨(), v⟩ = e ⟨(), w⟩ := Prod.ext (Subsingleton.elim _ _) hvw
    exact eq_of_heq (TotalSpace.mk.injEq _ _ _ _ ▸ e.injOn (hsrc _) (hsrc _) h1).2
  have hmk : Continuous fun v : EuclideanSpace ℝ (Fin 1) =>
      (⟨(), σ v⟩ : TotalSpace (EuclideanSpace ℝ (Fin 1))
        (fun _ : Unit => EuclideanSpace ℝ (Fin 1))) := by
    refine continuous_induced_rng.2 ?_
    refine ((continuous_const (y := ())).prodMk continuous_id).congr fun v => ?_
    simp [σ]
  have hg : Continuous fun v => L (σ v) :=
    continuous_snd.comp (e.continuousOn.comp_continuous hmk fun v => hsrc _)
  let Le := LinearEquiv.ofInjectiveEndo L hinj
  have hσ : Continuous σ := by
    refine ((LinearMap.continuous_of_finiteDimensional Le.symm.toLinearMap).comp hg).congr
      fun v => ?_
    exact Le.symm_apply_apply (σ v)
  have h0 : Filter.Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1 + 1)) • u) Filter.atTop (nhds 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (Filter.tendsto_add_atTop_nat 1)
    have h2 := h1.smul_const u
    rw [zero_smul] at h2
    exact h2.congr fun k => by simp
  have hu : u ≠ 0 := fun h1 => by
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h1
    simp [u] at h2
  have hfix : ∀ k : ℕ, σ ((1 / ((k : ℝ) + 1 + 1)) • u) = (1 / ((k : ℝ) + 1 + 1)) • u := fun k => by
    have hpos : 0 < 1 / ((k : ℝ) + 1 + 1) := by positivity
    refine Equiv.swap_apply_of_ne_of_ne (smul_ne_zero hpos.ne' hu) fun h1 => ?_
    have h2 := smul_left_injective ℝ hu (h1.trans (one_smul ℝ u).symm)
    rw [div_eq_one_iff_eq (by positivity)] at h2
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  have h3 : Filter.Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1 + 1)) • u) Filter.atTop (nhds (σ 0)) :=
    ((hσ.tendsto 0).comp h0).congr hfix
  exact hu ((Equiv.swap_apply_left 0 u).symm.trans (tendsto_nhds_unique h3 h0))

end Bundle.HasRankSanity

namespace Manifold.XStructureSanity

open Bundle Module
open scoped Manifold ContDiff

section Standard

variable {X : Type*} [TopologicalSpace X] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The `(X, ζ)`-structure on a finite-dimensional normed space `E`, a manifold modelled on
itself, over a continuous `f : E → X`: `ζ` is the trivial bundle `X × ℝⁿ` and the isomorphism
`TE ⊕ ℝ^{n - dim E} ≃ f^*ζ` is a constant frame `L`. -/
noncomputable def ofFrame (n : ℕ)
    (L : (E × EuclideanSpace ℝ (Fin (n - finrank ℝ E))) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (f : C(E, X)) : XStructure n (Trivial X (EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, E) E := by
  have hL : Continuous L := LinearMap.continuous_of_finiteDimensional _
  have hLs : Continuous L.symm := LinearMap.continuous_of_finiteDimensional _
  have hD := FiberBundle.Prod.isInducing_diag E (TangentSpace 𝓘(ℝ, E))
    (EuclideanSpace ℝ (Fin (n - finrank ℝ E)))
    (Trivial E (EuclideanSpace ℝ (Fin (n - finrank ℝ E))))
  have hT : Continuous fun q : TangentBundle 𝓘(ℝ, E) E => q.snd :=
    continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).continuous
  have hTp : Continuous fun q : TangentBundle 𝓘(ℝ, E) E => q.proj :=
    continuous_fst.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).continuous
  have hTr : Continuous fun q : TotalSpace (EuclideanSpace ℝ (Fin (n - finrank ℝ E)))
      (Trivial E (EuclideanSpace ℝ (Fin (n - finrank ℝ E)))) => q.snd :=
    continuous_snd.comp (Trivial.isInducing_toProd _ _).continuous
  have hTrU : Continuous fun q : TotalSpace (EuclideanSpace ℝ (Fin n))
      (Trivial X (EuclideanSpace ℝ (Fin n))) => q.snd :=
    continuous_snd.comp (Trivial.isInducing_toProd _ _).continuous
  refine { toFun := f
           fiberEquiv := fun _ => L
           continuous_toFun_total := ?_
           continuous_invFun_total := ?_ }
  · have hsnd := (hT.comp (continuous_fst.comp hD.continuous)).prodMk
      (hTr.comp (continuous_snd.comp hD.continuous))
    have hproj := hTp.comp (continuous_fst.comp hD.continuous)
    refine (inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin n))
      (Trivial X (EuclideanSpace ℝ (Fin n))) _).continuous_iff.2 ?_
    exact hproj.prodMk ((Trivial.isInducing_toProd _ _).continuous_iff.2
      ((f.continuous.comp hproj).prodMk (hL.comp hsnd)))
  · have qproj := Pullback.continuous_proj (F := EuclideanSpace ℝ (Fin n))
      (E := Trivial X (EuclideanSpace ℝ (Fin n))) f
    have qsnd := hTrU.comp (Pullback.continuous_lift (F := EuclideanSpace ℝ (Fin n))
      (E := Trivial X (EuclideanSpace ℝ (Fin n))) f)
    refine hD.continuous_iff.2 (Continuous.prodMk ?_ ?_)
    · exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).isInducing.continuous_iff.2
        (qproj.prodMk (continuous_fst.comp (hLs.comp qsnd)))
    · exact (Trivial.isInducing_toProd _ _).continuous_iff.2
        (qproj.prodMk (continuous_snd.comp (hLs.comp qsnd)))

/-- Example. Every continuous map `f : E → X` from a normed space of dimension at most `n` is the
map of an `(X, X × ℝⁿ)`-structure on `E`, the standard stable framing. -/
theorem exists_xStructure_toFun_eq (n : ℕ) (h : finrank ℝ E ≤ n) (f : C(E, X)) :
    ∃ s : XStructure n (Trivial X (EuclideanSpace ℝ (Fin n))) 𝓘(ℝ, E) E, s.toFun = f :=
  ⟨ofFrame n (LinearEquiv.ofFinrankEq _ _
    (by rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]; omega)) f, rfl⟩

end Standard

/-- Example. The source's instance: the line over the circle by `t ↦ e^{it}`, with `ζ` the trivial
plane bundle and the stable framing `Tℝ ⊕ ℝ ≃ ℝ²` (`n = 2`, `m = 1`). -/
theorem exists_xStructure_circle_exp :
    ∃ s : XStructure 2 (Trivial Circle (EuclideanSpace ℝ (Fin 2))) 𝓘(ℝ, ℝ) ℝ,
      ∀ t : ℝ, s.toFun t = Circle.exp t := by
  obtain ⟨s, hs⟩ := exists_xStructure_toFun_eq (E := ℝ) 2 (by simp) Circle.exp
  exact ⟨s, fun t => by rw [hs]⟩

section General

variable {X : Type*} [TopologicalSpace X] (n : ℕ) (V : X → Type*) [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) V)]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [Bundle.IsRankVectorBundle n V]

/-- Property. A manifold with a point that carries an `(X, ζ)`-structure is finite-dimensional
of dimension `m ≤ n`: the fibre `T_m M ⊕ ℝ^{n-m}` has the dimension `n` of `ζ`. -/
theorem finiteDimensional_and_finrank_le (s : XStructure n V I M) (m : M) :
    FiniteDimensional ℝ E ∧ finrank ℝ E ≤ n := by
  have hV := HasRank.finiteDimensional (n := n) (V := V) (s.toFun m)
  have e : (E × EuclideanSpace ℝ (Fin (n - finrank ℝ E))) ≃ₗ[ℝ] V (s.toFun m) := s.fiberEquiv m
  have hfd : FiniteDimensional ℝ (E × EuclideanSpace ℝ (Fin (n - finrank ℝ E))) :=
    e.symm.finiteDimensional
  have hE : FiniteDimensional ℝ E :=
    FiniteDimensional.of_injective
      (LinearMap.inl ℝ E (EuclideanSpace ℝ (Fin (n - finrank ℝ E)))) LinearMap.inl_injective
  refine ⟨hE, ?_⟩
  have h := e.finrank_eq
  rw [finrank_prod, finrank_euclideanSpace_fin, HasRank.finrank_eq (n := n) (s.toFun m)] at h
  omega

/-- Property. The bundle isomorphism of an `(X, ζ)`-structure is a homeomorphism of the total
space of `TM ⊕ ℝ^{n-m}` onto that of `f^*ζ`. -/
theorem isHomeomorph_total (s : XStructure n V I M) :
    IsHomeomorph fun p : TotalSpace (E × EuclideanSpace ℝ (Fin (n - finrank ℝ E)))
        ((TangentSpace I : M → Type _) ×ᵇ Trivial M (EuclideanSpace ℝ (Fin (n - finrank ℝ E)))) =>
      (⟨p.proj, s.fiberEquiv p.proj p.2⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin n)) (⇑s.toFun *ᵖ V)) := by
  let φ : TotalSpace (E × EuclideanSpace ℝ (Fin (n - finrank ℝ E)))
      ((TangentSpace I : M → Type _) ×ᵇ Trivial M (EuclideanSpace ℝ (Fin (n - finrank ℝ E)))) ≃ₜ
      TotalSpace (EuclideanSpace ℝ (Fin n)) (⇑s.toFun *ᵖ V) :=
    { toFun := fun p => ⟨p.proj, s.fiberEquiv p.proj p.2⟩
      invFun := fun q => ⟨q.proj, (s.fiberEquiv q.proj).symm q.2⟩
      left_inv := fun p => by
        obtain ⟨m, v⟩ := p
        simp
      right_inv := fun q => by
        obtain ⟨m, w⟩ := q
        exact congrArg (TotalSpace.mk m) ((s.fiberEquiv m).apply_symm_apply w)
      continuous_toFun := s.continuous_toFun_total
      continuous_invFun := s.continuous_invFun_total }
  exact φ.isHomeomorph

/-- Property. The source's notion is given back: an `(X, ζ)`-structure on `M` exists exactly when
some continuous `f : M → X` has a homeomorphism of the total space of `TM ⊕ ℝ^{n-m}` onto that
of `f^*ζ` which is linear from each fibre to the fibre over the same point. -/
theorem nonempty_iff_exists_homeomorph :
    Nonempty (XStructure n V I M) ↔ ∃ (f : C(M, X))
      (φ : TotalSpace (E × EuclideanSpace ℝ (Fin (n - finrank ℝ E)))
        ((TangentSpace I : M → Type _) ×ᵇ Trivial M (EuclideanSpace ℝ (Fin (n - finrank ℝ E)))) ≃ₜ
        TotalSpace (EuclideanSpace ℝ (Fin n)) (⇑f *ᵖ V))
      (L : ∀ m : M, (TangentSpace I m × EuclideanSpace ℝ (Fin (n - finrank ℝ E))) →ₗ[ℝ] V (f m)),
      ∀ p, φ p = ⟨p.proj, L p.proj p.2⟩ := by
  constructor
  · rintro ⟨s⟩
    refine ⟨s.toFun,
      { toFun := fun p => ⟨p.proj, s.fiberEquiv p.proj p.2⟩
        invFun := fun q => ⟨q.proj, (s.fiberEquiv q.proj).symm q.2⟩
        left_inv := fun p => by
          obtain ⟨m, v⟩ := p
          simp
        right_inv := fun q => by
          obtain ⟨m, w⟩ := q
          exact congrArg (TotalSpace.mk m) ((s.fiberEquiv m).apply_symm_apply w)
        continuous_toFun := s.continuous_toFun_total
        continuous_invFun := s.continuous_invFun_total },
      fun m => (s.fiberEquiv m).toLinearMap, fun p => rfl⟩
  · rintro ⟨f, φ, L, hφ⟩
    have hinj : ∀ m, Function.Injective (L m) := fun m v w hvw => by
      have h := φ.injective ((hφ ⟨m, v⟩).trans (((congrArg (TotalSpace.mk m) hvw)).trans
        (hφ ⟨m, w⟩).symm))
      injection h with _ h2
    have hsurj : ∀ m, Function.Surjective (L m) := fun m w => by
      obtain ⟨⟨m', v⟩, hp⟩ :=
        φ.surjective (⟨m, w⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) (⇑f *ᵖ V))
      rw [hφ] at hp
      injection hp with h1 h2
      subst h1
      exact ⟨v, eq_of_heq h2⟩
    refine ⟨{ toFun := f
              fiberEquiv := fun m => LinearEquiv.ofBijective (L m) ⟨hinj m, hsurj m⟩
              continuous_toFun_total := ?_
              continuous_invFun_total := ?_ }⟩
    · have : (fun p : TotalSpace (E × EuclideanSpace ℝ (Fin (n - finrank ℝ E)))
          ((TangentSpace I : M → Type _) ×ᵇ
            Trivial M (EuclideanSpace ℝ (Fin (n - finrank ℝ E)))) =>
          (⟨p.proj, LinearEquiv.ofBijective (L p.proj) ⟨hinj p.proj, hsurj p.proj⟩ p.2⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin n)) (⇑f *ᵖ V))) = φ :=
        funext fun p => (hφ p).symm
      rw [this]
      exact φ.continuous
    · have : (fun q : TotalSpace (EuclideanSpace ℝ (Fin n)) (⇑f *ᵖ V) =>
          (⟨q.proj, (LinearEquiv.ofBijective (L q.proj) ⟨hinj q.proj, hsurj q.proj⟩).symm q.2⟩ :
            TotalSpace (E × EuclideanSpace ℝ (Fin (n - finrank ℝ E)))
              ((TangentSpace I : M → Type _) ×ᵇ
                Trivial M (EuclideanSpace ℝ (Fin (n - finrank ℝ E)))))) = φ.symm :=
        funext fun q => by
          obtain ⟨m, w⟩ := q
          rw [Homeomorph.eq_symm_apply, hφ]
          exact congrArg (TotalSpace.mk m)
            ((LinearEquiv.ofBijective (L m) ⟨hinj m, hsurj m⟩).apply_symm_apply w)
      rw [this]
      exact φ.symm.continuous

/-- Property. The empty manifold carries an `(X, ζ)`-structure whatever `n` and `m` are. -/
theorem nonempty_xStructure_of_isEmpty [IsEmpty M] : Nonempty (XStructure n V I M) :=
  ⟨{ toFun := ⟨isEmptyElim, continuous_of_discreteTopology⟩
     fiberEquiv := fun m => isEmptyElim m
     continuous_toFun_total := by
       refine continuous_of_const fun p => isEmptyElim p.proj
     continuous_invFun_total := by
       refine continuous_of_const fun q => isEmptyElim q.proj }⟩

end General

/-- Non-example. The plane has no `(pt, ℝ¹)`-structure: `m = 2 > 1 = n`. -/
theorem isEmpty_xStructure_plane_line :
    IsEmpty (XStructure 1 (Trivial Unit (EuclideanSpace ℝ (Fin 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) :=
  ⟨fun s => by
    have h := (finiteDimensional_and_finrank_le 1 _ _ _ s 0).2
    rw [finrank_euclideanSpace_fin] at h
    omega⟩

end Manifold.XStructureSanity

namespace Bundle.FrameSphereSanity

open Bundle

variable {X : Type*} [TopologicalSpace X] (n : ℕ) (V : X → Type*)
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) V)]

section Continuity

variable [FiberBundle (EuclideanSpace ℝ (Fin n)) V]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) V]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) V]

/-- The projection `p : X₀ → X` of the unit sphere bundle. -/
def sphereProj : C(unitSphereBundle n V, X) :=
  ⟨fun p => p.1.proj, (FiberBundle.continuous_proj _ V).comp continuous_subtype_val⟩

end Continuity

end Bundle.FrameSphereSanity
