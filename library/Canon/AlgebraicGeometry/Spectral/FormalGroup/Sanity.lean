import Canon.AlgebraicGeometry.Spectral.FormalGroup
import Canon.AlgebraicGeometry.Spectral.ModuleFunctor.Sanity
import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Coalgebra.Sanity
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.Trivial
import Canon.Lemmas.ComplementaryLemmas.SmoothCoalgebra.AffineLine
import Canon.Lemmas.ComplementaryLemmas.SmoothCoalgebra.Exhaustion

universe u

open CategoryTheory TensorProduct Coalgebra

namespace Coalgebra

variable (k : Type u) [CommRing k]

/-- `cSpec(C)` takes the zero algebra to a single point (the grouplike element `0 = 1`). -/
theorem nonempty_unique_cospectrum_obj_punit (C : Type u) [AddCommGroup C] [Module k C]
    [Coalgebra k C] :
    Nonempty (Unique ((cospectrum k C).obj (CommAlgCat.of k PUnit.{u + 1}))) := by
  let S : CommAlgCat.{u} k := CommAlgCat.of k PUnit.{u + 1}
  have : Subsingleton S := inferInstanceAs (Subsingleton PUnit.{u + 1})
  have : Subsingleton (S ⊗[k] C) := Module.subsingleton S _
  have : Subsingleton ((S ⊗[k] C) ⊗[S] (S ⊗[k] C)) := Module.subsingleton S _
  show Nonempty (Unique (GroupLike S (S ⊗[k] C)))
  refine ⟨{ default := ⟨0, ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩, uniq := ?_ }⟩
  rintro ⟨v, hv⟩
  obtain rfl : v = 0 := Subsingleton.elim _ _
  rfl

/-- The convolution dual `C^∨` of a smooth coalgebra over a nonzero ring is nonzero: `C ≅
Γ*_k(M)` has the element of `Γ⁰ = k` with counit `1`, so the unit `ε` of `C^∨` is nonzero. -/
theorem nontrivial_withConv_dual_of_isSmooth [Nontrivial k] (C : Type u) [AddCommGroup C]
    [Module k C] [Coalgebra k C] (hC : IsSmooth k C) : Nontrivial (WithConv (C →ₗ[k] k)) := by
  obtain ⟨M, _, _, _, _, e, he⟩ := hC
  let x₀ : ⨂[k]^0 M := (PiTensorProduct.isEmptyEquiv (Fin 0)).symm 1
  have hx : x₀ ∈ TensorPower.symmetricTensors k 0 M := by
    simp only [TensorPower.symmetricTensors, Submodule.mem_iInf, LinearMap.mem_eqLocus]
    intro σ
    obtain rfl : σ = Equiv.refl _ := Subsingleton.elim _ _
    rw [PiTensorProduct.reindex_refl]
    rfl
  have hc : counit (R := k) (e.symm (DirectSum.lof k ℕ _ 0 ⟨x₀, hx⟩)) = 1 := by
    have := DividedPowerCoalgebra.IsComulCounit.counit_lof_zero he ⟨x₀, hx⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
    rw [this]
    exact LinearEquiv.apply_symm_apply _ _
  obtain ⟨c, hc⟩ : ∃ c, counit (R := k) c = 1 := ⟨_, hc⟩
  refine ⟨⟨1, 0, fun h10 => one_ne_zero (α := k) ?_⟩⟩
  have h0 := congrArg (fun f : WithConv (C →ₗ[k] k) => WithConv.ofConv f c) h10
  change Algebra.linearMap k k (counit c) = 0 at h0
  rwa [hc, Algebra.linearMap_apply, map_one] at h0

/-- The convolution dual `C^∨` with the topology of pointwise convergence on `C` (`k`
discrete) is a topological ring: `(f * g)(c) = ∑ f(c₁) g(c₂)` only reads finitely many values. -/
theorem isTopologicalRing_withConv_dual (C : Type u) [AddCommGroup C] [Module k C]
    [Coalgebra k C] :
    letI : TopologicalSpace k := ⊥
    letI : TopologicalSpace (WithConv (C →ₗ[k] k)) :=
      TopologicalSpace.induced (fun f : WithConv (C →ₗ[k] k) => ⇑f.ofConv) inferInstance
    IsTopologicalRing (WithConv (C →ₗ[k] k)) := by
  let : TopologicalSpace k := ⊥
  have : DiscreteTopology k := ⟨rfl⟩
  let : TopologicalSpace (WithConv (C →ₗ[k] k)) :=
    TopologicalSpace.induced (fun f : WithConv (C →ₗ[k] k) => ⇑f.ofConv) inferInstance
  have hev (c : C) : Continuous fun f : WithConv (C →ₗ[k] k) => f c :=
    (continuous_apply c).comp continuous_induced_dom
  refine { continuous_add := ?_, continuous_mul := ?_, continuous_neg := ?_ }
  · exact continuous_induced_rng.2 (continuous_pi fun c =>
      ((hev c).comp continuous_fst).add ((hev c).comp continuous_snd))
  · refine continuous_induced_rng.2 (continuous_pi fun c => ?_)
    have e : (fun p : WithConv (C →ₗ[k] k) × WithConv (C →ₗ[k] k) => (p.1 * p.2) c) =
        fun p => ∑ i ∈ (ℛ k c).index, p.1 ((ℛ k c).left i) * p.2 ((ℛ k c).right i) :=
      funext fun p => (ℛ k c).convMul_apply p.1 p.2
    change Continuous fun p : WithConv (C →ₗ[k] k) × WithConv (C →ₗ[k] k) => (p.1 * p.2) c
    rw [e]
    exact continuous_finsetSum _ fun i _ =>
      ((hev _).comp continuous_fst).mul ((hev _).comp continuous_snd)
  · exact continuous_induced_rng.2 (continuous_pi fun c => (hev c).neg)

variable {k}

/-- `cSpec(C)` of a flat cocommutative coalgebra `C ≅ Γ*_k(kⁿ)` (the divided power
coalgebra `Γ_k(n)`, so `cSpec(C) = Spf k[[t₁, …, tₙ]]`) is a formal hyperplane.
Catalogue: ht-def-formal-hyperplane. -/
theorem isFormalHyperplane_cospectrum_of_isStandardSmooth (C : Type u) [AddCommGroup C]
    [Module k C] [Coalgebra k C] [Module.Flat k C] [IsCocomm k C] (hC : IsStandardSmooth k C) :
    IsFormalHyperplane k (cospectrum k C) := by
  obtain ⟨n, e, he⟩ := hC
  exact ⟨⟨⟨CoalgCat.of k C, inferInstanceAs (Module.Flat k C), inferInstanceAs (IsCocomm k C)⟩,
    ⟨Fin n → k, inferInstance, inferInstance, inferInstance, inferInstance, e, he⟩⟩, ⟨Iso.refl _⟩⟩

/-- The cospectrum of every smooth coalgebra `C ≅ Γ*_k(M)`, with `M` finitely generated projective
and not necessarily free, is a formal hyperplane.
Catalogue: ht-def-formal-hyperplane. -/
theorem isFormalHyperplane_cospectrum (C : SmoothCoalgCat.{u, u} k) :
    IsFormalHyperplane k (cospectrum k C.obj.obj) :=
  ⟨C, ⟨Iso.refl _⟩⟩

namespace IsFormalHyperplane

variable {X : CommAlgCat.{u} k ⥤ Type u}

/-- Degenerate case: a formal hyperplane takes the zero algebra to a single point.
Catalogue: ht-def-formal-hyperplane. -/
theorem nonempty_unique_obj_punit (h : IsFormalHyperplane k X) :
    Nonempty (Unique (X.obj (CommAlgCat.of k PUnit.{u + 1}))) := by
  obtain ⟨C, ⟨e⟩⟩ := h
  obtain ⟨hu⟩ := nonempty_unique_cospectrum_obj_punit k C.obj.obj
  exact ⟨@Equiv.unique _ _ hu (e.app _).toEquiv⟩

/-- Degenerate case: over the zero ring the ring of functions `O_X` is the zero ring.
Catalogue: ht-not-ring-of-functions-2. -/
theorem subsingleton_ringOfFunctions [Subsingleton k] (h : IsFormalHyperplane k X) :
    Subsingleton h.ringOfFunctions :=
  ⟨fun f g => by
    obtain ⟨f⟩ := f
    obtain ⟨g⟩ := g
    congr 1
    exact LinearMap.ext fun _ => Subsingleton.elim _ _⟩

/-- Over a nonzero ring `O_X` is nonzero: a smooth coalgebra `C ≅ Γ*_k(M)` has the element of
`Γ⁰ = k` with counit `1`, so the unit `ε` of `C^∨` is nonzero.
Catalogue: ht-not-ring-of-functions-2. -/
theorem nontrivial_ringOfFunctions [Nontrivial k] (h : IsFormalHyperplane k X) :
    Nontrivial h.ringOfFunctions :=
  nontrivial_withConv_dual_of_isSmooth k _ h.choose.property

/-- The adic topology on `O_X` (pointwise convergence on `C`, `k` discrete) makes it a topological
ring.
Catalogue: ht-not-ring-of-functions-2. -/
theorem isTopologicalRing_ringOfFunctions (h : IsFormalHyperplane k X) :
    IsTopologicalRing h.ringOfFunctions :=
  letI := h.choose.obj.property.2
  isTopologicalRing_withConv_dual k h.choose.obj.obj

/-- Characterisation, easiest instance: `O_X` is, as a `k`-module, the linear dual `C^∨` of a
smooth coalgebra `C` with `X ≅ cSpec(C)`.
Catalogue: ht-not-ring-of-functions-2. -/
theorem exists_ringOfFunctions_linearEquiv_dual (h : IsFormalHyperplane k X) :
    ∃ C : SmoothCoalgCat.{u, u} k, Nonempty (X ≅ cospectrum k C.obj.obj) ∧
      Nonempty (h.ringOfFunctions ≃ₗ[k] Module.Dual k C.obj.obj) :=
  ⟨h.choose, h.choose_spec, ⟨WithConv.linearEquiv k _⟩⟩

end IsFormalHyperplane

/-- Non-instance: the empty functor is not a formal hyperplane (it has no point over `0`).
Catalogue: ht-def-formal-hyperplane. -/
theorem not_isFormalHyperplane_const_pempty :
    ¬ IsFormalHyperplane k ((Functor.const (CommAlgCat.{u} k)).obj PEmpty.{u + 1}) := fun h => by
  obtain ⟨hu⟩ := h.nonempty_unique_obj_punit
  exact PEmpty.elim (@default _ hu.toInhabited)

end Coalgebra

namespace EInfinityRingSpace

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P} {R₀ : R.Pi0Ring}

/-- Agreement: a formal hyperplane over `R` is, on discrete `π₀R`-algebras, a formal hyperplane
over the discrete ring `π₀R` (`cSpec(C)` there only sees the smooth coalgebra `π₀C`).
Catalogue: ht-def-formal-hyperplane-2. -/
theorem IsFormalHyperplane.toCoalgebra {X : CommAlgCat.{u} R₀.ring ⥤ Type u}
    (h : IsFormalHyperplane R₀ X) : Coalgebra.IsFormalHyperplane R₀.ring X := by
  obtain ⟨C, rfl, hC, e⟩ := h
  exact ⟨⟨C.coalg, hC⟩, e⟩

/-- Restatement: `cSpec(C)` of a smooth coalgebra `C` over `R` is a formal
hyperplane; this unfolds the definition.
Catalogue: ht-def-formal-hyperplane-2. -/
theorem isFormalHyperplane_cospectrum (C : R.FlatCoalgebra) (hC : C.IsSmooth) :
    IsFormalHyperplane C.pi0Ring C.cospectrum :=
  ⟨C, rfl, hC, ⟨Iso.refl _⟩⟩

/-- Degenerate case: a formal hyperplane over `R` takes the zero algebra to a single point.
Catalogue: ht-def-formal-hyperplane-2. -/
theorem IsFormalHyperplane.nonempty_unique_obj_punit {X : CommAlgCat.{u} R₀.ring ⥤ Type u}
    (h : IsFormalHyperplane R₀ X) :
    Nonempty (Unique (X.obj (CommAlgCat.of R₀.ring PUnit.{u + 1}))) :=
  h.toCoalgebra.nonempty_unique_obj_punit

/-- Non-instance: the empty functor is not a formal hyperplane over `R` (it has no point over `0`).
Catalogue: ht-def-formal-hyperplane-2. -/
theorem not_isFormalHyperplane_const_pempty :
    ¬ IsFormalHyperplane R₀ ((Functor.const (CommAlgCat.{u} R₀.ring)).obj PEmpty.{u + 1}) :=
  fun h => Coalgebra.not_isFormalHyperplane_const_pempty h.toCoalgebra

/-- Instance: over the discrete zero ring `0 = PUnit`, the zero coalgebra `C = 0 = Γ*_0(0)` is
smooth, so `cSpec(C)` is a formal hyperplane over `0`.
Catalogue: ht-def-formal-hyperplane-2. -/
theorem isFormalHyperplane_cospectrum_zeroFlat_punit (P : Operad.EInfinityPair.{u}) :
    IsFormalHyperplane (CoalgebraSanity.zeroFlat P PUnit.{u + 1}).pi0Ring
      (CoalgebraSanity.zeroFlat P PUnit.{u + 1}).cospectrum := by
  let k := (CoalgebraSanity.zeroFlat P PUnit.{u + 1}).pi0Ring.ring
  have : Subsingleton k := inferInstanceAs (Subsingleton PUnit.{u + 1})
  have : Subsingleton (CoalgebraSanity.zeroFlat P PUnit.{u + 1}).coalg.obj :=
    inferInstanceAs (Subsingleton PUnit.{u + 1})
  have : Subsingleton (DividedPowerCoalgebra k PUnit.{u + 1}) := Module.subsingleton k _
  refine ⟨_, rfl, ⟨PUnit.{u + 1}, inferInstance, inferInstance, inferInstance, inferInstance,
    LinearEquiv.ofSubsingleton _ _, ?_⟩, ⟨Iso.refl _⟩⟩
  have : ∀ (M : Type u) [AddCommGroup M] [Module k M], Subsingleton M :=
    fun M _ _ => Module.subsingleton k M
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ _ _ => Subsingleton.elim _ _,
    fun _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩

namespace IsFormalHyperplane

variable {X : CommAlgCat.{u} R₀.ring ⥤ Type u}

/-- Degenerate case: over `π₀R = 0` the ring of functions `π₀ O_X` is the zero ring.
Catalogue: ht-not-ring-of-functions-2. -/
theorem subsingleton_ringOfFunctions [Subsingleton R₀.ring] (h : IsFormalHyperplane R₀ X) :
    Subsingleton h.ringOfFunctions := by
  have : Subsingleton h.choose.pi0Ring.ring := by rw [h.choose_spec.fst]; infer_instance
  exact ⟨fun f g => by
    obtain ⟨f⟩ := f
    obtain ⟨g⟩ := g
    congr 1
    exact LinearMap.ext fun _ => Subsingleton.elim _ _⟩

/-- Over `π₀R ≠ 0` the ring of functions `π₀ O_X` is nonzero: `π₀C ≅ Γ*_{π₀R}(M)` has the element
of `Γ⁰` with counit `1`, so the unit `ε` is nonzero.
Catalogue: ht-not-ring-of-functions-2. -/
theorem nontrivial_ringOfFunctions [Nontrivial R₀.ring] (h : IsFormalHyperplane R₀ X) :
    Nontrivial h.ringOfFunctions := by
  have : Nontrivial h.choose.pi0Ring.ring := by rw [h.choose_spec.fst]; infer_instance
  exact Coalgebra.nontrivial_withConv_dual_of_isSmooth _ _ h.choose_spec.snd.1

/-- The adic topology on `π₀ O_X` (pointwise convergence on `π₀C`, `π₀R` discrete) makes it a
topological ring.
Catalogue: ht-not-ring-of-functions-2. -/
theorem isTopologicalRing_ringOfFunctions (h : IsFormalHyperplane R₀ X) :
    IsTopologicalRing h.ringOfFunctions :=
  letI := h.choose.coalg.property.2
  Coalgebra.isTopologicalRing_withConv_dual _ h.choose.coalg.obj

end IsFormalHyperplane

/-- Degenerate case: over the zero algebra the base point is the only point of a pointed formal
hyperplane.
Catalogue: ht-not-pointed-formal-hyperplane-over-r. -/
theorem IsPointedFormalHyperplane.eq_point_obj_punit {X : CommAlgCat.{u} R₀.ring ⥤ Pointed.{u}}
    (h : IsPointedFormalHyperplane R₀ X) (x : X.obj (CommAlgCat.of R₀.ring PUnit.{u + 1})) :
    x = (X.obj (CommAlgCat.of R₀.ring PUnit.{u + 1})).point := by
  obtain ⟨hu⟩ := IsFormalHyperplane.nonempty_unique_obj_punit h
  exact (hu.uniq x).trans (hu.uniq _).symm

/-- Non-instance: the constant functor at the two-point set pointed at `true` is not a pointed
formal hyperplane.
Catalogue: ht-not-pointed-formal-hyperplane-over-r. -/
theorem not_isPointedFormalHyperplane_const_bool :
    ¬ IsPointedFormalHyperplane R₀
      ((Functor.const (CommAlgCat.{u} R₀.ring)).obj (Pointed.of (ULift.up.{u} true))) :=
  fun h => Bool.false_ne_true (congrArg ULift.down (h.eq_point_obj_punit (ULift.up.{u} false)))

open ComplementaryLemmas.ModuleFunctor

/-- Degenerate case: a formal group takes the zero algebra to the zero group.
Catalogue: ht-def-formal-group-4. -/
theorem IsFormalGroup.eq_zero_obj_punit
    {G : Under (openComponents R) ⥤ SimplicialObject AddCommGrpCat.{u}} (hG : IsFormalGroup R₀ G)
    (x : (discrete R₀ G).obj (CommAlgCat.of R₀.ring PUnit.{u + 1})) : x = 0 := by
  obtain ⟨hu⟩ := hG.isFormalHyperplane.nonempty_unique_obj_punit
  exact (hu.uniq x).trans
    (hu.uniq (0 : (discrete R₀ G).obj (CommAlgCat.of R₀.ring PUnit.{u + 1}))).symm

/-- Non-instance: the constant functor at `ℤ` is not a formal group.
Catalogue: ht-def-formal-group-4. -/
theorem not_isFormalGroup_const_int :
    ¬ IsFormalGroup R₀ ((Functor.const (Under (openComponents R))).obj
      ((SimplicialObject.const _).obj (AddCommGrpCat.of (ULift.{u} ℤ)))) := fun h => by
  obtain ⟨x, hx⟩ := (QuotientAddGroup.eq_zero_iff (ULift.up (1 : ℤ))).1
    (h.eq_zero_obj_punit (QuotientAddGroup.mk (ULift.up (1 : ℤ))))
  exact zero_ne_one ((congrArg ULift.down ((sub_self x).symm.trans hx)) : (0 : ℤ) = 1)

/-- The underlying formal hyperplane `Ω^∞ ∘ Ĝ` of a formal group is a formal hyperplane whose
value at the zero algebra is a point (a disjoint base point `Ĝ(S)₊` would give two).
Catalogue: ht-not-ring-of-functions. -/
theorem IsFormalGroup.nonempty_unique_underlyingHyperplane_obj_punit
    {G : Under (openComponents R) ⥤ SimplicialObject AddCommGrpCat.{u}} (hG : IsFormalGroup R₀ G) :
    Nonempty (Unique ((underlyingHyperplane R₀ G).obj (CommAlgCat.of R₀.ring PUnit.{u + 1}))) :=
  hG.isFormalHyperplane.nonempty_unique_obj_punit

/-- The ring of functions `O_Ĝ = O_X` of a formal group over `R` with `π₀R ≠ 0` is nonzero.
Catalogue: ht-not-ring-of-functions. -/
theorem IsFormalGroup.nontrivial_ringOfFunctions [Nontrivial R₀.ring]
    {G : Under (openComponents R) ⥤ SimplicialObject AddCommGrpCat.{u}} (hG : IsFormalGroup R₀ G) :
    Nontrivial hG.ringOfFunctions :=
  hG.isFormalHyperplane.nontrivial_ringOfFunctions

end EInfinityRingSpace

namespace ComplementaryLemmas.ModuleFunctor

open EInfinityRingSpace

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P} {R₀ : R.Pi0Ring}
  {G : Under (openComponents R) ⥤ SimplicialObject AddCommGrpCat.{u}}

/-- On ordinary algebras a formal group over `R` is a formal hyperplane over the ordinary ring
`π₀R`. -/
theorem isFormalHyperplane_discrete (hG : IsFormalGroup R₀ G) :
    Coalgebra.IsFormalHyperplane R₀.ring (discrete R₀ G ⋙ forget AddCommGrpCat) :=
  hG.isFormalHyperplane.toCoalgebra

/-- The formal spectrum of an adic algebra has exactly one point over the zero ring. -/
theorem nonempty_unique_formalSpectrum_zero (O : AdicEInfinityAlgebra (openComponents R)) :
    Nonempty (Unique (O.formalSpectrum.obj
      ((ordinaryAlgebras R₀).obj (CommAlgCat.of R₀.ring PUnit.{u + 1})))) := by
  have h (A : EInfinityRingSpace P) : Subsingleton (A.Hom (.ofCommRing P PUnit.{u + 1})) :=
    ⟨fun f g => hom_ext (ContinuousMap.ext fun _ => rfl)⟩
  let f (A : EInfinityRingSpace P) : A.Hom (.ofCommRing P PUnit.{u + 1}) :=
    ⟨.const _ PUnit.unit, fun _ _ => rfl, fun _ _ => rfl⟩
  refine ⟨⟨⟨⟨⟨(f _, .const _ (f _)), (h _).elim _ _, (h _).elim _ _⟩, ?_⟩⟩, ?_⟩⟩
  · have h : Subsingleton (ZerothHomotopy PUnit.{u + 1}) := Quot.Subsingleton
    exact IsLocallyConstant.of_constant _ fun _ _ => h.elim _ _
  · rintro ⟨⟨⟨g, p⟩, hp⟩, hg⟩
    exact Subtype.ext (Subtype.ext (Prod.ext ((h _).elim _ _)
      (ContinuousMap.ext fun _ => (h _).elim _ _)))

/-- The value of a formal group at the zero algebra is a contractible space: not only its group of
path components is zero, but all its homotopy groups are. -/
theorem isWeakEquivalence_formalGroup_zero (hG : IsFormalGroup R₀ G) :
    SSet.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from ((underlyingSpaces G).obj
      ((ordinaryAlgebras R₀).obj (CommAlgCat.of R₀.ring PUnit.{u + 1})))) := by
  obtain ⟨O, hO⟩ := hG.exists_functionRing
  obtain ⟨_⟩ :=
    nonempty_unique_formalSpectrum_zero (R₀ := R₀) (restrictAdic O.toAdicEInfinityAlgebra)
  exact (hO.isContractible_iff _).2 (isContractible_toSSet _)

/-- Over an ordinary ring `k`, as a discrete ring spectrum, the formal hyperplanes are those over
the ring `k`: the functors `cSpec(C)` for the smooth coalgebras `C` over `k`, such as the formal
completion of affine `n`-space at the origin. -/
theorem isFormalHyperplane_pi0Ring_iff (P : Operad.EInfinityPair.{u}) (k : Type u) [CommRing k]
    (X : CommAlgCat.{u} k ⥤ Type u) :
    EInfinityRingSpace.IsFormalHyperplane (EilenbergMacLane.pi0Ring P k) X ↔
      Coalgebra.IsFormalHyperplane k X :=
  ⟨fun h => h.toCoalgebra, fun ⟨C, hC⟩ =>
    ⟨EilenbergMacLane.flatCoalgebra P C.obj, rfl, C.property, hC⟩⟩

/-- Instance: the nilpotent points of a formal group law over `k`, such as `x + y + xy`, are a
formal hyperplane over `k`, whose points over an algebra are its nilpotent elements. -/
theorem isFormalHyperplane_nilpotentPointFunctor (P : Operad.EInfinityPair.{u}) {k : Type u}
    [CommRing k] (F : FormalGroup k) :
    EInfinityRingSpace.IsFormalHyperplane (EilenbergMacLane.pi0Ring P k)
      (F.nilpotentPointFunctor ⋙ forget AddMonCat.{u}) :=
  (isFormalHyperplane_pi0Ring_iff P k _).2 (FormalLine.isFormalHyperplane F)

/-- Instance: over every commutative ring `k` the zero functor is a formal group, of dimension zero:
its ring of functions is `k` with the discrete topology. -/
theorem exists_isFormalGroup_zeroFunctor (P : Operad.EInfinityPair.{u}) (k : Type u) [CommRing k] :
    ∃ h : IsFormalGroup (EilenbergMacLane.pi0Ring P k) (TrivialFormalGroup.zeroFunctor P k),
      Function.Bijective (algebraMap (EilenbergMacLane.pi0Ring P k).ring h.ringOfFunctions) ∧
        DiscreteTopology h.ringOfFunctions :=
  ⟨TrivialFormalGroup.isFormalGroup P k, TrivialFormalGroup.bijective_algebraMap _,
    TrivialFormalGroup.discreteTopology _⟩

end ComplementaryLemmas.ModuleFunctor

namespace ComplementaryLemmas.FormalHyperplane

section Ring

variable {k : Type u} [CommRing k] {X : CommAlgCat.{u} k ⥤ Type u}

/-- The ring of functions of a formal hyperplane `X` consists of the functions on `X`: its elements
have values in `S` at the points of `X(S)`, and every natural map `X(S) → S` is given by exactly one
element. -/
theorem exists_evaluation (h : Coalgebra.IsFormalHyperplane k X) :
    ∃ ev : X ⟶ coyoneda.obj (Opposite.op (CommAlgCat.of k h.ringOfFunctions)),
      ∀ θ : X ⟶ forget (CommAlgCat.{u} k), ∃! a : h.ringOfFunctions,
        ∀ (S : CommAlgCat.{u} k) (x : X.obj S), (ev.app S x).hom a = θ.app S x := by
  have := h.choose.obj.property.1
  have := h.choose.obj.property.2
  obtain ⟨i⟩ := h.choose_spec
  obtain ⟨E⟩ := SmoothCoalgebra.nonempty_exhaustion h.choose.property
  refine ⟨i.hom ≫ cospectrumToSpecDual k h.choose.obj.obj, fun θ => ?_⟩
  obtain ⟨f, hf, hu⟩ := E.existsUnique_functional (i.inv ≫ θ)
  refine ⟨WithConv.toConv f, fun S x => ?_, fun g hg => WithConv.ext (hu _ fun S y => ?_)⟩
  · exact (hf S (i.hom.app S x)).trans (congrArg (θ.app S) (i.hom_inv_id_app_apply S x))
  · exact (congrArg (fun y : (cospectrum k h.choose.obj.obj).obj S => TensorProduct.rid k S
      (g.ofConv.lTensor S y.val)) (i.inv_hom_id_app_apply S y)).symm.trans (hg S (i.inv.app S y))

/-- The ring of functions does not depend on the choice of a coalgebra: for every smooth coalgebra
`C` with `X ≅ cSpec(C)` it is the dual algebra of `C` with the topology of pointwise convergence. -/
theorem exists_ringOfFunctions_algEquiv (h : Coalgebra.IsFormalHyperplane k X)
    (C : SmoothCoalgCat.{u, u} k) (i : X ≅ cospectrum k C.obj.obj) :
    letI : TopologicalSpace k := ⊥
    ∃ f : h.ringOfFunctions ≃ₐ[k] WithConv (C.obj.obj →ₗ[k] k),
      Topology.IsInducing fun a => ⇑(f a).ofConv := by
  have := h.choose.obj.property.1
  have := h.choose.obj.property.2
  have := C.obj.property.1
  have := C.obj.property.2
  obtain ⟨j⟩ := h.choose_spec
  obtain ⟨F⟩ := SmoothCoalgebra.nonempty_coalgEquiv C.property h.choose.property (i.symm ≪≫ j)
  let _ : TopologicalSpace k := ⊥
  have hF : Function.LeftInverse (fun g : C.obj.obj → k => g ∘ F.symm) fun g => g ∘ F :=
    fun g => funext fun c => congrArg g (F.apply_symm_apply c)
  exact ⟨SmoothCoalgebra.dualEquiv F,
    (hF.isEmbedding (Pi.continuous_precomp _) (Pi.continuous_precomp _)).isInducing.comp ⟨rfl⟩⟩

/-- Instance: the functions on the nilpotent points of a formal group law over `k` are the power
series in one variable, with the topology of convergence of the coefficients. -/
theorem exists_ringOfFunctions_algEquiv_powerSeries (F : FormalGroup k)
    (h : Coalgebra.IsFormalHyperplane k (F.nilpotentPointFunctor ⋙ forget AddMonCat.{u})) :
    letI : TopologicalSpace k := ⊥
    ∃ f : h.ringOfFunctions ≃ₐ[k] PowerSeries k,
      Topology.IsInducing fun a n => PowerSeries.coeff n (f a) := by
  let _ : TopologicalSpace k := ⊥
  obtain ⟨i⟩ := FormalLine.nonempty_iso_cospectrum F
  obtain ⟨f, hf⟩ := exists_ringOfFunctions_algEquiv h
    ⟨dividedPowerCoalg k, FormalLine.isSmooth_dividedPowerCoalg k⟩ i
  obtain ⟨b, hΔ, hε⟩ := FormalLine.exists_basis (R := k)
  obtain ⟨g, hg⟩ := FormalLine.exists_algEquiv_powerSeries b hΔ hε
  let _ : TopologicalSpace (WithConv ((dividedPowerCoalg k).obj →ₗ[k] k)) :=
    .induced (fun f : WithConv (_ →ₗ[k] k) => ⇑f.ofConv) inferInstance
  exact ⟨f.trans g, hg.comp ((Topology.IsInducing.of_comp_iff ⟨rfl⟩).1 hf)⟩

end Ring

variable {P : Operad.EInfinityPair.{u}} {R : EInfinityRingSpace P} {R₀ : R.Pi0Ring}
  {X : CommAlgCat.{u} R₀.ring ⥤ Type u}

/-- The ring of functions of a formal hyperplane over `R` is that of the hyperplane over the
ordinary ring `π₀R`. -/
theorem exists_algEquiv_toCoalgebra (h : EInfinityRingSpace.IsFormalHyperplane R₀ X) :
    ∃ f : h.ringOfFunctions ≃ₐ[R₀.ring] h.toCoalgebra.ringOfFunctions, IsHomeomorph f := by
  have key (C : R.FlatCoalgebra) (e : C.pi0Ring = R₀) (hC : C.IsSmooth)
      (i : X ≅ e ▸ C.cospectrum) :
      letI : TopologicalSpace C.pi0Ring.ring := ⊥
      ∃ f : h.toCoalgebra.ringOfFunctions ≃+*
          WithConv (C.coalg.obj →ₗ[C.pi0Ring.ring] C.pi0Ring.ring),
        (∀ r, f (algebraMap R₀.ring _ r) = algebraMap C.pi0Ring.ring _
          ((eqToHom (congrArg EInfinityRingSpace.Pi0Ring.ring e.symm)).hom r)) ∧
            Topology.IsInducing fun a => ⇑(f a).ofConv := by
    subst e
    obtain ⟨f, hf⟩ := exists_ringOfFunctions_algEquiv h.toCoalgebra ⟨C.coalg, hC⟩ i
    exact ⟨f.toRingEquiv, f.commutes, hf⟩
  obtain ⟨f, hf, hi⟩ := key h.choose h.choose_spec.fst h.choose_spec.snd.1 h.choose_spec.snd.2.some
  let _ : TopologicalSpace h.choose.pi0Ring.ring := ⊥
  let g : h.ringOfFunctions ≃+* h.toCoalgebra.ringOfFunctions := f.symm
  have hg : Topology.IsInducing g.symm := (Topology.IsInducing.of_comp_iff ⟨rfl⟩).1 hi
  exact ⟨.ofRingEquiv (f := g) fun r => g.symm.injective ((g.symm_apply_apply _).trans (hf r).symm),
    (g.symm.toEquiv.toHomeomorphOfIsInducing hg).symm.isHomeomorph⟩

end ComplementaryLemmas.FormalHyperplane
