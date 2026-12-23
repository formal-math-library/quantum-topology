/-
The value of the level of a finite group on the bundle `x ↦ 4 x` over the three-torus.
-/
import Canon.Lemmas.ChernSimons.FiniteLevel.Cochain
import Canon.Lemmas.ChernSimons.TorusCube

/-!
# The value on the three-torus

Multiplication by four is a bundle of `(ℤ / 4) ^ 3` over the torus.  Of the six simplices of the
cube only that of the identity permutation has edges on which the group cocycle is not zero, so
the cochain of the data takes the value one quarter, modulo the integers, on its classifying maps.

## Main results

* `ChernSimons.FiniteLevel.torus`: the bundle.
* `ChernSimons.FiniteLevel.cochain_sweepCycle`: the value on the cube.
-/

open Bundle MulOpposite CategoryTheory Simplicial AlgebraicTopology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace ChernSimons.FiniteLevel

attribute [local instance] charts lieGroup

/-- The translation of the torus by an element of the group. -/
def shift (g : Gauge) : FlatTorus 3 :=
  show UnitAddTorus (Fin 3) from fun i => ZMod.toAddCircle (Multiplicative.toAdd g i)

theorem shift_mul (g h : Gauge) : shift (g * h) = shift g + shift h :=
  funext fun _ => map_add (ZMod.toAddCircle (N := 4)) _ _

theorem shift_one : shift 1 = 0 := funext fun _ => map_zero (ZMod.toAddCircle (N := 4))

theorem shift_injective : Function.Injective shift := fun _ _ e =>
  Multiplicative.toAdd.injective (funext fun i => ZMod.toAddCircle_injective 4 (congrFun e i))

theorem shift_mk (n : Fin 3 → ℤ) :
    shift (Multiplicative.ofAdd fun i => (n i : ZMod 4)) =
      FlatTorus.proj (WithLp.toLp 2 fun i => (n i : ℝ) / 4) :=
  funext fun i => by
    show ZMod.toAddCircle ((n i : ZMod 4)) = _
    rw [ZMod.toAddCircle_intCast]
    rfl

/-- The total space of the bundle over the torus, the torus itself. -/
def TorusTotal : Type := FlatTorus 3

/-- A point of the torus as a point of the total space. -/
def TorusTotal.of : FlatTorus 3 → TorusTotal := id

/-- A point of the total space as a point of the torus. -/
def TorusTotal.point : TorusTotal → FlatTorus 3 := id

instance : TopologicalSpace TorusTotal := inferInstanceAs (TopologicalSpace (FlatTorus 3))

instance : T2Space TorusTotal := inferInstanceAs (T2Space (FlatTorus 3))

instance : CompactSpace TorusTotal := inferInstanceAs (CompactSpace (FlatTorus 3))

instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) TorusTotal :=
  inferInstanceAs (ChartedSpace _ (FlatTorus 3))

instance : IsManifold (𝓡 3) ∞ TorusTotal := inferInstanceAs (IsManifold (𝓡 3) ∞ (FlatTorus 3))

instance : MulAction Gaugeᵐᵒᵖ TorusTotal where
  smul g x := .of (shift g.unop + x.point)
  one_smul x := by
    show TorusTotal.of (shift 1 + x.point) = x
    rw [shift_one, zero_add]
    rfl
  mul_smul g h x := by
    show TorusTotal.of (shift (h.unop * g.unop) + x.point) =
      TorusTotal.of (shift g.unop + (shift h.unop + x.point))
    rw [shift_mul, add_assoc, add_left_comm]

theorem contMDiff_shift (g : Gaugeᵐᵒᵖ) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ fun x : TorusTotal => g • x := by
  have key : ContMDiff (𝓡 3) (𝓡 3) ∞ fun x : FlatTorus 3 => shift g.unop + x := fun x => by
    obtain ⟨v, rfl⟩ := FlatTorus.proj_surjective x
    obtain ⟨w, hw⟩ := FlatTorus.proj_surjective (shift g.unop)
    have hp := FlatTorus.isLocalDiffeomorph_proj (d := 3) ∞ v
    have hadd : ContMDiff (𝓡 3) (𝓡 3) ∞ fun u : EuclideanSpace ℝ (Fin 3) => w + u :=
      (contDiff_const.add contDiff_id).contMDiff
    have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hp.localInverse (FlatTorus.proj v) :=
      hp.localInverse_isLocalDiffeomorphAt
    have h := ((FlatTorus.isLocalDiffeomorph_proj (d := 3) ∞).contMDiff.comp
      hadd).contMDiffAt.comp (FlatTorus.proj v) h1.contMDiffAt
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hp.localInverse_open_source.mem_nhds hp.localInverse_mem_source] with y hy
    show shift g.unop + y = FlatTorus.proj (w + hp.localInverse y)
    rw [FlatTorus.proj_add, hw]
    exact congrArg (fun z : FlatTorus 3 => shift g.unop + z) (hp.localInverse_right_inv hy).symm
  exact key

instance : ContinuousConstSMul Gaugeᵐᵒᵖ TorusTotal := ⟨fun g => (contMDiff_shift g).continuous⟩

/-- Multiplication by four. -/
def quad (x : TorusTotal) : FlatTorus 3 := (4 : ℕ) • x.point

theorem proj_four_smul {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    FlatTorus.proj ((4 : ℝ) • v) = (4 : ℕ) • FlatTorus.proj v := by
  rw [← FlatTorus.projHom_apply, ← FlatTorus.projHom_apply, ← map_nsmul]
  congr 1
  module

theorem quad_proj (v : EuclideanSpace ℝ (Fin 3)) :
    quad (.of (FlatTorus.proj v)) = FlatTorus.proj ((4 : ℝ) • v) :=
  (proj_four_smul v).symm

theorem quad_shift (g : Gaugeᵐᵒᵖ) (x : TorusTotal) : quad (g • x) = quad x := by
  show (4 : ℕ) • (shift g.unop + x.point) = (4 : ℕ) • x.point
  rw [smul_add, add_eq_right]
  exact funext fun i => (map_nsmul (ZMod.toAddCircle (N := 4)) 4 _).symm.trans (by
    rw [show (4 : ℕ) • (Multiplicative.toAdd g.unop i : ZMod 4) = 0 from by
      rw [nsmul_eq_mul]; exact mul_eq_zero_of_left (by decide) _, map_zero]
    rfl)

theorem quad_surjective : Function.Surjective quad := fun q => by
  obtain ⟨v, rfl⟩ := FlatTorus.proj_surjective q
  exact ⟨.of (FlatTorus.proj ((1 / 4 : ℝ) • v)), by rw [quad_proj]; congr 1; module⟩

theorem continuous_quad : Continuous quad :=
  (continuous_nsmul 4 : Continuous fun x : FlatTorus 3 => (4 : ℕ) • x)

theorem quad_eq_quad_iff {x y : TorusTotal} :
    quad x = quad y ↔ x ∈ MulAction.orbit Gaugeᵐᵒᵖ y := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨v, hv⟩ := FlatTorus.proj_surjective (x.point)
    obtain ⟨w, hw⟩ := FlatTorus.proj_surjective (y.point)
    change quad (.of x.point) = quad (.of y.point) at h
    rw [← hv, ← hw, quad_proj, quad_proj] at h
    replace h := FlatTorus.proj_eq_proj_iff.1 h.symm
    choose n hn using h
    refine ⟨op (Multiplicative.ofAdd fun i => (n i : ZMod 4)), ?_⟩
    show TorusTotal.of (shift _ + y.point) = TorusTotal.of x.point
    rw [unop_op, shift_mk, ← hw, ← hv, ← FlatTorus.proj_add]
    congr 2
    ext i
    have := hn i
    simp at this ⊢
    linarith
  · rintro ⟨g, rfl⟩
    exact quad_shift g y

theorem isQuotientCoveringMap_quad : IsQuotientCoveringMap quad Gaugeᵐᵒᵖ :=
  .of_free_finite
    (continuous_quad.isClosedMap.isQuotientMap continuous_quad quad_surjective)
    quad_eq_quad_iff fun g x h => unop_injective (shift_injective (by
      have h' : shift g.unop + x.point = x.point := h
      show shift g.unop = shift 1
      rw [shift_one]
      exact add_eq_right.1 h'))

/-- The bundle `x ↦ 4 x` over the torus. -/
abbrev torus : PrincipalBundle.{0} Gauge (FlatTorus 3) :=
  PrincipalBundle.ofCovering
    { TotalSpace := TorusTotal
      proj := quad
      isQuotientCoveringMap := isQuotientCoveringMap_quad }

instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) torus.E :=
  inferInstanceAs (ChartedSpace _ TorusTotal)

instance : IsManifold (𝓡 3) ∞ torus.E := inferInstanceAs (IsManifold (𝓡 3) ∞ TorusTotal)

/-- Multiplication by four is a local diffeomorphism of the torus. -/
theorem isLocalDiffeomorph_fourfold (d : ℕ) :
    IsLocalDiffeomorph (𝓡 d) (𝓡 d) ∞ fun x : FlatTorus d => (4 : ℕ) • x := fun x => by
  obtain ⟨v, rfl⟩ := FlatTorus.proj_surjective x
  have hp := FlatTorus.isLocalDiffeomorph_proj (d := d) ∞ v
  let scale : EuclideanSpace ℝ (Fin d) ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := EuclideanSpace ℝ (Fin d))
      (Units.mk0 (4 : ℝ) four_ne_zero)).toDiffeomorph
  have h1 : IsLocalDiffeomorphAt (𝓡 d) (𝓡 d) ∞ hp.localInverse (FlatTorus.proj v) :=
    hp.localInverse_isLocalDiffeomorphAt
  obtain ⟨Φ, hΦ, heq⟩ := (h1.comp (𝓡 d) _ (scale.isLocalDiffeomorph _)).comp (𝓡 d) _
    (FlatTorus.isLocalDiffeomorph_proj ∞ _)
  refine ⟨{ toPartialEquiv := Φ.toPartialEquiv.restr hp.localInverse.source
            open_source := Φ.open_source.inter hp.localInverse_open_source
            open_target := Φ.toOpenPartialHomeomorph.isOpen_inter_preimage_symm
              hp.localInverse_open_source
            contMDiffOn_toFun := Φ.contMDiffOn_toFun.mono Set.inter_subset_left
            contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono Set.inter_subset_left },
    ⟨hΦ, hp.localInverse_mem_source⟩, fun y hy => ?_⟩
  show (4 : ℕ) • y = Φ y
  rw [← heq hy.1]
  show (4 : ℕ) • y = FlatTorus.proj ((4 : ℝ) • hp.localInverse y)
  rw [proj_four_smul]
  exact congrArg (fun w : FlatTorus d => (4 : ℕ) • w) (hp.localInverse_right_inv hy.2).symm

theorem isLocalDiffeomorph_quad : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ quad :=
  isLocalDiffeomorph_fourfold 3

theorem isSmooth_torus : torus.IsSmooth (𝓡 3) (𝓡 0) (𝓡 3) :=
  PrincipalBundle.isSmooth_of_isLocalDiffeomorph isLocalDiffeomorph_quad
    fun g => contMDiff_shift (op g)

theorem isConnection_torus : torus.IsConnection (𝓡 0) (𝓡 3) isSmooth_torus 0 where
  contMDiff := contMDiff_of_subsingleton
  equivariant _ _ _ := Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _
  vertical _ _ := Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _

/-- The edge values of a simplex that lifts to a simplex with vertices in one orbit. -/
theorem edgeValue_transport_of_lift {n : ℕ}
    (s : (TopCat.toSSet.obj (TopCat.of classifyingSpace)) _⦋n⦌)
    (Λ : C(stdSimplex ℝ (Fin (n + 1)), MilnorJoin.Point Gauge))
    (hΛ : ∀ b, MilnorJoin.proj Gauge (Λ b) = SingularSimplex.toMap s b)
    (e : MilnorJoin.Point Gauge) (g : Fin (n + 1) → Gauge)
    (hg : ∀ k, Λ (stdSimplex.vertex k) = (g k)⁻¹ • e) (i j : Fin (n + 1)) :
    transport.edgeValue s i j = g i * (g j)⁻¹ := by
  have hcov := MilnorJoin.isQuotientCoveringMap_proj Gauge
  set γ := SingularSimplex.vertexPath s i j
  have hbase : ∀ k, SingularSimplex.toMap s (stdSimplex.vertex k) = MilnorJoin.proj Gauge e :=
    fun k => by rw [← hΛ, hg]; exact hcov.map_smul _
  obtain ⟨m, hm⟩ : ∃ m : Gauge, e = m • (chosen (MilnorJoin.proj Gauge e) : MilnorJoin.Point Gauge) :=
    ⟨hcov.fiberEquivGroup (chosen _) ⟨e, rfl⟩,
      (hcov.fiberEquivGroup_smul_self (chosen (MilnorJoin.proj Gauge e)) (e' := ⟨e, rfl⟩)).symm⟩
  have hch : ∀ k, (chosen (SingularSimplex.toMap s (stdSimplex.vertex k)) :
      MilnorJoin.Point Gauge) = chosen (MilnorJoin.proj Gauge e) := fun k => by rw [hbase k]
  have hmem : ((g i)⁻¹ * m) • (chosen (SingularSimplex.toMap s (stdSimplex.vertex i)) :
      MilnorJoin.Point Gauge) ∈ MilnorJoin.proj Gauge ⁻¹' {SingularSimplex.toMap s (stdSimplex.vertex i)} :=
    (hcov.map_smul _).trans (chosen _).2
  have h1 := IsQuotientCoveringMap.monodromy_smul_eq_pathTransport hcov chosen γ _ hmem
  rw [hcov.isCoveringMap.monodromy_mk_eq_of_lift γ _
    (Γ := fun t => Λ (SingularSimplex.stdVertexPath i j t))
    (Λ.continuous.comp (SingularSimplex.stdVertexPath i j).continuous) (fun t => hΛ _)
    (by
      show Λ (SingularSimplex.stdVertexPath i j 0) = ((g i)⁻¹ * m) • (chosen _ : MilnorJoin.Point Gauge)
      rw [Path.source, hg, hch, mul_smul, ← hm])] at h1
  change Λ (SingularSimplex.stdVertexPath i j 1) = _ at h1
  rw [Path.target, hg, hch] at h1
  have h1' : ((g j)⁻¹ * m) • (chosen (MilnorJoin.proj Gauge e) : MilnorJoin.Point Gauge) =
      ((g i)⁻¹ * m * transport.toFun γ) • (chosen (MilnorJoin.proj Gauge e) :
        MilnorJoin.Point Gauge) := by rw [mul_smul ((g j)⁻¹) m, ← hm]; exact h1
  have h2 := MilnorJoin.smul_left_injective _ h1'
  show transport.toFun γ = _
  rw [eq_mul_inv_iff_mul_eq]
  calc transport.toFun γ * g j = g i * ((g i)⁻¹ * m * transport.toFun γ) * (m⁻¹ * g j) := by
        group
        simp [mul_comm, mul_left_comm]
    _ = g i := by rw [show (g i)⁻¹ * m * transport.toFun γ = (g j)⁻¹ * m from h2.symm]; group

/-- The element of the group at a vertex of the cube. -/
def corner (σ : Equiv.Perm (Fin 3)) (k : Fin 4) : Gauge :=
  Multiplicative.ofAdd fun i => if ((σ.symm i : Fin 3) : ℕ) < (k : ℕ) then 1 else 0

theorem shift_corner (σ : Equiv.Perm (Fin 3)) (k : Fin 4) :
    shift (corner σ k) = FlatTorus.proj ((1 / 4 : ℝ) • FlatTorus.cubeVertex σ k) := by
  have h : corner σ k = Multiplicative.ofAdd fun i =>
      ((if ((σ.symm i : Fin 3) : ℕ) < (k : ℕ) then 1 else 0 : ℤ) : ZMod 4) := by
    refine congrArg Multiplicative.ofAdd (funext fun i => ?_)
    split <;> simp
  rw [h, shift_mk]
  congr 1
  ext i
  simp only [PiLp.smul_apply, FlatTorus.cubeVertex_apply, smul_eq_mul]
  split <;> simp

theorem groupCocycle_corner (σ : Equiv.Perm (Fin 3)) :
    (Multiplicative.toAdd (groupCocycle (corner σ 0 * (corner σ 1)⁻¹)
      (corner σ 1 * (corner σ 2)⁻¹) (corner σ 2 * (corner σ 3)⁻¹))).val =
      if σ = 1 then 1 else 0 := by
  revert σ
  decide

section Value

variable {EB HB B : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {γ : C(B, classifyingSpace)} {f : FlatTorus 3 → B} (hf : ContMDiff (𝓡 3) IB ∞ f)
  {Φ : torus.E → MilnorJoin.Point Gauge} (hΦ : Continuous Φ)
  (hg : ∀ (g : Gauge) (q : torus.E), Φ (op g • q) = g⁻¹ • Φ q)
  (hγ : ∀ q : torus.E, γ (f (quad q)) = MilnorJoin.proj Gauge (Φ q))

include hΦ hg hγ in
/-- Under a classifying map of the bundle the lift has the value one on the simplex of the identity
and zero on the others. -/
theorem liftCochain_simplex (σ : Equiv.Perm (Fin 3)) :
    singularCochainMap ℤ ℤ 3 (γ.comp ⟨f, hf.continuous⟩) liftCochain
      (SingularSimplex.affineSimplex (FlatTorus.projMap 3) (FlatTorus.cubeVertex σ)) =
      if σ = 1 then 1 else 0 := by
  let pt : stdSimplex ℝ (Fin 4) → torus.E := fun b =>
    TorusTotal.of (FlatTorus.proj ((1 / 4 : ℝ) • SingularSimplex.affine (FlatTorus.cubeVertex σ) b))
  have hpt : Continuous pt :=
    FlatTorus.continuous_proj.comp
      ((continuous_const_smul _).comp (SingularSimplex.affine _).continuous)
  have hedge := fun i j => edgeValue_transport_of_lift
    ((TopCat.toSSet.map (TopCat.ofHom (γ.comp ⟨f, hf.continuous⟩))).app (Opposite.op ⦋3⦌)
      (SingularSimplex.affineSimplex (FlatTorus.projMap 3) (FlatTorus.cubeVertex σ)))
    ⟨fun b => Φ (pt b), hΦ.comp hpt⟩
    (fun b => by
      show MilnorJoin.proj Gauge (Φ (pt b)) = _
      rw [← hγ, SingularSimplex.toMap_map, SingularSimplex.affineSimplex,
        SingularSimplex.toMap_ofMap]
      refine congrArg (fun q => γ (f q)) ((quad_proj _).trans ?_)
      rw [smul_smul, show (4 : ℝ) * (1 / 4) = 1 by norm_num, one_smul]
      rfl)
    (Φ (TorusTotal.of 0 : torus.E)) (corner σ) (fun k => by
      refine (congrArg Φ ?_).trans (hg (corner σ k) (TorusTotal.of 0))
      show TorusTotal.of (FlatTorus.proj _) = TorusTotal.of (shift (corner σ k) + 0)
      rw [add_zero, shift_corner, SingularSimplex.affine_apply,
        Finset.sum_eq_single k (fun l _ hl => by simp [stdSimplex.vertex, hl]) (by simp)]
      simp [stdSimplex.vertex]) i j
  show ((Multiplicative.toAdd (Additive.toMul (transport.cochain₃ groupCocycle _))).val : ℤ) = _
  rw [PathTransport.cochain₃_apply, toMul_ofMul, hedge, hedge, hedge, groupCocycle_corner]
  split <;> simp

include hΦ hg hγ in
/-- On the cube the lift has the value one. -/
theorem pullChain_sweepCycle :
    pullChain γ liftCochain (pushChain hf 3 ThreeLattice.sweepCycle) = 1 := by
  have key : ∀ C : SmoothSimplex (𝓡 3) (FlatTorus 3) 3 →₀ ℤ,
      pullChain γ liftCochain (pushChain hf 3 C) =
        Finsupp.linearCombination ℤ
          (singularCochainMap ℤ ℤ 3 (γ.comp ⟨f, hf.continuous⟩) liftCochain)
          (toSingularChain 3 C) := fun C => by
    simp only [pullChain, pushChain, toSingularChain, Finsupp.lmapDomain_apply,
      Finsupp.linearCombination_mapDomain]
    rfl
  rw [key, ThreeLattice.toSingularChain_sweepCycle, FlatTorus.cubeCycle, map_sum]
  simp [affineChain, liftCochain_simplex hf hΦ hg hγ, Finset.sum_ite_eq']

/-- On the cube the cochain of the data has the value one quarter. -/
theorem cochain_sweepCycle {F : torus.E → bundle.E}
    (hF : F ∈ PrincipalBundle.connectionMaps (I := 𝓡 0) (IP := 𝓘(ℝ, Slots)) (IQ := 𝓡 3)
      (P := bundle) (Q := torus) 0 0)
    {f : FlatTorus 3 → Base} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, Slots) ∞ f)
    (hfF : ∀ q : torus.E, f (quad q) = proj (F q)) :
    data.cochain (pushChain hf 3 ThreeLattice.sweepCycle) = 1 / 4 := by
  obtain ⟨-, -, φ, hφ, hφp⟩ := exists_classifying.choose_spec
  show (pullChain classifying liftCochain (pushChain hf 3 _) : ℝ) / 4 = _
  rw [pullChain_sweepCycle hf (φ.continuous.comp hF.1.continuous) (fun g q => ?_) fun q =>
    (congrArg classifying (hfF q)).trans (hφp _).symm, Int.cast_one]
  have h := hφ g⁻¹ (F q)
  change φ (op (g⁻¹)⁻¹ • F q) = _ at h
  rw [inv_inv, ← hF.2.1] at h
  exact h

end Value

end ChernSimons.FiniteLevel

end
