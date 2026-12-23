import Canon.Geometry.Manifold.RiemannSurface.Moduli
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Algebra.Module.ZLattice.Basic
import Canon.Models.RiemannSphereOnePoint
import Canon.Geometry.Manifold.RiemannSurface.Bordered.DBrane.Sanity
import Canon.Lemmas.Complex.AnnulusRigidity
import Canon.Lemmas.Complex.AnnulusRotation
import Canon.Lemmas.Complex.DiscAutomorphism
import Canon.Lemmas.Complex.DiscMoebiusValues
import Canon.Lemmas.FurtherTheory.SurfaceGenusUnique
import Canon.Lemmas.RiemannSurface.HoleInterior
import Canon.Lemmas.RiemannSurface.InverseHolomorphic
import Canon.Lemmas.RiemannSurface.SphereDiscMoebius
import Canon.Lemmas.RiemannSurface.SphereRotation
import Canon.Lemmas.RiemannSurface.SphereUnitDisc
import Mathlib.Logic.Equiv.Bool
import Mathlib.Topology.Separation.Connected

open Set Topology Filter TopologicalSpace Complex
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y]

/-- Multiplication by `a`, as a real-linear endomorphism of every tangent space `T_z ℂ = ℂ`. -/
def mulField (a : ℂ) : ∀ z : ℂ, TangentSpace 𝓘(ℝ, ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) z :=
  fun _ => ContinuousLinearMap.mul ℝ ℂ a

/-- `J = i·` on `ℂ` is an integrable almost complex structure (the reused notion at `E = ℂ`): the
identity chart of the maximal atlas is a holomorphic coordinate for it. -/
theorem isIntegrableAlmostComplexStructure_mulField_I :
    IsIntegrableAlmostComplexStructure (E := ℂ) (M := ℂ) (mulField I) where
  comp_self _ := ContinuousLinearMap.ext fun (v : ℂ) =>
    show I * (I * v) = -v by rw [← mul_assoc, I_mul_I, neg_one_mul]
  contMDiff x₀ := by
    rw [Bundle.contMDiffAt_section, contMDiffAt_iff_contDiffAt]
    refine (contDiffAt_const (c := ContinuousLinearMap.mul ℝ ℂ I)).congr_of_eventuallyEq
      (Eventually.of_forall fun x => ?_)
    ext v
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      TangentBundle.continuousLinearMapAt_model_space, TangentBundle.symmL_model_space, mulField]
    rfl
  exists_chart x := by
    refine ⟨chartAt ℂ x, IsManifold.chart_mem_maximalAtlas x, mem_chart_source ℂ x, ?_⟩
    intro y _ v
    have hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ x) y = ContinuousLinearMap.id ℝ ℂ := by
      simp only [chartAt_self_eq]
      exact mfderiv_id
    simp only [hd]
    rfl

/-- Sign convention of the reused chart condition: the identity chart does not put the conjugate
structure `J = −i·` in standard form (`dφ ∘ J = i · dφ` fails at `φ = id`). -/
theorem not_standardForm_chartAt_mulField_neg_I :
    ¬ ∀ y ∈ (chartAt ℂ (0 : ℂ)).source, ∀ v : TangentSpace 𝓘(ℝ, ℂ) y,
      (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (0 : ℂ)) y (mulField (-I) y v)) =
        I • (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (0 : ℂ)) y v) := by
  intro h
  have := h 0 (mem_chart_source ℂ 0) (1 : ℂ)
  have hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (0 : ℂ)) 0 = ContinuousLinearMap.id ℝ ℂ := by
    simp only [chartAt_self_eq]
    exact mfderiv_id
  rw [hd] at this
  have h' : -I * 1 = I * (1 : ℂ) := this
  norm_num [Complex.ext_iff] at h'

namespace BoundaryCoordinates

variable {n m : ℕ}

/-- The boundary parametrisation has coordinate `w = 1 / z = ζ⁻¹`, i.e. `z = ζ`. -/
theorem coord_boundaryParam (c : BoundaryCoordinates X n) (i : Fin n) (ζ : Circle) :
    c.coord i (c.boundaryParam i ζ) = (ζ : ℂ)⁻¹ :=
  (c.coord i).right_inv (c.closedBall_subset i (by simp [Circle.norm_coe]))

/-- Each boundary circle lies in the surface `Σ_p`. -/
theorem boundaryParam_mem_surface (c : BoundaryCoordinates X n) (i : Fin n) (ζ : Circle) :
    c.boundaryParam i ζ ∈ c.surface := by
  intro j hj
  obtain ⟨w, hw, hwe⟩ := hj
  have hζ : (ζ : ℂ)⁻¹ ∈ Metric.closedBall (0 : ℂ) 1 := by simp [Circle.norm_coe]
  by_cases hij : i = j
  · subst hij
    have h1 := (c.coord i).right_inv (c.closedBall_subset i (Metric.ball_subset_closedBall hw))
    rw [hwe, coord_boundaryParam] at h1
    rw [← h1] at hw
    simp [Circle.norm_coe] at hw
  · exact (c.pairwise_disjoint hij).ne_of_mem ⟨_, hζ, rfl⟩
      ⟨w, Metric.ball_subset_closedBall hw, rfl⟩ hwe.symm

/-- With no holes, `Σ_p` is the whole surface. -/
theorem surface_of_zero (c : BoundaryCoordinates X 0) : c.surface = univ :=
  eq_univ_of_forall fun _ i => i.elim0

end BoundaryCoordinates

/-- The identity biholomorphism. -/
def biholomorphRefl (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] :
    RiemannSurface.Biholomorph X X :=
  { Equiv.refl X with
    mdifferentiable_toFun := mdifferentiable_id, mdifferentiable_invFun := mdifferentiable_id }

/-- The inverse of a biholomorphism. -/
def biholomorphSymm [RiemannSurface X] [RiemannSurface Y] (e : RiemannSurface.Biholomorph X Y) :
    RiemannSurface.Biholomorph Y X :=
  { e.toEquiv.symm with
    mdifferentiable_toFun := e.mdifferentiable_invFun,
    mdifferentiable_invFun := e.mdifferentiable_toFun }

/-- The composite of two biholomorphisms. -/
def biholomorphTrans {Z : Type*} [TopologicalSpace Z] [ChartedSpace ℂ Z] [RiemannSurface X]
    [RiemannSurface Y] [RiemannSurface Z]
    (e : RiemannSurface.Biholomorph X Y) (e' : RiemannSurface.Biholomorph Y Z) :
    RiemannSurface.Biholomorph X Z :=
  { e.toEquiv.trans e'.toEquiv with
    mdifferentiable_toFun := e'.mdifferentiable_toFun.comp e.mdifferentiable_toFun,
    mdifferentiable_invFun := e.mdifferentiable_invFun.comp e'.mdifferentiable_invFun }

/-- Two genus-`g` Riemann surfaces are the same point of the moduli space iff they are
biholomorphic: the quotient identifies nothing more. -/
theorem RiemannSurface.ModuliSpace.mk_eq_mk_iff {g : ℕ} (X Y : GenusRiemannSurface g) :
    RiemannSurface.ModuliSpace.mk X = RiemannSurface.ModuliSpace.mk Y ↔
      Nonempty (RiemannSurface.Biholomorph X.carrier Y.carrier) := by
  refine ⟨fun h => ?_, fun ⟨e⟩ => Quot.sound ⟨e⟩⟩
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel _ _ h => exact h
  | refl X => exact ⟨biholomorphRefl X.carrier⟩
  | symm _ _ _ ih => exact ⟨biholomorphSymm ih.some⟩
  | trans _ _ _ _ _ ih ih' => exact ⟨biholomorphTrans ih.some ih'.some⟩

/-- A bordered surface (polygon model minus open discs) is nonempty: it contains the boundary
circle of a hole, or is the whole closed surface when there is none. -/
theorem nonempty_borderedSurfaceCarrier (B : Canon.Skein.BorderedSurface) :
    Nonempty B.Carrier := by
  by_cases h : B.holes = 0
  · exact ⟨⟨(Quotient.mk _ ⟨0, by simp⟩ : Canon.Skein.ClosedSurface B.genus),
      fun i => absurd i.2 (by omega)⟩⟩
  · let i₀ : Fin B.holes := ⟨0, Nat.pos_of_ne_zero h⟩
    let one : Canon.Skein.Disc := ⟨1, by simp⟩
    refine ⟨⟨B.hole i₀ one, fun j z hz he => ?_⟩⟩
    by_cases hj : j = i₀
    · subst hj
      have := (B.isEmbedding_hole i₀).injective he
      rw [this] at hz
      simp [one] at hz
    · exact Set.disjoint_left.mp (B.pairwise_disjoint_hole hj) ⟨z, rfl⟩ ⟨one, he.symm⟩

/-- A genus-`g` Riemann surface is nonempty (the genus condition excludes the empty surface). -/
theorem GenusRiemannSurface.nonempty_carrier {g : ℕ} (X : GenusRiemannSurface g) :
    Nonempty X.carrier := by
  obtain ⟨B, -, ⟨e⟩⟩ := X.hasGenus
  obtain ⟨x⟩ := nonempty_borderedSurfaceCarrier B
  exact ⟨e.symm x⟩

namespace GenusRiemannSurface

/-- The carrier of a genus-`g` Riemann surface has genus `g`, and no other: genera are unique. -/
theorem genus_carrier {g : ℕ} (X : GenusRiemannSurface g) : Surface.genus X.carrier = g :=
  FurtherTheory.SurfaceGenus.genus_eq X.hasGenus

/-- A genus-`g` Riemann surface is compact, so the plane is none. -/
theorem compactSpace_carrier {g : ℕ} (X : GenusRiemannSurface g) : CompactSpace X.carrier := by
  obtain ⟨B, -, ⟨e⟩⟩ := X.hasGenus
  have := FurtherTheory.SurfaceGenus.compactSpace_carrier B
  exact e.symm.compactSpace

end GenusRiemannSurface

/-- Equivalent coordinate coverings of the model surface define the same point of `M_g`. -/
theorem ComplexStructure.Moduli.mk_eq_of_equivalent {g : ℕ}
    (A B : HolomorphicAtlas (Canon.Skein.ClosedSurface g)) (h : A.Equivalent B) :
    (Quot.mk _ A : ComplexStructure.Moduli g) = Quot.mk _ B := by
  refine Quot.sound ⟨Homeomorph.refl _, ?_⟩
  have : ((Homeomorph.refl _).toOpenPartialHomeomorph.trans ·) '' B.charts = B.charts := by simp
  rw [this]
  exact h

/-- Complex conjugation, as a homeomorphism of `ℂ`. -/
@[simps]
def conjHomeomorph : ℂ ≃ₜ ℂ where
  toFun := conj
  invFun := conj
  left_inv := Complex.conj_conj
  right_inv := Complex.conj_conj
  continuous_toFun := Complex.continuous_conj
  continuous_invFun := Complex.continuous_conj

theorem isHolomorphicCompatible_of_eqOn {e e' : OpenPartialHomeomorph ℂ ℂ}
    (h : ∀ w ∈ (e'.symm.trans e).source, (e'.symm.trans e) w = w) :
    e.IsHolomorphicCompatible e' := by
  refine ⟨differentiableOn_id.congr h, fun w hw => ?_⟩
  have hev : (e'.symm.trans e) =ᶠ[𝓝 w] id :=
    Filter.eventuallyEq_of_mem ((e'.symm.trans e).open_source.mem_nhds hw) h
  rw [hev.deriv_eq, deriv_id]
  exact one_ne_zero

theorem isHolomorphicCompatible_self (e : OpenPartialHomeomorph ℂ ℂ) :
    e.IsHolomorphicCompatible e :=
  isHolomorphicCompatible_of_eqOn fun _ hw => e.right_inv hw.1

theorem isHolomorphicCompatible_of_id {e e' : OpenPartialHomeomorph ℂ ℂ} (he : ∀ z, e z = z)
    (he' : ∀ z, e'.symm z = z) : e.IsHolomorphicCompatible e' :=
  isHolomorphicCompatible_of_eqOn fun w _ => by simp [he, he']

/-- The identity coordinate covering of `ℂ`. -/
def idAtlas : HolomorphicAtlas ℂ :=
  ⟨{OpenPartialHomeomorph.refl ℂ}, fun x => ⟨_, mem_singleton _, by simp⟩, by
    rintro e he e' he'
    rw [mem_singleton_iff] at he he'
    subst he he'
    exact isHolomorphicCompatible_self _⟩

/-- The conjugate coordinate covering `{z̄}` of `ℂ`. -/
def conjAtlas : HolomorphicAtlas ℂ :=
  ⟨{conjHomeomorph.toOpenPartialHomeomorph}, fun x => ⟨_, mem_singleton _, by simp⟩, by
    rintro e he e' he'
    rw [mem_singleton_iff] at he he'
    subst he he'
    exact isHolomorphicCompatible_self _⟩

/-- `ℂ` and its conjugate `ℂ̄` are identified by the moduli relation (by `z ↦ z̄`), though their
coverings are not equivalent. -/
theorem isPullback_idAtlas_conjAtlas : idAtlas.IsPullback conjAtlas := by
  refine ⟨conjHomeomorph, fun x => ⟨_, Or.inl (mem_singleton _), by simp⟩, ?_⟩
  have key : ∀ e ∈ idAtlas.charts ∪
      (conjHomeomorph.toOpenPartialHomeomorph.trans ·) '' conjAtlas.charts,
      (∀ z, e z = z) ∧ ∀ z, e.symm z = z := by
    rintro e (he | ⟨e, he, rfl⟩)
    · rw [show idAtlas.charts = {OpenPartialHomeomorph.refl ℂ} from rfl, mem_singleton_iff] at he
      subst he
      simp
    · rw [show conjAtlas.charts = {conjHomeomorph.toOpenPartialHomeomorph} from rfl,
        mem_singleton_iff] at he
      subst he
      constructor <;> intro z <;> simp
  exact fun e he e' he' => isHolomorphicCompatible_of_id (key e he).1 (key e' he').2

/-- Complex conjugation is not complex-differentiable at `0`. -/
theorem not_differentiableAt_conj_zero : ¬ DifferentiableAt ℂ (fun z : ℂ => conj z) 0 := by
  intro h
  set L := fderiv ℂ (fun z : ℂ => conj z) 0
  have h2 : HasFDerivAt (fun z : ℂ => conj z) (Complex.conjCLE : ℂ →L[ℝ] ℂ) 0 :=
    Complex.conjCLE.hasFDerivAt
  have h3 := (h.hasFDerivAt.restrictScalars ℝ).unique h2
  have hI : L I = conj I := congrArg (fun M : ℂ →L[ℝ] ℂ => M I) h3
  have h1 : L 1 = conj 1 := congrArg (fun M : ℂ →L[ℝ] ℂ => M 1) h3
  rw [Complex.conj_I] at hI
  rw [map_one (starRingEnd ℂ)] at h1
  have hL := L.map_smul I 1
  rw [smul_eq_mul, smul_eq_mul, mul_one] at hL
  rw [hI, h1, mul_one] at hL
  norm_num [Complex.ext_iff] at hL

/-- The conjugate covering is not equivalent to the identity covering. -/
theorem not_equivalent_idAtlas_conjAtlas : ¬ idAtlas.Equivalent conjAtlas := by
  rintro ⟨-, h⟩
  have := (h (OpenPartialHomeomorph.refl ℂ) (Or.inl (mem_singleton _))
    conjHomeomorph.toOpenPartialHomeomorph (Or.inr (mem_singleton _))).1
  have hd := this.differentiableAt (x := 0) (by simp)
  have hf : ⇑(conjHomeomorph.toOpenPartialHomeomorph.symm.trans (OpenPartialHomeomorph.refl ℂ)) =
      fun z => conj z := by
    funext z
    simp
  rw [hf] at hd
  exact not_differentiableAt_conj_zero hd

/-- The coordinate covering of `ℂ` by one chart onto the unit disc. -/
def ballAtlas : HolomorphicAtlas ℂ :=
  ⟨{OpenPartialHomeomorph.univUnitBall}, fun _ => ⟨_, mem_singleton _, trivial⟩, by
    rintro e he e' he'
    rw [mem_singleton_iff] at he he'
    subst he he'
    exact isHolomorphicCompatible_self _⟩

/-- The plane and the disc are not identified in `M`: no homeomorphism of `ℂ` pulls the disc
structure back to the standard one (a bounded injective entire function would exist). -/
theorem not_isPullback_idAtlas_ballAtlas : ¬ idAtlas.IsPullback ballAtlas := by
  rintro ⟨f, -, h⟩
  have hc' := (h (f.toOpenPartialHomeomorph.trans OpenPartialHomeomorph.univUnitBall)
    (Or.inr ⟨_, mem_singleton _, rfl⟩) (OpenPartialHomeomorph.refl ℂ)
    (Or.inl (mem_singleton _))).1
  have hsrc : ((OpenPartialHomeomorph.refl ℂ).symm.trans
      (f.toOpenPartialHomeomorph.trans OpenPartialHomeomorph.univUnitBall)).source = univ := by
    simp [OpenPartialHomeomorph.univUnitBall_source]
  rw [hsrc] at hc'
  have hd : Differentiable ℂ (fun z => OpenPartialHomeomorph.univUnitBall (f z)) := by
    intro z
    have := (hc' z trivial).differentiableAt (by simp)
    simp only [OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.refl_symm,
      OpenPartialHomeomorph.refl_apply, Homeomorph.toOpenPartialHomeomorph_apply] at this
    exact this
  have hb : Bornology.IsBounded (range fun z => OpenPartialHomeomorph.univUnitBall (f z)) := by
    refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset ?_
    rintro _ ⟨z, rfl⟩
    rw [← OpenPartialHomeomorph.univUnitBall_target]
    exact OpenPartialHomeomorph.univUnitBall.map_source
      (by simp [OpenPartialHomeomorph.univUnitBall_source])
  have he := hd.apply_eq_apply_of_bounded hb (f.symm 0) (f.symm 1)
  simp only [Homeomorph.apply_symm_apply] at he
  have := OpenPartialHomeomorph.univUnitBall.injOn
    (by simp [OpenPartialHomeomorph.univUnitBall_source])
    (by simp [OpenPartialHomeomorph.univUnitBall_source]) he
  exact zero_ne_one this

/-- A curve without nodes is not on the compactification divisor. -/
theorem StableNodalCurve.mk_not_mem_compactificationDivisor {g n : ℕ} (C : StableNodalCurve g n)
    (h : C.nodes = 0) : Quot.mk _ C ∉ StableNodalCurve.compactificationDivisor g n := by
  rintro ⟨D, hD, hpos⟩
  let N : StableNodalCurve.Moduli g n → ℕ := Quot.lift StableNodalCurve.nodes fun C D hCD => by
    obtain ⟨_, σ, _⟩ := hCD
    simpa using Fintype.card_congr σ
  have : D.nodes = C.nodes := congrArg N hD
  omega

/-- The two branches of a node are distinct points. -/
theorem StableNodalCurve.node_fst_ne_snd {g n : ℕ} (C : StableNodalCurve g n)
    (k : Fin C.nodes) : (C.node k).1 ≠ (C.node k).2 := by
  intro h
  have := C.injective_branch (a₁ := (k, false)) (a₂ := (k, true)) (by simp [h])
  simp at this

/-- A marked point is never a branch of a node. -/
theorem StableNodalCurve.mark_ne_node_fst {g n : ℕ} (C : StableNodalCurve g n) (i : Fin n)
    (k : Fin C.nodes) : C.mark i ≠ (C.node k).1 := by
  simpa using C.mark_ne_branch i (k, false)

section Marks

/-- A curve of `M̄_{g,n}` has `n` marked points: no two of the marks are at one point. -/
theorem StableNodalCurve.ncard_range_mark {g n : ℕ} (C : StableNodalCurve g n) :
    (range C.mark).ncard = n := by
  rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective C.injective_mark, Nat.card_fin]

end Marks

/-- The number of nodes is an invariant of the point of `M̄_{g,n}`. -/
theorem StableNodalCurve.Moduli.nodes_eq_of_mk_eq {g n : ℕ} {C D : StableNodalCurve g n}
    (h : StableNodalCurve.Moduli.mk C = StableNodalCurve.Moduli.mk D) : C.nodes = D.nodes := by
  let N : StableNodalCurve.Moduli g n → ℕ := Quot.lift StableNodalCurve.nodes fun C D hCD => by
    obtain ⟨_, σ, _⟩ := hCD
    simpa using Fintype.card_congr σ
  exact congrArg N h

section Relabelling

/-- The order of the nodes and of the two branches of each is no part of a point of `M̄_{g,n}`:
two curves on one normalisation with the same marks whose node pairs differ by a renumbering `σ`
and by interchanges of branches have the same class. -/
theorem StableNodalCurve.Moduli.mk_eq_of_relabel {g n : ℕ} (C : StableNodalCurve g n)
    (σ : Equiv.Perm (Fin C.nodes)) (node : Fin C.nodes → C.carrier × C.carrier)
    (hnode : ∀ k, node (σ k) = C.node k ∨ node (σ k) = (C.node k).swap)
    (hbr : Function.Injective fun p : Fin C.nodes × Bool =>
      if p.2 then (node p.1).2 else (node p.1).1)
    (hmark : ∀ i (p : Fin C.nodes × Bool),
      C.mark i ≠ if p.2 then (node p.1).2 else (node p.1).1)
    (hconn : ConnectedSpace (Quot fun x y => ∃ k, node k = (x, y)))
    (hstable : ∀ x, Surface.genus (connectedComponent x) ≤ 1 → 3 - 2 * Surface.genus
      (connectedComponent x) ≤ Nat.card {i // C.mark i ∈ connectedComponent x} +
        Nat.card {p : Fin C.nodes × Bool // (if p.2 then (node p.1).2 else (node p.1).1) ∈
          connectedComponent x}) :
    StableNodalCurve.Moduli.mk C = StableNodalCurve.Moduli.mk
      { C with
        node := node
        injective_branch := hbr
        mark_ne_branch := hmark
        connected := hconn
        stable := hstable } :=
  Quot.sound ⟨{ Equiv.refl C.carrier with
      mdifferentiable_toFun := mdifferentiable_id
      mdifferentiable_invFun := mdifferentiable_id }, σ, hnode, fun _ => rfl⟩

/-- A point of `M̄_{g,n}` is on the compactification divisor exactly when each of its curves has a
node, whatever the order in which the nodes are listed. -/
theorem StableNodalCurve.mk_mem_compactificationDivisor_iff {g n : ℕ} (C : StableNodalCurve g n) :
    StableNodalCurve.Moduli.mk C ∈ StableNodalCurve.compactificationDivisor g n ↔ 0 < C.nodes :=
  ⟨fun ⟨_, hD, hpos⟩ => StableNodalCurve.Moduli.nodes_eq_of_mk_eq hD ▸ hpos,
    fun h => ⟨C, rfl, h⟩⟩

end Relabelling

/-- The genus of a surface is a homeomorphism invariant. -/
theorem surface_genus_congr {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']
    (e : S ≃ₜ S') : Surface.genus S = Surface.genus S' := by
  unfold Surface.genus Surface.HasGenus
  congr 1
  ext g
  exact ⟨fun ⟨B, hB, ⟨f⟩⟩ => ⟨B, hB, ⟨e.symm.trans f⟩⟩, fun ⟨B, hB, ⟨f⟩⟩ => ⟨B, hB, ⟨e.trans f⟩⟩⟩

/-- There is no stable curve with `2 g − 2 + n ≤ 0`: each component has `2 g_v + n_v ≥ 3`, so
`3 #v ≤ 2 ∑ g_v + n + 2 #nodes = 2 (g + #v − 1) + n`, i.e. `#v ≤ 2 g − 2 + n`, while `#v ≥ 1`. -/
theorem StableNodalCurve.isEmpty_of_two_mul_add_le_two {g n : ℕ} (hgn : 2 * g + n ≤ 2) :
    IsEmpty (StableNodalCurve g n) := by
  refine ⟨fun C => ?_⟩
  classical
  have := C.compactSpace
  have : LocallyConnectedSpace C.carrier := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  let : Fintype (ConnectedComponents C.carrier) := Fintype.ofFinite _
  let br : Fin C.nodes × Bool → C.carrier := fun p =>
    if p.2 then (C.node p.1).2 else (C.node p.1).1
  let gen : ConnectedComponents C.carrier → ℕ := fun K =>
    Surface.genus {x // ConnectedComponents.mk x = K}
  let cntM : ConnectedComponents C.carrier → ℕ := fun K =>
    (Finset.univ.filter fun i => ConnectedComponents.mk (C.mark i) = K).card
  let cnt : ConnectedComponents C.carrier → ℕ := fun K =>
    (Finset.univ.filter fun p => ConnectedComponents.mk (br p) = K).card
  have hcomp : ∀ K, 3 ≤ 2 * gen K + (cntM K + cnt K) := by
    intro K
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
    have hg' : gen (ConnectedComponents.mk x) = Surface.genus (connectedComponent x) :=
      surface_genus_congr (Homeomorph.subtype (Homeomorph.refl _) fun _ =>
        ConnectedComponents.coe_eq_coe')
    have hm : cntM (ConnectedComponents.mk x) =
        Nat.card {i // C.mark i ∈ connectedComponent x} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      simp only [cntM, ConnectedComponents.coe_eq_coe']
    have hc : cnt (ConnectedComponents.mk x) =
        Nat.card {p : Fin C.nodes × Bool // br p ∈ connectedComponent x} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      simp only [cnt, ConnectedComponents.coe_eq_coe']
    rw [hg', hm, hc]
    by_cases h1 : Surface.genus (connectedComponent x) ≤ 1
    · have h2 : 3 - 2 * Surface.genus (connectedComponent x) ≤
          Nat.card {i // C.mark i ∈ connectedComponent x} +
            Nat.card {p : Fin C.nodes × Bool // br p ∈ connectedComponent x} := C.stable x h1
      omega
    · omega
  have hsumM : ∑ K, cntM K = n := by
    rw [← Finset.card_eq_sum_card_fiberwise fun i _ => Finset.mem_coe.2 (Finset.mem_univ
      (ConnectedComponents.mk (C.mark i)))]
    simp [Finset.card_univ]
  have hsum : ∑ K, cnt K = 2 * C.nodes := by
    rw [← Finset.card_eq_sum_card_fiberwise fun p _ => Finset.mem_coe.2 (Finset.mem_univ
      (ConnectedComponents.mk (br p)))]
    simp [Finset.card_univ, mul_comm]
  have key : (∑ K, gen K) + C.nodes + 1 = g + Fintype.card (ConnectedComponents C.carrier) := by
    rw [← finsum_eq_sum_of_fintype, ← Nat.card_eq_fintype_card]
    exact C.genus_eq
  have hle : ∑ _K : ConnectedComponents C.carrier, 3 ≤ ∑ K, (2 * gen K + (cntM K + cnt K)) :=
    Finset.sum_le_sum fun K _ => hcomp K
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsumM, hsum,
    Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
  have hne : Nonempty C.carrier := by
    obtain ⟨q⟩ := C.connected.toNonempty
    obtain ⟨a, -⟩ := Quot.exists_rep q
    exact ⟨a⟩
  have hpos : 0 < Fintype.card (ConnectedComponents C.carrier) := Fintype.card_pos
  omega

/-- Without marked points there is no stable curve of genus `≤ 1` (the `n = 0` case). -/
theorem StableNodalCurve.isEmpty_of_le_one {g : ℕ} (hg : g ≤ 1) :
    IsEmpty (StableNodalCurve g 0) :=
  StableNodalCurve.isEmpty_of_two_mul_add_le_two (by omega)

/-- There is no stable genus-1 curve without marked points: `M̄_{1,0}` is empty, and the source's
torus example needs the marked point of `M̄_{1,1}`. -/
theorem StableNodalCurve.isEmpty_one : IsEmpty (StableNodalCurve 1 0) :=
  StableNodalCurve.isEmpty_of_le_one le_rfl

/-- The annulus `{z : 1 < |z| < 2}`. -/
def annulusOneTwo : Opens ℂ :=
  ⟨{z | 1 < ‖z‖ ∧ ‖z‖ < 2},
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)⟩

/-- `{z : 1 < |z| < 2}` is an annulus of modulus `1`. -/
theorem isAnnulusOfModulus_annulusOneTwo :
    RiemannSurface.IsAnnulusOfModulus annulusOneTwo 1 := by
  have h : standardAnnulus 1 = annulusOneTwo := by
    ext z
    show ‖z‖ ∈ Ioo 1 (1 + 1) ↔ 1 < ‖z‖ ∧ ‖z‖ < 2
    norm_num
  rw [← h]
  exact ⟨one_pos, ⟨{ Equiv.refl _ with
    mdifferentiable_toFun := mdifferentiable_id, mdifferentiable_invFun := mdifferentiable_id }⟩⟩

/-- The empty surface is not an annulus of any modulus. -/
theorem not_isAnnulusOfModulus_bot (R : ℝ) :
    ¬ RiemannSurface.IsAnnulusOfModulus (⊥ : Opens ℂ) R := by
  rintro ⟨hR, ⟨e⟩⟩
  have hpos : (0 : ℝ) < 1 + R / 2 := by linarith
  have hmem : ((1 + R / 2 : ℝ) : ℂ) ∈ standardAnnulus R := by
    show ‖((1 + R / 2 : ℝ) : ℂ)‖ ∈ Ioo 1 (1 + R)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    constructor <;> linarith
  obtain ⟨x, hx⟩ := e.toEquiv.symm ⟨_, hmem⟩
  exact Opens.mem_bot.1 hx

/-- The modulus of `{z : 1 < |z| < 2}` is at most `1` (the equality needs
uniqueness of the modulus). -/
theorem annulusModulus_annulusOneTwo_le_one :
    RiemannSurface.annulusModulus annulusOneTwo ≤ 1 :=
  csInf_le ⟨0, fun _ h => h.1.le⟩ isAnnulusOfModulus_annulusOneTwo

/-- The junk value: the empty surface, which is not an annulus, has modulus `0`. -/
theorem annulusModulus_bot : RiemannSurface.annulusModulus (⊥ : Opens ℂ) = 0 := by
  have : {R | RiemannSurface.IsAnnulusOfModulus (⊥ : Opens ℂ) R} = ∅ :=
    eq_empty_of_forall_notMem fun R => not_isAnnulusOfModulus_bot R
  rw [RiemannSurface.annulusModulus, this, Real.sInf_empty]

namespace BorderedNodalSurface

variable {Λ : Type*} {α β : OpenClosedBoundary Λ}

/-- The incoming open marked points are pairwise distinct. -/
theorem openIn_injective (S : BorderedNodalSurface α β) : Function.Injective S.openIn :=
  fun a b h => Sum.inl_injective (S.injective_special (a₁ := .inl a) (a₂ := .inl b) h)

/-- Every surface is isomorphic to itself (by the identity). -/
theorem iso_refl (S : BorderedNodalSurface α β) : S.Iso S := by
  refine ⟨id, id, Equiv.refl _, fun _ => Homeomorph.refl _, Equiv.refl _, ?_⟩
  intro f
  exact ⟨bijOn_id _, invOn_id _, continuousOn_id, continuousOn_id, mdifferentiableOn_id,
    fun _ _ => rfl, fun _ => Or.inl rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl,
    fun _ _ _ => rfl⟩

/-- Every component has a free boundary, so a nonempty surface has a hole. -/
theorem holes_pos (S : BorderedNodalSurface α β) (x : S.carrier) : 0 < S.holes := by
  obtain ⟨i, -⟩ := S.free_boundary x
  exact i.pos

open Classical in
/-- `S` with every label on the closed outgoing circles replaced by `a`: no field constrains the
labels there, so this is again a point of `N(α, β)`. -/
def relabelClosed (S : BorderedNodalSurface α β) (a : Λ) : BorderedNodalSurface α β :=
  { S with
    label := fun p => if p.1 ∈ range S.closedOut then a else S.label p
    label_locallyConstant := fun i ζ hi hζ => by
      simpa only [if_neg hi] using S.label_locallyConstant i ζ hi hζ
    label_openIn := fun o => by
      have h : (S.openIn o).1 ∉ range S.closedOut := S.special_not_closed (.inl o)
      simpa only [if_neg h] using S.label_openIn o
    label_openOut := fun o => by
      have h : (S.openOut o).1 ∉ range S.closedOut := S.special_not_closed (.inr (.inl o))
      simpa only [if_neg h] using S.label_openOut o
    label_node := fun k => by
      have h1 : (S.node k).1.1 ∉ range S.closedOut := S.special_not_closed (.inr (.inr (k, false)))
      have h2 : (S.node k).2.1 ∉ range S.closedOut := S.special_not_closed (.inr (.inr (k, true)))
      simpa only [if_neg h1, if_neg h2] using S.label_node k }

/-- Changing the labels on the closed outgoing circles gives an isomorphic surface: `Iso` compares
labels on the free boundary only, so the junk values there do not split points of `N(α, β)`. -/
theorem iso_relabelClosed (S : BorderedNodalSurface α β) (a : Λ) : S.Iso (S.relabelClosed a) := by
  refine ⟨id, id, Equiv.refl _, fun _ => Homeomorph.refl _, Equiv.refl _, ?_⟩
  intro f
  exact ⟨bijOn_id _, invOn_id _, continuousOn_id, continuousOn_id, mdifferentiableOn_id,
    fun _ _ => rfl, fun _ => Or.inl rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl,
    fun _ hp _ => if_neg hp⟩

/-- Isomorphic surfaces have the same number of boundary circles. -/
theorem Iso.holes_eq {S T : BorderedNodalSurface α β} (h : S.Iso T) : S.holes = T.holes := by
  obtain ⟨-, -, σ, -⟩ := h
  simpa using Fintype.card_congr σ

/-- The number of boundary circles is an invariant of the point of `N(α, β)`: the quotient does
not identify surfaces with different numbers of holes. -/
theorem Moduli.holes_eq_of_mk_eq {S T : BorderedNodalSurface α β}
    (h : Moduli.mk S = Moduli.mk T) : S.holes = T.holes :=
  congrArg (Quot.lift BorderedNodalSurface.holes fun _ _ => Iso.holes_eq) h

/-- Isomorphic surfaces have the same number of boundary nodes. -/
theorem Iso.nodes_eq {S T : BorderedNodalSurface α β} (h : S.Iso T) : S.nodes = T.nodes := by
  obtain ⟨-, -, -, -, τ, -⟩ := h
  simpa using Fintype.card_congr τ

/-- The number of boundary nodes is an invariant of the point of `N(α, β)`: the quotient does
not identify surfaces with different numbers of nodes. -/
theorem Moduli.nodes_eq_of_mk_eq {S T : BorderedNodalSurface α β}
    (h : Moduli.mk S = Moduli.mk T) : S.nodes = T.nodes :=
  congrArg (Quot.lift BorderedNodalSurface.nodes fun _ _ => Iso.nodes_eq) h

/-- In a cellular surface, a two-holed component carrying a special point (so not an exceptional
annulus) has an outgoing closed boundary circle. -/
theorem IsCellular.exists_closedOut {S : BorderedNodalSurface α β} (hS : S.IsCellular)
    (i : Fin S.holes)
    (h2 : Nat.card {j // S.coords.point j ∈ connectedComponent (S.coords.point i)} = 2)
    (s : Fin α.numOpen ⊕ Fin β.numOpen ⊕ Fin S.nodes × Bool)
    (hs : (specialPoints S.openIn S.openOut S.node s).1 = i) :
    ∃ j ∈ range S.closedOut, S.coords.point j ∈ connectedComponent (S.coords.point i) := by
  obtain ⟨-, h1 | ⟨h, -⟩ | hexc⟩ := hS i
  · omega
  · exact h
  · exact absurd hs ((hexc.2.2 i mem_connectedComponent).2 s)

/-- A cellular surface defines a point of the cellular model `G(α, β)`. -/
theorem mk_mem_cellularModel (S : BorderedNodalSurface α β) (hS : S.IsCellular) :
    Quot.mk _ S ∈ cellularModel α β :=
  ⟨S, rfl, hS⟩

/-- Degenerate case: a surface with no holes is cellular (vacuously). -/
theorem isCellular_of_holes_eq_zero (S : BorderedNodalSurface α β) (h : S.holes = 0) :
    S.IsCellular :=
  fun i => absurd i.2 (by omega)

/-- A surface all of whose components are unmarked annuli of genus `0`, that is, components with
exactly two boundary circles, none of them outgoing closed, and without special points, is
cellular, each of its components being an exceptional annulus; so its class `Moduli.mk S` is a
point of the cellular model `G(α, β)`. -/
theorem isCellular_of_unmarked_annuli (S : BorderedNodalSurface α β)
    (hg : ∀ i, Surface.HasGenus (connectedComponent (S.coords.point i)) 0)
    (h2 : ∀ i, Nat.card {j // S.coords.point j ∈ connectedComponent (S.coords.point i)} = 2)
    (hno : ∀ j, j ∉ range S.closedOut ∧
      ∀ s, (specialPoints S.openIn S.openOut S.node s).1 ≠ j) :
    S.IsCellular ∧ Moduli.mk S ∈ cellularModel α β :=
  have hS : S.IsCellular := fun i => ⟨hg i, Or.inr (Or.inr ⟨hg i, h2 i, fun j _ => hno j⟩)⟩
  ⟨hS, mk_mem_cellularModel S hS⟩

/-- A component that is not of genus `0` is neither a disc nor an annulus, so the surface is not
cellular. -/
theorem not_isCellular_of_not_genus_zero (S : BorderedNodalSurface α β) (i : Fin S.holes)
    (h : ¬ Surface.HasGenus (connectedComponent (S.coords.point i)) 0) : ¬ S.IsCellular :=
  fun hc => h (hc i).1

/-- A function on `ℝ` that is locally constant at every point of `Ioo u v` is constant there. -/
theorem apply_eq_of_eventually_eq_Ioo {f : ℝ → Λ} {u v : ℝ}
    (h : ∀ x ∈ Ioo u v, ∀ᶠ y in 𝓝 x, f y = f x) {x y : ℝ} (hx : x ∈ Ioo u v)
    (hy : y ∈ Ioo u v) : f x = f y := by
  have : PreconnectedSpace (Ioo u v) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hl : IsLocallyConstant fun z : Ioo u v => f z := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    exact continuous_subtype_val.continuousAt.tendsto.eventually (h z z.2)
  exact hl.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

/-- `Circle.exp` is injective on arguments less than `2π` apart. -/
theorem circleExp_inj_of_sub_lt {x y : ℝ} (h1 : -(2 * Real.pi) < x - y)
    (h2 : x - y < 2 * Real.pi) (h : Circle.exp x = Circle.exp y) : x = y := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hpi := Real.pi_pos
  rcases lt_trichotomy m 0 with hm0 | rfl | hm0
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm0
    nlinarith
  · simpa using hm
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    nlinarith

/-- The labelling convention at open marked points (Costello §2, p. 17): on a node-free surface of
`N((0, 1, s, t), (0, 1, s', t'))` whose incoming and outgoing open marked points lie on one hole,
the label is `s` before and `t` after the incoming point and `t'` before and `s'` after the
outgoing one, so the two arcs of that circle force `s' = s` and `t' = t`. -/
theorem src_eq_and_tgt_eq_of_openIn_openOut_same_hole (s t s' t' : Λ)
    (S : BorderedNodalSurface (⟨0, 1, fun _ => s, fun _ => t⟩ : OpenClosedBoundary Λ)
      ⟨0, 1, fun _ => s', fun _ => t'⟩)
    (hsame : (S.openIn 0).1 = (S.openOut 0).1) (h0 : S.nodes = 0) : s' = s ∧ t' = t := by
  classical
  have hpi := Real.pi_pos
  rcases hin : S.openIn 0 with ⟨i, p⟩
  rcases hout : S.openOut 0 with ⟨i', q⟩
  have hii : i' = i := by rw [hin, hout] at hsame; exact hsame.symm
  subst hii
  have hpq : p ≠ q := by
    intro h
    have := S.injective_special (a₁ := .inl 0) (a₂ := .inr (.inl 0)) (by
      simp only [specialPoints, Sum.elim_inl, Sum.elim_inr]; rw [hin, hout, h])
    simp at this
  have hfree : ∀ ζ, ζ ≠ p → ζ ≠ q →
      (i', ζ) ∉ range (specialPoints S.openIn S.openOut S.node) := by
    rintro ζ hp' hq' ⟨sp, hsp⟩
    rcases sp with o | o | ⟨k, _⟩
    · obtain rfl : o = 0 := Subsingleton.elim _ _
      simp only [specialPoints, Sum.elim_inl] at hsp
      rw [hin] at hsp; exact hp' (Prod.ext_iff.1 hsp).2.symm
    · obtain rfl : o = 0 := Subsingleton.elim _ _
      simp only [specialPoints, Sum.elim_inl, Sum.elim_inr] at hsp
      rw [hout] at hsp; exact hq' (Prod.ext_iff.1 hsp).2.symm
    · exact absurd k.2 (by omega)
  have hnc : i' ∉ range S.closedOut := by rintro ⟨c, -⟩; exact c.elim0
  let f : ℝ → Λ := fun x => S.label (i', p * Circle.exp x)
  have hloc : ∀ x, p * Circle.exp x ≠ p → p * Circle.exp x ≠ q → ∀ᶠ y in 𝓝 x, f y = f x := by
    intro x h1 h2
    have hc : Continuous fun y : ℝ => p * Circle.exp y :=
      continuous_const.mul Circle.exp.continuous
    exact hc.continuousAt.tendsto.eventually (S.label_locallyConstant i' _ hnc (hfree _ h1 h2))
  have hIn := S.label_openIn 0
  have hOut := S.label_openOut 0
  rw [hin] at hIn
  rw [hout] at hOut
  set θ := Complex.arg ((p⁻¹ * q : Circle) : ℂ) with hθ
  have hqθ : q = p * Circle.exp θ := by rw [hθ, Circle.exp_arg]; group
  have hθ0 : θ ≠ 0 := by
    intro h; rw [h, Circle.exp_zero, mul_one] at hqθ; exact hpq hqθ.symm
  have hθ1 : -Real.pi < θ := Complex.neg_pi_lt_arg _
  have hθ2 : θ ≤ Real.pi := Complex.arg_le_pi _
  have hne : ∀ x, -(2 * Real.pi) < x → x < 2 * Real.pi → x ≠ 0 → -(2 * Real.pi) < x - θ →
      x - θ < 2 * Real.pi → x ≠ θ → ∀ᶠ y in 𝓝 x, f y = f x := by
    intro x hx1 hx2 hx0 hxθ1 hxθ2 hxθ
    refine hloc x (fun h => hx0 (circleExp_inj_of_sub_lt (y := 0) (by linarith) (by linarith) ?_))
      (fun h => hxθ (circleExp_inj_of_sub_lt hxθ1 hxθ2 ?_))
    · rw [Circle.exp_zero]; exact mul_eq_left.1 h
    · rw [hqθ] at h; exact mul_left_cancel h
  have hper : ∀ x, f (x + 2 * Real.pi) = f x := fun x => by
    simp only [f, Circle.exp_add_two_pi]
  obtain ⟨r, ⟨hr0, hrθ⟩, hrIn, hrOut⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT (abs_pos.2 hθ0)) (hIn.and hOut)).exists
  have eIn1 : f (-r) = s := hrIn.1
  have eIn2 : f r = t := hrIn.2
  have eOut1 : f (θ - r) = t' := by
    simp only [f]; rw [sub_eq_add_neg, Circle.exp_add, ← mul_assoc, ← hqθ]; exact hrOut.1
  have eOut2 : f (θ + r) = s' := by
    simp only [f]; rw [Circle.exp_add, ← mul_assoc, ← hqθ]; exact hrOut.2
  rcases lt_or_gt_of_ne hθ0 with hneg | hpos
  ·
    rw [abs_of_neg hneg] at hrθ
    have hA : ∀ x ∈ Ioo θ 0, ∀ᶠ y in 𝓝 x, f y = f x := fun x hx =>
      hne x (by linarith [hx.1]) (by linarith [hx.2]) hx.2.ne (by linarith [hx.1, hx.2])
        (by linarith [hx.1, hx.2]) hx.1.ne'
    have hB : ∀ x ∈ Ioo 0 (θ + 2 * Real.pi), ∀ᶠ y in 𝓝 x, f y = f x := fun x hx =>
      hne x (by linarith [hx.1]) (by linarith [hx.2]) hx.1.ne' (by linarith [hx.1, hx.2])
        (by linarith [hx.1, hx.2]) (show θ < x by linarith [hx.1]).ne'
    refine ⟨eOut2.symm.trans ((apply_eq_of_eventually_eq_Ioo hA ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩).trans eIn1), ?_⟩
    have eOut1' : f (θ - r + 2 * Real.pi) = t' := (hper _).trans eOut1
    exact eOut1'.symm.trans ((apply_eq_of_eventually_eq_Ioo hB ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩).trans eIn2)
  ·
    rw [abs_of_pos hpos] at hrθ
    have hA : ∀ x ∈ Ioo 0 θ, ∀ᶠ y in 𝓝 x, f y = f x := fun x hx =>
      hne x (by linarith [hx.1]) (by linarith [hx.2]) hx.1.ne' (by linarith [hx.1, hx.2])
        (by linarith [hx.1, hx.2]) hx.2.ne
    have hB : ∀ x ∈ Ioo θ (2 * Real.pi), ∀ᶠ y in 𝓝 x, f y = f x := fun x hx =>
      hne x (by linarith [hx.1]) hx.2 (show (0 : ℝ) < x by linarith [hx.1]).ne'
        (by linarith [hx.1, hx.2]) (by linarith [hx.1, hx.2]) hx.1.ne'
    have eIn1' : f (-r + 2 * Real.pi) = s := (hper _).trans eIn1
    exact ⟨eOut2.symm.trans ((apply_eq_of_eventually_eq_Ioo hB ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩).trans eIn1'),
      eOut1.symm.trans ((apply_eq_of_eventually_eq_Ioo hA ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩).trans eIn2)⟩

end BorderedNodalSurface

section Inhabitants

/-- The translation `z ↦ z - c`, as a global chart of the plane `ℂ`. -/
def translationChart (c : ℂ) : OpenPartialHomeomorph ℂ ℂ :=
  (Homeomorph.subRight c).toOpenPartialHomeomorph

theorem translationChart_apply (c z : ℂ) : translationChart c z = z - c := rfl

theorem translationChart_symm_apply (c z : ℂ) : (translationChart c).symm z = z + c := rfl

theorem translationChart_source (c : ℂ) : (translationChart c).source = univ := rfl

theorem translationChart_target (c : ℂ) : (translationChart c).target = univ := rfl

/-- Translations are analytic with analytic inverse: they lie in the `C^ω` groupoid of `ℂ`. -/
theorem translationChart_mem_contDiffGroupoid (c : ℂ) :
    translationChart c ∈ contDiffGroupoid ω 𝓘(ℂ) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  have hf : ContDiff ℂ ω (translationChart c) := by
    rw [show ⇑(translationChart c) = fun z => z - c from rfl]
    exact contDiff_id.sub contDiff_const
  have hg : ContDiff ℂ ω (translationChart c).symm := by
    rw [show ⇑(translationChart c).symm = fun z => z + c from rfl]
    exact contDiff_id.add contDiff_const
  refine ⟨?_, ?_⟩
  · simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp_id, Function.id_comp]
    exact hf.contDiffOn
  · simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp_id, Function.id_comp]
    exact hg.contDiffOn

/-- The translation chart is a local analytic coordinate: it lies in the analytic maximal atlas
of `ℂ`. -/
theorem translationChart_mem_maximalAtlas (c : ℂ) :
    translationChart c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω ℂ :=
  StructureGroupoid.mem_maximalAtlas_of_mem_groupoid _ (translationChart_mem_contDiffGroupoid c)

/-- Closed unit discs about centres more than `2` apart are disjoint. -/
theorem disjoint_translationChart_symm_image {c d : ℂ} (h : 2 < ‖c - d‖) :
    Disjoint ((translationChart c).symm '' Metric.closedBall 0 1)
      ((translationChart d).symm '' Metric.closedBall 0 1) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwe⟩
  rw [translationChart_symm_apply, translationChart_symm_apply] at hwe
  rw [mem_closedBall_zero_iff] at hz hw
  have h1 : c - d = w - z := by linear_combination -hwe
  have h2 := norm_sub_le w z
  rw [← h1] at h2
  linarith

/-- The plane `ℂ` with two coordinatised holes, the closed discs `|z - 2| ≤ 1` and `|z + 2| ≤ 1`,
with the translations `w = z ∓ 2` as the local analytic coordinates vanishing at the points
`Q = ±2`: the construction on the non-compact plane (the source's surfaces are closed;
the compact model is `sphereTwoHoles`); the surface `Σ_p` is the plane minus
the two open discs, with two parametrised boundary circles. -/
def planeTwoHoles : BoundaryCoordinates ℂ 2 where
  point := ![2, -2]
  coord := ![translationChart 2, translationChart (-2)]
  coord_mem i := by
    fin_cases i
    · exact translationChart_mem_maximalAtlas 2
    · exact translationChart_mem_maximalAtlas (-2)
  point_mem i := by
    fin_cases i
    · exact Set.mem_univ _
    · exact Set.mem_univ _
  coord_point i := by
    fin_cases i
    · show (2 : ℂ) - 2 = 0
      ring
    · show (-2 : ℂ) - -2 = 0
      ring
  closedBall_subset i := by
    fin_cases i
    · exact fun _ _ => Set.mem_univ _
    · exact fun _ _ => Set.mem_univ _
  pairwise_disjoint := by
    have h4 : ‖((4 : ℝ) : ℂ)‖ = 4 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have h : (2 : ℝ) < ‖(2 : ℂ) - -2‖ := by
      rw [show (2 : ℂ) - -2 = ((4 : ℝ) : ℂ) by push_cast; ring, h4]
      norm_num
    have h' : (2 : ℝ) < ‖(-2 : ℂ) - 2‖ := by
      rw [← norm_neg, neg_sub]
      exact h
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact disjoint_translationChart_symm_image h
    · exact disjoint_translationChart_symm_image h'
    · exact absurd rfl hij

/-- Both boundary circles of `planeTwoHoles` lie in its surface `Σ_p`: the general lemma
`BoundaryCoordinates.boundaryParam_mem_surface` read at the term; it holds of every term. -/
theorem planeTwoHoles_boundaryParam_mem_surface (i : Fin 2) (ζ : Circle) :
    planeTwoHoles.boundaryParam i ζ ∈ planeTwoHoles.surface :=
  planeTwoHoles.boundaryParam_mem_surface i ζ

/-- One hole in the plane: the point `Q = 0` with the identity coordinate `w = z`, that is,
`z = 1 / w` with `Q` at `z = ∞`. -/
def planeUnitHole : BoundaryCoordinates ℂ 1 where
  point _ := 0
  coord _ := OpenPartialHomeomorph.refl ℂ
  coord_mem _ := StructureGroupoid.id_mem_maximalAtlas _
  point_mem _ := mem_univ _
  coord_point _ := rfl
  closedBall_subset _ := subset_univ _
  pairwise_disjoint i j h := absurd (Subsingleton.elim i j) h

/-- The plane carries a hole whose coordinate is the identity (so the next two tests are not
empty). -/
theorem BoundaryCoordinates.exists_coord_eq_refl :
    ∃ c : BoundaryCoordinates ℂ 1, c.coord 0 = OpenPartialHomeomorph.refl ℂ :=
  ⟨planeUnitHole, rfl⟩

/-- A value of the surface: for one hole in the plane with the identity coordinate `w = z`, what
remains is the closed exterior `{1 ≤ |w|}` of the unit disc: the open disc `|w| < 1` (that is,
`|z| > 1`) is deleted and the circle `|w| = 1` stays as the boundary. -/
theorem BoundaryCoordinates.surface_eq_of_coord_eq_refl : ∀ c : BoundaryCoordinates ℂ 1,
    c.coord 0 = OpenPartialHomeomorph.refl ℂ → c.surface = {z : ℂ | 1 ≤ ‖z‖} := by
  intro c hc
  ext z
  simp only [BoundaryCoordinates.surface, Fin.forall_fin_one, hc, OpenPartialHomeomorph.refl_symm,
    OpenPartialHomeomorph.refl_apply, image_id, Metric.mem_ball, dist_zero_right, not_lt]

/-- A value of the boundary parametrisation: for the identity coordinate `w = z` on the plane,
the parameter `ζ` goes to the point `w = 1 / ζ`, the point with `z = ζ`. -/
theorem BoundaryCoordinates.boundaryParam_eq_inv_of_coord_eq_refl :
    ∀ c : BoundaryCoordinates ℂ 1, c.coord 0 = OpenPartialHomeomorph.refl ℂ →
      ∀ ζ : Circle, c.boundaryParam 0 ζ = (ζ : ℂ)⁻¹ := by
  intro c hc ζ
  simp [BoundaryCoordinates.boundaryParam, hc]

/-- The points `Q i` are distinct, as the source asks: their coordinate discs are disjoint. -/
theorem BoundaryCoordinates.point_injective :
    ∀ (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] (n : ℕ)
      (c : BoundaryCoordinates X n), Function.Injective c.point := by
  intro X _ _ n c i j hij
  by_contra hne
  have hi : c.point i ∈ (c.coord i).symm '' Metric.closedBall 0 1 :=
    ⟨0, Metric.mem_closedBall_self zero_le_one, by
      rw [← c.coord_point i]; exact (c.coord i).left_inv (c.point_mem i)⟩
  have hj : c.point j ∈ (c.coord j).symm '' Metric.closedBall 0 1 :=
    ⟨0, Metric.mem_closedBall_self zero_le_one, by
      rw [← c.coord_point j]; exact (c.coord j).left_inv (c.point_mem j)⟩
  exact (c.pairwise_disjoint hne).ne_of_mem hi hj hij

/-- The points `Q i` are deleted: each is the centre `w i = 0` of its open disc. -/
theorem BoundaryCoordinates.point_notMem_surface :
    ∀ (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] (n : ℕ)
      (c : BoundaryCoordinates X n) (i : Fin n), c.point i ∉ c.surface := by
  intro X _ _ n c i h
  exact h i ⟨0, Metric.mem_ball_self zero_lt_one, by
    rw [← c.coord_point i]; exact (c.coord i).left_inv (c.point_mem i)⟩

/-- Each chart covers its circle `|z i| = 1`: the boundary circle lies in the domain of the
coordinate. -/
theorem BoundaryCoordinates.boundaryParam_mem_source :
    ∀ (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] (n : ℕ)
      (c : BoundaryCoordinates X n) (i : Fin n) (ζ : Circle),
      c.boundaryParam i ζ ∈ (c.coord i).source := by
  intro X _ _ n c i ζ
  exact (c.coord i).map_target (c.closedBall_subset i (by simp [Circle.norm_coe]))

/-- The coordinates are analytic: on the plane, with its standard complex structure, each
coordinate `w i` is a holomorphic function on its domain. -/
theorem BoundaryCoordinates.differentiableOn_coord :
    ∀ (n : ℕ) (c : BoundaryCoordinates ℂ n) (i : Fin n),
      DifferentiableOn ℂ (c.coord i) (c.coord i).source := by
  intro n c i
  have h := (contDiffGroupoid ω 𝓘(ℂ)).compatible_of_mem_maximalAtlas
    (StructureGroupoid.id_mem_maximalAtlas _) (c.coord_mem i)
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  have h1 := h.1
  simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.comp_id, Function.id_comp, range_id, inter_univ, preimage_id] at h1
  have h2 : ContDiffOn ℂ ω (c.coord i) (c.coord i).source := by
    refine h1.congr_mono (fun z _ => by simp) ?_
    intro z hz
    simpa using hz
  exact h2.differentiableOn (by simp)

/-- Costello's object `α = (0, 1, s, t)` of `M_Λ` over the two-brane label set `Bool`: no closed
boundary and one open boundary, running from the D-brane `false` to the D-brane `true`
(the shape of the incoming object in Costello §6.1, p. 29 (pdf p. 29)). -/
def openStringBoundary : OpenClosedBoundary Bool :=
  ⟨0, 1, fun _ => false, fun _ => true⟩

/-- An object of `M_Λ` over `Bool` with one closed boundary and two open ones, `false → true`
and `true → false`. -/
def closedTwoOpenBoundary : OpenClosedBoundary Bool :=
  ⟨1, 2, ![false, true], ![true, false]⟩

/-- `openStringBoundary` has no closed part, as the incoming object of `N(α, β)` requires. -/
theorem openStringBoundary_numClosed : openStringBoundary.numClosed = 0 := rfl

/-- `closedTwoOpenBoundary` has a closed part (`numClosed = 1`). -/
theorem closedTwoOpenBoundary_numClosed_ne_zero : closedTwoOpenBoundary.numClosed ≠ 0 :=
  Nat.one_ne_zero

/-- `closedTwoOpenBoundary` is the incoming object of no `N(α, β)`: the field
`numClosed_in_eq_zero` asks the incoming object to have no closed part. -/
theorem isEmpty_borderedNodalSurface_closedTwoOpenBoundary (β : OpenClosedBoundary Bool) :
    IsEmpty (BorderedNodalSurface closedTwoOpenBoundary β) :=
  ⟨fun S => closedTwoOpenBoundary_numClosed_ne_zero S.numClosed_in_eq_zero⟩

/-- The object `(0, 0)` of `M_Λ` over `Bool`: no boundary at all. -/
def noBoundary : OpenClosedBoundary Bool :=
  ⟨0, 0, Fin.elim0, Fin.elim0⟩

/-- The empty type charted over `ℂ` (no charts): the carrier of the degenerate witness below. -/
@[instance_reducible] def emptyChartedSpaceModuli : ChartedSpace ℂ Empty :=
  ChartedSpace.empty ℂ Empty

attribute [local instance] emptyChartedSpaceModuli

/-- The empty type is, vacuously, a Riemann surface (`IsManifold.empty`, discrete so Hausdorff). -/
theorem riemannSurface_empty : RiemannSurface Empty := ⟨⟩

attribute [local instance] riemannSurface_empty

/-- No holes on the empty surface. -/
def emptyBoundaryCoordinates : BoundaryCoordinates Empty 0 where
  point := Fin.elim0
  coord := Fin.elim0
  coord_mem i := i.elim0
  point_mem i := i.elim0
  coord_point i := i.elim0
  closedBall_subset i := i.elim0
  pairwise_disjoint i := i.elim0

/-- Degenerate witness: the empty surface as a point of `N((0, 0), (0, 0))` — carrier `Empty`,
no holes, no nodes, no marked points, labels vacuous. It shows the fields of
`BorderedNodalSurface` are jointly satisfiable and clears nothing else. -/
def emptyBorderedNodalSurface : BorderedNodalSurface noBoundary noBoundary where
  numClosed_in_eq_zero := rfl
  carrier := Empty
  holes := 0
  coords := emptyBoundaryCoordinates
  nodes := 0
  node := Fin.elim0
  closedOut := ⟨fun c => c.elim0, fun c => c.elim0⟩
  closedMark c := c.elim0
  openIn o := o.elim0
  openOut o := o.elim0
  label p := p.1.elim0
  injective_special := by
    rintro (o | o | ⟨k, -⟩) <;> first | exact o.elim0 | exact k.elim0
  special_not_closed := by
    rintro (o | o | ⟨k, -⟩) <;> first | exact o.elim0 | exact k.elim0
  label_locallyConstant i := i.elim0
  label_openIn o := o.elim0
  label_openOut o := o.elim0
  label_node k := k.elim0
  free_boundary x := x.elim
  stable i := i.elim0

/-- The degenerate witness has no boundary circle (so it is a point of no genuine `N(α, β)`). -/
theorem emptyBorderedNodalSurface_holes : emptyBorderedNodalSurface.holes = 0 := rfl

end Inhabitants

open Set Topology Filter Manifold
open scoped ContDiff

noncomputable section

namespace RiemannSurfaceModuliModels

/-- The period pair `(1, i)`: the lattice `ℤ ⊕ τℤ` at `τ = i`. -/
def gaussPair : PeriodPair where
  ω₁ := 1
  ω₂ := Complex.I
  indep := by
    have := Complex.basisOneI.linearIndependent
    rwa [Complex.coe_basisOneI] at this

/-- The square torus `ℂ ⧸ (ℤ ⊕ iℤ)`. -/
abbrev Tor : Type := ℂ ⧸ gaussPair.lattice.toAddSubgroup

/-- The projection `π : ℂ → ℂ ⧸ (ℤ ⊕ iℤ)`. -/
def torusMk : ℂ → Tor := QuotientAddGroup.mk

/-- `π` is continuous. -/
theorem continuous_torusMk : Continuous torusMk := continuous_quot_mk

/-- `π` is open. -/
theorem isOpenMap_torusMk : IsOpenMap torusMk := QuotientAddGroup.isOpenMap_coe

/-- `π` is onto. -/
theorem surjective_torusMk : Function.Surjective torusMk := QuotientAddGroup.mk_surjective

/-- `π a = π b` iff `a - b` lies in the lattice. -/
theorem torusMk_eq_iff (a b : ℂ) : torusMk a = torusMk b ↔ a - b ∈ gaussPair.lattice := by
  rw [torusMk, QuotientAddGroup.eq_iff_sub_mem]
  rfl

/-- `z ∈ ℤ ⊕ iℤ` iff its real and imaginary parts are integers. -/
theorem mem_lattice_iff (z : ℂ) :
    z ∈ gaussPair.lattice ↔ (∃ m : ℤ, z.re = m) ∧ ∃ n : ℤ, z.im = n := by
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨⟨m, by simp [gaussPair]⟩, ⟨n, by simp [gaussPair]⟩⟩
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    exact ⟨m, n, Complex.ext (by simp [gaussPair, hm]) (by simp [gaussPair, hn])⟩

/-- The lattice is closed. -/
scoped instance : IsClosed (gaussPair.lattice.toAddSubgroup : Set ℂ) :=
  ⟨gaussPair.isClosed_lattice.isOpen_compl⟩

/-- The torus is Hausdorff. -/
scoped instance : T2Space Tor := inferInstance

/-- The lattice is uniformly discrete. -/
theorem exists_radius : ∃ r : ℝ, 0 < r ∧ ∀ l ∈ gaussPair.lattice, ‖l‖ < 2 * r → l = 0 := by
  obtain ⟨ε, hε, h⟩ :=
    Metric.isOpen_iff.mp (isOpen_discrete ({0} : Set gaussPair.lattice)) 0 rfl
  refine ⟨ε / 2, by positivity, fun l hl hn => ?_⟩
  have : (⟨l, hl⟩ : gaussPair.lattice) ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball, Subtype.dist_eq]
    simpa using (show ‖l‖ < ε by linarith)
  simpa using h this

/-- A radius `r` with `‖l‖ ≥ 2r` for every nonzero lattice vector `l`. -/
def radius : ℝ := exists_radius.choose

/-- The chart radius is positive. -/
theorem radius_pos : 0 < radius := exists_radius.choose_spec.1

/-- A lattice vector shorter than twice the chart radius is zero. -/
theorem eq_zero_of_norm_lt (l : ℂ) (hl : l ∈ gaussPair.lattice) (hn : ‖l‖ < 2 * radius) :
    l = 0 :=
  exists_radius.choose_spec.2 l hl hn

/-- `π` is injective on every ball of the chart radius. -/
theorem injOn_torusMk (a : ℂ) : InjOn torusMk (Metric.ball a radius) := by
  intro x hx y hy hxy
  have h1 := Metric.mem_ball.mp hx
  have h2 := Metric.mem_ball.mp hy
  refine sub_eq_zero.mp (eq_zero_of_norm_lt _ ((torusMk_eq_iff x y).mp hxy) ?_)
  calc ‖x - y‖ = dist x y := (dist_eq_norm x y).symm
    _ ≤ dist x a + dist y a := dist_triangle_right _ _ _
    _ < 2 * radius := by linarith

/-- The inverse of a chart: `π` on the ball of radius `r` around `a`. -/
def localSection (a : ℂ) : OpenPartialHomeomorph ℂ Tor :=
  OpenPartialHomeomorph.ofContinuousOpen
    ((injOn_torusMk a).toPartialEquiv _ _) continuous_torusMk.continuousOn
    isOpenMap_torusMk Metric.isOpen_ball

/-- The local section is `π`. -/
theorem localSection_apply (a z : ℂ) : localSection a z = torusMk z := rfl

/-- Near any point, a local lift of `π` differs from the identity by a lattice vector. -/
theorem eventuallyEq_lift (a z₀ : ℂ) (hz₀ : torusMk z₀ ∈ (localSection a).target) :
    (fun z => (localSection a).symm (torusMk z)) =ᶠ[𝓝 z₀]
      fun z => z + ((localSection a).symm (torusMk z₀) - z₀) := by
  set g := fun z => (localSection a).symm (torusMk z)
  have hmem : ∀ᶠ z in 𝓝 z₀, torusMk z ∈ (localSection a).target :=
    continuous_torusMk.continuousAt.preimage_mem_nhds
      ((localSection a).open_target.mem_nhds hz₀)
  have hcont : ContinuousAt g z₀ :=
    ((localSection a).continuousAt_symm hz₀).comp continuous_torusMk.continuousAt
  have hlat : ∀ z, torusMk z ∈ (localSection a).target → g z - z ∈ gaussPair.lattice := by
    intro z hz
    rw [← torusMk_eq_iff, ← localSection_apply a]
    exact (localSection a).right_inv hz
  have hclose : ∀ᶠ z in 𝓝 z₀, dist (g z - z) (g z₀ - z₀) < 2 * radius :=
    (hcont.sub continuousAt_id).eventually
      (Metric.ball_mem_nhds _ (by linarith [radius_pos]))
  filter_upwards [hmem, hclose] with z hz hd
  have h := eq_zero_of_norm_lt _
    (sub_mem (hlat z hz) (hlat z₀ hz₀)) (by rwa [← dist_eq_norm])
  change g z = z + (g z₀ - z₀)
  linear_combination h

/-- Local lifts of `π` are analytic. -/
theorem contDiffAt_lift {n : WithTop ℕ∞} (a z₀ : ℂ)
    (hz₀ : torusMk z₀ ∈ (localSection a).target) :
    ContDiffAt ℂ n (fun z => (localSection a).symm (torusMk z)) z₀ :=
  (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq (eventuallyEq_lift a z₀ hz₀)

/-- A chosen representative in `ℂ` of a point of the torus. -/
def rep (q : Tor) : ℂ := (surjective_torusMk q).choose

/-- The chosen representative projects back to the point. -/
theorem torusMk_rep (q : Tor) : torusMk (rep q) = q :=
  (surjective_torusMk q).choose_spec

/-- The complex charts of `ℂ ⧸ (ℤ ⊕ iℤ)`: local inverses of `π`. -/
scoped instance : ChartedSpace ℂ Tor where
  atlas := range fun a => (localSection a).symm
  chartAt q := (localSection (rep q)).symm
  mem_chart_source q :=
    ⟨rep q, Metric.mem_ball_self radius_pos, torusMk_rep q⟩
  chart_mem_atlas q := ⟨rep q, rfl⟩

/-- The changes of charts are locally translations, hence analytic. -/
scoped instance : IsManifold 𝓘(ℂ) ω Tor := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨a, rfl⟩ ⟨b, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
    preimage_id_eq, id_eq, inter_univ, Function.id_comp, Function.comp_id,
    OpenPartialHomeomorph.symm_symm]
  intro z hz
  have hz' : z ∈ (localSection a).source ∧
      localSection a z ∈ (localSection b).symm.source := by
    simpa [OpenPartialHomeomorph.trans_source] using hz
  exact (contDiffAt_lift b z hz'.2).contDiffWithinAt

/-- `ℂ ⧸ (ℤ ⊕ iℤ)` is a Riemann surface. -/
scoped instance : RiemannSurface Tor where

open Canon.Skein

/-- `|Re z| + |Im z|`, the norm whose unit sphere is the diamond. -/
def sig (z : ℂ) : ℝ := |z.re| + |z.im|

/-- `σ` is nonnegative. -/
theorem sig_nonneg (z : ℂ) : 0 ≤ sig z := by unfold sig; positivity

/-- The Euclidean norm is at most `σ`. -/
theorem norm_le_sig (z : ℂ) : ‖z‖ ≤ sig z := Complex.norm_le_abs_re_add_abs_im z

/-- `σ` is positive off `0`. -/
theorem sig_pos {z : ℂ} (hz : z ≠ 0) : 0 < sig z :=
  lt_of_lt_of_le (norm_pos_iff.2 hz) (norm_le_sig z)

/-- `σ` is continuous. -/
theorem continuous_sig : Continuous sig := by unfold sig; fun_prop

/-- `σ` is absolutely homogeneous. -/
theorem sig_smul (r : ℝ) (z : ℂ) : sig ((r : ℂ) * z) = |r| * sig z := by
  simp only [sig, Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul]
  ring

/-- The radial map of the disc onto the diamond `|x| + |y| ≤ 1`. -/
def dmap (z : ℂ) : ℂ := ((‖z‖ / sig z : ℝ) : ℂ) * z

/-- The real part of the radial map. -/
theorem dmap_re (z : ℂ) : (dmap z).re = ‖z‖ / sig z * z.re := by simp [dmap]

/-- The imaginary part of the radial map. -/
theorem dmap_im (z : ℂ) : (dmap z).im = ‖z‖ / sig z * z.im := by simp [dmap]

/-- The radial map carries the circle of radius `r` onto the diamond `σ = r`. -/
theorem sig_dmap (z : ℂ) : sig (dmap z) = ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [sig, dmap]
  have h := sig_pos hz
  have hr : 0 ≤ ‖z‖ / sig z := by positivity
  rw [dmap, sig_smul, abs_of_nonneg hr]
  field_simp

/-- The radial map does not increase the norm. -/
theorem norm_dmap_le (z : ℂ) : ‖dmap z‖ ≤ ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [dmap]
  have h := sig_pos hz
  rw [dmap, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc ‖z‖ / sig z * ‖z‖ ≤ 1 * ‖z‖ := by
        gcongr; exact div_le_one_of_le₀ (norm_le_sig z) (sig_nonneg z)
    _ = ‖z‖ := one_mul _

/-- The radial map is continuous (also at `0`). -/
theorem continuous_dmap : Continuous dmap := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · rw [ContinuousAt, show dmap 0 = 0 by simp [dmap], tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) norm_dmap_le ?_
    simpa using (continuous_norm.tendsto (0 : ℂ))
  · have h := (sig_pos hz).ne'
    unfold dmap
    exact (Complex.continuous_ofReal.continuousAt.comp
      ((continuous_norm.continuousAt).div continuous_sig.continuousAt h)).mul
      continuousAt_id

/-- The inverse radial map `p ↦ p σ(p) / ‖p‖` of the diamond onto the disc. -/
def emap (p : ℂ) : ℂ := ((sig p / ‖p‖ : ℝ) : ℂ) * p

/-- `emap` is a left inverse of the radial map. -/
theorem emap_dmap (z : ℂ) : emap (dmap z) = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [emap, dmap]
  have h := sig_pos hz
  have hn := norm_pos_iff.2 hz
  have hnd : ‖dmap z‖ = ‖z‖ / sig z * ‖z‖ := by
    rw [dmap, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [emap, sig_dmap, hnd, dmap, ← mul_assoc, ← Complex.ofReal_mul]
  convert one_mul z
  rw [Complex.ofReal_eq_one]
  field_simp

/-- `emap` is a right inverse of the radial map. -/
theorem dmap_emap (p : ℂ) : dmap (emap p) = p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [emap, dmap]
  have h := sig_pos hp
  have hn := norm_pos_iff.2 hp
  have hr : 0 ≤ sig p / ‖p‖ := by positivity
  have hs : sig (emap p) = sig p / ‖p‖ * sig p := by
    rw [emap, sig_smul, abs_of_nonneg hr]
  have hnm : ‖emap p‖ = sig p / ‖p‖ * ‖p‖ := by
    rw [emap, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
  rw [dmap, hs, hnm, emap, ← mul_assoc, ← Complex.ofReal_mul]
  convert one_mul p
  rw [Complex.ofReal_eq_one]
  field_simp

/-- The rotation of the diamond onto the square `[-½, ½]²`:
`p ↦ (p.re + p.im)/2 + i (p.im - p.re)/2`. -/
def rot (p : ℂ) : ℂ :=
  (((p.re + p.im) / 2 : ℝ) : ℂ) + (((p.im - p.re) / 2 : ℝ) : ℂ) * Complex.I

/-- The real part of the rotation. -/
@[simp] theorem rot_re (p : ℂ) : (rot p).re = (p.re + p.im) / 2 := by simp [rot]

/-- The imaginary part of the rotation. -/
@[simp] theorem rot_im (p : ℂ) : (rot p).im = (p.im - p.re) / 2 := by simp [rot]

/-- The rotation is continuous. -/
theorem continuous_rot : Continuous rot := by unfold rot; fun_prop

/-- The map of the closed disc onto the torus: onto the diamond, rotate to the square, project. -/
def G0 (x : Disc) : Tor := torusMk (rot (dmap x))

/-- The map of the disc onto the torus is continuous. -/
theorem continuous_G0 : Continuous G0 :=
  continuous_torusMk.comp (continuous_rot.comp (continuous_dmap.comp continuous_subtype_val))

/-- Two points with integer differences of real and imaginary parts have equal images. -/
theorem torusMk_eq_of (z w : ℂ) (m n : ℤ) (hm : z.re - w.re = m) (hn : z.im - w.im = n) :
    torusMk z = torusMk w :=
  (torusMk_eq_iff z w).2
    ((mem_lattice_iff _).2 ⟨⟨m, by simpa using hm⟩, ⟨n, by simpa using hn⟩⟩)

/-- `β(t)`: the second coordinate, in the square, of the point of the edge `a` at
parameter `t`. -/
def beta (t : ℝ) : ℝ :=
  (Real.sin (Real.pi / 2 * t) - Real.cos (Real.pi / 2 * t)) /
    (2 * (Real.sin (Real.pi / 2 * t) + Real.cos (Real.pi / 2 * t)))

/-- `β(1 - t)` in terms of the cosine and sine at `t`. -/
theorem beta_one_sub (t : ℝ) :
    beta (1 - t) = (Real.cos (Real.pi / 2 * t) - Real.sin (Real.pi / 2 * t)) /
      (2 * (Real.cos (Real.pi / 2 * t) + Real.sin (Real.pi / 2 * t))) := by
  have : Real.pi / 2 * (1 - t) = Real.pi / 2 - Real.pi / 2 * t := by ring
  rw [beta, this, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]

/-- The point of the torus named by a boundary gluing code of the genus-1 polygon. -/
def Phi : Option (ℕ × Bool × ℝ) → Tor
  | none => torusMk ⟨1 / 2, -1 / 2⟩
  | some (_, false, t) => torusMk ⟨1 / 2, beta t⟩
  | some (_, true, t) => torusMk ⟨-beta t, 1 / 2⟩

/-- A point `x` of the unit circle is `i^k e^{iπf/2}` for the integer and fractional
parts `k`, `f` of `u = 4 (arg x / 2π mod 1)`, the edge and parameter of its gluing code. -/
theorem boundary_decomp (x : ℂ) (hx : ‖x‖ = 1) (u : ℝ)
    (hu : u = 4 * ((1 : ℕ) : ℝ) * Int.fract (Complex.arg x / (2 * Real.pi))) :
    x = Complex.I ^ ⌊u⌋₊ *
      Complex.exp (((Real.pi / 2 * Int.fract u : ℝ) : ℂ) * Complex.I) := by
  have h1 : x = Complex.exp (Complex.arg x * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I x
    rw [hx, Complex.ofReal_one, one_mul] at this
    exact this.symm
  set v := Complex.arg x / (2 * Real.pi) with hvdef
  have hu0 : 0 ≤ u := by rw [hu]; have := Int.fract_nonneg v; positivity
  have hk : ((⌊u⌋₊ : ℕ) : ℝ) + Int.fract u = u := by
    rw [natCast_floor_eq_intCast_floor hu0]; exact Int.floor_add_fract u
  have hfv : Int.fract v = u / 4 := by rw [hu]; push_cast; ring
  have hpi := Real.pi_pos
  have harg : Complex.arg x = 2 * Real.pi * ⌊v⌋ + Real.pi / 2 * (⌊u⌋₊ : ℕ) +
      Real.pi / 2 * Int.fract u := by
    have hv : (⌊v⌋ : ℝ) + Int.fract v = v := Int.floor_add_fract v
    have : Complex.arg x = 2 * Real.pi * v := by rw [hvdef]; field_simp
    rw [this]
    linear_combination (-(2 * Real.pi)) * hv + (2 * Real.pi) * hfv - (Real.pi / 2) * hk
  set K := ⌊u⌋₊
  set F := Int.fract u
  conv_lhs => rw [h1, harg]
  have e : (((2 * Real.pi * ⌊v⌋ + Real.pi / 2 * (K : ℝ) + Real.pi / 2 * F : ℝ)) : ℂ) *
      Complex.I = (⌊v⌋ : ℂ) * (2 * Real.pi * Complex.I) + (K : ℂ) * (Real.pi / 2 * Complex.I)
      + ((Real.pi / 2 * F : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
    Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I, one_mul]

/-- The map of the disc onto the torus in coordinates. -/
theorem G0_eq (x : Disc) : G0 x =
    torusMk ⟨‖(x : ℂ)‖ / sig x * ((x : ℂ).re + (x : ℂ).im) / 2,
      ‖(x : ℂ)‖ / sig x * ((x : ℂ).im - (x : ℂ).re) / 2⟩ := by
  unfold G0
  congr 1
  apply Complex.ext <;> simp [dmap_re, dmap_im] <;> ring

/-- On the boundary circle the map of the disc onto the torus factors through the gluing
code: the glued edges `a, a⁻¹` and `b, b⁻¹` go to the same points. -/
theorem G0_boundary (x : Disc) (hx : ‖(x : ℂ)‖ = 1) :
    G0 x = Phi (polygonEdgeCode 1 x) := by
  set u := 4 * ((1 : ℕ) : ℝ) * Int.fract (Complex.arg (x : ℂ) / (2 * Real.pi)) with hu
  have hdec := boundary_decomp (x : ℂ) hx u hu
  have hcode : polygonEdgeCode 1 x = if Int.fract u = 0 then none else
      some (⌊u⌋₊ / 4, ⌊u⌋₊ % 2 == 1,
        if ⌊u⌋₊ % 4 < 2 then Int.fract u else 1 - Int.fract u) := rfl
  have hu0 : 0 ≤ u := by
    rw [hu]; have := Int.fract_nonneg (Complex.arg (x : ℂ) / (2 * Real.pi)); positivity
  have hu4 : u < 4 := by
    rw [hu]; have := Int.fract_lt_one (Complex.arg (x : ℂ) / (2 * Real.pi)); push_cast
    linarith
  have hk4 : ⌊u⌋₊ < 4 := (Nat.floor_lt hu0).2 (by exact_mod_cast hu4)
  rw [hcode, G0_eq, hx]
  have hF0 : 0 ≤ Int.fract u := Int.fract_nonneg u
  have hF1 : Int.fract u < 1 := Int.fract_lt_one u
  generalize Int.fract u = F at hF0 hF1 hdec ⊢
  generalize ⌊u⌋₊ = k at hk4 hdec ⊢
  have hpi := Real.pi_pos
  have hcpos : 0 < Real.cos (Real.pi / 2 * F) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have hspos : 0 ≤ Real.sin (Real.pi / 2 * F) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
  generalize hc : Real.cos (Real.pi / 2 * F) = c at hcpos
  generalize hs : Real.sin (Real.pi / 2 * F) = s at hspos
  have hb : beta F = (s - c) / (2 * (s + c)) := by rw [beta, hc, hs]
  have hb' : beta (1 - F) = (c - s) / (2 * (c + s)) := by rw [beta_one_sub, hc, hs]
  have hsc : s + c ≠ 0 := by positivity
  have hcs : c + s ≠ 0 := by positivity
  have hz : F = 0 → c = 1 ∧ s = 0 := by
    rintro rfl; simp at hc hs; exact ⟨hc.symm, hs.symm⟩
  have hre : ∀ z : ℂ, z = Complex.exp (((Real.pi / 2 * F : ℝ) : ℂ) * Complex.I) →
      z.re = c ∧ z.im = s := by
    rintro z rfl
    exact ⟨by rw [Complex.exp_ofReal_mul_I_re, hc], by rw [Complex.exp_ofReal_mul_I_im, hs]⟩
  obtain ⟨er, ei⟩ := hre _ rfl
  generalize Complex.exp (((Real.pi / 2 * F : ℝ) : ℂ) * Complex.I) = E at hdec er ei
  interval_cases k
  · have h1 : (x : ℂ).re = c := by rw [hdec]; simp [er]
    have h2 : (x : ℂ).im = s := by rw [hdec]; simp [ei]
    have hσ : sig x = c + s := by
      rw [sig, h1, h2, abs_of_pos hcpos, abs_of_nonneg hspos]
    rw [hσ, h1, h2]
    by_cases hF : F = 0
    · obtain ⟨rfl, rfl⟩ := hz hF
      rw [if_pos hF]
      exact torusMk_eq_of _ _ 0 0 (by norm_num) (by norm_num)
    · rw [if_neg hF]
      refine torusMk_eq_of _ _ 0 0 ?_ ?_ <;> simp [hb] <;> field_simp <;> ring
  · have h1 : (x : ℂ).re = -s := by rw [hdec]; simp [er, ei]
    have h2 : (x : ℂ).im = c := by rw [hdec]; simp [er, ei]
    have hσ : sig x = c + s := by
      rw [sig, h1, h2, abs_neg, abs_of_pos hcpos, abs_of_nonneg hspos]; ring
    rw [hσ, h1, h2]
    by_cases hF : F = 0
    · obtain ⟨rfl, rfl⟩ := hz hF
      rw [if_pos hF]
      exact torusMk_eq_of _ _ 0 1 (by norm_num) (by norm_num)
    · rw [if_neg hF]
      refine torusMk_eq_of _ _ 0 0 ?_ ?_ <;> simp [Phi, hb] <;> field_simp <;> ring
  · have h1 : (x : ℂ).re = -c := by rw [hdec]; simp [er, ei, pow_two]
    have h2 : (x : ℂ).im = -s := by rw [hdec]; simp [er, ei, pow_two]
    have hσ : sig x = c + s := by
      rw [sig, h1, h2, abs_neg, abs_neg, abs_of_pos hcpos, abs_of_nonneg hspos]
    rw [hσ, h1, h2]
    by_cases hF : F = 0
    · obtain ⟨rfl, rfl⟩ := hz hF
      rw [if_pos hF]
      exact torusMk_eq_of _ _ (-1) 1 (by norm_num) (by norm_num)
    · rw [if_neg hF]
      refine torusMk_eq_of _ _ (-1) 0 ?_ ?_ <;> simp [Phi, hb'] <;> field_simp <;> ring
  · have h1 : (x : ℂ).re = s := by rw [hdec]; simp [er, ei, pow_succ]
    have h2 : (x : ℂ).im = -c := by rw [hdec]; simp [er, ei, pow_succ]
    have hσ : sig x = c + s := by
      rw [sig, h1, h2, abs_neg, abs_of_pos hcpos, abs_of_nonneg hspos]; ring
    rw [hσ, h1, h2]
    by_cases hF : F = 0
    · obtain ⟨rfl, rfl⟩ := hz hF
      rw [if_pos hF]
      exact torusMk_eq_of _ _ (-1) 0 (by norm_num) (by norm_num)
    · rw [if_neg hF]
      refine torusMk_eq_of _ _ 0 (-1) ?_ ?_ <;> simp [Phi, hb'] <;> field_simp <;> ring

/-- The map of the disc onto the torus respects the identifications of the polygon model. -/
theorem G0_wd {x y : Disc} (h : polygonCode 1 x = polygonCode 1 y) : G0 x = G0 y := by
  have hx1 : ‖(x : ℂ)‖ ≤ 1 := by
    have := x.2; rwa [Metric.mem_closedBall, dist_zero_right] at this
  have hy1 : ‖(y : ℂ)‖ ≤ 1 := by
    have := y.2; rwa [Metric.mem_closedBall, dist_zero_right] at this
  unfold polygonCode at h
  by_cases hx : ‖(x : ℂ)‖ < 1 <;> by_cases hy : ‖(y : ℂ)‖ < 1 <;>
    simp only [hx, hy, if_true, if_false, reduceCtorEq] at h
  · have : x = y := Subtype.ext (Sum.inl_injective h)
    rw [this]
  · rw [G0_boundary x (by linarith), G0_boundary y (by linarith), Sum.inr_injective h]

/-- Equal images with real parts less than `1` apart have equal real parts. -/
theorem re_eq_of {z w : ℂ} (h : torusMk z = torusMk w) (hr : |z.re - w.re| < 1) :
    z.re = w.re := by
  obtain ⟨⟨m, hm⟩, -⟩ := (mem_lattice_iff _).1 ((torusMk_eq_iff z w).1 h)
  rw [Complex.sub_re] at hm
  rw [hm, ← Int.cast_abs] at hr
  have : |m| < 1 := by exact_mod_cast hr
  have : m = 0 := by rw [abs_lt] at this; omega
  subst this
  simp at hm; linarith

/-- Equal images with imaginary parts less than `1` apart have equal imaginary parts. -/
theorem im_eq_of {z w : ℂ} (h : torusMk z = torusMk w) (hr : |z.im - w.im| < 1) :
    z.im = w.im := by
  obtain ⟨-, ⟨n, hn⟩⟩ := (mem_lattice_iff _).1 ((torusMk_eq_iff z w).1 h)
  rw [Complex.sub_im] at hn
  rw [hn, ← Int.cast_abs] at hr
  have : |n| < 1 := by exact_mod_cast hr
  have : n = 0 := by rw [abs_lt] at this; omega
  subst this
  simp at hn; linarith

/-- The interior of the disc goes into the open square `|Re|, |Im| < ½`. -/
theorem interior_bound (x : ℂ) (hx : ‖x‖ < 1) :
    |(rot (dmap x)).re| < 1 / 2 ∧ |(rot (dmap x)).im| < 1 / 2 := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp [dmap]
  have hσ := sig_pos h0
  have hr : 0 ≤ ‖x‖ / sig x := by positivity
  have key : ∀ v : ℝ, |v| ≤ sig x → |‖x‖ / sig x * v / 2| < 1 / 2 := by
    intro v hv
    rw [abs_div, abs_mul, abs_of_nonneg hr, abs_two]
    have : ‖x‖ / sig x * |v| ≤ ‖x‖ := by
      calc ‖x‖ / sig x * |v| ≤ ‖x‖ / sig x * sig x := by gcongr
        _ = ‖x‖ := by field_simp
    linarith
  have e1 : (rot (dmap x)).re = ‖x‖ / sig x * (x.re + x.im) / 2 := by
    simp [dmap_re, dmap_im]; ring
  have e2 : (rot (dmap x)).im = ‖x‖ / sig x * (x.im - x.re) / 2 := by
    simp [dmap_re, dmap_im]; ring
  rw [e1, e2]
  exact ⟨key _ ((abs_add_le _ _).trans (le_of_eq rfl)),
    key _ ((abs_sub _ _).trans (by rw [sig, add_comm]))⟩

/-- `|β(t)| < ½` on the open edge. -/
theorem abs_beta_lt {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : |beta t| < 1 / 2 := by
  have hpi := Real.pi_pos
  have hc : 0 < Real.cos (Real.pi / 2 * t) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have hs : 0 < Real.sin (Real.pi / 2 * t) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  rw [beta, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * _), div_lt_iff₀ (by positivity)]
  rw [abs_lt]; constructor <;> nlinarith

/-- `β` is injective on the open edge. -/
theorem beta_inj {t t' : ℝ} (h0 : 0 < t) (h1 : t < 1) (h0' : 0 < t') (h1' : t' < 1)
    (h : beta t = beta t') : t = t' := by
  have hpi := Real.pi_pos
  have hc : 0 < Real.cos (Real.pi / 2 * t) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have hs : 0 < Real.sin (Real.pi / 2 * t) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  have hc' : 0 < Real.cos (Real.pi / 2 * t') :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have hs' : 0 < Real.sin (Real.pi / 2 * t') :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  unfold beta at h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  have hsin : Real.sin (Real.pi / 2 * t - Real.pi / 2 * t') = 0 := by
    rw [Real.sin_sub]; nlinarith
  rw [Real.sin_eq_zero_iff_of_lt_of_lt (by nlinarith) (by nlinarith)] at hsin
  have : Real.pi / 2 * (t - t') = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · linarith

/-- A genus-1 gluing code is `none` (a vertex) or names edge pair `0` at a parameter in
`(0, 1)`. -/
theorem code_cases (x : ℂ) : polygonEdgeCode 1 x = none ∨
    ∃ b t, 0 < t ∧ t < 1 ∧ polygonEdgeCode 1 x = some (0, b, t) := by
  set u := 4 * ((1 : ℕ) : ℝ) * Int.fract (Complex.arg x / (2 * Real.pi)) with hu
  have hcode : polygonEdgeCode 1 x = if Int.fract u = 0 then none else
      some (⌊u⌋₊ / 4, ⌊u⌋₊ % 2 == 1,
        if ⌊u⌋₊ % 4 < 2 then Int.fract u else 1 - Int.fract u) := rfl
  have hu0 : 0 ≤ u := by
    rw [hu]; have := Int.fract_nonneg (Complex.arg x / (2 * Real.pi)); positivity
  have hu4 : u < 4 := by
    rw [hu]; have := Int.fract_lt_one (Complex.arg x / (2 * Real.pi)); push_cast
    linarith
  have hk4 : ⌊u⌋₊ < 4 := (Nat.floor_lt hu0).2 (by exact_mod_cast hu4)
  rw [hcode]
  by_cases hF : Int.fract u = 0
  · left; rw [if_pos hF]
  · right
    rw [if_neg hF, Nat.div_eq_of_lt hk4]
    have h0 : 0 < Int.fract u := lt_of_le_of_ne (Int.fract_nonneg u) (Ne.symm hF)
    have h1 := Int.fract_lt_one u
    split_ifs
    · exact ⟨_, _, h0, h1, rfl⟩
    · exact ⟨_, _, by linarith, by linarith, rfl⟩

/-- Distinct gluing codes name distinct points of the torus. -/
theorem Phi_inj_aux {c c' : Option (ℕ × Bool × ℝ)}
    (hc : c = none ∨ ∃ b t, 0 < t ∧ t < 1 ∧ c = some (0, b, t))
    (hc' : c' = none ∨ ∃ b t, 0 < t ∧ t < 1 ∧ c' = some (0, b, t))
    (h : Phi c = Phi c') : c = c' := by
  rcases hc with rfl | ⟨b, t, ht0, ht1, rfl⟩ <;>
    rcases hc' with rfl | ⟨b', t', ht0', ht1', rfl⟩
  · rfl
  · have hb := abs_beta_lt ht0' ht1'
    rw [abs_lt] at hb
    cases b' <;> simp only [Phi] at h
    · have := im_eq_of h (by simp; rw [abs_lt]; constructor <;> linarith)
      simp at this; linarith
    · have := re_eq_of h (by simp; rw [abs_lt]; constructor <;> linarith)
      simp at this; linarith
  · have hb := abs_beta_lt ht0 ht1
    rw [abs_lt] at hb
    cases b <;> simp only [Phi] at h
    · have := im_eq_of h (by simp; rw [abs_lt]; constructor <;> linarith)
      simp at this; linarith
    · have := re_eq_of h (by simp; rw [abs_lt]; constructor <;> linarith)
      simp at this; linarith
  · have hb := abs_beta_lt ht0 ht1
    have hb' := abs_beta_lt ht0' ht1'
    rw [abs_lt] at hb hb'
    cases b <;> cases b' <;> simp only [Phi] at h
    · have := im_eq_of h (by simp; rw [abs_lt]; constructor <;> linarith)
      simp at this; rw [beta_inj ht0 ht1 ht0' ht1' this]
    · have := re_eq_of h (by simp; rw [abs_lt]; constructor <;> linarith)
      simp at this; linarith
    · have := re_eq_of h (by simp; rw [abs_lt]; constructor <;> linarith)
      simp at this; linarith
    · have := re_eq_of h (by simp; rw [abs_lt]; constructor <;> linarith)
      simp at this; rw [beta_inj ht0 ht1 ht0' ht1' (by linarith)]

/-- No point of the open square is named by a gluing code. -/
theorem Phi_ne_interior (c : Option (ℕ × Bool × ℝ)) (p : ℂ) (hr : |p.re| < 1 / 2)
    (hi : |p.im| < 1 / 2) : torusMk p ≠ Phi c := by
  intro h
  rw [abs_lt] at hr hi
  rcases c with _ | ⟨_, b, t⟩
  · have := re_eq_of h (by simp; rw [abs_lt]; constructor <;> linarith)
    simp at this; linarith
  · cases b <;> simp only [Phi] at h
    · have := re_eq_of h (by simp; rw [abs_lt]; constructor <;> linarith)
      simp at this; linarith
    · have := im_eq_of h (by simp; rw [abs_lt]; constructor <;> linarith)
      simp at this; linarith

/-- The map of the disc onto the torus identifies only points of the polygon model that are
identified. -/
theorem G0_inj {x y : Disc} (h : G0 x = G0 y) : polygonCode 1 x = polygonCode 1 y := by
  have hx1 : ‖(x : ℂ)‖ ≤ 1 := by
    have := x.2; rwa [Metric.mem_closedBall, dist_zero_right] at this
  have hy1 : ‖(y : ℂ)‖ ≤ 1 := by
    have := y.2; rwa [Metric.mem_closedBall, dist_zero_right] at this
  unfold polygonCode
  by_cases hx : ‖(x : ℂ)‖ < 1 <;> by_cases hy : ‖(y : ℂ)‖ < 1 <;>
    simp only [hx, hy, if_true, if_false]
  · obtain ⟨a1, a2⟩ := interior_bound _ hx
    obtain ⟨b1, b2⟩ := interior_bound _ hy
    rw [abs_lt] at a1 a2 b1 b2
    have e1 := re_eq_of h (by rw [abs_lt]; constructor <;> linarith)
    have e2 := im_eq_of h (by rw [abs_lt]; constructor <;> linarith)
    have e : rot (dmap x) = rot (dmap y) := Complex.ext e1 e2
    have e' : dmap x = dmap y := by
      apply Complex.ext
      · have := congrArg Complex.re e; have := congrArg Complex.im e; simp at *; linarith
      · have := congrArg Complex.re e; have := congrArg Complex.im e; simp at *; linarith
    congr 1
    calc (x : ℂ) = emap (dmap x) := (emap_dmap _).symm
      _ = emap (dmap y) := by rw [e']
      _ = y := emap_dmap _
  · exfalso
    obtain ⟨a1, a2⟩ := interior_bound _ hx
    exact Phi_ne_interior _ _ a1 a2 (h.trans (G0_boundary y (by linarith)))
  · exfalso
    obtain ⟨a1, a2⟩ := interior_bound _ hy
    exact Phi_ne_interior _ _ a1 a2 (h.symm.trans (G0_boundary x (by linarith)))
  · rw [G0_boundary x (by linarith), G0_boundary y (by linarith)] at h
    rw [Phi_inj_aux (code_cases _) (code_cases _) h]

/-- Every point of the torus comes from the disc. -/
theorem G0_surj : Function.Surjective G0 := by
  intro q
  obtain ⟨w, rfl⟩ := surjective_torusMk q
  set a := w.re - round w.re
  set b := w.im - round w.im
  have ha : |a| ≤ 1 / 2 := abs_sub_round w.re
  have hb : |b| ≤ 1 / 2 := abs_sub_round w.im
  set p : ℂ := ⟨a - b, a + b⟩
  have hσ : sig p ≤ 1 := by
    simp only [sig, p]
    rw [abs_le] at ha hb
    rcases abs_cases (a - b) with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
      rcases abs_cases (a + b) with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h1, h2] <;> linarith
  have hnorm : ‖emap p‖ ≤ 1 := by
    rcases eq_or_ne p 0 with h0 | h0
    · simp [h0, emap]
    have hn := norm_pos_iff.2 h0
    rw [emap, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (sig_nonneg p) hn.le)]
    field_simp
    exact hσ
  refine ⟨⟨emap p, by rwa [Metric.mem_closedBall, dist_zero_right]⟩, ?_⟩
  unfold G0
  rw [dmap_emap]
  refine torusMk_eq_of _ _ (-round w.re) (-round w.im) ?_ ?_ <;> simp [p, a, b] <;> ring

/-- The genus-1 polygon model onto the torus, induced by `G0`. -/
def Gbar : ClosedSurface 1 → Tor :=
  Quotient.lift G0 fun _ _ h => G0_wd h

/-- The induced map of the polygon model is continuous. -/
theorem continuous_Gbar : Continuous Gbar :=
  continuous_G0.quotient_lift _

/-- The induced map of the polygon model is bijective. -/
theorem bijective_Gbar : Function.Bijective Gbar := by
  constructor
  · intro a b h
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    exact Quotient.sound (G0_inj h)
  · intro q
    obtain ⟨x, rfl⟩ := G0_surj q
    exact ⟨Quotient.mk _ x, rfl⟩

/-- The polygon model is compact, a quotient of the closed disc. -/
scoped instance : CompactSpace (ClosedSurface 1) :=
  inferInstanceAs (CompactSpace (Quotient (Setoid.ker (polygonCode 1))))

/-- The polygon model of genus `1` is homeomorphic to the torus `ℂ ⧸ (ℤ ⊕ iℤ)`. -/
def polygonHomeomorph : ClosedSurface 1 ≃ₜ Tor :=
  continuous_Gbar.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Gbar bijective_Gbar)

/-- The closed genus-1 surface as a bordered surface with no holes. -/
def torusBordered : BorderedSurface where
  genus := 1
  holes := 0
  hole i := Fin.elim0 i
  isEmbedding_hole i := Fin.elim0 i
  pairwise_disjoint_hole i := Fin.elim0 i

/-- The carrier of `torusBordered` is the whole polygon model. -/
def torusBorderedHomeomorph : torusBordered.Carrier ≃ₜ ClosedSurface 1 where
  toFun x := x.1
  invFun x := ⟨x, fun i => Fin.elim0 i⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

/-- `ℂ ⧸ (ℤ ⊕ iℤ)` has genus `1`. -/
theorem hasGenus_tor : Surface.HasGenus Tor 1 :=
  ⟨torusBordered, rfl, ⟨polygonHomeomorph.symm.trans torusBorderedHomeomorph.symm⟩⟩

/-- The torus `ℂ ⧸ Λ`, `Λ = ℤ ⊕ τℤ` at `τ = i ∈ H`, as a genus-1 Riemann surface (a point of
`M_1`): charts are the local inverses of `ℂ → ℂ ⧸ Λ`, and the genus-1 polygon model is
homeomorphic to it (`polygonHomeomorph`, the square with opposite sides glued).
See more: Dijkgraaf, *A geometrical approach to two-dimensional conformal field theory* (thesis),
§3.3, p. 35 (pdf p. 47), prose, where the torus is introduced as `ℂ/Λ`.
Not formalized here: `¬ Surface.HasGenus Tor 0`. -/
def squareTorus : GenusRiemannSurface 1 where
  carrier := Tor
  hasGenus := hasGenus_tor

/-- The source's first statement about the torus `ℂ ⧸ (ℤ ⊕ τℤ)`, at `τ = i`: on the carrier
the identifications `z ∼ z + 1 ∼ z + τ` hold.
See more: Dijkgraaf, thesis, §3.3, p. 35 (pdf p. 47), where the torus is described by the
identifications `z ∼ z + 1 ∼ z + τ`. -/
theorem squareTorus_first_identifications (z : ℂ) :
    (torusMk z : squareTorus.carrier) = torusMk (z + 1) ∧
      (torusMk z : squareTorus.carrier) = torusMk (z + Complex.I) :=
  ⟨torusMk_eq_of _ _ (-1) 0 (by simp) (by simp), torusMk_eq_of _ _ 0 (-1) (by simp) (by simp)⟩

/-- Only the lattice is identified: `π` is injective on the open unit square
`|Re z| < ½`, `|Im z| < ½`, so the carrier is not a point or a finite set. -/
theorem squareTorus_sep_injOn :
    Set.InjOn (torusMk : ℂ → squareTorus.carrier) {z | |z.re| < 1 / 2 ∧ |z.im| < 1 / 2} := by
  rintro z ⟨h1, h2⟩ w ⟨h3, h4⟩ h
  rw [abs_lt] at h1 h2 h3 h4
  exact Complex.ext (re_eq_of h (by rw [abs_lt]; constructor <;> linarith))
    (im_eq_of h (by rw [abs_lt]; constructor <;> linarith))

/-- `0` and `¼` are distinct points of the carrier. -/
theorem squareTorus_sep_ne :
    (torusMk 0 : squareTorus.carrier) ≠ torusMk ((1 / 4 : ℝ) : ℂ) := by
  intro h
  have h0 : (0 : ℂ) ∈ {z : ℂ | |z.re| < 1 / 2 ∧ |z.im| < 1 / 2} := by
    simp only [Set.mem_setOf_eq, Complex.zero_re, Complex.zero_im, abs_zero]; norm_num
  have h1 : ((1 / 4 : ℝ) : ℂ) ∈ {z : ℂ | |z.re| < 1 / 2 ∧ |z.im| < 1 / 2} := by
    simp only [Set.mem_setOf_eq, Complex.ofReal_re, Complex.ofReal_im, abs_zero]
    norm_num [abs_of_pos]
  have := congrArg Complex.re (squareTorus_sep_injOn h0 h1 h)
  norm_num at this

/-- The carrier is compact: the torus is a closed surface. -/
theorem squareTorus_sep_compact : CompactSpace squareTorus.carrier :=
  polygonHomeomorph.compactSpace

/-- `π` is holomorphic. -/
theorem mdifferentiable_torusMk : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) torusMk := by
  intro z
  rw [mdifferentiableAt_iff]
  refine ⟨continuous_torusMk.continuousAt, ?_⟩
  have h : writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) z torusMk =
      fun w => (localSection (rep (torusMk z))).symm (torusMk w) := by
    ext w
    simp [writtenInExtChartAt, chartAt_self_eq]
    rfl
  rw [h]
  refine ((contDiffAt_lift (n := 1) _ z ?_).differentiableAt one_ne_zero).differentiableWithinAt
  exact mem_chart_source ℂ (torusMk z)

/-- A self-map of the torus covered by a holomorphic map of `ℂ` is holomorphic. -/
theorem mdifferentiable_of_lift (f : Tor → Tor) (g : ℂ → ℂ) (hg : Differentiable ℂ g)
    (hfg : ∀ z, f (torusMk z) = torusMk (g z)) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := by
  intro q
  have he : chartAt ℂ q ∈ atlas ℂ Tor := chart_mem_atlas ℂ q
  have hq : q ∈ (chartAt ℂ q).source := mem_chart_source ℂ q
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (torusMk ∘ g ∘ chartAt ℂ q) q :=
    (mdifferentiable_torusMk _).comp q
      ((mdifferentiableAt_iff_differentiableAt.2 (hg _)).comp q (mdifferentiableAt_atlas he hq))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt ℂ q).open_source.mem_nhds hq] with p hp
  have : torusMk (chartAt ℂ q p) = p := (localSection (rep q)).right_inv hp
  change f p = torusMk (g (chartAt ℂ q p))
  rw [← hfg, this]

/-- Multiplication by a unit `w` of `ℤ[i]` preserves `ℤ ⊕ iℤ`. -/
theorem mul_mem_lattice {w : ℂ} (hw : w = Complex.I ∨ w = -Complex.I) (z : ℂ)
    (hz : z ∈ gaussPair.lattice) : w * z ∈ gaussPair.lattice := by
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := (mem_lattice_iff z).1 hz
  rw [mem_lattice_iff]
  rcases hw with rfl | rfl
  · exact ⟨⟨-n, by simp [hn]⟩, ⟨m, by simp [hm]⟩⟩
  · exact ⟨⟨n, by simp [hn]⟩, ⟨-m, by simp [hm]⟩⟩

/-- The map of the torus induced by multiplication by `w = ±i`. -/
def mulT (w : ℂ) (hw : w = Complex.I ∨ w = -Complex.I) : Tor → Tor :=
  QuotientAddGroup.map _ _ (AddMonoidHom.mulLeft w) fun z hz => by
    rw [AddSubgroup.mem_comap]; exact mul_mem_lattice hw z hz

/-- `mulT w (π z) = π (w z)`. -/
theorem mulT_mk (w : ℂ) (hw : w = Complex.I ∨ w = -Complex.I) (z : ℂ) :
    mulT w hw (torusMk z) = torusMk (w * z) := rfl

/-- The rotation `z ↦ iz` of the square torus, with inverse `z ↦ -iz`, as a biholomorphism. -/
def rotBiholomorph : RiemannSurface.Biholomorph Tor Tor where
  toFun := mulT Complex.I (Or.inl rfl)
  invFun := mulT (-Complex.I) (Or.inr rfl)
  left_inv q := by
    obtain ⟨z, rfl⟩ := surjective_torusMk q
    rw [mulT_mk, mulT_mk, ← mul_assoc]
    congr 1
    ring_nf; simp
  right_inv q := by
    obtain ⟨z, rfl⟩ := surjective_torusMk q
    rw [mulT_mk, mulT_mk, ← mul_assoc]
    congr 1
    ring_nf; simp
  mdifferentiable_toFun :=
    mdifferentiable_of_lift _ _ (differentiable_id.const_mul _) (mulT_mk _ _)
  mdifferentiable_invFun :=
    mdifferentiable_of_lift _ _ (differentiable_id.const_mul _) (mulT_mk _ _)

/-- At `τ = i` the torus has the extra automorphism `z ↦ iz` of order `4` (the source's
automorphism group `ℤ₄` at the fixed point `τ = i` of `M_1`): a biholomorphism of the carrier
whose fourth power is the identity and whose square is not.
See more: Dijkgraaf, thesis, §3.3, p. 35 (pdf p. 47), which lists the special points
`τ = i, ω, i∞` of `M_1` together with their automorphism groups `ℤ₄, ℤ₆, ℤ`. -/
theorem squareTorus_first_automorphism :
    ∃ φ : RiemannSurface.Biholomorph squareTorus.carrier squareTorus.carrier,
      (∀ z, φ.toEquiv (torusMk z) = torusMk (Complex.I * z)) ∧
      (∀ q, φ.toEquiv (φ.toEquiv (φ.toEquiv (φ.toEquiv q))) = q) ∧
      ∃ q, φ.toEquiv (φ.toEquiv q) ≠ q := by
  refine ⟨rotBiholomorph, mulT_mk Complex.I (Or.inl rfl), ?_, ⟨torusMk ((1 / 4 : ℝ) : ℂ), ?_⟩⟩
  · intro q
    obtain ⟨z, rfl⟩ := surjective_torusMk q
    change mulT Complex.I (Or.inl rfl) (mulT Complex.I (Or.inl rfl) (mulT Complex.I (Or.inl rfl)
      (mulT Complex.I (Or.inl rfl) (torusMk z)))) = _
    simp only [mulT_mk]
    congr 1
    ring_nf; simp
  · change mulT Complex.I (Or.inl rfl) (mulT Complex.I (Or.inl rfl) (torusMk _)) ≠ _
    simp only [mulT_mk]
    intro h
    have h0 : -((1 / 4 : ℝ) : ℂ) ∈ {z : ℂ | |z.re| < 1 / 2 ∧ |z.im| < 1 / 2} := by
      simp only [Set.mem_setOf_eq, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, abs_neg, abs_zero]
      norm_num [abs_of_pos]
    have h1 : ((1 / 4 : ℝ) : ℂ) ∈ {z : ℂ | |z.re| < 1 / 2 ∧ |z.im| < 1 / 2} := by
      simp only [Set.mem_setOf_eq, Complex.ofReal_re, Complex.ofReal_im, abs_zero]
      norm_num [abs_of_pos]
    have e : Complex.I * (Complex.I * ((1 / 4 : ℝ) : ℂ)) = -((1 / 4 : ℝ) : ℂ) := by
      ring_nf; simp
    rw [e] at h
    have := congrArg Complex.re (squareTorus_sep_injOn h0 h1 h)
    norm_num at this

/-- The changes of charts of the torus are real-smooth: the torus is a smooth real surface. -/
scoped instance isManifoldRealTor : IsManifold 𝓘(ℝ, ℂ) ∞ Tor := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨a, rfl⟩ ⟨b, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
    preimage_id_eq, id_eq, inter_univ, Function.id_comp, Function.comp_id,
    OpenPartialHomeomorph.symm_symm]
  intro z hz
  have hz' : z ∈ (localSection a).source ∧
      localSection a z ∈ (localSection b).symm.source := by
    simpa [OpenPartialHomeomorph.trans_source] using hz
  have h : ContDiffAt ℂ ∞ (fun w => (localSection b).symm (torusMk w)) z :=
    contDiffAt_lift b z hz'.2
  exact (h.restrict_scalars ℝ).contDiffWithinAt

/-- A local lift `w ↦ (localSection a)⁻¹ (π w)` has real derivative the identity: it is a
translation near every point. -/
theorem fderivWithin_torusLift (a w : ℂ) (hw : torusMk w ∈ (localSection a).target) :
    fderivWithin ℝ (fun w => (localSection a).symm (torusMk w)) (range 𝓘(ℝ, ℂ)) w =
      ContinuousLinearMap.id ℝ ℂ := by
  rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  exact (((hasFDerivAt_id w).add_const _).congr_of_eventuallyEq
    (eventuallyEq_lift a w hw)).fderiv

/-- A point of the torus is the image of its coordinate in its own chart. -/
theorem torusMk_chartAt (q : Tor) : torusMk (chartAt ℂ q q) = q :=
  (localSection (rep q)).right_inv (mem_chart_source ℂ q)

/-- The tangent coordinate changes of the torus are the identity. -/
theorem torus_coordChange_achart (x x' z : Tor) (hz₀ : z ∈ (chartAt ℂ x).source)
    (hz : z ∈ (chartAt ℂ x').source) :
    (tangentBundleCore 𝓘(ℝ, ℂ) Tor).coordChange (achart ℂ x) (achart ℂ x') z =
      ContinuousLinearMap.id ℝ ℂ := by
  rw [tangentBundleCore_coordChange_achart]
  have hw : torusMk (chartAt ℂ x z) ∈ (localSection (rep x')).target := by
    rw [show torusMk (chartAt ℂ x z) = z from (localSection (rep x)).right_inv hz₀]
    exact hz
  exact fderivWithin_torusLift (rep x') _ hw

/-- Multiplication by `i` on every tangent space of the torus. -/
def torusJ : ∀ q : Tor, TangentSpace 𝓘(ℝ, ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) q :=
  fun _ => ContinuousLinearMap.mul ℝ ℂ Complex.I

/-- Each chart of the torus has real derivative the identity at every point of its domain. -/
theorem hasMFDerivAt_chartAt_torus (x y : Tor) (hy : y ∈ (chartAt ℂ x).source) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ x) y (ContinuousLinearMap.id ℝ ℂ) := by
  refine ⟨(chartAt ℂ x).continuousAt hy, ?_⟩
  have hw : torusMk (chartAt ℂ y y) ∈ (localSection (rep x)).target := by
    rw [torusMk_chartAt]
    exact hy
  rw [modelWithCornersSelf_coe, range_id]
  show HasFDerivWithinAt (fun w : ℂ => (localSection (rep x)).symm (torusMk w))
    (ContinuousLinearMap.id ℝ ℂ) univ (chartAt ℂ y y)
  exact (((hasFDerivAt_id _).add_const _).congr_of_eventuallyEq
    (eventuallyEq_lift (rep x) _ hw)).hasFDerivWithinAt

/-- `J = i·` on the torus squares to `-1`. -/
theorem torusJ_comp_self (q : Tor) :
    (torusJ q).comp (torusJ q) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℂ) q) :=
  ContinuousLinearMap.ext fun (v : ℂ) =>
    show Complex.I * (Complex.I * v) = -v by rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]

/-- `J = i·` on the torus is an integrable almost complex structure: in every chart of the torus
(a local inverse of `π`) it is multiplication by `i`. -/
theorem isIntegrableAlmostComplexStructure_torusJ :
    IsIntegrableAlmostComplexStructure (E := ℂ) (M := Tor) torusJ where
  comp_self := torusJ_comp_self
  contMDiff x₀ := by
    rw [Bundle.contMDiffAt_section]
    refine (contMDiffAt_const (c := ContinuousLinearMap.mul ℝ ℂ Complex.I)).congr_of_eventuallyEq
      ?_
    filter_upwards [(chartAt ℂ x₀).open_source.mem_nhds (mem_chart_source ℂ x₀)] with x hx
    rw [hom_trivializationAt_apply]
    simp only [ContinuousLinearMap.inCoordinates]
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx,
      TangentBundle.symmL_trivializationAt_eq_core hx,
      torus_coordChange_achart x x₀ x (mem_chart_source ℂ x) hx,
      torus_coordChange_achart x₀ x x hx (mem_chart_source ℂ x)]
    rfl
  exists_chart x := by
    refine ⟨chartAt ℂ x, IsManifold.chart_mem_maximalAtlas x, mem_chart_source ℂ x, ?_⟩
    intro y hy v
    rw [(hasMFDerivAt_chartAt_torus x y hy).mfderiv]
    rfl

/-- A fact about the carriers only (`J` is not mentioned): the identity chart covers `ℂ`; no chart
covers the compact torus. -/
theorem torus_separation :
    (∀ e : OpenPartialHomeomorph Tor ℂ, e.source ≠ univ) ∧
      (chartAt ℂ (0 : ℂ)).source = univ := by
  refine ⟨fun e he => ?_, rfl⟩
  have hc : CompactSpace Tor := squareTorus_sep_compact
  have hcpt : IsCompact e.target := by
    rw [← e.image_source_eq_target, he]
    exact isCompact_univ.image_of_continuousOn (he ▸ e.continuousOn)
  have hne : e.target.Nonempty := ⟨e (torusMk 0), e.map_source (he ▸ mem_univ _)⟩
  have huniv : e.target = univ := IsClopen.eq_univ ⟨hcpt.isClosed, e.open_target⟩ hne
  exact noncompact_univ ℂ (huniv ▸ hcpt)

/-- Sign convention only, as on `ℂ`; no non-example: `J = -i·` is itself integrable on the torus
(through the conjugate charts; not proved here); the chart of the torus at `π 0` does not
put it in standard form. -/
theorem torus_neg_I_competitor :
    ¬ ∀ y ∈ (chartAt ℂ (torusMk 0)).source, ∀ v : TangentSpace 𝓘(ℝ, ℂ) y,
      (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (torusMk 0)) y
          (ContinuousLinearMap.mul ℝ ℂ (-Complex.I) v)) =
        Complex.I • (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (torusMk 0)) y v) := by
  intro h
  have hy := mem_chart_source ℂ (torusMk 0)
  have := h _ hy (1 : ℂ)
  rw [(hasMFDerivAt_chartAt_torus _ _ hy).mfderiv] at this
  have h' : -Complex.I * 1 = Complex.I * (1 : ℂ) := this
  norm_num [Complex.ext_iff] at h'

/-- The real-linear shear `(x, y) ↦ (x + y, y)` of `ℂ = ℝ²`, as a linear equivalence. -/
def torusShearLinear : ℂ ≃ₗ[ℝ] ℂ where
  toFun z := ⟨z.re + z.im, z.im⟩
  invFun z := ⟨z.re - z.im, z.im⟩
  map_add' z w := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.add_im]
      ring
    · simp only [Complex.add_im]
  map_smul' c z := by
    apply Complex.ext
    · simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul, RingHom.id_apply]
      ring
    · simp only [Complex.smul_im, smul_eq_mul, RingHom.id_apply]
  left_inv z := by
    apply Complex.ext
    · show z.re + z.im - z.im = z.re
      ring
    · rfl
  right_inv z := by
    apply Complex.ext
    · show z.re - z.im + z.im = z.re
      ring
    · rfl

/-- The shear `(x, y) ↦ (x + y, y)` of `ℂ`, as a continuous real-linear equivalence. It is not
complex-linear. -/
def torusShear : ℂ ≃L[ℝ] ℂ := torusShearLinear.toContinuousLinearEquiv

/-- The shear in coordinates. -/
theorem torusShear_apply (z : ℂ) : torusShear z = ⟨z.re + z.im, z.im⟩ := rfl

/-- The inverse shear in coordinates. -/
theorem torusShear_symm_apply (z : ℂ) : torusShear.symm z = ⟨z.re - z.im, z.im⟩ := rfl

/-- The constant complex structure `J_A = A⁻¹ ∘ i· ∘ A` on `ℂ = ℝ²`, for the shear `A`:
`J_A (x, y) = (-x - 2 y, x + y)`. -/
def shearJ : ℂ →L[ℝ] ℂ :=
  (torusShear.symm : ℂ →L[ℝ] ℂ).comp
    ((ContinuousLinearMap.mul ℝ ℂ Complex.I).comp (torusShear : ℂ →L[ℝ] ℂ))

/-- `J_A` in coordinates. -/
theorem shearJ_apply (v : ℂ) : shearJ v = ⟨-v.re - 2 * v.im, v.re + v.im⟩ := by
  change torusShear.symm (Complex.I * torusShear v) = _
  rw [torusShear_apply, torusShear_symm_apply]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  · simp only [Complex.mul_im, Complex.I_re, Complex.I_im]
    ring

/-- The sheared field `J_A` on every tangent space of the torus. -/
def torusShearJ : ∀ q : Tor, TangentSpace 𝓘(ℝ, ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) q :=
  fun _ => shearJ

/-- The shear is real-smooth with real-smooth inverse: it lies in the `C^∞` groupoid of `ℝ²`. -/
theorem torusShear_mem_contDiffGroupoid :
    torusShear.toHomeomorph.toOpenPartialHomeomorph ∈ contDiffGroupoid ∞ 𝓘(ℝ, ℂ) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  refine ⟨?_, ?_⟩
  · simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp_id, Function.id_comp]
    exact torusShear.contDiff.contDiffOn
  · simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp_id, Function.id_comp]
    exact torusShear.symm.contDiff.contDiffOn

/-- A chart of the smooth maximal atlas of the torus followed by a smooth change of coordinate of
`ℝ²` is again a chart of the smooth maximal atlas. -/
theorem torus_trans_mem_maximalAtlas {e : OpenPartialHomeomorph Tor ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ Tor) {S : OpenPartialHomeomorph ℂ ℂ}
    (hS : S ∈ contDiffGroupoid ∞ 𝓘(ℝ, ℂ)) :
    e ≫ₕ S ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ Tor := by
  intro e' he'
  obtain ⟨h1, h2⟩ := he e' he'
  constructor
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid ∞ 𝓘(ℝ, ℂ)).trans ((contDiffGroupoid ∞ 𝓘(ℝ, ℂ)).symm hS) h1
  · rw [← OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid ∞ 𝓘(ℝ, ℂ)).trans h2 hS

/-- The sheared chart `A ∘ φ` of the torus at `x` has real derivative the shear `A`. -/
theorem hasMFDerivAt_shearChart (x y : Tor) (hy : y ∈ (chartAt ℂ x).source) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ x ≫ₕ torusShear.toHomeomorph.toOpenPartialHomeomorph)
      y ((torusShear : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.id ℝ ℂ)) :=
  (torusShear : ℂ →L[ℝ] ℂ).hasMFDerivAt.comp y (hasMFDerivAt_chartAt_torus x y hy)

/-- `J_A` on the torus is an integrable almost complex structure: it is put in standard form by
the sheared charts `A ∘ φ`, which lie in the smooth maximal atlas. -/
theorem isIntegrableAlmostComplexStructure_torusShearJ :
    IsIntegrableAlmostComplexStructure (E := ℂ) (M := Tor) torusShearJ := {
  comp_self := fun _ => ContinuousLinearMap.ext fun (v : ℂ) => by
    show shearJ (shearJ v) = -v
    rw [shearJ_apply, shearJ_apply]
    apply Complex.ext
    · simp only [Complex.neg_re]
      ring
    · simp only [Complex.neg_im]
      ring
  contMDiff := fun x₀ => by
    rw [Bundle.contMDiffAt_section]
    refine (contMDiffAt_const (c := shearJ)).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt ℂ x₀).open_source.mem_nhds (mem_chart_source ℂ x₀)] with x hx
    rw [hom_trivializationAt_apply]
    simp only [ContinuousLinearMap.inCoordinates]
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx,
      TangentBundle.symmL_trivializationAt_eq_core hx,
      torus_coordChange_achart x x₀ x (mem_chart_source ℂ x) hx,
      torus_coordChange_achart x₀ x x hx (mem_chart_source ℂ x)]
    rfl
  exists_chart := fun x => by
    refine ⟨chartAt ℂ x ≫ₕ torusShear.toHomeomorph.toOpenPartialHomeomorph,
      torus_trans_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)
        torusShear_mem_contDiffGroupoid, ⟨mem_chart_source ℂ x, trivial⟩, ?_⟩
    intro y hy v
    rw [(hasMFDerivAt_shearChart x y hy.1).mfderiv]
    show torusShear (shearJ v) = Complex.I * torusShear v
    exact torusShear.apply_symm_apply _ }

end RiemannSurfaceModuliModels

namespace RiemannSurfaceModuliModels

open OnePoint Canon.Models.RiemannSphereOnePoint
open scoped Canon.Models.RiemannSphereOnePoint

/-- The nodal rational curve, a point of `M̄_{1,1}`: Dijkgraaf's torus pinched as `τ → i∞`.
See more: Dijkgraaf, thesis, §3.3, p. 35 (pdf p. 47), prose describing the degeneration of the
torus as `τ → i∞`.
The term: the normalisation `ℙ¹ = OnePoint ℂ` of genus `0`, one node
`0 ∼ ∞` (the two ends of the pinched tube), and the marked point `1`; arithmetic genus
`0 + 1 + 1 − 1 = 1`. -/
def nodalRationalCurve : StableNodalCurve 1 1 where
  carrier := OnePoint ℂ
  nodes := 1
  node _ := (((0 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ))
  mark _ := ((1 : ℂ) : OnePoint ℂ)
  injective_branch := nodal_injective_branch
  injective_mark a b _ := Subsingleton.elim a b
  mark_ne_branch := nodal_mark_ne_branch
  connected := connectedSpace_quot _
  genus_eq := nodal_genus_eq
  stable := nodal_stable

/-- The source's first assertion at the term: the pinched torus is a singular surface on the
boundary of `M_1`, the compactification divisor. Its class lies in `∂M_{1,1}`, with one node and
a normalisation of genus `0`. -/
theorem nodalRationalCurve_mem_compactificationDivisor :
    nodalRationalCurve.nodes = 1 ∧ Surface.HasGenus nodalRationalCurve.carrier 0 ∧
      StableNodalCurve.Moduli.mk nodalRationalCurve ∈
        StableNodalCurve.compactificationDivisor 1 1 :=
  ⟨rfl, hasGenus_sphere, ⟨nodalRationalCurve, rfl, Nat.one_pos⟩⟩

/-- The pinched torus is stable: some curve of `M̄_{1,1}` has one node and a connected normalisation
of genus `0`.  The two branches of the node and the marked point are the three special points that a
sphere needs. -/
theorem exists_pinchedTorus : ∃ C : StableNodalCurve 1 1,
    C.nodes = 1 ∧ ConnectedSpace C.carrier ∧ Surface.HasGenus C.carrier 0 :=
  ⟨nodalRationalCurve, rfl, (inferInstance : ConnectedSpace (OnePoint ℂ)), hasGenus_sphere⟩

/-- The torus with one marked point is stable: some curve of `M̄_{1,1}` has no node.  A component of
genus `1` needs only one special point. -/
theorem exists_markedTorus : ∃ C : StableNodalCurve 1 1,
    C.nodes = 0 ∧ Surface.HasGenus C.carrier 1 := by
  have : ConnectedSpace Tor := surjective_torusMk.connectedSpace continuous_torusMk
  have : CompactSpace Tor := squareTorus_sep_compact
  have hg (p : Tor → Prop) (hp : ∀ q, p q) : Surface.genus {q // p q} = 1 :=
    (surface_genus_congr (subtypeHomeomorphOfForall hp)).trans
      (FurtherTheory.SurfaceGenus.genus_eq hasGenus_tor)
  let _ : Unique (ConnectedComponents Tor) :=
    { default := ConnectedComponents.mk (torusMk 0), uniq := fun _ => Subsingleton.elim _ _ }
  refine ⟨{
    carrier := Tor
    nodes := 0
    node := Fin.elim0
    mark := fun _ => torusMk 0
    injective_branch := fun p => p.1.elim0
    injective_mark := fun a b _ => Subsingleton.elim a b
    mark_ne_branch := fun _ p => p.1.elim0
    connected := Quot.mk_surjective.connectedSpace continuous_quot_mk
    genus_eq := by rw [finsum_unique, hg _ fun _ => Subsingleton.elim _ _, Nat.card_unique]
    stable := fun q _ => ?_ }, rfl, hasGenus_tor⟩
  rw [hg _ fun q' => PreconnectedSpace.connectedComponent_eq_univ q ▸ mem_univ q']
  simp

/-- The glued curve of `nodalRationalCurve` identifies the two branches `0` and `∞` of its node;
the point `0` is not glued to the marked point `1`.
Source of the model (it does not print `0 ∼ ∞`): Dijkgraaf, thesis, §3.3, p. 35 (pdf p. 47),
where the torus degenerates at `τ = i∞`. -/
theorem nodalRationalCurve_glued :
    Quot.mk (fun x y : OnePoint ℂ => ∃ k, nodalRationalCurve.node k = (x, y))
        ((0 : ℂ) : OnePoint ℂ) = Quot.mk _ (∞ : OnePoint ℂ) ∧
      Quot.mk (fun x y : OnePoint ℂ => ∃ k, nodalRationalCurve.node k = (x, y))
        ((0 : ℂ) : OnePoint ℂ) ≠ Quot.mk _ ((1 : ℂ) : OnePoint ℂ) := by
  refine ⟨Quot.sound ⟨(0 : Fin 1), rfl⟩, fun h => ?_⟩
  let f : OnePoint ℂ → Prop := fun x => x = ((0 : ℂ) : OnePoint ℂ) ∨ x = (∞ : OnePoint ℂ)
  have hf : ∀ x y : OnePoint ℂ, (∃ k, nodalRationalCurve.node k = (x, y)) → f x = f y := by
    rintro x y ⟨k, hk⟩
    have hx : x = ((0 : ℂ) : OnePoint ℂ) := (Prod.ext_iff.1 hk).1.symm
    have hy : y = (∞ : OnePoint ℂ) := (Prod.ext_iff.1 hk).2.symm
    subst hx hy
    exact propext ⟨fun _ => Or.inr rfl, fun _ => Or.inl rfl⟩
  have h3 : f ((1 : ℂ) : OnePoint ℂ) := by
    have h2 := congrArg (Quot.lift f hf) h
    change f _ = f _ at h2
    exact h2 ▸ Or.inl rfl
  rcases h3 with h3 | h3
  · exact one_ne_zero (OnePoint.coe_injective h3)
  · exact OnePoint.coe_ne_infty _ h3

/-- The class of `0` in the glued curve of `nodalRationalCurve` is exactly `{0, ∞}`: the node
glues `0` to `∞` and to nothing else. -/
theorem nodalRationalCurve_glued_class (x : OnePoint ℂ) :
    Quot.mk (fun x y : OnePoint ℂ => ∃ k, nodalRationalCurve.node k = (x, y)) x =
        Quot.mk _ ((0 : ℂ) : OnePoint ℂ) ↔
      x = ((0 : ℂ) : OnePoint ℂ) ∨ x = (∞ : OnePoint ℂ) := by
  let f : OnePoint ℂ → Prop := fun x => x = ((0 : ℂ) : OnePoint ℂ) ∨ x = (∞ : OnePoint ℂ)
  have hf : ∀ x y : OnePoint ℂ, (∃ k, nodalRationalCurve.node k = (x, y)) → f x = f y := by
    rintro x y ⟨k, hk⟩
    have hx : x = ((0 : ℂ) : OnePoint ℂ) := (Prod.ext_iff.1 hk).1.symm
    have hy : y = (∞ : OnePoint ℂ) := (Prod.ext_iff.1 hk).2.symm
    subst hx hy
    exact propext ⟨fun _ => Or.inr rfl, fun _ => Or.inl rfl⟩
  constructor
  · intro h
    have h2 := congrArg (Quot.lift f hf) h
    change f x = f _ at h2
    have h0 : f ((0 : ℂ) : OnePoint ℂ) := Or.inl rfl
    rw [← h2] at h0
    exact h0
  · rintro (rfl | rfl)
    · rfl
    · exact (Quot.sound ⟨(0 : Fin 1), rfl⟩).symm

/-- Separation from the degenerate (node-free, smooth) members: no curve of `M̄_{1,1}` without a
node has the class of the nodal rational curve. -/
theorem nodalRationalCurve_ne_of_nodes_eq_zero (C : StableNodalCurve 1 1) (hC : C.nodes = 0) :
    StableNodalCurve.Moduli.mk C ≠ StableNodalCurve.Moduli.mk nodalRationalCurve := fun h => by
  have := StableNodalCurve.Moduli.nodes_eq_of_mk_eq h
  rw [hC] at this
  exact absurd this (by decide)

/-- The degenerate member: `ℙ¹` marked at `0`, `1`, `∞` with no node (classically the one point
of `M̄_{0,3}`; not proved here). It is smooth, so the node clauses are vacuous and its class
is off the compactification divisor. -/
def threePointedSphere : StableNodalCurve 0 3 where
  carrier := OnePoint ℂ
  nodes := 0
  node := Fin.elim0
  mark := ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)]
  injective_branch p := p.1.elim0
  injective_mark := threeMarks_injective
  mark_ne_branch _ p := p.1.elim0
  connected := connectedSpace_quot _
  genus_eq := smooth_genus_eq
  stable := threeMarks_stable _ _

/-- Separation from the degenerate member: the three-pointed sphere has no node and lies off the
compactification divisor, while the nodal rational curve has a node and lies on it. -/
theorem threePointedSphere_separation :
    StableNodalCurve.Moduli.mk threePointedSphere ∉ StableNodalCurve.compactificationDivisor 0 3 ∧
      threePointedSphere.nodes ≠ nodalRationalCurve.nodes :=
  ⟨StableNodalCurve.mk_not_mem_compactificationDivisor _ rfl, by decide⟩

/-- In two spheres side by side each sphere is a connected component. -/
theorem connectedComponent_twoSpheres (s : OnePoint ℂ ⊕ OnePoint ℂ) :
    connectedComponent s = if s.isLeft then range Sum.inl else range Sum.inr := by
  cases s with
  | inl x =>
    exact (isClopen_range_inl.connectedComponent_subset (mem_range_self x)).antisymm
      ((isPreconnected_range continuous_inl).subset_connectedComponent (mem_range_self x))
  | inr x =>
    exact (isClopen_range_inr.connectedComponent_subset (mem_range_self x)).antisymm
      ((isPreconnected_range continuous_inr).subset_connectedComponent (mem_range_self x))

/-- Each of two spheres side by side has genus `0`. -/
theorem genus_twoSpheres (s : OnePoint ℂ ⊕ OnePoint ℂ) :
    Surface.genus (connectedComponent s) = 0 := by
  rw [connectedComponent_twoSpheres]
  cases s with
  | inl x => exact genus_eq_zero_of_homeomorph IsOpenEmbedding.inl.isEmbedding.toHomeomorph.symm
  | inr x => exact genus_eq_zero_of_homeomorph IsOpenEmbedding.inr.isEmbedding.toHomeomorph.symm

/-- A boundary point of `M̄_{0,4}`: two spheres joined at one node, two marks on each.  The
normalisation is not connected; the curve is, after gluing. -/
theorem exists_stableNodalCurve_zero_four :
    ∃ C : StableNodalCurve 0 4, C.nodes = 1 ∧ ¬ ConnectedSpace C.carrier ∧
      StableNodalCurve.Moduli.mk C ∈ StableNodalCurve.compactificationDivisor 0 4 := by
  let i : ConnectedComponents (OnePoint ℂ ⊕ OnePoint ℂ) ≃ Bool :=
    { toFun := fun K => Quotient.liftOn' K Sum.isLeft fun a b (h : connectedComponent a = _) => by
        rw [connectedComponent_twoSpheres, connectedComponent_twoSpheres] at h
        cases a <;> cases b <;> simp only [Sum.isLeft_inl, Sum.isLeft_inr, if_true,
          Bool.false_eq_true, if_false] at h ⊢
        · exact absurd (h ▸ mem_range_self (∞ : OnePoint ℂ) :
            (Sum.inl ∞ : OnePoint ℂ ⊕ OnePoint ℂ) ∈ range Sum.inr) (by simp)
        · exact absurd (h ▸ mem_range_self (∞ : OnePoint ℂ) :
            (Sum.inr ∞ : OnePoint ℂ ⊕ OnePoint ℂ) ∈ range Sum.inl) (by simp)
      invFun := fun b => ConnectedComponents.mk (if b then Sum.inl ∞ else Sum.inr ∞)
      left_inv := fun K => Quotient.inductionOn' K fun a => by
        refine ConnectedComponents.coe_eq_coe.2 ?_
        rw [connectedComponent_twoSpheres, connectedComponent_twoSpheres]
        cases a <;> rfl
      right_inv := fun b => by cases b <;> rfl }
  have hcard : Nat.card (ConnectedComponents (OnePoint ℂ ⊕ OnePoint ℂ)) = 2 := by
    rw [Nat.card_congr i]; simp
  have hgen : ∀ K : ConnectedComponents (OnePoint ℂ ⊕ OnePoint ℂ),
      Surface.genus {x // ConnectedComponents.mk x = K} = 0 := fun K => by
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe K
    refine genus_eq_zero_of_homeomorph ?_
    refine (Homeomorph.subtype (Homeomorph.refl _) fun _ => ConnectedComponents.coe_eq_coe').trans ?_
    refine (Homeomorph.setCongr (connectedComponent_twoSpheres a)).trans ?_
    cases a with
    | inl x => exact IsOpenEmbedding.inl.isEmbedding.toHomeomorph.symm
    | inr x => exact IsOpenEmbedding.inr.isEmbedding.toHomeomorph.symm
  let m : Fin 4 → OnePoint ℂ ⊕ OnePoint ℂ :=
    ![Sum.inl ((0 : ℂ) : OnePoint ℂ), Sum.inl ((1 : ℂ) : OnePoint ℂ),
      Sum.inr ((0 : ℂ) : OnePoint ℂ), Sum.inr ((1 : ℂ) : OnePoint ℂ)]
  let C : StableNodalCurve 0 4 :=
    { carrier := OnePoint ℂ ⊕ OnePoint ℂ
      nodes := 1
      node := fun _ => (Sum.inl ∞, Sum.inr ∞)
      mark := m
      injective_branch := by
        rintro ⟨j, b⟩ ⟨k, c⟩ h
        have := Subsingleton.elim j k
        subst this
        cases b <;> cases c <;> simp_all
      injective_mark := fun j k h => by fin_cases j <;> fin_cases k <;> simp [m] at h ⊢
      mark_ne_branch := fun j p => by
        rcases p with ⟨k, _ | _⟩ <;> fin_cases j <;> simp [m]
      connected := by
        let r : OnePoint ℂ ⊕ OnePoint ℂ → OnePoint ℂ ⊕ OnePoint ℂ → Prop :=
          fun x y => ∃ _ : Fin 1, (Sum.inl (∞ : OnePoint ℂ), Sum.inr (∞ : OnePoint ℂ)) = (x, y)
        have h : IsConnected (range (Quot.mk r ∘ Sum.inl) ∪ range (Quot.mk r ∘ Sum.inr)) :=
          (isConnected_range (continuous_quot_mk.comp continuous_inl)).union
            ⟨Quot.mk r (Sum.inl ∞), mem_range_self _, ∞, (Quot.sound ⟨0, rfl⟩).symm⟩
            (isConnected_range (continuous_quot_mk.comp continuous_inr))
        refine connectedSpace_iff_univ.2 ?_
        convert h using 1
        refine (eq_univ_of_forall fun q => ?_).symm
        induction q using Quot.inductionOn with
        | _ a => cases a with
          | inl x => exact Or.inl ⟨x, rfl⟩
          | inr x => exact Or.inr ⟨x, rfl⟩
      genus_eq := by simp only [hgen, finsum_zero, hcard]
      stable := fun x _ => by
        rw [genus_twoSpheres, connectedComponent_twoSpheres]
        have hc : ∀ {α : Type} [Fintype α] (p q : α → Prop) [DecidablePred q],
            (∀ a, p a ↔ q a) → Nat.card {a // p a} = Fintype.card {a // q a} := fun p q _ h => by
          rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card]
        cases x with
        | inl y =>
          rw [hc _ (fun j : Fin 4 => j < 2) (fun j => by fin_cases j <;> simp [m]),
            hc _ (fun p : Fin 1 × Bool => p.2 = false) (fun p => by
              rcases p with ⟨k, _ | _⟩ <;> simp)]
          decide
        | inr y =>
          rw [hc _ (fun j : Fin 4 => 2 ≤ j) (fun j => by fin_cases j <;> simp [m]),
            hc _ (fun p : Fin 1 × Bool => p.2 = true) (fun p => by
              rcases p with ⟨k, _ | _⟩ <;> simp)]
          decide }
  refine ⟨C, rfl, fun h => ?_, C, rfl, Nat.one_pos⟩
  have := h
  exact absurd (hcard ▸ Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩ : (2 : ℕ) = 1)
    (by decide)

/-- A failing competitor: the same nodal sphere without its marked point is no stable curve, since
`M̄_{1,0}` is empty (the component would carry only the two node branches). -/
theorem nodalRationalCurve_unmarked_competitor : IsEmpty (StableNodalCurve 1 0) :=
  StableNodalCurve.isEmpty_one

section StableCurves

variable {g n : ℕ}

/-- A stable curve of type `(g, n)` has `n` marked points, no two of them equal. -/
theorem ncard_range_mark (C : StableNodalCurve g n) : (range C.mark).ncard = n := by
  rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective C.injective_mark, Nat.card_fin]

/-- Twice the genus and the special points of a component make at least three. -/
theorem three_le_component (C : StableNodalCurve g n) (x : C.carrier) :
    3 ≤ 2 * Surface.genus (connectedComponent x) +
      (Nat.card {i // C.mark i ∈ connectedComponent x} +
        Nat.card {p : Fin C.nodes × Bool // (if p.2 then (C.node p.1).2 else (C.node p.1).1) ∈
          connectedComponent x}) := by
  by_cases h : Surface.genus (connectedComponent x) ≤ 1
  · have := C.stable x h
    omega
  · omega

/-- **The strata of `M̄_{g,n}`**: a stable curve of type `(g, n)` has at most `2 g − 2 + n`
components and at most `3 g − 3 + n` nodes. -/
theorem components_le_and_nodes_le (C : StableNodalCurve g n) :
    Nat.card (ConnectedComponents C.carrier) + 2 ≤ 2 * g + n ∧ C.nodes + 3 ≤ 3 * g + n := by
  classical
  have := C.compactSpace
  have : LocallyConnectedSpace C.carrier := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  let : Fintype (ConnectedComponents C.carrier) := Fintype.ofFinite _
  let gen : ConnectedComponents C.carrier → ℕ := fun K =>
    Surface.genus {x // ConnectedComponents.mk x = K}
  let special : Fin n ⊕ Fin C.nodes × Bool → ConnectedComponents C.carrier :=
    Sum.elim (fun i => ConnectedComponents.mk (C.mark i)) fun p =>
      ConnectedComponents.mk (if p.2 then (C.node p.1).2 else (C.node p.1).1)
  have hcomp : ∀ K, 3 ≤ 2 * gen K + (Finset.univ.filter fun s => special s = K).card := by
    intro K
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
    have hg : gen (ConnectedComponents.mk x) = Surface.genus (connectedComponent x) :=
      surface_genus_congr (Homeomorph.subtype (Homeomorph.refl _) fun _ =>
        ConnectedComponents.coe_eq_coe')
    have hs : (Finset.univ.filter fun s => special s = ConnectedComponents.mk x).card =
        Nat.card {i // C.mark i ∈ connectedComponent x} + Nat.card {p : Fin C.nodes × Bool //
          (if p.2 then (C.node p.1).2 else (C.node p.1).1) ∈ connectedComponent x} := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr Equiv.subtypeSum,
        Nat.card_sum]
      simp only [special, Sum.elim_inl, Sum.elim_inr, ConnectedComponents.coe_eq_coe']
    rw [hg, hs]
    exact three_le_component C x
  have hle := Finset.sum_le_sum fun K (_ : K ∈ Finset.univ) => hcomp K
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_eq_sum_card_fiberwise
    (f := special) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)), Finset.sum_const,
    Finset.card_univ, Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_bool, smul_eq_mul] at hle
  have hg := C.genus_eq
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] at hg
  rw [Nat.card_eq_fintype_card]
  have hgen : ∑ K, gen K = ∑ K : ConnectedComponents C.carrier,
    Surface.genus {x // ConnectedComponents.mk x = K} := rfl
  have hpos : 0 < Fintype.card (ConnectedComponents C.carrier) := by
    obtain ⟨q⟩ := C.connected.toNonempty
    obtain ⟨a, -⟩ := Quot.exists_rep q
    exact Fintype.card_pos_iff.2 ⟨ConnectedComponents.mk a⟩
  omega

/-- A stable curve without nodes is its own normalisation: it is connected. -/
theorem connectedSpace_carrier (C : StableNodalCurve g n) (hC : C.nodes = 0) :
    ConnectedSpace C.carrier := by
  have hr : ∀ x y : C.carrier, ¬ ∃ k, C.node k = (x, y) := fun x y ⟨k, _⟩ =>
    (Fin.cast hC k).elim0
  have := C.connected
  let f : Quot (fun x y : C.carrier => ∃ k, C.node k = (x, y)) → C.carrier :=
    Quot.lift id fun x y h => absurd h (hr x y)
  have hf : Continuous f := continuous_quot_lift _ continuous_id
  exact (show Function.Surjective f from fun x => ⟨Quot.mk _ x, rfl⟩).connectedSpace hf

/-- In a connected surface there is one component, and its genus is that of the surface. -/
theorem components_of_connectedSpace (X : Type) [TopologicalSpace X] [ConnectedSpace X] :
    Nat.card (ConnectedComponents X) = 1 ∧
      (∑ᶠ K : ConnectedComponents X, Surface.genus {x // ConnectedComponents.mk x = K}) =
        Surface.genus X := by
  obtain ⟨K₀⟩ : Nonempty (ConnectedComponents X) := inferInstance
  refine ⟨Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨K₀⟩⟩, ?_⟩
  rw [finsum_eq_single _ K₀ fun K hK => absurd (Subsingleton.elim K K₀) hK]
  exact surface_genus_congr ((Homeomorph.setCongr (eq_univ_of_forall fun _ =>
    Subsingleton.elim _ _)).trans (Homeomorph.Set.univ _))

/-- **The smooth members of `M̄_{g,n}` have genus `g`**: without nodes the arithmetic genus is the
genus of the surface. -/
theorem genus_carrier (C : StableNodalCurve g n) (hC : C.nodes = 0) :
    Surface.genus C.carrier = g := by
  have := connectedSpace_carrier C hC
  have h := C.genus_eq
  rw [(components_of_connectedSpace C.carrier).1, (components_of_connectedSpace C.carrier).2,
    hC] at h
  omega

/-- **The smooth curves in `M̄_{g,n}`**: a compact connected Riemann surface of genus `g` with `n`
distinct marked points is a stable curve without nodes exactly in the hyperbolic cases
`2 g − 2 + n > 0`. -/
theorem exists_smooth_iff {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    [CompactSpace X] [ConnectedSpace X] (hX : Surface.genus X = g) {mark : Fin n → X}
    (hmark : Function.Injective mark) :
    (∃ C : StableNodalCurve g n, C.nodes = 0 ∧
      ∃ e : RiemannSurface.Biholomorph X C.carrier, ∀ i, C.mark i = e.toEquiv (mark i)) ↔
      2 < 2 * g + n := by
  subst hX
  constructor
  · rintro ⟨C, -⟩
    by_contra h
    exact (StableNodalCurve.isEmpty_of_two_mul_add_le_two (not_lt.1 h)).false C
  · intro h
    refine ⟨{ carrier := X
              nodes := 0
              node := Fin.elim0
              mark := mark
              injective_branch := fun p => p.1.elim0
              injective_mark := hmark
              mark_ne_branch := fun _ p => p.1.elim0
              connected := Quot.mk_surjective.connectedSpace continuous_quot_mk
              genus_eq := ?_
              stable := fun x _ => ?_ }, rfl, biholomorphRefl X, fun _ => rfl⟩
    · rw [(components_of_connectedSpace X).1, (components_of_connectedSpace X).2]
    · have hx : connectedComponent x = univ := PreconnectedSpace.connectedComponent_eq_univ x
      have hgx : Surface.genus (connectedComponent x) = Surface.genus X :=
        surface_genus_congr ((Homeomorph.setCongr hx).trans (Homeomorph.Set.univ _))
      have hm : Nat.card {i // mark i ∈ connectedComponent x} = n := by
        rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun i => hx ▸ mem_univ _), Nat.card_fin]
      rw [hgx, hm]
      omega

/-- The square torus with one marked point is a smooth member of `M̄_{1,1}`, off the
compactification divisor, which holds the nodal rational curve. -/
theorem exists_smooth_torus : ∃ C : StableNodalCurve 1 1,
    Nonempty (RiemannSurface.Biholomorph squareTorus.carrier C.carrier) ∧
      StableNodalCurve.Moduli.mk C ∉ StableNodalCurve.compactificationDivisor 1 1 := by
  have := squareTorus_sep_compact
  have : ConnectedSpace squareTorus.carrier := surjective_torusMk.connectedSpace continuous_torusMk
  obtain ⟨C, hC, e, -⟩ := (exists_smooth_iff (mark := fun _ : Fin 1 => (torusMk 0 :
    squareTorus.carrier)) squareTorus.genus_carrier (Function.injective_of_subsingleton _)).2
      (by norm_num)
  exact ⟨C, ⟨e⟩, StableNodalCurve.mk_not_mem_compactificationDivisor C hC⟩

/-- An irreducible curve with a node: the two branches of the node and one marked point make a
sphere stable. -/
theorem exists_irreducible_nodal :
    ∃ C : StableNodalCurve 1 1, C.nodes = 1 ∧ ConnectedSpace C.carrier :=
  ⟨nodalRationalCurve, rfl, inferInstanceAs (ConnectedSpace (OnePoint ℂ))⟩

end StableCurves

/-- The Riemann sphere `ℙ¹ = OnePoint ℂ` as a Riemann surface of genus `0`: the least member
(classically `M_0` is one point; not proved here). -/
def riemannSphereGenusZero : GenusRiemannSurface 0 where
  carrier := OnePoint ℂ
  hasGenus := hasGenus_sphere

/-- One coordinatised hole on `ℙ¹`: the point `0` with the coordinate `w = z`; `Σ_p` is the disc
`|z| ≥ 1` (with `∞`). -/
def sphereOneHole : BoundaryCoordinates (OnePoint ℂ) 1 where
  point _ := ((0 : ℂ) : OnePoint ℂ)
  coord _ := chartZero
  coord_mem _ := IsManifold.subset_maximalAtlas (Set.mem_insert _ _)
  point_mem _ := by simp [chartZero_source]
  coord_point _ := chartZero_coe 0
  closedBall_subset _ := by simp [chartZero_target]
  pairwise_disjoint i j h := absurd (Subsingleton.elim i j) h

/-- The open-string object from the D-brane `0` to the D-brane `1` of `Λ = Fin 2`: no closed
boundary, one open boundary. -/
abbrev stripBoundary : OpenClosedBoundary (Fin 2) where
  numClosed := 0
  numOpen := 1
  src _ := 0
  tgt _ := 1

open BorderedNodalSurface (specialPoints) in
/-- Costello's strip, the identity of the open-string object `0 → 1`, a point of `N(α, α)`.
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, after Definition 6.1.1, p. 30 (pdf
p. 30), where the strip is introduced as the identity morphism of an open-string object.
The term: the disc `|z| ≥ 1` of `ℙ¹` (one hole, at `0`) with the incoming open marked point at
`ζ = 1` and the outgoing one at `ζ = -1`, no node, the lower boundary arc labelled by the D-brane
`0` and the upper one by `1`. A degenerate case: there is no node, so `node`, `label_node` and
`stable` are vacuous; it is the only term at which `label_openIn` and `label_openOut` see
`s ≠ t`. -/
def costelloStrip : BorderedNodalSurface stripBoundary stripBoundary where
  numClosed_in_eq_zero := rfl
  carrier := OnePoint ℂ
  holes := 1
  coords := sphereOneHole
  nodes := 0
  node k := k.elim0
  closedOut := ⟨fun c => c.elim0, fun c => c.elim0⟩
  closedMark c := c.elim0
  openIn _ := (0, Circle.exp 0)
  openOut _ := (0, Circle.exp Real.pi)
  label := stripLabel
  injective_special := by
    rintro (a | a | ⟨k, b⟩) (a' | a' | ⟨k', b'⟩) h
    · exact congrArg Sum.inl (Subsingleton.elim a a')
    · simp [specialPoints, one_ne_circleExp_pi] at h
    · exact k'.elim0
    · simp [specialPoints, one_ne_circleExp_pi.symm] at h
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subsingleton.elim a a')
    · exact k'.elim0
    · exact k.elim0
    · exact k.elim0
    · exact k.elim0
  special_not_closed _ := by
    rintro ⟨c, -⟩
    exact c.elim0
  label_locallyConstant i ζ _ hζ := by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have him : (ζ : ℂ).im ≠ 0 := by
      intro h
      rcases eq_exp_zero_or_pi_of_im_eq_zero ζ h with rfl | rfl
      · exact hζ ⟨.inl 0, rfl⟩
      · exact hζ ⟨.inr (.inl 0), rfl⟩
    have hc : Continuous fun η : Circle => (η : ℂ).im :=
      Complex.continuous_im.comp continuous_subtype_val
    rcases him.lt_or_gt with h | h
    · filter_upwards [(hc.tendsto ζ).eventually (gt_mem_nhds h)] with η hη
      simp [stripLabel, not_lt.2 hη.le, not_lt.2 h.le]
    · filter_upwards [(hc.tendsto ζ).eventually (lt_mem_nhds h)] with η hη
      simp [stripLabel, hη, h]
  label_openIn _ := by
    filter_upwards [eventually_sin_pos] with t ht
    refine ⟨?_, ?_⟩
    · rw [← Circle.exp_add, zero_add]
      exact stripLabel_eq_of_sin_neg (by rw [Real.sin_neg]; linarith)
    · rw [← Circle.exp_add, zero_add]
      exact stripLabel_eq_of_sin_pos ht
  label_openOut _ := by
    filter_upwards [eventually_sin_pos] with t ht
    refine ⟨?_, ?_⟩
    · rw [← Circle.exp_add]
      exact stripLabel_eq_of_sin_pos (by rw [← sub_eq_add_neg, Real.sin_pi_sub]; exact ht)
    · rw [← Circle.exp_add]
      exact stripLabel_eq_of_sin_neg (by rw [add_comm, Real.sin_add_pi]; linarith)
  label_node k := k.elim0
  free_boundary x := by
    refine ⟨0, Circle.exp (Real.pi / 2), fun ⟨c, _⟩ => c.elim0, ?_, ?_⟩
    · rintro ⟨s, hs⟩
      have hs' := congrArg (fun p : Fin 1 × Circle => (p.2 : ℂ).im) hs
      rcases s with a | a | ⟨k, b⟩
      · simp [specialPoints] at hs'
      · simp [specialPoints] at hs'
      · exact k.elim0
    · exact Relation.EqvGen.rel _ _ (Or.inl (by rw [connectedComponent_sphere]; trivial))
  stable _ _ _ := by
    rintro ⟨s, ⟨p, rfl⟩, -⟩
    exact p.1.elim0

/-- A check at the term: the strip lies in the cellular model by the disc clause of `IsCellular`
(not the exceptional one); the source's line names exceptional surfaces, not the strip:
Costello, Definition 6.1.2, p. 30 (pdf p. 30).
The strip is a disc (genus `0`, one hole), so its class lies in
`G(α, α)`. -/
theorem costelloStrip_mem_cellularModel :
    BorderedNodalSurface.Moduli.mk costelloStrip ∈
      BorderedNodalSurface.cellularModel stripBoundary stripBoundary := by
  refine BorderedNodalSurface.mk_mem_cellularModel _ fun i => ⟨?_, Or.inl ?_⟩
  · show Surface.HasGenus (connectedComponent ((0 : ℂ) : OnePoint ℂ)) 0
    rw [connectedComponent_sphere]
    exact hasGenus_zero_of_homeomorph (Homeomorph.Set.univ _)
  · show Nat.card {j : Fin 1 // ((0 : ℂ) : OnePoint ℂ) ∈
      connectedComponent ((0 : ℂ) : OnePoint ℂ)} = 1
    rw [connectedComponent_sphere]
    simp

/-- Separation from the degenerate witness on record (the empty surface, with no hole): the strip
has a boundary circle. -/
theorem costelloStrip_holes_ne_empty :
    costelloStrip.holes ≠ emptyBorderedNodalSurface.holes := by
  decide

/-- A failing competitor: with the same disc and marked points, the outgoing object cannot be
the reversed string `1 → 0`: on one node-free hole the labels force `s' = s` and `t' = t`. -/
theorem costelloStrip_reversed_competitor
    (S : BorderedNodalSurface stripBoundary (⟨0, 1, fun _ => 1, fun _ => 0⟩ :
      OpenClosedBoundary (Fin 2)))
    (hsame : (S.openIn 0).1 = (S.openOut 0).1) (h0 : S.nodes = 0) : False := by
  have := (BorderedNodalSurface.src_eq_and_tgt_eq_of_openIn_openOut_same_hole (0 : Fin 2) 1 1 0
    S hsame h0).1
  exact absurd this (by decide)

/-- A chart of the analytic maximal atlas of `ℙ¹` followed by an analytic change of coordinate of
`ℂ` is again a chart of the maximal atlas. -/
theorem sphere_trans_mem_maximalAtlas {e : OpenPartialHomeomorph (OnePoint ℂ) ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (OnePoint ℂ)) {S : OpenPartialHomeomorph ℂ ℂ}
    (hS : S ∈ contDiffGroupoid ω 𝓘(ℂ)) :
    e ≫ₕ S ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (OnePoint ℂ) := by
  intro e' he'
  obtain ⟨h1, h2⟩ := he e' he'
  constructor
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid ω 𝓘(ℂ)).trans ((contDiffGroupoid ω 𝓘(ℂ)).symm hS) h1
  · rw [← OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid ω 𝓘(ℂ)).trans h2 hS

/-- The coordinate change `w ↦ 2 w` of `ℂ`. -/
def sphereDoubleChart : OpenPartialHomeomorph ℂ ℂ :=
  (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).toOpenPartialHomeomorph

/-- `w ↦ 2 w` is analytic with analytic inverse. -/
theorem sphereDoubleChart_mem_contDiffGroupoid : sphereDoubleChart ∈ contDiffGroupoid ω 𝓘(ℂ) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  have hf : ContDiff ℂ ω sphereDoubleChart := by
    rw [show ⇑sphereDoubleChart = fun z => 2 * z from rfl]
    exact contDiff_const.mul contDiff_id
  have hg : ContDiff ℂ ω sphereDoubleChart.symm := by
    rw [show ⇑sphereDoubleChart.symm = fun z => 2⁻¹ * z from rfl]
    exact contDiff_const.mul contDiff_id
  refine ⟨?_, ?_⟩
  · simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp_id, Function.id_comp]
    exact hf.contDiffOn
  · simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp_id, Function.id_comp]
    exact hg.contDiffOn

/-- The closed disc `|2 z| ≤ 1` about `0` and the closed disc `|2 / z| ≤ 1` about `∞` of `ℙ¹` are
disjoint: the first lies in `|z| ≤ 1/2`, the second in `|z| ≥ 2` with `∞`. -/
theorem sphereTwoHoles_disjoint :
    Disjoint ((chartZero ≫ₕ sphereDoubleChart).symm '' Metric.closedBall 0 1)
      ((chartInfty ≫ₕ sphereDoubleChart).symm '' Metric.closedBall 0 1) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwe⟩
  rw [mem_closedBall_zero_iff] at hz hw
  change sphereInv ((2⁻¹ * w : ℂ) : OnePoint ℂ) = ((2⁻¹ * z : ℂ) : OnePoint ℂ) at hwe
  by_cases hw0 : (2⁻¹ * w : ℂ) = 0
  · rw [hw0, sphereInv_zero] at hwe
    exact OnePoint.coe_ne_infty _ hwe.symm
  rw [sphereInv_coe_of_ne hw0] at hwe
  have h := congrArg norm (OnePoint.coe_injective hwe)
  have h2 : ‖(2 : ℂ)⁻¹‖ = 2⁻¹ := by norm_num
  rw [norm_inv, norm_mul, norm_mul, h2] at h
  have ha : 0 < ‖w‖ := norm_pos_iff.2 fun h0 => hw0 (by rw [h0, mul_zero])
  have hinv : 1 ≤ ‖w‖⁻¹ := (one_le_inv₀ ha).2 hw
  rw [mul_inv, inv_inv] at h
  nlinarith [norm_nonneg z]

/-- Two coordinatised holes on the Riemann sphere `ℙ¹`: the point `0` with the coordinate
`w = 2 z` and the point `∞` with the coordinate `w = 2 / z`. The closed discs `|w| ≤ 1` are
`|z| ≤ 1/2` and `|z| ≥ 2` (with `∞`), and `Σ_p` is the annulus `1/2 ≤ |z| ≤ 2`
(`sphereTwoHoles_surface_eq`).
The source's construction of a surface from points with local coordinates, by removing the
unit discs (not this example): Dijkgraaf, thesis, §3.3, pp. 35–36 (pdf pp. 47–48). -/
def sphereTwoHoles : BoundaryCoordinates (OnePoint ℂ) 2 where
  point := ![((0 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)]
  coord := ![chartZero ≫ₕ sphereDoubleChart, chartInfty ≫ₕ sphereDoubleChart]
  coord_mem i := by
    fin_cases i
    · exact sphere_trans_mem_maximalAtlas (IsManifold.subset_maximalAtlas (Set.mem_insert _ _))
        sphereDoubleChart_mem_contDiffGroupoid
    · exact sphere_trans_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (Set.mem_insert_of_mem _ rfl))
        sphereDoubleChart_mem_contDiffGroupoid
  point_mem i := by
    fin_cases i
    · exact ⟨by simp [chartZero_source], trivial⟩
    · exact ⟨by simp [chartInfty_source], trivial⟩
  coord_point i := by
    fin_cases i
    · show 2 * chartZero ((0 : ℂ) : OnePoint ℂ) = 0
      rw [chartZero_coe, mul_zero]
    · show 2 * chartZero (sphereInv (∞ : OnePoint ℂ)) = 0
      rw [sphereInv_infty, chartZero_coe, mul_zero]
  closedBall_subset i := by
    fin_cases i
    · exact fun _ _ => ⟨trivial, by simp [chartZero_target]⟩
    · exact fun _ _ => ⟨trivial, by simp [chartInfty_target]⟩
  pairwise_disjoint i j hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact sphereTwoHoles_disjoint
    · exact sphereTwoHoles_disjoint.symm
    · exact absurd rfl hij

/-- The general lemma `BoundaryCoordinates.boundaryParam_mem_surface` read at the term; it holds
of every term, and no source is quoted for it. -/
theorem sphereTwoHoles_boundaryParam_mem_surface (i : Fin 2) (ζ : Circle) :
    sphereTwoHoles.boundaryParam i ζ ∈ sphereTwoHoles.surface :=
  sphereTwoHoles.boundaryParam_mem_surface i ζ

/-- The surface `Σ_p` of `sphereTwoHoles`, computed: it is the closed annulus `1/2 ≤ |z| ≤ 2` of
`ℂ ⊆ ℙ¹`; the points `0` and `∞` lie outside it. -/
theorem sphereTwoHoles_surface_eq :
    sphereTwoHoles.surface = ((↑) : ℂ → OnePoint ℂ) '' {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} := by
  have h2 : ‖(2 : ℂ)⁻¹‖ = 2⁻¹ := by norm_num
  ext x
  constructor
  · intro hx
    induction x with
    | infty =>
      refine absurd ⟨0, Metric.mem_ball_self one_pos, ?_⟩ (hx 1)
      change sphereInv ((2⁻¹ * 0 : ℂ) : OnePoint ℂ) = (∞ : OnePoint ℂ)
      rw [mul_zero, sphereInv_zero]
    | coe z =>
      refine ⟨z, ⟨not_lt.1 fun hlt => ?_, not_lt.1 fun hlt => ?_⟩, rfl⟩
      · refine hx 0 ⟨2 * z, ?_, ?_⟩
        · rw [mem_ball_zero_iff, norm_mul, Complex.norm_two]
          linarith
        · change ((2⁻¹ * (2 * z) : ℂ) : OnePoint ℂ) = z
          rw [inv_mul_cancel_left₀ two_ne_zero]
      · have hz : z ≠ 0 := by
          rintro rfl
          rw [norm_zero] at hlt
          linarith
        have hinv : ‖z‖⁻¹ < 2⁻¹ := inv_strictAnti₀ (by norm_num) hlt
        refine hx 1 ⟨2 * z⁻¹, ?_, ?_⟩
        · rw [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_two]
          linarith
        · change sphereInv ((2⁻¹ * (2 * z⁻¹) : ℂ) : OnePoint ℂ) = z
          rw [inv_mul_cancel_left₀ two_ne_zero, sphereInv_coe_of_ne (inv_ne_zero hz), inv_inv]
  · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩ i ⟨w, hw, hwe⟩
    rw [mem_ball_zero_iff] at hw
    fin_cases i
    · change ((2⁻¹ * w : ℂ) : OnePoint ℂ) = (z : OnePoint ℂ) at hwe
      have hn := congrArg norm (OnePoint.coe_injective hwe)
      rw [norm_mul, h2] at hn
      linarith
    · change sphereInv ((2⁻¹ * w : ℂ) : OnePoint ℂ) = (z : OnePoint ℂ) at hwe
      by_cases hw0 : (2⁻¹ * w : ℂ) = 0
      · rw [hw0, sphereInv_zero] at hwe
        exact OnePoint.coe_ne_infty _ hwe.symm
      rw [sphereInv_coe_of_ne hw0] at hwe
      have hz : z * (2⁻¹ * w) = 1 := by
        rw [← OnePoint.coe_injective hwe]
        exact inv_mul_cancel₀ hw0
      have hn := congrArg norm hz
      rw [norm_mul, norm_mul, norm_one, h2] at hn
      nlinarith [norm_nonneg z, norm_nonneg w]

/-- The boundary circles of `sphereTwoHoles`, computed: the circle about `0` is `|z| = 1/2`,
`ζ ↦ ζ⁻¹ / 2`, and the circle about `∞` is `|z| = 2`, `ζ ↦ 2 ζ`. -/
theorem sphereTwoHoles_boundaryParam (ζ : Circle) :
    sphereTwoHoles.boundaryParam 0 ζ = ((2⁻¹ * (ζ : ℂ)⁻¹ : ℂ) : OnePoint ℂ) ∧
      sphereTwoHoles.boundaryParam 1 ζ = ((2 * (ζ : ℂ) : ℂ) : OnePoint ℂ) := by
  refine ⟨rfl, ?_⟩
  change sphereInv ((2⁻¹ * (ζ : ℂ)⁻¹ : ℂ) : OnePoint ℂ) = _
  rw [sphereInv_coe_of_ne (mul_ne_zero (inv_ne_zero two_ne_zero)
    (inv_ne_zero (Circle.coe_ne_zero ζ))), mul_inv, inv_inv, inv_inv, mul_comm]

/-- The surface `Σ_p` of `sphereTwoHoles` is compact, as the source's surfaces with boundary
are. -/
theorem isCompact_sphereTwoHoles_surface : IsCompact sphereTwoHoles.surface := by
  rw [sphereTwoHoles_surface_eq]
  refine IsCompact.image ?_ OnePoint.continuous_coe
  refine (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun z hz => ?_
  rw [mem_closedBall_zero_iff]
  exact hz.2

/-- Separation from `planeTwoHoles`: the surface `Σ_p` of the plane with two holes is not compact
(it contains every real `t ≥ 4`), while that of `sphereTwoHoles` is. -/
theorem not_isCompact_planeTwoHoles_surface : ¬ IsCompact planeTwoHoles.surface := by
  intro h
  obtain ⟨R, hR⟩ := h.isBounded.subset_closedBall (0 : ℂ)
  have hmem : ((max R 0 + 4 : ℝ) : ℂ) ∈ planeTwoHoles.surface := by
    rintro i ⟨w, hw, hwe⟩
    rw [mem_ball_zero_iff] at hw
    have hre := Complex.abs_re_le_norm w
    have hM := le_max_right R 0
    fin_cases i
    · change w + 2 = ((max R 0 + 4 : ℝ) : ℂ) at hwe
      have := congrArg Complex.re hwe
      simp only [Complex.add_re, Complex.ofReal_re] at this
      rw [abs_le] at hre
      norm_num at this
      linarith [hre.2]
    · change w + -2 = ((max R 0 + 4 : ℝ) : ℂ) at hwe
      have := congrArg Complex.re hwe
      simp only [Complex.add_re, Complex.ofReal_re] at this
      rw [abs_le] at hre
      norm_num at this
      linarith [hre.2]
  have hle := mem_closedBall_zero_iff.1 (hR hmem)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hle
  linarith [le_max_left R 0]

/-- The point `i = exp(i π / 2)` of the circle is not `1`. -/
theorem circleExp_pi_div_two_ne_one : Circle.exp (Real.pi / 2) ≠ 1 := by
  intro h
  have := congrArg (fun z : Circle => (z : ℂ).im) h
  simp only [circleExp_im, Real.sin_pi_div_two, Circle.coe_one, Complex.one_im] at this
  norm_num at this

/-- The point `i = exp(i π / 2)` of the circle is not `-1 = exp(i π)`. -/
theorem circleExp_pi_div_two_ne_pi : Circle.exp (Real.pi / 2) ≠ Circle.exp Real.pi := by
  intro h
  have := congrArg (fun z : Circle => (z : ℂ).im) h
  simp only [circleExp_im, Real.sin_pi_div_two, Real.sin_pi] at this
  norm_num at this

/-- The empty object `(0, 0)` of `M_Λ` over `Λ = Fin 2`: no boundary. -/
abbrev emptyBoundaryFin2 : OpenClosedBoundary (Fin 2) where
  numClosed := 0
  numOpen := 0
  src := Fin.elim0
  tgt := Fin.elim0

/-- One open boundary from the D-brane `1` back to the D-brane `1`. -/
abbrev loopBoundary : OpenClosedBoundary (Fin 2) where
  numClosed := 0
  numOpen := 1
  src _ := 1
  tgt _ := 1

/-- The node of `selfNodeDisc`: the boundary points `ζ = 1` and `ζ = -1` of the one hole. -/
def selfNode : Fin 1 → (Fin 1 × Circle) × (Fin 1 × Circle) :=
  fun _ => ((0, Circle.exp 0), (0, Circle.exp Real.pi))

open BorderedNodalSurface (specialPoints) in
/-- The disc `|z| ≥ 1` of `ℙ¹` (one hole, at `0`) with its boundary points `ζ = 1` and `ζ = -1`
glued to a node, and one outgoing open marked point at `ζ = i`: a point of
`N((0, 0), (0, 1, 1, 1))` over `Λ = Fin 2`. The lower arc, from one branch of the node to the
other, carries the D-brane `0`; the two upper arcs, on either side of the marked point, carry `1`.
Across the node the lower arc continues into the lower arc and the upper into the upper.
Source of the notion of nodal surface with boundary nodes (not of this surface): Costello,
TCFTs and Calabi–Yau categories, §6.1, before Definition 6.1.2, p. 29 (pdf p. 29). -/
def selfNodeDisc : BorderedNodalSurface emptyBoundaryFin2 loopBoundary where
  numClosed_in_eq_zero := rfl
  carrier := OnePoint ℂ
  holes := 1
  coords := sphereOneHole
  nodes := 1
  node := selfNode
  closedOut := ⟨fun c => c.elim0, fun c => c.elim0⟩
  closedMark c := c.elim0
  openIn o := o.elim0
  openOut _ := (0, Circle.exp (Real.pi / 2))
  label := stripLabel
  injective_special := by
    rintro (a | a | ⟨k, b⟩) (a' | a' | ⟨k', b'⟩) h
    · exact a.elim0
    · exact a.elim0
    · exact a.elim0
    · exact a'.elim0
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subsingleton.elim a a')
    · cases b'
      · exact absurd (by simpa [specialPoints, selfNode] using h) circleExp_pi_div_two_ne_one
      · exact absurd (by simpa [specialPoints, selfNode] using h) circleExp_pi_div_two_ne_pi
    · exact a'.elim0
    · cases b
      · exact absurd (by simpa [specialPoints, selfNode] using h.symm) circleExp_pi_div_two_ne_one
      · exact absurd (by simpa [specialPoints, selfNode] using h.symm) circleExp_pi_div_two_ne_pi
    · have hk : k = k' := Subsingleton.elim k k'
      subst hk
      cases b <;> cases b'
      · rfl
      · simp [specialPoints, selfNode, one_ne_circleExp_pi] at h
      · simp [specialPoints, selfNode, one_ne_circleExp_pi.symm] at h
      · rfl
  special_not_closed _ := by
    rintro ⟨c, -⟩
    exact c.elim0
  label_locallyConstant i ζ _ hζ := by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have him : (ζ : ℂ).im ≠ 0 := by
      intro h
      rcases eq_exp_zero_or_pi_of_im_eq_zero ζ h with rfl | rfl
      · exact hζ ⟨.inr (.inr (0, false)), rfl⟩
      · exact hζ ⟨.inr (.inr (0, true)), rfl⟩
    have hc : Continuous fun η : Circle => (η : ℂ).im :=
      Complex.continuous_im.comp continuous_subtype_val
    rcases him.lt_or_gt with h | h
    · filter_upwards [(hc.tendsto ζ).eventually (gt_mem_nhds h)] with η hη
      simp [stripLabel, not_lt.2 hη.le, not_lt.2 h.le]
    · filter_upwards [(hc.tendsto ζ).eventually (lt_mem_nhds h)] with η hη
      simp [stripLabel, hη, h]
  label_openIn o := o.elim0
  label_openOut _ := by
    have hpi := Real.pi_pos
    filter_upwards [Ioo_mem_nhdsGT (half_pos hpi)] with t ht
    have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩
    refine ⟨?_, ?_⟩
    · rw [← Circle.exp_add]
      exact stripLabel_eq_of_sin_pos (by rw [← sub_eq_add_neg, Real.sin_pi_div_two_sub]; exact hcos)
    · rw [← Circle.exp_add]
      exact stripLabel_eq_of_sin_pos (by rw [add_comm, Real.sin_add_pi_div_two]; exact hcos)
  label_node _ := by
    filter_upwards [eventually_sin_pos] with t ht
    refine ⟨?_, ?_⟩
    · show stripLabel (0, Circle.exp 0 * Circle.exp (-t)) =
        stripLabel (0, Circle.exp Real.pi * Circle.exp t)
      rw [← Circle.exp_add, ← Circle.exp_add,
        stripLabel_eq_of_sin_neg (by rw [zero_add, Real.sin_neg]; linarith),
        stripLabel_eq_of_sin_neg (by rw [add_comm, Real.sin_add_pi]; linarith)]
    · show stripLabel (0, Circle.exp Real.pi * Circle.exp (-t)) =
        stripLabel (0, Circle.exp 0 * Circle.exp t)
      rw [← Circle.exp_add, ← Circle.exp_add,
        stripLabel_eq_of_sin_pos (by rw [← sub_eq_add_neg, Real.sin_pi_sub]; exact ht),
        stripLabel_eq_of_sin_pos (by rw [zero_add]; exact ht)]
  free_boundary x := by
    refine ⟨0, Circle.exp (-(Real.pi / 2)), fun ⟨c, _⟩ => c.elim0, ?_, ?_⟩
    · rintro ⟨s, hs⟩
      have hs' := congrArg (fun p : Fin 1 × Circle => (p.2 : ℂ).im) hs
      rcases s with a | a | ⟨k, b⟩
      · exact a.elim0
      · have h1 : (1 : ℝ) = -1 := by simpa [specialPoints] using hs'
        norm_num at h1
      · cases b <;> simp [specialPoints, selfNode] at hs'
    · exact Relation.EqvGen.rel _ _ (Or.inl (by rw [connectedComponent_sphere]; trivial))
  stable i _ _ _ := by
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun s => Subsingleton.elim _ i)]
    simp [Nat.card_eq_fintype_card]

open BorderedNodalSurface (specialPoints) in
/-- A check at the term, not a theorem of the source (whose definition allows nodes along the
boundary): the node clauses of the definition read at the term (`nodes` by `rfl`; the field
`stable` with its three hypotheses discharged). The node is genuine: its branches are the two
distinct boundary points `1` and `-1` of `ℙ¹`, it lies on a disc component of genus `0`, and that
component is stable, with three special points (the node's two branches and the open marked
point).
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, before Definition 6.1.2, p. 29 (pdf
p. 29), the passage on nodes of bordered surfaces whose clauses are checked here. -/
theorem selfNodeDisc_first_node :
    selfNodeDisc.nodes = 1 ∧
      selfNodeDisc.coords.boundaryParam (selfNodeDisc.node (0 : Fin 1)).1.1
          (selfNodeDisc.node (0 : Fin 1)).1.2 ≠
        selfNodeDisc.coords.boundaryParam (selfNodeDisc.node (0 : Fin 1)).2.1
          (selfNodeDisc.node (0 : Fin 1)).2.2 ∧
      Surface.HasGenus (connectedComponent (selfNodeDisc.coords.point (0 : Fin 1))) 0 ∧
      3 ≤ Nat.card {s // (specialPoints selfNodeDisc.openIn selfNodeDisc.openOut
        selfNodeDisc.node s).1 = (0 : Fin 1)} := by
  have hg : Surface.HasGenus (connectedComponent (selfNodeDisc.coords.point (0 : Fin 1))) 0 := by
    show Surface.HasGenus (connectedComponent ((0 : ℂ) : OnePoint ℂ)) 0
    rw [connectedComponent_sphere]
    exact hasGenus_zero_of_homeomorph (Homeomorph.Set.univ _)
  refine ⟨rfl, ?_, hg, selfNodeDisc.stable (0 : Fin 1) hg
    (fun j _ => Subsingleton.elim (α := Fin 1) j 0)
    ⟨.inr (.inr ((0 : Fin 1), false)), ⟨_, rfl⟩, rfl⟩⟩
  intro h
  have h' : ((((Circle.exp 0 : Circle) : ℂ)⁻¹ : ℂ) : OnePoint ℂ) =
      ((((Circle.exp Real.pi : Circle) : ℂ)⁻¹ : ℂ) : OnePoint ℂ) := h
  have h'' := congrArg Complex.re (OnePoint.coe_injective h')
  simp only [Circle.coe_exp, Complex.ofReal_zero, zero_mul, Complex.exp_zero, inv_one,
    Complex.exp_pi_mul_I, Complex.one_re, Complex.inv_re, Complex.neg_re] at h''
  norm_num at h''

/-- Count of nodes only (`1 ≠ 0`), not a statement on classes: the strip and the empty surface
have no node, the self-node disc has one. -/
theorem selfNodeDisc_separation :
    selfNodeDisc.nodes ≠ costelloStrip.nodes ∧
      selfNodeDisc.nodes ≠ emptyBorderedNodalSurface.nodes := by
  decide

open BorderedNodalSurface (specialPoints) in
/-- A failing competitor: without the open marked point the disc with one boundary node is
unstable. Over `N((0, 0), (0, 0))` no surface with one hole and one node has a disc component:
that component would carry only the two branches of the node. -/
theorem selfNode_unmarked_competitor
    (S : BorderedNodalSurface emptyBoundaryFin2 emptyBoundaryFin2) (h1 : S.holes = 1)
    (hn : S.nodes = 1)
    (hg : Surface.HasGenus (connectedComponent (S.coords.point ⟨0, by omega⟩)) 0) : False := by
  let k0 : Fin S.nodes := ⟨0, by omega⟩
  have hst := S.stable ⟨0, by omega⟩ hg (fun j _ => Fin.ext (by have := j.2; simp; omega))
    ⟨.inr (.inr (k0, false)), ⟨_, rfl⟩, Fin.ext (by
      have := (specialPoints S.openIn S.openOut S.node (.inr (.inr (k0, false)))).1.2
      simp only; omega)⟩
  have hc : Nat.card (Fin emptyBoundaryFin2.numOpen ⊕ Fin emptyBoundaryFin2.numOpen ⊕
      Fin S.nodes × Bool) = 2 := by
    simp [Nat.card_eq_fintype_card, hn]
  have := hst.trans ((Finite.card_subtype_le _).trans hc.le)
  omega

/-- The self-node disc lies in the cellular model `G(∅, loop)`: its one component is a disc
(genus `0`, one hole), by the disc clause of `IsCellular`. -/
theorem selfNodeDisc_mem_cellularModel :
    BorderedNodalSurface.Moduli.mk selfNodeDisc ∈
      BorderedNodalSurface.cellularModel emptyBoundaryFin2 loopBoundary := by
  refine BorderedNodalSurface.mk_mem_cellularModel _ fun i => ⟨?_, Or.inl ?_⟩
  · show Surface.HasGenus (connectedComponent ((0 : ℂ) : OnePoint ℂ)) 0
    rw [connectedComponent_sphere]
    exact hasGenus_zero_of_homeomorph (Homeomorph.Set.univ _)
  · show Nat.card {j : Fin 1 // ((0 : ℂ) : OnePoint ℂ) ∈
      connectedComponent ((0 : ℂ) : OnePoint ℂ)} = 1
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨inferInstance, ⟨⟨0, by rw [connectedComponent_sphere]; exact Set.mem_univ _⟩⟩⟩

open BorderedNodalSurface (specialPoints) in
/-- Costello's disc with one open point, the unit for the D-brane `1`: the disc `|z| ≥ 1` of `ℙ¹`
with one outgoing open marked point at `ζ = i`, no node, and the whole boundary labelled `1`; a
node-free point of the same `N((0, 0), (0, 1, 1, 1))` as `selfNodeDisc`.
See more: Costello, TCFTs and Calabi–Yau categories, §6.1, after Definition 6.1.1, p. 30 (pdf
p. 30), where this disc is introduced. -/
def unitDisc : BorderedNodalSurface emptyBoundaryFin2 loopBoundary where
  numClosed_in_eq_zero := rfl
  carrier := OnePoint ℂ
  holes := 1
  coords := sphereOneHole
  nodes := 0
  node k := k.elim0
  closedOut := ⟨fun c => c.elim0, fun c => c.elim0⟩
  closedMark c := c.elim0
  openIn o := o.elim0
  openOut _ := (0, Circle.exp (Real.pi / 2))
  label _ := 1
  injective_special := by
    rintro (a | a | ⟨k, b⟩) (a' | a' | ⟨k', b'⟩) h
    · exact a.elim0
    · exact a.elim0
    · exact a.elim0
    · exact a'.elim0
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subsingleton.elim a a')
    · exact k'.elim0
    · exact k.elim0
    · exact k.elim0
    · exact k.elim0
  special_not_closed _ := by
    rintro ⟨c, -⟩
    exact c.elim0
  label_locallyConstant _ _ _ _ := Eventually.of_forall fun _ => rfl
  label_openIn o := o.elim0
  label_openOut _ := Eventually.of_forall fun _ => ⟨rfl, rfl⟩
  label_node k := k.elim0
  free_boundary x := by
    refine ⟨0, Circle.exp (-(Real.pi / 2)), fun ⟨c, _⟩ => c.elim0, ?_, ?_⟩
    · rintro ⟨s, hs⟩
      have hs' := congrArg (fun p : Fin 1 × Circle => (p.2 : ℂ).im) hs
      rcases s with a | a | ⟨k, b⟩
      · exact a.elim0
      · have h1 : (1 : ℝ) = -1 := by simpa [specialPoints] using hs'
        norm_num at h1
      · exact k.elim0
    · exact Relation.EqvGen.rel _ _ (Or.inl (by rw [connectedComponent_sphere]; trivial))
  stable _ _ _ := by
    rintro ⟨s, ⟨p, rfl⟩, -⟩
    exact p.1.elim0

/-- Separation at the level of classes: no node-free point of `N((0, 0), (0, 1, 1, 1))` is the
class of the self-node disc, since the number of nodes is an invariant of the class. -/
theorem selfNodeDisc_mk_ne_of_nodes_eq_zero
    (S : BorderedNodalSurface emptyBoundaryFin2 loopBoundary) (hS : S.nodes = 0) :
    BorderedNodalSurface.Moduli.mk S ≠ BorderedNodalSurface.Moduli.mk selfNodeDisc := fun h => by
  have := BorderedNodalSurface.Moduli.nodes_eq_of_mk_eq h
  rw [hS] at this
  exact absurd this (by decide)

/-- Separation from Costello's unit disc in the same `N((0, 0), (0, 1, 1, 1))`: the unit disc and
the self-node disc are different points of the moduli space. -/
theorem selfNodeDisc_mk_ne_unitDisc :
    BorderedNodalSurface.Moduli.mk unitDisc ≠ BorderedNodalSurface.Moduli.mk selfNodeDisc :=
  selfNodeDisc_mk_ne_of_nodes_eq_zero unitDisc rfl

/-- A failing competitor for `sphereTwoHoles`: the unscaled coordinates `z` at `0` and `1 / z` at
`∞` are no boundary coordinates, since their closed unit discs `|z| ≤ 1` and `|z| ≥ 1` meet at
`z = 1`; the factor `2` of `sphereTwoHoles` is what makes `pairwise_disjoint` hold. -/
theorem not_exists_boundaryCoordinates_chartZero_chartInfty :
    ¬ ∃ c : BoundaryCoordinates (OnePoint ℂ) 2, c.coord = ![chartZero, chartInfty] := by
  rintro ⟨c, hc⟩
  have h := c.pairwise_disjoint (show (0 : Fin 2) ≠ 1 by decide)
  rw [hc] at h
  have hb : (1 : ℂ) ∈ Metric.closedBall 0 1 := by
    rw [mem_closedBall_zero_iff, norm_one]
  have h0 : ((1 : ℂ) : OnePoint ℂ) ∈ chartZero.symm '' Metric.closedBall 0 1 := ⟨1, hb, rfl⟩
  have h1 : ((1 : ℂ) : OnePoint ℂ) ∈ chartInfty.symm '' Metric.closedBall 0 1 := by
    refine ⟨1, hb, ?_⟩
    rw [chartInfty_symm_apply, sphereInv_coe_of_ne one_ne_zero, inv_one]
  exact Set.disjoint_left.mp h h0 h1

/-- The object `(1, 0)` of `M_Λ` over `Λ = Fin 2`: one closed boundary, no open one. -/
abbrev closedOneBoundary : OpenClosedBoundary (Fin 2) where
  numClosed := 1
  numOpen := 0
  src := Fin.elim0
  tgt := Fin.elim0

open BorderedNodalSurface (specialPoints) in
/-- The annulus `1/2 ≤ |z| ≤ 2` of `ℙ¹` (`sphereTwoHoles`) as a point of `N((0, 0), (1, 0))` over
`Λ = Fin 2`: the circle `|z| = 2` about `∞` is the outgoing closed circle, marked at `ζ = 1`; the
circle `|z| = 1/2` about `0` is free boundary, labelled by the D-brane `0`; no node and no open
point. It uses the closed part of the outgoing object (`closedOut`, `closedMark`). -/
def closedOutAnnulus : BorderedNodalSurface emptyBoundaryFin2 closedOneBoundary where
  numClosed_in_eq_zero := rfl
  carrier := OnePoint ℂ
  holes := 2
  coords := sphereTwoHoles
  nodes := 0
  node k := k.elim0
  closedOut := ⟨fun _ => 1, fun a b _ => Subsingleton.elim a b⟩
  closedMark _ := 1
  openIn o := o.elim0
  openOut o := o.elim0
  label _ := 0
  injective_special := by
    rintro (a | a | ⟨k, b⟩)
    · exact a.elim0
    · exact a.elim0
    · exact k.elim0
  special_not_closed := by
    rintro (a | a | ⟨k, b⟩)
    · exact a.elim0
    · exact a.elim0
    · exact k.elim0
  label_locallyConstant _ _ _ _ := Eventually.of_forall fun _ => rfl
  label_openIn o := o.elim0
  label_openOut o := o.elim0
  label_node k := k.elim0
  free_boundary x := by
    refine ⟨0, 1, fun ⟨c, hc⟩ => (by decide : (1 : Fin 2) ≠ 0) hc, ?_, ?_⟩
    · rintro ⟨s, -⟩
      rcases s with a | a | ⟨k, b⟩
      · exact a.elim0
      · exact a.elim0
      · exact k.elim0
    · exact Relation.EqvGen.rel _ _ (Or.inl (by rw [connectedComponent_sphere]; trivial))
  stable _ _ _ := by
    rintro ⟨s, ⟨p, rfl⟩, -⟩
    exact p.1.elim0

/-- The outgoing closed circle of `closedOutAnnulus` is the circle `|z| = 2`, `ζ ↦ 2 ζ`, and its
surface is the closed annulus `1/2 ≤ |z| ≤ 2`. -/
theorem closedOutAnnulus_closedCircle (ζ : Circle) :
    closedOutAnnulus.coords.boundaryParam (closedOutAnnulus.closedOut 0) ζ =
        ((2 * (ζ : ℂ) : ℂ) : OnePoint ℂ) ∧
      closedOutAnnulus.coords.surface =
        ((↑) : ℂ → OnePoint ℂ) '' {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} :=
  ⟨(sphereTwoHoles_boundaryParam ζ).2, sphereTwoHoles_surface_eq⟩

/-- The two D-brane labels of an open boundary are independent data: an open boundary may run from
one D-brane to another one, as the one open boundary of the object `(0, 1, false, true)` does. -/
theorem exists_src_ne_tgt :
    ∃ (α : OpenClosedBoundary Bool) (o : Fin α.numOpen), α.src o ≠ α.tgt o :=
  ⟨⟨0, 1, fun _ => false, fun _ => true⟩, (0 : Fin 1), Bool.false_ne_true⟩

/-- The incoming object of the entry's example over `Λ = Bool`, the sphere with four holes whose
free arcs are labelled `false` (circle 2) and `true` (circle 3): one closed boundary and one open
boundary, which begins and ends on the free arc of circle 2, so `s = t = false`. -/
def fourHolesIn : OpenClosedBoundary Bool :=
  ⟨1, 1, fun _ => false, fun _ => false⟩

/-- The outgoing object of the same example: one closed boundary and one open boundary, which
begins and ends on the free arc of circle 3, so `s = t = true`. -/
def fourHolesOut : OpenClosedBoundary Bool :=
  ⟨1, 1, fun _ => true, fun _ => true⟩

/-- The two objects of the four-holed example have the same numbers `C = 1` and `O = 1` of closed
and open boundaries and are told apart by their D-brane labels alone; both have a closed part, and
neither is the object `closedTwoOpenBoundary`, which has a second open boundary. -/
theorem fourHolesIn_ne_fourHolesOut :
    fourHolesIn.numClosed = 1 ∧ fourHolesOut.numClosed = 1 ∧
      fourHolesIn.numOpen = 1 ∧ fourHolesOut.numOpen = 1 ∧
      (∀ o, fourHolesIn.src o = false ∧ fourHolesIn.tgt o = false) ∧
      (∀ o, fourHolesOut.src o = true ∧ fourHolesOut.tgt o = true) ∧
      fourHolesIn ≠ fourHolesOut ∧ fourHolesIn ≠ closedTwoOpenBoundary := by
  refine ⟨rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, fun h => ?_, fun h => ?_⟩
  · have h1 : ∀ o : Fin fourHolesOut.numOpen, fourHolesOut.src o = false := by
      rw [← h]; intro o; rfl
    exact Bool.false_ne_true (h1 (0 : Fin 1)).symm
  · exact absurd (congrArg OpenClosedBoundary.numOpen h) (by decide)

end RiemannSurfaceModuliModels

/-! ### The class map sees the conformal structure

Discs with the same class have their outgoing open marked points related by a Möbius
transformation of the disc (`Moduli.exists_moebius_of_mk_eq`); on the marked discs of the sphere
this separates three points from the same points in the reversed cyclic order, and four points
from four points with another cross-ratio. -/

namespace BoundaryCoordinates

variable {n : ℕ}

/-- The surface with coordinatised holes is closed: the open coordinate discs are open. -/
theorem isClosed_surface (c : BoundaryCoordinates X n) : IsClosed c.surface :=
  RiemannSurfaceHoles.isClosed_compl_image_ball c.coord c.closedBall_subset

/-- On a Hausdorff surface, the interior of the surface with coordinatised holes is the surface
minus its boundary circles. -/
theorem mem_interior_surface_iff [T2Space X] (c : BoundaryCoordinates X n) (x : X) :
    x ∈ interior c.surface ↔ x ∈ c.surface ∧ ∀ i ζ, x ≠ c.boundaryParam i ζ := by
  have hint : interior c.surface = {x | ∀ i, x ∉ (c.coord i).symm '' Metric.closedBall (0 : ℂ) 1} :=
    RiemannSurfaceHoles.interior_compl_image_ball c.coord c.closedBall_subset
  rw [hint]
  constructor
  · intro hx
    refine ⟨fun i ⟨w, hw, hwx⟩ => hx i ⟨w, Metric.ball_subset_closedBall hw, hwx⟩, ?_⟩
    rintro i ζ rfl
    refine hx i ⟨(ζ : ℂ)⁻¹, ?_, rfl⟩
    rw [mem_closedBall_zero_iff, norm_inv, Circle.norm_coe, inv_one]
  · rintro ⟨hx, hne⟩ i ⟨w, hw, rfl⟩
    have hw1 : ‖w‖ = 1 := by
      refine le_antisymm (by simpa using hw) (not_lt.1 fun hlt => hx i ⟨w, ?_, rfl⟩)
      simpa using hlt
    refine hne i ⟨w⁻¹, by simp [Submonoid.unitSphere, hw1]⟩ ?_
    show (c.coord i).symm w = (c.coord i).symm (w⁻¹)⁻¹
    rw [inv_inv]

end BoundaryCoordinates

namespace BorderedNodalSurface

variable {Λ : Type*} {α β : OpenClosedBoundary Λ}

/-- A surface with one boundary circle has no exceptional annulus. -/
theorem not_isExceptionalAnnulus_of_holes_eq_one (S : BorderedNodalSurface α β) (hS : S.holes = 1)
    (i : Fin S.holes) : ¬ S.IsExceptionalAnnulus i := by
  rintro ⟨-, h2, -⟩
  have : Subsingleton (Fin S.holes) := by rw [hS]; infer_instance
  have h1 : Nat.card {j // S.coords.point j ∈ connectedComponent (S.coords.point i)} ≤ 1 :=
    Finite.card_le_one_iff_subsingleton.2 inferInstance
  omega

/-- An isomorphism maps the interior of the surface onto the interior: it matches the boundary
circles. -/
theorem bijOn_interior_of_boundary {S T : BorderedNodalSurface α β} {Φ : S.carrier → T.carrier}
    {σ : Fin S.holes ≃ Fin T.holes} {ψ : Fin S.holes → Circle ≃ₜ Circle}
    (hb : BijOn Φ S.coords.surface T.coords.surface)
    (hbd : ∀ i ζ, Φ (S.coords.boundaryParam i ζ) = T.coords.boundaryParam (σ i) (ψ i ζ)) :
    BijOn Φ (interior S.coords.surface) (interior T.coords.surface) := by
  refine ⟨fun x hx => ?_, hb.injOn.mono interior_subset, fun y hy => ?_⟩
  · rw [BoundaryCoordinates.mem_interior_surface_iff] at hx ⊢
    refine ⟨hb.mapsTo hx.1, fun j η h => ?_⟩
    have h' : Φ x = Φ (S.coords.boundaryParam (σ.symm j) ((ψ (σ.symm j)).symm η)) := by
      rw [hbd, h]; simp
    exact hx.2 _ _ (hb.injOn hx.1 (BoundaryCoordinates.boundaryParam_mem_surface _ _ _) h')
  · rw [BoundaryCoordinates.mem_interior_surface_iff] at hy
    obtain ⟨x, hx, rfl⟩ := hb.surjOn hy.1
    refine ⟨x, ?_, rfl⟩
    rw [BoundaryCoordinates.mem_interior_surface_iff]
    refine ⟨hx, ?_⟩
    rintro i ζ rfl
    exact hy.2 _ _ (hbd i ζ)

/-- The relation used to compare the classes of discs: equal numbers of boundary circles and,
for one circle, a homeomorphism of the surfaces, holomorphic with its inverse inside, matching
the outgoing open marked points. -/
def DiscRel (X Y : BorderedNodalSurface α β) : Prop :=
  X.holes = Y.holes ∧ (X.holes = 1 →
    ∃ (Φ : X.carrier → Y.carrier) (Ψ : Y.carrier → X.carrier),
      BijOn Φ X.coords.surface Y.coords.surface ∧ InvOn Ψ Φ X.coords.surface Y.coords.surface ∧
      ContinuousOn Φ X.coords.surface ∧ ContinuousOn Ψ Y.coords.surface ∧
      BijOn Φ (interior X.coords.surface) (interior Y.coords.surface) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Φ (interior X.coords.surface) ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Ψ (interior Y.coords.surface) ∧
      ∀ o, Φ (X.coords.boundaryParam (X.openOut o).1 (X.openOut o).2) =
        Y.coords.boundaryParam (Y.openOut o).1 (Y.openOut o).2)

/-- `DiscRel` is reflexive (the identity). -/
theorem discRel_refl (X : BorderedNodalSurface α β) : DiscRel X X :=
  ⟨rfl, fun _ => ⟨id, id, bijOn_id _, invOn_id _, continuousOn_id, continuousOn_id, bijOn_id _,
    mdifferentiableOn_id, mdifferentiableOn_id, fun _ => rfl⟩⟩

/-- `DiscRel` is symmetric (the inverse homeomorphism). -/
theorem DiscRel.symm {X Y : BorderedNodalSurface α β} (h : DiscRel X Y) : DiscRel Y X := by
  refine ⟨h.1.symm, fun hY => ?_⟩
  obtain ⟨Φ, Ψ, hb, hinv, hΦ, hΨ, hbi, hdΦ, hdΨ, hm⟩ := h.2 (h.1.trans hY)
  have hmaps : MapsTo Ψ Y.coords.surface X.coords.surface := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hb.surjOn hy
    rw [hinv.1 hx]; exact hx
  have hmapsi : MapsTo Ψ (interior Y.coords.surface) (interior X.coords.surface) := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hbi.surjOn hy
    rw [hinv.1 (interior_subset hx)]; exact hx
  refine ⟨Ψ, Φ, hinv.symm.bijOn hmaps hb.mapsTo, hinv.symm, hΨ, hΦ,
    (hinv.symm.mono interior_subset interior_subset).bijOn hmapsi hbi.mapsTo, hdΨ, hdΦ,
    fun o => ?_⟩
  rw [← hm o]
  exact hinv.1 (BoundaryCoordinates.boundaryParam_mem_surface _ _ _)

/-- `DiscRel` is transitive (the composite homeomorphism). -/
theorem DiscRel.trans {X Y Z : BorderedNodalSurface α β} (h : DiscRel X Y) (h' : DiscRel Y Z) :
    DiscRel X Z := by
  refine ⟨h.1.trans h'.1, fun hX => ?_⟩
  obtain ⟨Φ, Ψ, hb, hinv, hΦ, hΨ, hbi, hdΦ, hdΨ, hm⟩ := h.2 hX
  obtain ⟨Φ', Ψ', hb', hinv', hΦ', hΨ', hbi', hdΦ', hdΨ', hm'⟩ := h'.2 (h.1 ▸ hX)
  have hmaps : MapsTo Ψ' Z.coords.surface Y.coords.surface := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hb'.surjOn hy
    rw [hinv'.1 hx]; exact hx
  have hmapsi : MapsTo Ψ' (interior Z.coords.surface) (interior Y.coords.surface) := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hbi'.surjOn hy
    rw [hinv'.1 (interior_subset hx)]; exact hx
  refine ⟨Φ' ∘ Φ, Ψ ∘ Ψ', hb'.comp hb, ?_, hΦ'.comp hΦ hb.mapsTo, hΨ.comp hΨ' hmaps,
    hbi'.comp hbi, hdΦ'.comp hdΦ hbi.mapsTo, hdΨ.comp hdΨ' hmapsi, fun o => ?_⟩
  · refine ⟨fun x hx => ?_, fun z hz => ?_⟩
    · simp only [Function.comp_apply]
      rw [hinv'.1 (hb.mapsTo hx), hinv.1 hx]
    · simp only [Function.comp_apply]
      rw [hinv.2 (hmaps hz), hinv'.2 hz]
  · simp only [Function.comp_apply]
    rw [hm o, hm' o]

/-- An isomorphism of surfaces with one boundary circle is holomorphic with its inverse. -/
theorem Iso.discRel {X Y : BorderedNodalSurface α β} (h : X.Iso Y) : DiscRel X Y := by
  refine ⟨h.holes_eq, fun hX => ?_⟩
  obtain ⟨Φ, Ψ, σ, ψ, τ, hb, hinv, hΦ, hΨ, hd, hbd, -, -, -, hout, -⟩ := h
  have hbi := bijOn_interior_of_boundary hb hbd
  have hempty : (⋃ i ∈ {i | X.IsExceptionalAnnulus i}, connectedComponent (X.coords.point i)) =
      (∅ : Set X.carrier) := by
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists]
    exact fun i hi _ => X.not_isExceptionalAnnulus_of_holes_eq_one hX i hi
  rw [hempty, sdiff_empty] at hd
  refine ⟨Φ, Ψ, hb, hinv, hΦ, hΨ, hbi, hd, ?_, fun o => ?_⟩
  · exact RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn isOpen_interior
      isOpen_interior hd hbi (hinv.mono interior_subset interior_subset)
      (hΨ.mono interior_subset)
  · rw [hbd, hout o]

/-- Surfaces with the same class are related by `DiscRel`. -/
theorem Moduli.discRel_of_mk_eq {S T : BorderedNodalSurface α β}
    (h : Moduli.mk S = Moduli.mk T) : DiscRel S T := by
  have h' : Relation.EqvGen Iso S T := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel _ _ h => exact h.discRel
  | refl _ => exact discRel_refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end BorderedNodalSurface

namespace BorderedNodalSurface

variable {Λ : Type*} {α β : OpenClosedBoundary Λ}

/-- The class remembers the conformal structure. Let `S` and `T` be discs (one boundary circle)
with coordinates `f`, `g`: bijections of the surfaces onto the closed unit disc, continuous,
holomorphic inside, mapping the interiors onto the open disc. If `S` and `T` are the same point
of `N(α, β)`, the outgoing open marked points of `T` are the images of those of `S` under one
Möbius transformation `z ↦ (c z + a) / (1 + ā c z)` of the disc, `‖a‖ < 1`, `‖c‖ = 1`. -/
theorem Moduli.exists_moebius_of_mk_eq (S T : BorderedNodalSurface α β)
    (h : Moduli.mk S = Moduli.mk T) (hS : S.holes = 1) (f : S.carrier → ℂ) (g : T.carrier → ℂ)
    (hf : BijOn f S.coords.surface (Metric.closedBall 0 1)) (hfc : ContinuousOn f S.coords.surface)
    (hfi : BijOn f (interior S.coords.surface) (Metric.ball 0 1))
    (hfd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (interior S.coords.surface))
    (hg : BijOn g T.coords.surface (Metric.closedBall 0 1)) (hgc : ContinuousOn g T.coords.surface)
    (hgi : BijOn g (interior T.coords.surface) (Metric.ball 0 1))
    (hgd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (interior T.coords.surface)) :
    ∃ a c : ℂ, ‖a‖ < 1 ∧ ‖c‖ = 1 ∧ ∀ o : Fin β.numOpen,
      g (T.coords.boundaryParam (T.openOut o).1 (T.openOut o).2) =
        (c * f (S.coords.boundaryParam (S.openOut o).1 (S.openOut o).2) + a) /
          (1 + conj a * c * f (S.coords.boundaryParam (S.openOut o).1 (S.openOut o).2)) := by
  obtain ⟨Φ, Ψ, hb, hinv, hΦ, hΨ, hbi, hdΦ, hdΨ, hm⟩ := (Moduli.discRel_of_mk_eq h).2 hS
  -- the inverse `e` of the coordinate `f`
  have hne : Nonempty S.carrier := by
    obtain ⟨x, -, -⟩ := hf.surjOn (Metric.mem_closedBall_self (zero_le_one' ℝ))
    exact ⟨x⟩
  set e : ℂ → S.carrier := Function.invFunOn f S.coords.surface with he
  have hinve : InvOn e f S.coords.surface (Metric.closedBall 0 1) := hf.invOn_invFunOn
  have hemaps : MapsTo e (Metric.closedBall 0 1) S.coords.surface := hf.surjOn.mapsTo_invFunOn
  have hemapsi : MapsTo e (Metric.ball 0 1) (interior S.coords.surface) := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := hfi.surjOn hz
    rw [hinve.1 (interior_subset hx)]; exact hx
  have hcomp : CompactSpace S.carrier := S.compactSpace
  have hec : ContinuousOn e (Metric.closedBall 0 1) :=
    RiemannSurfaceHoles.continuousOn_of_invOn_of_isCompact S.coords.isClosed_surface.isCompact hfc
      hf hinve
  have hed : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e (Metric.ball 0 1) :=
    RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn isOpen_interior Metric.isOpen_ball
      hfd hfi (hinve.mono interior_subset Metric.ball_subset_closedBall)
      (hec.mono Metric.ball_subset_closedBall)
  have heb : BijOn e (Metric.closedBall 0 1) S.coords.surface :=
    hinve.symm.bijOn hemaps hf.mapsTo
  have hebi : BijOn e (Metric.ball 0 1) (interior S.coords.surface) :=
    (hinve.symm.mono Metric.ball_subset_closedBall interior_subset).bijOn hemapsi hfi.mapsTo
  -- the map `k = g ∘ Φ ∘ e` of the closed disc
  obtain ⟨a, c, ha, hc, hk⟩ := Complex.exists_moebius_of_bijOn_closedBall (k := g ∘ Φ ∘ e)
    (hg.comp (hb.comp heb)) (hgc.comp (hΦ.comp hec hemaps) (hb.mapsTo.comp hemaps))
    (hgi.comp (hbi.comp hebi))
    ((hgd.comp (hdΦ.comp hed hemapsi) (hbi.mapsTo.comp hemapsi)).differentiableOn)
  refine ⟨a, c, ha, hc, fun o => ?_⟩
  have hmem := S.coords.boundaryParam_mem_surface (S.openOut o).1 (S.openOut o).2
  have := hk _ (hf.mapsTo hmem)
  simp only [Function.comp_apply] at this
  rw [hinve.1 hmem, hm o] at this
  exact this

end BorderedNodalSurface

namespace RiemannSurfaceModuliModels

open OnePoint Canon.Models.RiemannSphereOnePoint RiemannSphereDisc
open scoped Canon.Models.RiemannSphereOnePoint

/-- The surface of `sphereOneHole` is the disc `|z| ≥ 1` around `∞`. -/
theorem sphereOneHole_surface : sphereOneHole.surface = outerDisc := by
  ext x
  exact ⟨fun h => h 0, fun h _ => h⟩

/-- No incoming boundary and `n` outgoing open boundaries, each from the D-brane `0` to itself. -/
abbrev outBoundary (n : ℕ) : OpenClosedBoundary (Fin 2) where
  numClosed := 0
  numOpen := n
  src _ := 0
  tgt _ := 0

open BorderedNodalSurface (specialPoints) in
/-- The disc `|z| ≥ 1` of `ℙ¹` (one hole, at `0`) with `n` outgoing open marked points, the
`o`-th at the boundary point `ζ = p o` (the point `z = (p o)⁻¹`, with coordinate `1 / z = p o`),
no node, and the whole boundary labelled by the D-brane `0`. -/
def markedDisc {n : ℕ} (p : Fin n → Circle) (hp : Function.Injective p) :
    BorderedNodalSurface emptyBoundaryFin2 (outBoundary n) where
  numClosed_in_eq_zero := rfl
  carrier := OnePoint ℂ
  holes := 1
  coords := sphereOneHole
  nodes := 0
  node k := k.elim0
  closedOut := ⟨fun c => c.elim0, fun c => c.elim0⟩
  closedMark c := c.elim0
  openIn o := o.elim0
  openOut o := (0, p o)
  label _ := 0
  injective_special := by
    rintro (a | a | ⟨k, b⟩) (a' | a' | ⟨k', b'⟩) h
    · exact a.elim0
    · exact a.elim0
    · exact a.elim0
    · exact a'.elim0
    · exact congrArg (Sum.inr ∘ Sum.inl) (hp (congrArg Prod.snd h))
    · exact k'.elim0
    · exact k.elim0
    · exact k.elim0
    · exact k.elim0
  special_not_closed _ := by
    rintro ⟨c, -⟩
    exact c.elim0
  label_locallyConstant _ _ _ _ := Eventually.of_forall fun _ => rfl
  label_openIn o := o.elim0
  label_openOut _ := Eventually.of_forall fun _ => ⟨rfl, rfl⟩
  label_node k := k.elim0
  free_boundary x := by
    have hnt : Nontrivial Circle := ⟨⟨1, Circle.exp Real.pi, one_ne_circleExp_pi⟩⟩
    have hinf : Infinite Circle := PreconnectedSpace.infinite
    obtain ⟨ζ, hζ⟩ := (Set.finite_range p).exists_notMem
    refine ⟨0, ζ, fun ⟨c, _⟩ => c.elim0, ?_, ?_⟩
    · rintro ⟨s, hs⟩
      rcases s with a | a | ⟨k, b⟩
      · exact a.elim0
      · exact hζ ⟨a, congrArg Prod.snd hs⟩
      · exact k.elim0
    · exact Relation.EqvGen.rel _ _ (Or.inl (by rw [connectedComponent_sphere]; trivial))
  stable _ _ _ := by
    rintro ⟨s, ⟨p, rfl⟩, -⟩
    exact p.1.elim0

/-- The moduli of marked discs: two discs of `ℙ¹` with `n` outgoing open marked points at `p` and
at `q` that are the same point of `N(α, β)` differ by a Möbius transformation of the disc,
`q o = (c · p o + a) / (1 + ā c · p o)` for all `o`, with `‖a‖ < 1` and `‖c‖ = 1`. -/
theorem markedDisc_exists_moebius_of_mk_eq {n : ℕ} (p q : Fin n → Circle)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (h : BorderedNodalSurface.Moduli.mk (markedDisc p hp) =
      BorderedNodalSurface.Moduli.mk (markedDisc q hq)) :
    ∃ a c : ℂ, ‖a‖ < 1 ∧ ‖c‖ = 1 ∧
      ∀ o, (q o : ℂ) = (c * p o + a) / (1 + conj a * c * p o) := by
  have hs : ∀ (r : Fin n → Circle) (hr : Function.Injective r),
      (markedDisc r hr).coords.surface = outerDisc := fun _ _ => sphereOneHole_surface
  obtain ⟨a, c, ha, hc, hk⟩ := BorderedNodalSurface.Moduli.exists_moebius_of_mk_eq _ _ h rfl
    chartInfty chartInfty
    (by rw [hs]; exact bijOn_chartInfty_outerDisc)
    (by rw [hs]; exact continuousOn_chartInfty_outerDisc)
    (by rw [hs]; exact bijOn_chartInfty_interior_outerDisc)
    (by rw [hs]; exact mdifferentiableOn_chartInfty_interior_outerDisc)
    (by rw [hs]; exact bijOn_chartInfty_outerDisc)
    (by rw [hs]; exact continuousOn_chartInfty_outerDisc)
    (by rw [hs]; exact bijOn_chartInfty_interior_outerDisc)
    (by rw [hs]; exact mdifferentiableOn_chartInfty_interior_outerDisc)
  refine ⟨a, c, ha, hc, fun o => ?_⟩
  have h1 := hk o
  have hq' : chartInfty ((markedDisc q hq).coords.boundaryParam ((markedDisc q hq).openOut o).1
      ((markedDisc q hq).openOut o).2) = q o := chartInfty_symm_inv_circle (q o)
  have hp' : chartInfty ((markedDisc p hp).coords.boundaryParam ((markedDisc p hp).openOut o).1
      ((markedDisc p hp).openOut o).2) = p o := chartInfty_symm_inv_circle (p o)
  rw [hq', hp'] at h1
  exact h1

end RiemannSurfaceModuliModels

namespace RiemannSurfaceModuliModels

open OnePoint Canon.Models.RiemannSphereOnePoint RiemannSphereDisc
open scoped Canon.Models.RiemannSphereOnePoint

/-- The point `i` of the unit circle. -/
def circleI : Circle := ⟨I, by simp [Submonoid.unitSphere]⟩

/-- The point `(3 + 4 i) / 5` of the unit circle. -/
def circleP : Circle := ⟨(3 + 4 * I) / 5, by
  have h : ‖(3 + 4 * I : ℂ)‖ = 5 := by
    rw [Complex.norm_def, Real.sqrt_eq_iff_mul_self_eq (Complex.normSq_nonneg _) (by norm_num)]
    simp [Complex.normSq_apply]
    norm_num
  simp [Submonoid.unitSphere, h]⟩

/-- The point `circleI` is `i`. -/
theorem coe_circleI : (circleI : ℂ) = I := rfl

/-- The inverse of `circleI` is `-i`. -/
theorem coe_circleI_inv : ((circleI⁻¹ : Circle) : ℂ) = -I := by
  rw [Circle.coe_inv_eq_conj, coe_circleI, conj_I]

/-- The point `circleP` is `(3 + 4 i) / 5`. -/
theorem coe_circleP : (circleP : ℂ) = (3 + 4 * I) / 5 := rfl

/-- The point `-1` of the circle is `-1`. -/
theorem coe_neg_one_circle : ((-1 : Circle) : ℂ) = -1 := by
  simp

/-- Outgoing points at `1`, `i`, `-1`, in this order. -/
def triMarks : Fin 3 → Circle := ![1, circleI, -1]

/-- The points `1`, `i`, `-1` are distinct. -/
theorem triMarks_injective : Function.Injective triMarks := by
  have hc : Function.Injective fun o => (triMarks o : ℂ) := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [triMarks, coe_circleI, Complex.ext_iff] at h ⊢ <;> norm_num at h
  exact fun i j h => hc (congrArg _ h)

/-- Outgoing points at `1`, `i`, `-1`, `-i`, in this order. -/
def quadMarks : Fin 4 → Circle := ![1, circleI, -1, circleI⁻¹]

/-- Outgoing points at `1`, `(3 + 4 i) / 5`, `-1`, `-i`, in this order. -/
def quadMarks' : Fin 4 → Circle := ![1, circleP, -1, circleI⁻¹]

/-- The points `1`, `i`, `-1`, `-i` are distinct. -/
theorem quadMarks_injective : Function.Injective quadMarks := by
  have hc : Function.Injective fun o => (quadMarks o : ℂ) := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [quadMarks, coe_circleI, Complex.ext_iff] at h ⊢ <;> norm_num at h
  exact fun i j h => hc (congrArg _ h)

/-- The points `1`, `(3 + 4 i) / 5`, `-1`, `-i` are distinct. -/
theorem quadMarks'_injective : Function.Injective quadMarks' := by
  have hc : Function.Injective fun o => (quadMarks' o : ℂ) := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [quadMarks', coe_circleP, coe_circleI, Complex.ext_iff] at h ⊢ <;> norm_num at h
  exact fun i j h => hc (congrArg _ h)

/-- The class sees the orientation of the boundary: the disc with outgoing open points at `1`,
`i`, `-1` and the disc with the points at `1`, `-i`, `-1` are different points of `N(α, β)`,
although complex conjugation is a homeomorphism of the first onto the second matching the marked
points and the labels: no Möbius transformation of the disc maps `1, i, -1` to `1, -i, -1`. -/
theorem markedDisc_mk_ne_conj :
    BorderedNodalSurface.Moduli.mk (markedDisc triMarks triMarks_injective) ≠
      BorderedNodalSurface.Moduli.mk (markedDisc (fun o => (triMarks o)⁻¹)
        (inv_injective.comp triMarks_injective)) := by
  intro h
  obtain ⟨a, c, ha, hc, hk⟩ := markedDisc_exists_moebius_of_mk_eq _ _ _ _ h
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  simp only [triMarks, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, inv_one, Circle.coe_one, coe_circleI_inv, coe_circleI]
    at h0 h1 h2
  rw [inv_neg, inv_one, coe_neg_one_circle] at h2
  exact Complex.not_moebius_one_I_neg_one ha hc h0 h1 h2

/-- The class sees the cross-ratio: the disc with outgoing open points at `1`, `i`, `-1`, `-i`
and the disc with the points at `1`, `(3 + 4 i) / 5`, `-1`, `-i` (the same cyclic order, so the
surfaces are homeomorphic preserving the orientation and the marked points) are different points
of `N(α, β)`: a Möbius transformation of the disc fixing `1`, `-1` and `-i` is the identity. -/
theorem markedDisc_mk_ne_of_crossRatio :
    BorderedNodalSurface.Moduli.mk (markedDisc quadMarks quadMarks_injective) ≠
      BorderedNodalSurface.Moduli.mk (markedDisc quadMarks' quadMarks'_injective) := by
  intro h
  obtain ⟨a, c, ha, hc, hk⟩ := markedDisc_exists_moebius_of_mk_eq _ _ _ _ h
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  simp only [quadMarks, quadMarks', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Circle.coe_one, coe_circleI_inv,
    coe_circleI, coe_circleP, coe_neg_one_circle] at h0 h1 h2 h3
  obtain ⟨rfl, rfl⟩ := Complex.moebius_eq_id_of_fixed ha hc h0 h2 h3
  have := congrArg Complex.re h1
  norm_num at this

end RiemannSurfaceModuliModels

namespace RiemannSurfaceModuliModels

open OnePoint Canon.Models.RiemannSphereOnePoint RiemannSphereDisc
open scoped Canon.Models.RiemannSphereOnePoint

/-- An identification through a map that is not the identity: rotating the outgoing open marked
points of a disc by a unit complex number `u` does not change its class. The isomorphism is the
rotation of the sphere, `w ↦ u w` in the coordinate `1 / z`, which is holomorphic. -/
theorem markedDisc_mk_eq_rotate {n : ℕ} (u : Circle) (p : Fin n → Circle)
    (hp : Function.Injective p) :
    BorderedNodalSurface.Moduli.mk (markedDisc p hp) =
      BorderedNodalSurface.Moduli.mk (markedDisc (fun o => u * p o)
        ((mul_right_injective u).comp hp)) := by
  have hs : ∀ (r : Fin n → Circle) (hr : Function.Injective r),
      (markedDisc r hr).coords.surface = outerDisc := fun _ _ => sphereOneHole_surface
  refine Quot.sound ⟨sphereRot u, (sphereRot u).symm, Equiv.refl _,
    fun _ => Homeomorph.mulLeft u, Equiv.refl _, ?_⟩
  intro f
  refine ⟨?_, ?_, (sphereRot u).continuous.continuousOn,
    (sphereRot u).symm.continuous.continuousOn, ?_, fun i ζ => ?_, fun k => k.elim0,
    fun c => c.elim0, fun o => o.elim0, fun o => rfl, fun _ _ _ => rfl⟩
  · rw [hs, hs]
    exact bijOn_sphereRot_outerDisc u
  · exact ⟨fun x _ => (sphereRot u).symm_apply_apply x, fun x _ => (sphereRot u).apply_symm_apply x⟩
  · refine (mdifferentiableOn_sphereRot u).mono fun x hx => outerDisc_subset_source ?_
    rw [← hs p hp]
    exact interior_subset hx.1
  · exact sphereRot_symm_inv_circle u ζ

end RiemannSurfaceModuliModels

/-! ### The exceptional annulus is one point

The annuli `1/2 ≤ |z| ≤ r` of the sphere, without marked points, are exceptional annuli, and all
of them have the same class (`unmarkedAnnulus_mk_eq`): the radial stretch from one to another is
an isomorphism, although no holomorphy is asked of it. -/

namespace RiemannSurfaceModuliModels

open OnePoint Canon.Models.RiemannSphereOnePoint
open scoped Canon.Models.RiemannSphereOnePoint

/-- The coordinate change `w ↦ r w` of `ℂ`, for a real number `r ≠ 0`. -/
def sphereScaleChart (r : ℝ) (hr : r ≠ 0) : OpenPartialHomeomorph ℂ ℂ :=
  (Homeomorph.mulLeft₀ (r : ℂ) (Complex.ofReal_ne_zero.2 hr)).toOpenPartialHomeomorph

/-- `w ↦ r w` is analytic with analytic inverse. -/
theorem sphereScaleChart_mem_contDiffGroupoid (r : ℝ) (hr : r ≠ 0) :
    sphereScaleChart r hr ∈ contDiffGroupoid ω 𝓘(ℂ) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
  have hf : ContDiff ℂ ω (sphereScaleChart r hr) := by
    rw [show ⇑(sphereScaleChart r hr) = fun z => (r : ℂ) * z from rfl]
    exact contDiff_const.mul contDiff_id
  have hg : ContDiff ℂ ω (sphereScaleChart r hr).symm := by
    rw [show ⇑(sphereScaleChart r hr).symm = fun z => (r : ℂ)⁻¹ * z from rfl]
    exact contDiff_const.mul contDiff_id
  refine ⟨?_, ?_⟩
  · simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp_id, Function.id_comp]
    exact hf.contDiffOn
  · simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.comp_id, Function.id_comp]
    exact hg.contDiffOn

/-- For `r > 1` the closed disc `|2 z| ≤ 1` about `0` and the closed disc `|r / z| ≤ 1` about `∞`
of `ℙ¹` are disjoint. -/
theorem sphereAnnulus_disjoint (r : ℝ) (hr : 1 < r) :
    Disjoint ((chartZero ≫ₕ sphereDoubleChart).symm '' Metric.closedBall 0 1)
      ((chartInfty ≫ₕ sphereScaleChart r (by positivity)).symm '' Metric.closedBall 0 1) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwe⟩
  rw [mem_closedBall_zero_iff] at hz hw
  change sphereInv (((r : ℂ)⁻¹ * w : ℂ) : OnePoint ℂ) = ((2⁻¹ * z : ℂ) : OnePoint ℂ) at hwe
  by_cases hw0 : ((r : ℂ)⁻¹ * w : ℂ) = 0
  · rw [hw0, sphereInv_zero] at hwe
    exact OnePoint.coe_ne_infty _ hwe.symm
  rw [sphereInv_coe_of_ne hw0] at hwe
  have h := congrArg norm (OnePoint.coe_injective hwe)
  have h2 : ‖(2 : ℂ)⁻¹‖ = 2⁻¹ := by norm_num
  have hrn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hw1 : w ≠ 0 := fun h0 => hw0 (by rw [h0, mul_zero])
  have ha : 0 < ‖w‖ := norm_pos_iff.2 hw1
  rw [norm_inv, norm_mul, norm_mul, norm_inv, hrn, h2, mul_inv, inv_inv] at h
  have hinv : 1 ≤ ‖w‖⁻¹ := (one_le_inv₀ ha).2 hw
  nlinarith [norm_nonneg z]

/-- Two coordinatised holes on the Riemann sphere `ℙ¹`, for a real number `r > 1`: the point `0`
with the coordinate `w = 2 z` and the point `∞` with the coordinate `w = r / z`. The surface is
the closed annulus `1/2 ≤ |z| ≤ r` (`sphereAnnulus_surface_eq`). -/
def sphereAnnulus (r : ℝ) (hr : 1 < r) : BoundaryCoordinates (OnePoint ℂ) 2 where
  point := ![((0 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)]
  coord := ![chartZero ≫ₕ sphereDoubleChart, chartInfty ≫ₕ sphereScaleChart r (by positivity)]
  coord_mem i := by
    fin_cases i
    · exact sphere_trans_mem_maximalAtlas (IsManifold.subset_maximalAtlas (Set.mem_insert _ _))
        sphereDoubleChart_mem_contDiffGroupoid
    · exact sphere_trans_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (Set.mem_insert_of_mem _ rfl))
        (sphereScaleChart_mem_contDiffGroupoid r _)
  point_mem i := by
    fin_cases i
    · exact ⟨by simp [chartZero_source], trivial⟩
    · exact ⟨by simp [chartInfty_source], trivial⟩
  coord_point i := by
    fin_cases i
    · show 2 * chartZero ((0 : ℂ) : OnePoint ℂ) = 0
      rw [chartZero_coe, mul_zero]
    · show (r : ℂ) * chartZero (sphereInv (∞ : OnePoint ℂ)) = 0
      rw [sphereInv_infty, chartZero_coe, mul_zero]
  closedBall_subset i := by
    fin_cases i
    · exact fun _ _ => ⟨trivial, by simp [chartZero_target]⟩
    · exact fun _ _ => ⟨trivial, by simp [chartInfty_target]⟩
  pairwise_disjoint i j hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact sphereAnnulus_disjoint r hr
    · exact (sphereAnnulus_disjoint r hr).symm
    · exact absurd rfl hij

/-- The surface of `sphereAnnulus r`, computed: the closed annulus `1/2 ≤ |z| ≤ r` of
`ℂ ⊆ ℙ¹`. -/
theorem sphereAnnulus_surface_eq (r : ℝ) (hr : 1 < r) :
    (sphereAnnulus r hr).surface = ((↑) : ℂ → OnePoint ℂ) '' {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ r} := by
  have h2 : ‖(2 : ℂ)⁻¹‖ = 2⁻¹ := by norm_num
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hrn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  ext x
  constructor
  · intro hx
    induction x with
    | infty =>
      refine absurd ⟨0, Metric.mem_ball_self one_pos, ?_⟩ (hx 1)
      change sphereInv (((r : ℂ)⁻¹ * 0 : ℂ) : OnePoint ℂ) = (∞ : OnePoint ℂ)
      rw [mul_zero, sphereInv_zero]
    | coe z =>
      refine ⟨z, ⟨not_lt.1 fun hlt => ?_, not_lt.1 fun hlt => ?_⟩, rfl⟩
      · refine hx 0 ⟨2 * z, ?_, ?_⟩
        · rw [mem_ball_zero_iff, norm_mul, Complex.norm_two]
          linarith
        · change ((2⁻¹ * (2 * z) : ℂ) : OnePoint ℂ) = z
          rw [inv_mul_cancel_left₀ two_ne_zero]
      · have hz : z ≠ 0 := by
          rintro rfl
          rw [norm_zero] at hlt
          linarith
        have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz
        refine hx 1 ⟨(r : ℂ) * z⁻¹, ?_, ?_⟩
        · rw [mem_ball_zero_iff, norm_mul, norm_inv, hrn, ← div_eq_mul_inv, div_lt_one hzpos]
          exact hlt
        · change sphereInv (((r : ℂ)⁻¹ * ((r : ℂ) * z⁻¹) : ℂ) : OnePoint ℂ) = z
          rw [inv_mul_cancel_left₀ hr0, sphereInv_coe_of_ne (inv_ne_zero hz), inv_inv]
  · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩ i ⟨w, hw, hwe⟩
    rw [mem_ball_zero_iff] at hw
    fin_cases i
    · change ((2⁻¹ * w : ℂ) : OnePoint ℂ) = (z : OnePoint ℂ) at hwe
      have hn := congrArg norm (OnePoint.coe_injective hwe)
      rw [norm_mul, h2] at hn
      linarith
    · change sphereInv (((r : ℂ)⁻¹ * w : ℂ) : OnePoint ℂ) = (z : OnePoint ℂ) at hwe
      by_cases hw0 : ((r : ℂ)⁻¹ * w : ℂ) = 0
      · rw [hw0, sphereInv_zero] at hwe
        exact OnePoint.coe_ne_infty _ hwe.symm
      rw [sphereInv_coe_of_ne hw0] at hwe
      have hz : z * ((r : ℂ)⁻¹ * w) = 1 := by
        rw [← OnePoint.coe_injective hwe]
        exact inv_mul_cancel₀ hw0
      have hn := congrArg norm hz
      rw [norm_mul, norm_mul, norm_one, norm_inv, hrn] at hn
      have hrpos : (0 : ℝ) < r := by positivity
      have : ‖z‖ * ‖w‖ = r := by
        field_simp at hn
        linarith
      nlinarith [norm_nonneg z, norm_nonneg w]

/-- The boundary circles of `sphereAnnulus r`, computed: the circle about `0` is `|z| = 1/2`,
`ζ ↦ ζ⁻¹ / 2`, and the circle about `∞` is `|z| = r`, `ζ ↦ r ζ`. -/
theorem sphereAnnulus_boundaryParam (r : ℝ) (hr : 1 < r) (ζ : Circle) :
    (sphereAnnulus r hr).boundaryParam 0 ζ = ((2⁻¹ * (ζ : ℂ)⁻¹ : ℂ) : OnePoint ℂ) ∧
      (sphereAnnulus r hr).boundaryParam 1 ζ = (((r : ℂ) * (ζ : ℂ) : ℂ) : OnePoint ℂ) := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  refine ⟨rfl, ?_⟩
  change sphereInv (((r : ℂ)⁻¹ * (ζ : ℂ)⁻¹ : ℂ) : OnePoint ℂ) = _
  rw [sphereInv_coe_of_ne (mul_ne_zero (inv_ne_zero hr0)
    (inv_ne_zero (Circle.coe_ne_zero ζ))), mul_inv, inv_inv, inv_inv]

/-- The radial stretch of the plane that fixes the circle `|z| = 1/2` and multiplies the distance
to it by `a`: `z ↦ (1/2 + a (|z| - 1/2)) z / |z|`. -/
def radialStretch (a : ℝ) (z : ℂ) : ℂ := (((1 / 2 + a * (‖z‖ - 1 / 2)) / ‖z‖ : ℝ) : ℂ) * z

/-- The radial stretch moves a point of modulus `t ≥ 1/2` to modulus `1/2 + a (t - 1/2)`. -/
theorem norm_radialStretch {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 1 / 2 ≤ ‖z‖) :
    ‖radialStretch a z‖ = 1 / 2 + a * (‖z‖ - 1 / 2) := by
  have hpos : 0 < ‖z‖ := by linarith
  have hnum : 0 < 1 / 2 + a * (‖z‖ - 1 / 2) := by nlinarith
  rw [radialStretch, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos hnum hpos).le,
    div_mul_cancel₀ _ hpos.ne']

/-- The radial stretches by `a` and by `a⁻¹` are inverse to each other outside the disc
`|z| < 1/2`. -/
theorem radialStretch_inv_radialStretch {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : 1 / 2 ≤ ‖z‖) :
    radialStretch a⁻¹ (radialStretch a z) = z := by
  have hpos : 0 < ‖z‖ := by linarith
  have hnum : 0 < 1 / 2 + a * (‖z‖ - 1 / 2) := by nlinarith
  have hn := norm_radialStretch ha hz
  rw [radialStretch, hn]
  rw [radialStretch, ← mul_assoc, ← Complex.ofReal_mul]
  have : (1 / 2 + a⁻¹ * (1 / 2 + a * (‖z‖ - 1 / 2) - 1 / 2)) / (1 / 2 + a * (‖z‖ - 1 / 2)) *
      ((1 / 2 + a * (‖z‖ - 1 / 2)) / ‖z‖) = 1 := by
    rw [add_sub_cancel_left, inv_mul_cancel_left₀ ha.ne', add_sub_cancel, div_mul_div_comm,
      mul_comm, div_self (mul_pos hnum hpos).ne']
  rw [this, Complex.ofReal_one, one_mul]

/-- The radial stretch is continuous away from the origin. -/
theorem continuousOn_radialStretch (a : ℝ) : ContinuousOn (radialStretch a) {z | z ≠ 0} := by
  unfold radialStretch
  refine ContinuousOn.mul (Complex.continuous_ofReal.comp_continuousOn ?_) continuousOn_id
  refine ContinuousOn.div (by fun_prop) continuous_norm.continuousOn fun z hz => ?_
  exact norm_ne_zero_iff.2 hz

/-- The radial stretch fixes the circle `|z| = 1/2`. -/
theorem radialStretch_of_norm_eq_half (a : ℝ) {z : ℂ} (hz : ‖z‖ = 1 / 2) :
    radialStretch a z = z := by
  rw [radialStretch, hz, sub_self, mul_zero, add_zero, div_self (by norm_num), Complex.ofReal_one,
    one_mul]

/-- The radial stretch by `(r' - 1/2) / (r - 1/2)` maps the circle `|z| = r` to the circle
`|z| = r'`: it sends `r ζ` to `r' ζ`. -/
theorem radialStretch_mul_circle {r r' : ℝ} (hr : 1 < r) (ζ : Circle) :
    radialStretch ((r' - 1 / 2) / (r - 1 / 2)) ((r : ℂ) * ζ) = (r' : ℂ) * ζ := by
  have hr0 : (0 : ℝ) < r := by positivity
  have hn : ‖(r : ℂ) * (ζ : ℂ)‖ = r := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  rw [radialStretch, hn, div_mul_cancel₀ _ (by linarith : r - 1 / 2 ≠ 0), ← mul_assoc,
    ← Complex.ofReal_mul]
  congr 2
  field_simp
  ring

/-- The radial stretch by `(r' - 1/2) / (r - 1/2)` maps the annulus `1/2 ≤ |z| ≤ r` into the
annulus `1/2 ≤ |z| ≤ r'`. -/
theorem radialStretch_mem {r r' : ℝ} (hr : 1 < r) (hr' : 1 < r') {z : ℂ}
    (hz : 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ r) :
    1 / 2 ≤ ‖radialStretch ((r' - 1 / 2) / (r - 1 / 2)) z‖ ∧
      ‖radialStretch ((r' - 1 / 2) / (r - 1 / 2)) z‖ ≤ r' := by
  have ha : 0 < (r' - 1 / 2) / (r - 1 / 2) := div_pos (by linarith) (by linarith)
  rw [norm_radialStretch ha hz.1]
  refine ⟨by nlinarith [hz.1], ?_⟩
  have h1 : (r' - 1 / 2) / (r - 1 / 2) * (‖z‖ - 1 / 2) ≤
      (r' - 1 / 2) / (r - 1 / 2) * (r - 1 / 2) :=
    mul_le_mul_of_nonneg_left (by linarith [hz.2]) ha.le
  rw [div_mul_cancel₀ _ (by linarith : r - 1 / 2 ≠ 0)] at h1
  linarith

/-- The radial stretch as a map of the sphere `ℙ¹` (its value at `∞` plays no role). -/
def sphereStretch (a : ℝ) (x : OnePoint ℂ) : OnePoint ℂ :=
  ((radialStretch a (chartZero x) : ℂ) : OnePoint ℂ)

/-- The radial stretch of the sphere on the points of the plane. -/
theorem sphereStretch_coe (a : ℝ) (z : ℂ) :
    sphereStretch a (z : OnePoint ℂ) = ((radialStretch a z : ℂ) : OnePoint ℂ) := by
  rw [sphereStretch, chartZero_coe]

/-- The radial stretch of the sphere is continuous on every annulus `1/2 ≤ |z| ≤ r`. -/
theorem continuousOn_sphereStretch (a r : ℝ) :
    ContinuousOn (sphereStretch a) (((↑) : ℂ → OnePoint ℂ) '' {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ r}) := by
  refine OnePoint.continuous_coe.comp_continuousOn ((continuousOn_radialStretch a).comp
    (chartZero.continuousOn.mono ?_) ?_)
  · rintro _ ⟨z, -, rfl⟩
    rw [chartZero_source]
    exact mem_range_self z
  · rintro _ ⟨z, hz, rfl⟩
    rw [chartZero_coe]
    intro h0
    have h1 : (1 : ℝ) / 2 ≤ ‖z‖ := hz.1
    rw [h0, norm_zero] at h1
    norm_num at h1

open BorderedNodalSurface (specialPoints) in
/-- The annulus `1/2 ≤ |z| ≤ r` of `ℙ¹` without marked points and without nodes, both boundary
circles free and labelled by the D-brane `0`: a point of `N((0, 0), (0, 0))` over `Λ = Fin 2`. -/
def unmarkedAnnulus (r : ℝ) (hr : 1 < r) :
    BorderedNodalSurface emptyBoundaryFin2 emptyBoundaryFin2 where
  numClosed_in_eq_zero := rfl
  carrier := OnePoint ℂ
  holes := 2
  coords := sphereAnnulus r hr
  nodes := 0
  node k := k.elim0
  closedOut := ⟨fun c => c.elim0, fun c => c.elim0⟩
  closedMark c := c.elim0
  openIn o := o.elim0
  openOut o := o.elim0
  label _ := 0
  injective_special := by
    rintro (a | a | ⟨k, b⟩)
    · exact a.elim0
    · exact a.elim0
    · exact k.elim0
  special_not_closed := by
    rintro (a | a | ⟨k, b⟩)
    · exact a.elim0
    · exact a.elim0
    · exact k.elim0
  label_locallyConstant _ _ _ _ := Eventually.of_forall fun _ => rfl
  label_openIn o := o.elim0
  label_openOut o := o.elim0
  label_node k := k.elim0
  free_boundary x := by
    refine ⟨0, 1, fun ⟨c, _⟩ => c.elim0, ?_, ?_⟩
    · rintro ⟨s, -⟩
      rcases s with a | a | ⟨k, b⟩
      · exact a.elim0
      · exact a.elim0
      · exact k.elim0
    · exact Relation.EqvGen.rel _ _ (Or.inl (by rw [connectedComponent_sphere]; trivial))
  stable _ _ _ := by
    rintro ⟨s, ⟨p, rfl⟩, -⟩
    exact p.1.elim0

/-- Both boundary circles of `unmarkedAnnulus r` bound an exceptional annulus: their component
is the sphere, of genus `0`, with two holes, no outgoing closed circle and no special point. -/
theorem unmarkedAnnulus_isExceptionalAnnulus (r : ℝ) (hr : 1 < r) (i : Fin 2) :
    (unmarkedAnnulus r hr).IsExceptionalAnnulus i := by
  refine ⟨?_, ?_, fun j _ => ⟨fun ⟨c, _⟩ => c.elim0, fun s => ?_⟩⟩
  · show Surface.HasGenus (connectedComponent ((sphereAnnulus r hr).point i : OnePoint ℂ)) 0
    rw [connectedComponent_sphere]
    exact hasGenus_zero_of_homeomorph (Homeomorph.Set.univ _)
  · show Nat.card {j : Fin 2 // (sphereAnnulus r hr).point j ∈
      connectedComponent ((sphereAnnulus r hr).point i : OnePoint ℂ)} = 2
    rw [connectedComponent_sphere]
    simp
  · rcases s with a | a | ⟨k, b⟩
    · exact a.elim0
    · exact a.elim0
    · exact k.elim0

/-- The exceptional annulus is one point of `N(α, β)`: the annuli `1/2 ≤ |z| ≤ r` of `ℙ¹`, for
all `r > 1`, have the same class. The isomorphism is the radial stretch, a homeomorphism that
matches the boundary circles; no holomorphy is asked of it, since both surfaces are exceptional
annuli. -/
theorem unmarkedAnnulus_mk_eq (r r' : ℝ) (hr : 1 < r) (hr' : 1 < r') :
    BorderedNodalSurface.Moduli.mk (unmarkedAnnulus r hr) =
      BorderedNodalSurface.Moduli.mk (unmarkedAnnulus r' hr') := by
  have ha : 0 < (r' - 1 / 2) / (r - 1 / 2) := div_pos (by linarith) (by linarith)
  have hinv : ((r' - 1 / 2) / (r - 1 / 2))⁻¹ = (r - 1 / 2) / (r' - 1 / 2) := inv_div _ _
  have hs : ∀ (t : ℝ) (ht : 1 < t), (unmarkedAnnulus t ht).coords.surface =
      ((↑) : ℂ → OnePoint ℂ) '' {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ t} := sphereAnnulus_surface_eq
  have hmaps : MapsTo (sphereStretch ((r' - 1 / 2) / (r - 1 / 2)))
      (unmarkedAnnulus r hr).coords.surface (unmarkedAnnulus r' hr').coords.surface := by
    rw [hs, hs]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, radialStretch_mem hr hr' hz, (sphereStretch_coe _ z).symm⟩
  have hmaps' : MapsTo (sphereStretch ((r' - 1 / 2) / (r - 1 / 2))⁻¹)
      (unmarkedAnnulus r' hr').coords.surface (unmarkedAnnulus r hr).coords.surface := by
    rw [hs, hs, hinv]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, radialStretch_mem hr' hr hz, (sphereStretch_coe _ z).symm⟩
  have hinvOn : InvOn (sphereStretch ((r' - 1 / 2) / (r - 1 / 2))⁻¹)
      (sphereStretch ((r' - 1 / 2) / (r - 1 / 2)))
      (unmarkedAnnulus r hr).coords.surface (unmarkedAnnulus r' hr').coords.surface := by
    constructor
    · intro x hx
      rw [hs] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      rw [sphereStretch_coe, sphereStretch_coe, radialStretch_inv_radialStretch ha hz.1]
    · intro x hx
      rw [hs] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      rw [sphereStretch_coe, sphereStretch_coe]
      have h := radialStretch_inv_radialStretch (inv_pos.2 ha) hz.1
      rw [inv_inv] at h
      rw [h]
  refine Quot.sound ⟨sphereStretch ((r' - 1 / 2) / (r - 1 / 2)),
    sphereStretch ((r' - 1 / 2) / (r - 1 / 2))⁻¹, Equiv.refl _, fun _ => Homeomorph.refl _,
    Equiv.refl _, ?_⟩
  intro f
  refine ⟨hinvOn.bijOn hmaps hmaps', hinvOn, ?_, ?_, fun x hx => ?_, fun i ζ => ?_,
    fun k => k.elim0, fun c => c.elim0, fun o => o.elim0, fun o => o.elim0, fun _ _ _ => rfl⟩
  · rw [hs]
    exact continuousOn_sphereStretch _ _
  · rw [hs]
    exact continuousOn_sphereStretch _ _
  · refine absurd (mem_iUnion₂.2 ⟨0, unmarkedAnnulus_isExceptionalAnnulus r hr 0, ?_⟩) hx.2
    show (x : OnePoint ℂ) ∈ connectedComponent ((sphereAnnulus r hr).point 0 : OnePoint ℂ)
    rw [connectedComponent_sphere]
    trivial
  · fin_cases i
    · show sphereStretch _ ((sphereAnnulus r hr).boundaryParam 0 ζ) =
        (sphereAnnulus r' hr').boundaryParam 0 ζ
      rw [(sphereAnnulus_boundaryParam r hr ζ).1, (sphereAnnulus_boundaryParam r' hr' ζ).1,
        sphereStretch_coe, radialStretch_of_norm_eq_half]
      rw [norm_mul, norm_inv, norm_inv, Circle.norm_coe, Complex.norm_two]
      norm_num
    · show sphereStretch _ ((sphereAnnulus r hr).boundaryParam 1 ζ) =
        (sphereAnnulus r' hr').boundaryParam 1 ζ
      rw [(sphereAnnulus_boundaryParam r hr ζ).2, (sphereAnnulus_boundaryParam r' hr' ζ).2,
        sphereStretch_coe, radialStretch_mul_circle hr]

end RiemannSurfaceModuliModels

/-! ### The class remembers the modulus of an annulus

Two annuli with an outgoing open marked point on each boundary circle are not exceptional, so an
isomorphism between them is holomorphic inside. The annuli `1/2 ≤ |z| ≤ 2` and `1/2 ≤ |z| ≤ 8`
of the sphere, so marked, are different points (`markedAnnulus_mk_ne`), whereas without marked
points they are the same point (`unmarkedAnnulus_mk_eq`). -/

namespace BorderedNodalSurface

variable {Λ : Type*} {α β : OpenClosedBoundary Λ}

/-- A boundary circle with an outgoing open marked point does not bound an exceptional annulus. -/
theorem not_isExceptionalAnnulus_of_openOut (S : BorderedNodalSurface α β) {i : Fin S.holes}
    (hi : ∃ o, (S.openOut o).1 = i) : ¬ S.IsExceptionalAnnulus i := by
  rintro ⟨-, -, h⟩
  obtain ⟨o, ho⟩ := hi
  exact (h i mem_connectedComponent).2 (Sum.inr (Sum.inl o)) ho

/-- The relation used to compare the classes of surfaces with an outgoing open marked point on
every boundary circle: both surfaces are so marked or neither is, and if they are there is a
homeomorphism of the surfaces, holomorphic with its inverse inside. -/
def MarkedRel (X Y : BorderedNodalSurface α β) : Prop :=
  ((∀ j, ∃ o, (X.openOut o).1 = j) ↔ ∀ j, ∃ o, (Y.openOut o).1 = j) ∧
    ((∀ j, ∃ o, (X.openOut o).1 = j) →
      ∃ (Φ : X.carrier → Y.carrier) (Ψ : Y.carrier → X.carrier),
        BijOn Φ X.coords.surface Y.coords.surface ∧ InvOn Ψ Φ X.coords.surface Y.coords.surface ∧
        ContinuousOn Φ X.coords.surface ∧ ContinuousOn Ψ Y.coords.surface ∧
        BijOn Φ (interior X.coords.surface) (interior Y.coords.surface) ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Φ (interior X.coords.surface) ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Ψ (interior Y.coords.surface))

/-- `MarkedRel` is reflexive (the identity). -/
theorem markedRel_refl (X : BorderedNodalSurface α β) : MarkedRel X X :=
  ⟨Iff.rfl, fun _ => ⟨id, id, bijOn_id _, invOn_id _, continuousOn_id, continuousOn_id, bijOn_id _,
    mdifferentiableOn_id, mdifferentiableOn_id⟩⟩

/-- `MarkedRel` is symmetric (the inverse homeomorphism). -/
theorem MarkedRel.symm {X Y : BorderedNodalSurface α β} (h : MarkedRel X Y) : MarkedRel Y X := by
  refine ⟨h.1.symm, fun hY => ?_⟩
  obtain ⟨Φ, Ψ, hb, hinv, hΦ, hΨ, hbi, hdΦ, hdΨ⟩ := h.2 (h.1.2 hY)
  have hmaps : MapsTo Ψ Y.coords.surface X.coords.surface := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hb.surjOn hy
    rw [hinv.1 hx]; exact hx
  have hmapsi : MapsTo Ψ (interior Y.coords.surface) (interior X.coords.surface) := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hbi.surjOn hy
    rw [hinv.1 (interior_subset hx)]; exact hx
  exact ⟨Ψ, Φ, hinv.symm.bijOn hmaps hb.mapsTo, hinv.symm, hΨ, hΦ,
    (hinv.symm.mono interior_subset interior_subset).bijOn hmapsi hbi.mapsTo, hdΨ, hdΦ⟩

/-- `MarkedRel` is transitive (the composite homeomorphism). -/
theorem MarkedRel.trans {X Y Z : BorderedNodalSurface α β} (h : MarkedRel X Y)
    (h' : MarkedRel Y Z) : MarkedRel X Z := by
  refine ⟨h.1.trans h'.1, fun hX => ?_⟩
  obtain ⟨Φ, Ψ, hb, hinv, hΦ, hΨ, hbi, hdΦ, hdΨ⟩ := h.2 hX
  obtain ⟨Φ', Ψ', hb', hinv', hΦ', hΨ', hbi', hdΦ', hdΨ'⟩ := h'.2 (h.1.1 hX)
  have hmaps : MapsTo Ψ' Z.coords.surface Y.coords.surface := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hb'.surjOn hy
    rw [hinv'.1 hx]; exact hx
  have hmapsi : MapsTo Ψ' (interior Z.coords.surface) (interior Y.coords.surface) := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hbi'.surjOn hy
    rw [hinv'.1 (interior_subset hx)]; exact hx
  refine ⟨Φ' ∘ Φ, Ψ ∘ Ψ', hb'.comp hb, ⟨fun x hx => ?_, fun z hz => ?_⟩, hΦ'.comp hΦ hb.mapsTo,
    hΨ.comp hΨ' hmaps, hbi'.comp hbi, hdΦ'.comp hdΦ hbi.mapsTo, hdΨ.comp hdΨ' hmapsi⟩
  · simp only [Function.comp_apply]
    rw [hinv'.1 (hb.mapsTo hx), hinv.1 hx]
  · simp only [Function.comp_apply]
    rw [hinv.2 (hmaps hz), hinv'.2 hz]

/-- An isomorphism of surfaces with an outgoing open marked point on every boundary circle is
holomorphic with its inverse: no component is an exceptional annulus. -/
theorem Iso.markedRel {X Y : BorderedNodalSurface α β} (h : X.Iso Y) : MarkedRel X Y := by
  obtain ⟨Φ, Ψ, σ, ψ, τ, hb, hinv, hΦ, hΨ, hd, hbd, -, -, -, hout, -⟩ := h
  have hiff : (∀ j, ∃ o, (X.openOut o).1 = j) ↔ ∀ j, ∃ o, (Y.openOut o).1 = j := by
    constructor
    · intro hX j
      obtain ⟨o, ho⟩ := hX (σ.symm j)
      refine ⟨o, ?_⟩
      rw [hout o]
      show σ (X.openOut o).1 = j
      rw [ho, Equiv.apply_symm_apply]
    · intro hY j
      obtain ⟨o, ho⟩ := hY (σ j)
      refine ⟨o, σ.injective ?_⟩
      rw [← ho, hout o]
  refine ⟨hiff, fun hX => ?_⟩
  have hbi := bijOn_interior_of_boundary hb hbd
  have hempty : (⋃ i ∈ {i | X.IsExceptionalAnnulus i}, connectedComponent (X.coords.point i)) =
      (∅ : Set X.carrier) := by
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists]
    exact fun i hi _ => X.not_isExceptionalAnnulus_of_openOut (hX i) hi
  rw [hempty, sdiff_empty] at hd
  exact ⟨Φ, Ψ, hb, hinv, hΦ, hΨ, hbi, hd,
    RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn isOpen_interior
      isOpen_interior hd hbi (hinv.mono interior_subset interior_subset)
      (hΨ.mono interior_subset)⟩

/-- Surfaces with the same class are related by `MarkedRel`. -/
theorem Moduli.markedRel_of_mk_eq {S T : BorderedNodalSurface α β}
    (h : Moduli.mk S = Moduli.mk T) : MarkedRel S T := by
  have h' : Relation.EqvGen Iso S T := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel _ _ h => exact h.markedRel
  | refl _ => exact markedRel_refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The class remembers the modulus of an annulus. Let every boundary circle of `S` carry an
outgoing open marked point, and let `S` and `T` have coordinates `f`, `g`: bijections of the
surfaces onto the closed annuli `1/2 ≤ |z| ≤ 2` and `1/2 ≤ |z| ≤ 8`, continuous, holomorphic
inside, mapping the interiors onto the open annuli. Then `S` and `T` are different points of
`N(α, β)`. -/
theorem Moduli.mk_ne_of_annulus_coordinates (S T : BorderedNodalSurface α β)
    (hS : ∀ j, ∃ o, (S.openOut o).1 = j) (f : S.carrier → ℂ) (g : T.carrier → ℂ)
    (hf : BijOn f S.coords.surface {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2})
    (hfc : ContinuousOn f S.coords.surface)
    (hfi : BijOn f (interior S.coords.surface) {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2})
    (hfd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (interior S.coords.surface))
    (hg : BijOn g T.coords.surface {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 8})
    (hgc : ContinuousOn g T.coords.surface)
    (hgi : BijOn g (interior T.coords.surface) {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 8})
    (hgd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (interior T.coords.surface)) :
    Moduli.mk S ≠ Moduli.mk T := by
  intro h
  obtain ⟨Φ, Ψ, hb, hinv, hΦ, hΨ, hbi, hdΦ, hdΨ⟩ := (Moduli.markedRel_of_mk_eq h).2 hS
  -- the inverse `e` of the coordinate `f`
  have hne : Nonempty S.carrier := by
    obtain ⟨x, -, -⟩ := hf.surjOn (show (1 : ℂ) ∈ {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} by
      show 1 / 2 ≤ ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ ≤ 2
      rw [norm_one]; norm_num)
    exact ⟨x⟩
  have hopen : IsOpen {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hsub : {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} ⊆ {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} :=
    fun z hz => ⟨hz.1.le, hz.2.le⟩
  set e : ℂ → S.carrier := Function.invFunOn f S.coords.surface with he
  have hinve : InvOn e f S.coords.surface {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} := hf.invOn_invFunOn
  have hemaps : MapsTo e {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} S.coords.surface :=
    hf.surjOn.mapsTo_invFunOn
  have hemapsi : MapsTo e {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} (interior S.coords.surface) :=
    fun z hz => by
      obtain ⟨x, hx, rfl⟩ := hfi.surjOn hz
      rw [hinve.1 (interior_subset hx)]; exact hx
  have hcomp : CompactSpace S.carrier := S.compactSpace
  have hec : ContinuousOn e {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} :=
    RiemannSurfaceHoles.continuousOn_of_invOn_of_isCompact S.coords.isClosed_surface.isCompact hfc
      hf hinve
  have hed : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} :=
    RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn isOpen_interior hopen
      hfd hfi (hinve.mono interior_subset hsub) (hec.mono hsub)
  have heb : BijOn e {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} S.coords.surface :=
    hinve.symm.bijOn hemaps hf.mapsTo
  have hebi : BijOn e {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} (interior S.coords.surface) :=
    (hinve.symm.mono hsub interior_subset).bijOn hemapsi hfi.mapsTo
  -- the map `g ∘ Φ ∘ e` of the closed annulus
  exact Complex.not_bijOn_annulus_two_eight (g ∘ Φ ∘ e) (hg.comp (hb.comp heb))
    (hgc.comp (hΦ.comp hec hemaps) (hb.mapsTo.comp hemaps)) (hgi.comp (hbi.comp hebi))
    ((hgd.comp (hdΦ.comp hed hemapsi) (hbi.mapsTo.comp hemapsi)).differentiableOn)

end BorderedNodalSurface

namespace RiemannSurfaceModuliModels

open OnePoint Canon.Models.RiemannSphereOnePoint RiemannSphereDisc
open scoped Canon.Models.RiemannSphereOnePoint

/-- The interior of the surface of `sphereAnnulus r`, computed: the open annulus
`1/2 < |z| < r`. -/
theorem interior_sphereAnnulus_surface (r : ℝ) (hr : 1 < r) :
    interior (sphereAnnulus r hr).surface =
      ((↑) : ℂ → OnePoint ℂ) '' {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < r} := by
  have hr0 : (0 : ℝ) < r := by positivity
  have hrn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]
  ext x
  rw [BoundaryCoordinates.mem_interior_surface_iff, sphereAnnulus_surface_eq]
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hne⟩
    refine ⟨z, ⟨lt_of_le_of_ne hz.1 fun h => ?_, lt_of_le_of_ne hz.2 fun h => ?_⟩, rfl⟩
    · have hζ : ‖(2 * z)⁻¹‖ = 1 := by
        rw [norm_inv, norm_mul, Complex.norm_two, ← h]; norm_num
      obtain ⟨ζ, hζ'⟩ : ∃ ζ : Circle, (ζ : ℂ) = (2 * z)⁻¹ :=
        ⟨⟨(2 * z)⁻¹, by simpa [Submonoid.unitSphere] using hζ⟩, rfl⟩
      refine hne 0 ζ ?_
      rw [(sphereAnnulus_boundaryParam r hr ζ).1, hζ', inv_inv, inv_mul_cancel_left₀ two_ne_zero]
    · have hζ : ‖z / (r : ℂ)‖ = 1 := by rw [norm_div, hrn, h, div_self hr0.ne']
      obtain ⟨ζ, hζ'⟩ : ∃ ζ : Circle, (ζ : ℂ) = z / r :=
        ⟨⟨z / r, by simpa [Submonoid.unitSphere] using hζ⟩, rfl⟩
      refine hne 1 ζ ?_
      rw [(sphereAnnulus_boundaryParam r hr ζ).2, hζ',
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr0.ne')]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨z, ⟨hz.1.le, hz.2.le⟩, rfl⟩, fun i ζ h => ?_⟩
    have hcases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases hcases i with rfl | rfl
    · rw [show (sphereAnnulus r hr).boundaryParam 0 ζ = _ from
        (sphereAnnulus_boundaryParam r hr ζ).1] at h
      have hn := congrArg norm (OnePoint.coe_injective h)
      rw [norm_mul, norm_inv, norm_inv, Circle.norm_coe, Complex.norm_two] at hn
      have h1 := hz.1
      rw [hn] at h1
      norm_num at h1
    · rw [show (sphereAnnulus r hr).boundaryParam 1 ζ = _ from
        (sphereAnnulus_boundaryParam r hr ζ).2] at h
      have hn := congrArg norm (OnePoint.coe_injective h)
      rw [norm_mul, hrn, Circle.norm_coe, mul_one] at hn
      exact hz.2.ne hn

/-- The coordinate `z` of `ℂ ⊆ ℙ¹` maps the image of a set of the plane bijectively onto it. -/
theorem bijOn_chartZero_image (s : Set ℂ) : BijOn chartZero (((↑) : ℂ → OnePoint ℂ) '' s) s := by
  refine ⟨?_, ?_, fun z hz => ⟨z, ⟨z, hz, rfl⟩, chartZero_coe z⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [chartZero_coe]
    exact hz
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    rw [chartZero_coe, chartZero_coe] at h
    rw [h]

/-- The coordinate `z` is continuous on `ℂ ⊆ ℙ¹`. -/
theorem continuousOn_chartZero_image (s : Set ℂ) :
    ContinuousOn chartZero (((↑) : ℂ → OnePoint ℂ) '' s) :=
  chartZero.continuousOn.mono (by rw [chartZero_source]; exact image_subset_range _ _)

/-- The coordinate `z` is holomorphic on `ℂ ⊆ ℙ¹`. -/
theorem mdifferentiableOn_chartZero_image (s : Set ℂ) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) chartZero (((↑) : ℂ → OnePoint ℂ) '' s) :=
  (mdifferentiableOn_atlas (I := 𝓘(ℂ)) chartZero_mem_atlas).mono
    (by rw [chartZero_source]; exact image_subset_range _ _)

open BorderedNodalSurface (specialPoints) in
/-- The annulus `1/2 ≤ |z| ≤ r` of `ℙ¹` with one outgoing open marked point on each boundary
circle, at `ζ = 1` (the points `z = 1/2` and `z = r`), no node, and the whole boundary labelled by
the D-brane `0`. -/
def markedAnnulus (r : ℝ) (hr : 1 < r) :
    BorderedNodalSurface emptyBoundaryFin2 (outBoundary 2) where
  numClosed_in_eq_zero := rfl
  carrier := OnePoint ℂ
  holes := 2
  coords := sphereAnnulus r hr
  nodes := 0
  node k := k.elim0
  closedOut := ⟨fun c => c.elim0, fun c => c.elim0⟩
  closedMark c := c.elim0
  openIn o := o.elim0
  openOut o := (o, 1)
  label _ := 0
  injective_special := by
    rintro (a | a | ⟨k, b⟩) (a' | a' | ⟨k', b'⟩) h
    · exact a.elim0
    · exact a.elim0
    · exact a.elim0
    · exact a'.elim0
    · exact congrArg (Sum.inr ∘ Sum.inl) (congrArg Prod.fst h)
    · exact k'.elim0
    · exact k.elim0
    · exact k.elim0
    · exact k.elim0
  special_not_closed _ := by
    rintro ⟨c, -⟩
    exact c.elim0
  label_locallyConstant _ _ _ _ := Eventually.of_forall fun _ => rfl
  label_openIn o := o.elim0
  label_openOut _ := Eventually.of_forall fun _ => ⟨rfl, rfl⟩
  label_node k := k.elim0
  free_boundary x := by
    refine ⟨0, Circle.exp Real.pi, fun ⟨c, _⟩ => c.elim0, ?_, ?_⟩
    · rintro ⟨s, hs⟩
      rcases s with a | a | ⟨k, b⟩
      · exact a.elim0
      · exact one_ne_circleExp_pi (congrArg Prod.snd hs)
      · exact k.elim0
    · exact Relation.EqvGen.rel _ _ (Or.inl (by rw [connectedComponent_sphere]; trivial))
  stable _ _ _ := by
    rintro ⟨s, ⟨p, rfl⟩, -⟩
    exact p.1.elim0

/-- Stable annuli of different moduli are different points of `N(α, β)`: the annuli
`1/2 ≤ |z| ≤ 2` and `1/2 ≤ |z| ≤ 8` of `ℙ¹`, with an outgoing open marked point on each boundary
circle, have different classes, since an isomorphism between them would be holomorphic inside.
Without the marked points the same two annuli are one point (`unmarkedAnnulus_mk_eq`). -/
theorem markedAnnulus_mk_ne :
    BorderedNodalSurface.Moduli.mk (markedAnnulus 2 one_lt_two) ≠
      BorderedNodalSurface.Moduli.mk (markedAnnulus 8 (by norm_num)) := by
  have hs : ∀ (t : ℝ) (ht : 1 < t), (markedAnnulus t ht).coords.surface =
      ((↑) : ℂ → OnePoint ℂ) '' {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ t} := sphereAnnulus_surface_eq
  have hi : ∀ (t : ℝ) (ht : 1 < t), interior (markedAnnulus t ht).coords.surface =
      ((↑) : ℂ → OnePoint ℂ) '' {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < t} := interior_sphereAnnulus_surface
  refine BorderedNodalSurface.Moduli.mk_ne_of_annulus_coordinates _ _ (fun j => ⟨j, rfl⟩)
    chartZero chartZero ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hs]; exact bijOn_chartZero_image _
  · rw [hs]; exact continuousOn_chartZero_image _
  · rw [hi]; exact bijOn_chartZero_image _
  · rw [hi]; exact mdifferentiableOn_chartZero_image _
  · rw [hs]; exact bijOn_chartZero_image _
  · rw [hs]; exact continuousOn_chartZero_image _
  · rw [hi]; exact bijOn_chartZero_image _
  · rw [hi]; exact mdifferentiableOn_chartZero_image _

end RiemannSurfaceModuliModels

/-! ### The class of a marked disc is its orbit under the Möbius transformations

Every Möbius transformation of the disc, not only the rotations, is an isomorphism of marked
discs (`markedDisc_mk_eq_moebius`), so two marked discs are the same point exactly when a Möbius
transformation moves the marked points of one to those of the other (`markedDisc_mk_eq_iff`).
The discs with two marked points are one point (`markedDisc_two_mk_eq`), as are those with one
(`markedDisc_one_mk_eq`). -/

namespace RiemannSurfaceModuliModels

open OnePoint Canon.Models.RiemannSphereOnePoint RiemannSphereDisc
open scoped Canon.Models.RiemannSphereOnePoint

/-- The class of a marked disc depends on the marked points only. -/
theorem markedDisc_mk_congr {n : ℕ} {p q : Fin n → Circle} (hp : Function.Injective p)
    (hq : Function.Injective q) (h : p = q) :
    BorderedNodalSurface.Moduli.mk (markedDisc p hp) =
      BorderedNodalSurface.Moduli.mk (markedDisc q hq) := by
  subst h
  rfl

/-- An identification through a map that is not a rotation: moving the outgoing open marked
points of a disc by a Möbius transformation `w ↦ (c w + a) / (1 + ā c w)` of the disc, `‖a‖ < 1`,
`‖c‖ = 1`, does not change its class. The isomorphism is that transformation in the coordinate
`1 / z`. -/
theorem markedDisc_mk_eq_moebius {n : ℕ} (a c : ℂ) (ha : ‖a‖ < 1) (hc : ‖c‖ = 1)
    (p : Fin n → Circle) (hp : Function.Injective p) :
    BorderedNodalSurface.Moduli.mk (markedDisc p hp) =
      BorderedNodalSurface.Moduli.mk (markedDisc (fun o => discMoebiusCircle a c ha hc (p o))
        ((discMoebiusCircle a c ha hc).injective.comp hp)) := by
  have hs : ∀ (r : Fin n → Circle) (hr : Function.Injective r),
      (markedDisc r hr).coords.surface = outerDisc := fun _ _ => sphereOneHole_surface
  refine Quot.sound ⟨sphereMoebius a c, sphereMoebius (-(conj c * a)) (conj c), Equiv.refl _,
    fun _ => discMoebiusCircle a c ha hc, Equiv.refl _, ?_⟩
  intro f
  refine ⟨?_, ?_, ?_, ?_, ?_, fun i ζ => ?_, fun k => k.elim0,
    fun c => c.elim0, fun o => o.elim0, fun o => rfl, fun _ _ _ => rfl⟩
  · rw [hs, hs]
    exact bijOn_sphereMoebius_outerDisc ha hc
  · rw [hs, hs]
    exact invOn_sphereMoebius ha hc
  · rw [hs]
    exact continuousOn_sphereMoebius ha hc
  · rw [hs]
    exact continuousOn_sphereMoebius (norm_neg_conj_mul_lt_one ha hc).1
      (norm_neg_conj_mul_lt_one ha hc).2
  · refine (mdifferentiableOn_sphereMoebius ha hc).mono fun x hx => ?_
    rw [← hs p hp]
    exact hx.1
  · exact sphereMoebius_symm_inv_circle ha hc ζ

/-- The class of a marked disc is its orbit under the Möbius transformations of the disc: two
discs of `ℙ¹` with `n` outgoing open marked points at `p` and at `q` are the same point of
`N(α, β)` exactly when `q o = (c · p o + a) / (1 + ā c · p o)` for all `o`, for some `‖a‖ < 1`
and `‖c‖ = 1`. -/
theorem markedDisc_mk_eq_iff {n : ℕ} (p q : Fin n → Circle) (hp : Function.Injective p)
    (hq : Function.Injective q) :
    BorderedNodalSurface.Moduli.mk (markedDisc p hp) =
        BorderedNodalSurface.Moduli.mk (markedDisc q hq) ↔
      ∃ a c : ℂ, ‖a‖ < 1 ∧ ‖c‖ = 1 ∧
        ∀ o, (q o : ℂ) = (c * p o + a) / (1 + conj a * c * p o) := by
  refine ⟨markedDisc_exists_moebius_of_mk_eq p q hp hq, ?_⟩
  rintro ⟨a, c, ha, hc, h⟩
  rw [markedDisc_mk_eq_moebius a c ha hc p hp]
  exact markedDisc_mk_congr _ _ (funext fun o => Circle.ext (h o).symm)

/-- The marked points `1` and `-1` are distinct. -/
theorem injective_one_neg_one : Function.Injective (![1, -1] : Fin 2 → Circle) := by
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd h.symm (Circle.neg_ne_self 1)
  · exact absurd h (Circle.neg_ne_self 1)
  · rfl

/-- The discs with two outgoing open marked points are one point of `N(α, β)`: a rotation
followed by a parabolic Möbius transformation moves any two marked points to `1` and `-1`. The
source declares the moduli space of these unstable discs a single point; here it follows from
the definition. -/
theorem markedDisc_two_mk_eq (p q : Fin 2 → Circle) (hp : Function.Injective p)
    (hq : Function.Injective q) :
    BorderedNodalSurface.Moduli.mk (markedDisc p hp) =
      BorderedNodalSurface.Moduli.mk (markedDisc q hq) := by
  have key : ∀ (r : Fin 2 → Circle) (hr : Function.Injective r),
      BorderedNodalSurface.Moduli.mk (markedDisc r hr) =
        BorderedNodalSurface.Moduli.mk (markedDisc ![1, -1] injective_one_neg_one) := by
    intro r hr
    obtain ⟨a, c, ha, hc, e₀, e₁⟩ := exists_discMoebius_pair (r 0).norm_coe (r 1).norm_coe
      (fun h => by
        have := hr (Circle.ext h)
        simp at this)
    rw [markedDisc_mk_eq_iff]
    refine ⟨a, c, ha, hc, fun o => ?_⟩
    fin_cases o
    · exact e₀.symm
    · exact e₁.symm
  rw [key p hp, key q hq]

/-- The discs with one outgoing open marked point are one point of `N(α, β)`: a rotation moves
the marked point to any other place. -/
theorem markedDisc_one_mk_eq (p q : Fin 1 → Circle) (hp : Function.Injective p)
    (hq : Function.Injective q) :
    BorderedNodalSurface.Moduli.mk (markedDisc p hp) =
      BorderedNodalSurface.Moduli.mk (markedDisc q hq) := by
  rw [markedDisc_mk_eq_rotate (q 0 * (p 0)⁻¹) p hp]
  refine markedDisc_mk_congr _ _ (funext fun o => ?_)
  rw [Subsingleton.elim o 0, inv_mul_cancel_right]

end RiemannSurfaceModuliModels

/-! ### The order of the two branches of a node is immaterial

A node is stored as an ordered pair of boundary points. Exchanging the two branches of every node
gives a surface with the same class (`Moduli.mk_swapNodes`), by the identity map: an isomorphism
may match the branches of a node in either order. -/

namespace BorderedNodalSurface

variable {Λ : Type*} {α β : OpenClosedBoundary Λ}

/-- The exchange of the two branches in the index set of the special points. -/
def flipBranch (a b k : ℕ) : Fin a ⊕ Fin b ⊕ Fin k × Bool ≃ Fin a ⊕ Fin b ⊕ Fin k × Bool :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _)
    (Equiv.prodCongr (Equiv.refl _) Equiv.boolNot))

/-- The special points after the exchange of the branches of every node are the special points
read through `flipBranch`. -/
theorem specialPoints_swap {h a b k : ℕ} (pIn : Fin a → Fin h × Circle)
    (pOut : Fin b → Fin h × Circle) (node : Fin k → (Fin h × Circle) × (Fin h × Circle)) :
    specialPoints pIn pOut (fun j => ((node j).2, (node j).1)) =
      specialPoints pIn pOut node ∘ flipBranch a b k := by
  funext s
  rcases s with x | x | ⟨j, c⟩
  · rfl
  · rfl
  · cases c <;> rfl

/-- `S` with the two branches of every node exchanged. -/
def swapNodes (S : BorderedNodalSurface α β) : BorderedNodalSurface α β where
  numClosed_in_eq_zero := S.numClosed_in_eq_zero
  carrier := S.carrier
  compactSpace := S.compactSpace
  holes := S.holes
  coords := S.coords
  nodes := S.nodes
  node k := ((S.node k).2, (S.node k).1)
  closedOut := S.closedOut
  closedMark := S.closedMark
  openIn := S.openIn
  openOut := S.openOut
  label := S.label
  injective_special := by
    rw [specialPoints_swap]
    exact S.injective_special.comp (flipBranch _ _ _).injective
  special_not_closed s := by
    rw [specialPoints_swap]
    exact S.special_not_closed _
  label_locallyConstant i ζ hi hζ := by
    refine S.label_locallyConstant i ζ hi ?_
    rwa [specialPoints_swap, (flipBranch _ _ _).surjective.range_comp] at hζ
  label_openIn := S.label_openIn
  label_openOut := S.label_openOut
  label_node k := (S.label_node k).mono fun _ h => ⟨h.2, h.1⟩
  free_boundary x := by
    obtain ⟨i, ζ, hi, hζ, hrel⟩ := S.free_boundary x
    refine ⟨i, ζ, hi, ?_, ?_⟩
    · rwa [specialPoints_swap, (flipBranch _ _ _).surjective.range_comp]
    · generalize S.coords.boundaryParam i ζ = y at hrel
      induction hrel with
      | rel a b h =>
        rcases h with h | ⟨k, ha, hb⟩
        · exact Relation.EqvGen.rel _ _ (Or.inl h)
        · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨k, hb, ha⟩))
      | refl a => exact Relation.EqvGen.refl _
      | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans a b c _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'
  stable i hg hone hex := by
    have h := S.stable i hg hone (by
      obtain ⟨s, ⟨p, rfl⟩, hs⟩ := hex
      rw [specialPoints_swap] at hs
      exact ⟨flipBranch _ _ _ (Sum.inr (Sum.inr p)), ⟨(p.1, !p.2), rfl⟩, hs⟩)
    rw [specialPoints_swap]
    have e : {s // (specialPoints S.openIn S.openOut S.node (flipBranch _ _ _ s)).1 = i} ≃
        {s // (specialPoints S.openIn S.openOut S.node s).1 = i} :=
      (flipBranch _ _ _).subtypeEquiv fun _ => Iff.rfl
    exact h.trans (Nat.card_congr e).ge

/-- The exchange of the branches moves the first branch of a node to the second place. -/
theorem swapNodes_node (S : BorderedNodalSurface α β) (k : Fin S.nodes) :
    S.swapNodes.node k = ((S.node k).2, (S.node k).1) := rfl

/-- The order of the two branches of a node is immaterial: exchanging the branches of every node
does not change the class. The isomorphism is the identity, which matches each node with its
branches in the other order. -/
theorem Moduli.mk_swapNodes (S : BorderedNodalSurface α β) :
    Moduli.mk S.swapNodes = Moduli.mk S := by
  refine Quot.sound ⟨id, id, Equiv.refl _, fun _ => Homeomorph.refl _, Equiv.refl _, ?_⟩
  intro f
  exact ⟨bijOn_id _, invOn_id _, continuousOn_id, continuousOn_id, mdifferentiableOn_id,
    fun _ _ => rfl, fun _ => Or.inr rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl,
    fun _ _ _ => rfl⟩

end BorderedNodalSurface

namespace RiemannSurfaceModuliModels

open OnePoint Canon.Models.RiemannSphereOnePoint
open scoped Canon.Models.RiemannSphereOnePoint

/-- At the self-node disc the exchange is a change of the datum: its node has the branches
`ζ = 1`, `ζ = -1` in this order, the exchanged surface has them in the order `ζ = -1`, `ζ = 1`,
and the two surfaces are one point of `N(α, β)`. -/
theorem selfNodeDisc_swapNodes :
    selfNodeDisc.swapNodes.node (0 : Fin 1) ≠ selfNodeDisc.node (0 : Fin 1) ∧
      BorderedNodalSurface.Moduli.mk selfNodeDisc.swapNodes =
        BorderedNodalSurface.Moduli.mk selfNodeDisc := by
  refine ⟨fun h => ?_, BorderedNodalSurface.Moduli.mk_swapNodes _⟩
  have h1 : Circle.exp Real.pi = Circle.exp 0 := congrArg (fun p => p.1.2) h
  rw [Circle.exp_zero] at h1
  exact one_ne_circleExp_pi h1.symm

end RiemannSurfaceModuliModels

/-! ### Free boundaries and their D-brane labels

A surface needs a free boundary, not any boundary: a closed outgoing circle does not count
(`exists_notMem_range_closedOut`, `closedCap_competitor`). The labels on the free boundary are
remembered by the class (`Moduli.exists_free_label_eq_of_mk_eq`): the disc whose boundary circle
is labelled `0` and the disc whose circle is labelled `1` are different points
(`labelledDisc_mk_ne`). -/

namespace BorderedNodalSurface

variable {Λ : Type*} {α β : OpenClosedBoundary Λ}

/-- A free boundary is not a closed outgoing circle: every nonempty surface has a boundary circle
that is not closed outgoing. -/
theorem exists_notMem_range_closedOut (S : BorderedNodalSurface α β) (x : S.carrier) :
    ∃ i, i ∉ range S.closedOut := by
  obtain ⟨i, -, hi, -⟩ := S.free_boundary x
  exact ⟨i, hi⟩

/-- A failing competitor, the closed cap: a nonempty surface cannot have closed outgoing circles
only. A disc whose one boundary circle is closed outgoing is no point of `N(α, β)`. -/
theorem closedCap_competitor (S : BorderedNodalSurface α β) (x : S.carrier)
    (h : S.holes = β.numClosed) : False := by
  obtain ⟨i, hi⟩ := S.exists_notMem_range_closedOut x
  have hsurj : Function.Surjective S.closedOut :=
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨S.closedOut.injective, by simp [h]⟩).surjective
  exact hi (hsurj i)

/-- The D-brane labels on the free boundary of `S`: the labels of the boundary points that lie
on no closed outgoing circle and are not special. -/
def freeLabels (S : BorderedNodalSurface α β) : Set Λ :=
  {a | ∃ p : Fin S.holes × Circle, p.1 ∉ range S.closedOut ∧
    p ∉ range (specialPoints S.openIn S.openOut S.node) ∧ S.label p = a}

/-- Isomorphic surfaces carry the same labels on their free boundaries. -/
theorem Iso.freeLabels_eq {S T : BorderedNodalSurface α β} (h : S.Iso T) :
    S.freeLabels = T.freeLabels := by
  obtain ⟨Φ, Ψ, σ, ψ, τ, -, -, -, -, -, -, hnode, hclosed, hin, hout, hlabel⟩ := h
  set f : Fin S.holes × Circle → Fin T.holes × Circle := fun p => (σ p.1, ψ p.1 p.2) with hf
  have hinj : Function.Injective f := by
    rintro ⟨i, ζ⟩ ⟨j, η⟩ hpq
    have h1 : σ i = σ j := congrArg Prod.fst hpq
    have hij : i = j := σ.injective h1
    subst hij
    have h2 : ψ i ζ = ψ i η := congrArg Prod.snd hpq
    rw [(ψ i).injective h2]
  have hsurj : ∀ q, ∃ p, f p = q := fun q =>
    ⟨(σ.symm q.1, (ψ (σ.symm q.1)).symm q.2), by
      simp only [hf, Equiv.apply_symm_apply, Homeomorph.apply_symm_apply]⟩
  have hcl : ∀ p, (f p).1 ∈ range T.closedOut ↔ p.1 ∈ range S.closedOut := by
    intro p
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, σ.injective (((hclosed c).1).symm.trans hc)⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, by rw [(hclosed c).1, hc]⟩
  have hA : ∀ s, ∃ s', specialPoints T.openIn T.openOut T.node s' =
      f (specialPoints S.openIn S.openOut S.node s) := by
    rintro (o | o | ⟨k, b⟩)
    · exact ⟨.inl o, hin o⟩
    · exact ⟨.inr (.inl o), hout o⟩
    · rcases hnode k with hk | hk
      · refine ⟨.inr (.inr (τ k, b)), ?_⟩
        cases b <;> simp [specialPoints, hk]
      · refine ⟨.inr (.inr (τ k, !b)), ?_⟩
        cases b <;> simp [specialPoints, hk]
  have hB : ∀ s', ∃ s, specialPoints T.openIn T.openOut T.node s' =
      f (specialPoints S.openIn S.openOut S.node s) := by
    rintro (o | o | ⟨k, b⟩)
    · exact ⟨.inl o, hin o⟩
    · exact ⟨.inr (.inl o), hout o⟩
    · have hτ : τ (τ.symm k) = k := τ.apply_symm_apply k
      rcases hnode (τ.symm k) with hk | hk
      · refine ⟨.inr (.inr (τ.symm k, b)), ?_⟩
        rw [hτ] at hk
        cases b <;> simp [specialPoints, hk]
      · refine ⟨.inr (.inr (τ.symm k, !b)), ?_⟩
        rw [hτ] at hk
        cases b <;> simp [specialPoints, hk]
  have hsp : ∀ p, f p ∈ range (specialPoints T.openIn T.openOut T.node) ↔
      p ∈ range (specialPoints S.openIn S.openOut S.node) := by
    intro p
    constructor
    · rintro ⟨s', hs'⟩
      obtain ⟨s, hs⟩ := hB s'
      exact ⟨s, hinj (hs.symm.trans hs')⟩
    · rintro ⟨s, rfl⟩
      obtain ⟨s', hs'⟩ := hA s
      exact ⟨s', hs'⟩
  ext a
  constructor
  · rintro ⟨p, hp1, hp2, rfl⟩
    exact ⟨f p, fun hq => hp1 ((hcl p).1 hq), fun hq => hp2 ((hsp p).1 hq), hlabel p hp1 hp2⟩
  · rintro ⟨q, hq1, hq2, rfl⟩
    obtain ⟨p, rfl⟩ := hsurj q
    have hp1 : p.1 ∉ range S.closedOut := fun hp => hq1 ((hcl p).2 hp)
    have hp2 : p ∉ range (specialPoints S.openIn S.openOut S.node) := fun hp => hq2 ((hsp p).2 hp)
    exact ⟨p, hp1, hp2, (hlabel p hp1 hp2).symm⟩

/-- The labels on the free boundary are an invariant of the class. -/
theorem Moduli.freeLabels_eq_of_mk_eq {S T : BorderedNodalSurface α β}
    (h : Moduli.mk S = Moduli.mk T) : S.freeLabels = T.freeLabels :=
  congrArg (Quot.lift freeLabels fun _ _ h => h.freeLabels_eq) h

/-- The class remembers the D-brane labels: if `S` and `T` are the same point of `N(α, β)`, every
label of a free boundary point of `S` is the label of a free boundary point of `T`. -/
theorem Moduli.exists_free_label_eq_of_mk_eq {S T : BorderedNodalSurface α β}
    (h : Moduli.mk S = Moduli.mk T) (p : Fin S.holes × Circle) (hp : p.1 ∉ range S.closedOut)
    (hp' : p ∉ range (specialPoints S.openIn S.openOut S.node)) :
    ∃ q : Fin T.holes × Circle, q.1 ∉ range T.closedOut ∧
      q ∉ range (specialPoints T.openIn T.openOut T.node) ∧ T.label q = S.label p := by
  have hmem : S.label p ∈ T.freeLabels := by
    rw [← Moduli.freeLabels_eq_of_mk_eq h]
    exact ⟨p, hp, hp', rfl⟩
  exact hmem

end BorderedNodalSurface

namespace RiemannSurfaceModuliModels

open OnePoint Canon.Models.RiemannSphereOnePoint
open scoped Canon.Models.RiemannSphereOnePoint

open BorderedNodalSurface (specialPoints) in
/-- The disc `|z| ≥ 1` of `ℙ¹` (one hole, at `0`) without marked points and nodes, its boundary
circle free and labelled by the D-brane `a`: a point of `N((0, 0), (0, 0))` over `Λ = Fin 2`. -/
def labelledDisc (a : Fin 2) : BorderedNodalSurface emptyBoundaryFin2 emptyBoundaryFin2 where
  numClosed_in_eq_zero := rfl
  carrier := OnePoint ℂ
  holes := 1
  coords := sphereOneHole
  nodes := 0
  node k := k.elim0
  closedOut := ⟨fun c => c.elim0, fun c => c.elim0⟩
  closedMark c := c.elim0
  openIn o := o.elim0
  openOut o := o.elim0
  label _ := a
  injective_special := by
    rintro (x | x | ⟨k, b⟩)
    · exact x.elim0
    · exact x.elim0
    · exact k.elim0
  special_not_closed := by
    rintro (x | x | ⟨k, b⟩)
    · exact x.elim0
    · exact x.elim0
    · exact k.elim0
  label_locallyConstant _ _ _ _ := Eventually.of_forall fun _ => rfl
  label_openIn o := o.elim0
  label_openOut o := o.elim0
  label_node k := k.elim0
  free_boundary x := by
    refine ⟨0, 1, fun ⟨c, _⟩ => c.elim0, ?_, ?_⟩
    · rintro ⟨s, -⟩
      rcases s with x | x | ⟨k, b⟩
      · exact x.elim0
      · exact x.elim0
      · exact k.elim0
    · exact Relation.EqvGen.rel _ _ (Or.inl (by rw [connectedComponent_sphere]; trivial))
  stable _ _ _ := by
    rintro ⟨s, ⟨p, rfl⟩, -⟩
    exact p.1.elim0

/-- The labels on the free boundary of the disc labelled `a`, computed: the one label `a`. -/
theorem labelledDisc_freeLabels (a : Fin 2) : (labelledDisc a).freeLabels = {a} := by
  ext b
  constructor
  · rintro ⟨p, -, -, rfl⟩
    rfl
  · rintro rfl
    refine ⟨((0 : Fin 1), (1 : Circle)), fun ⟨c, _⟩ => c.elim0, ?_, rfl⟩
    rintro ⟨s, -⟩
    rcases s with x | x | ⟨k, b⟩
    · exact x.elim0
    · exact x.elim0
    · exact k.elim0

/-- The class sees the D-brane labels: the disc with its boundary circle labelled `0` and the
disc with its circle labelled `1` are different points of `N(α, β)`, although the identity is a
biholomorphic map between them. -/
theorem labelledDisc_mk_ne :
    BorderedNodalSurface.Moduli.mk (labelledDisc 0) ≠
      BorderedNodalSurface.Moduli.mk (labelledDisc 1) := by
  intro h
  have h' := BorderedNodalSurface.Moduli.freeLabels_eq_of_mk_eq h
  rw [labelledDisc_freeLabels, labelledDisc_freeLabels] at h'
  exact absurd (Set.singleton_eq_singleton_iff.1 h') (by decide)

end RiemannSurfaceModuliModels

/-! ### The class remembers the marked point of a closed circle

On the annulus `1/2 ≤ |z| ≤ 2` with the outer circle closed outgoing and an outgoing open marked
point at `z = 1/2`, an isomorphism is holomorphic inside and fixes `1/2`, so it is the identity:
the annuli whose closed circles are marked at different points are different points of `N(α, β)`
(`closedMarkAnnulus_mk_injective`). -/

namespace BorderedNodalSurface

variable {Λ : Type*} {α β : OpenClosedBoundary Λ}

/-- A closed outgoing boundary circle does not bound an exceptional annulus. -/
theorem not_isExceptionalAnnulus_of_mem_range_closedOut (S : BorderedNodalSurface α β)
    {i : Fin S.holes} (hi : i ∈ range S.closedOut) : ¬ S.IsExceptionalAnnulus i := by
  rintro ⟨-, -, h⟩
  exact (h i mem_connectedComponent).1 hi

/-- The relation used to compare the classes of surfaces on which every boundary circle is closed
outgoing or carries an outgoing open marked point: both surfaces are such or neither is, and if
they are there is a homeomorphism of the surfaces, holomorphic with its inverse inside, matching
the outgoing open marked points and the marked points of the closed circles. -/
def ClosedMarkRel (X Y : BorderedNodalSurface α β) : Prop :=
  ((∀ j, j ∈ range X.closedOut ∨ ∃ o, (X.openOut o).1 = j) ↔
      ∀ j, j ∈ range Y.closedOut ∨ ∃ o, (Y.openOut o).1 = j) ∧
    ((∀ j, j ∈ range X.closedOut ∨ ∃ o, (X.openOut o).1 = j) →
      ∃ (Φ : X.carrier → Y.carrier) (Ψ : Y.carrier → X.carrier),
        BijOn Φ X.coords.surface Y.coords.surface ∧ InvOn Ψ Φ X.coords.surface Y.coords.surface ∧
        ContinuousOn Φ X.coords.surface ∧ ContinuousOn Ψ Y.coords.surface ∧
        BijOn Φ (interior X.coords.surface) (interior Y.coords.surface) ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Φ (interior X.coords.surface) ∧
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Ψ (interior Y.coords.surface) ∧
        (∀ o, Φ (X.coords.boundaryParam (X.openOut o).1 (X.openOut o).2) =
          Y.coords.boundaryParam (Y.openOut o).1 (Y.openOut o).2) ∧
        ∀ c, Φ (X.coords.boundaryParam (X.closedOut c) (X.closedMark c)) =
          Y.coords.boundaryParam (Y.closedOut c) (Y.closedMark c))

/-- `ClosedMarkRel` is reflexive (the identity). -/
theorem closedMarkRel_refl (X : BorderedNodalSurface α β) : ClosedMarkRel X X :=
  ⟨Iff.rfl, fun _ => ⟨id, id, bijOn_id _, invOn_id _, continuousOn_id, continuousOn_id, bijOn_id _,
    mdifferentiableOn_id, mdifferentiableOn_id, fun _ => rfl, fun _ => rfl⟩⟩

/-- `ClosedMarkRel` is symmetric (the inverse homeomorphism). -/
theorem ClosedMarkRel.symm {X Y : BorderedNodalSurface α β} (h : ClosedMarkRel X Y) :
    ClosedMarkRel Y X := by
  refine ⟨h.1.symm, fun hY => ?_⟩
  obtain ⟨Φ, Ψ, hb, hinv, hΦ, hΨ, hbi, hdΦ, hdΨ, hm, hm'⟩ := h.2 (h.1.2 hY)
  have hmaps : MapsTo Ψ Y.coords.surface X.coords.surface := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hb.surjOn hy
    rw [hinv.1 hx]; exact hx
  have hmapsi : MapsTo Ψ (interior Y.coords.surface) (interior X.coords.surface) := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hbi.surjOn hy
    rw [hinv.1 (interior_subset hx)]; exact hx
  refine ⟨Ψ, Φ, hinv.symm.bijOn hmaps hb.mapsTo, hinv.symm, hΨ, hΦ,
    (hinv.symm.mono interior_subset interior_subset).bijOn hmapsi hbi.mapsTo, hdΨ, hdΦ,
    fun o => ?_, fun c => ?_⟩
  · rw [← hm o]
    exact hinv.1 (BoundaryCoordinates.boundaryParam_mem_surface _ _ _)
  · rw [← hm' c]
    exact hinv.1 (BoundaryCoordinates.boundaryParam_mem_surface _ _ _)

/-- `ClosedMarkRel` is transitive (the composite homeomorphism). -/
theorem ClosedMarkRel.trans {X Y Z : BorderedNodalSurface α β} (h : ClosedMarkRel X Y)
    (h' : ClosedMarkRel Y Z) : ClosedMarkRel X Z := by
  refine ⟨h.1.trans h'.1, fun hX => ?_⟩
  obtain ⟨Φ, Ψ, hb, hinv, hΦ, hΨ, hbi, hdΦ, hdΨ, hm, hc⟩ := h.2 hX
  obtain ⟨Φ', Ψ', hb', hinv', hΦ', hΨ', hbi', hdΦ', hdΨ', hm', hc'⟩ := h'.2 (h.1.1 hX)
  have hmaps : MapsTo Ψ' Z.coords.surface Y.coords.surface := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hb'.surjOn hy
    rw [hinv'.1 hx]; exact hx
  have hmapsi : MapsTo Ψ' (interior Z.coords.surface) (interior Y.coords.surface) := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hbi'.surjOn hy
    rw [hinv'.1 (interior_subset hx)]; exact hx
  refine ⟨Φ' ∘ Φ, Ψ ∘ Ψ', hb'.comp hb, ⟨fun x hx => ?_, fun z hz => ?_⟩, hΦ'.comp hΦ hb.mapsTo,
    hΨ.comp hΨ' hmaps, hbi'.comp hbi, hdΦ'.comp hdΦ hbi.mapsTo, hdΨ.comp hdΨ' hmapsi,
    fun o => ?_, fun c => ?_⟩
  · simp only [Function.comp_apply]
    rw [hinv'.1 (hb.mapsTo hx), hinv.1 hx]
  · simp only [Function.comp_apply]
    rw [hinv.2 (hmaps hz), hinv'.2 hz]
  · simp only [Function.comp_apply]
    rw [hm o, hm' o]
  · simp only [Function.comp_apply]
    rw [hc c, hc' c]

/-- An isomorphism of surfaces on which every boundary circle is closed outgoing or carries an
outgoing open marked point is holomorphic with its inverse, no component being an exceptional
annulus, and matches the marked points. -/
theorem Iso.closedMarkRel {X Y : BorderedNodalSurface α β} (h : X.Iso Y) : ClosedMarkRel X Y := by
  obtain ⟨Φ, Ψ, σ, ψ, τ, hb, hinv, hΦ, hΨ, hd, hbd, -, hcl, -, hout, -⟩ := h
  have hiff : (∀ j, j ∈ range X.closedOut ∨ ∃ o, (X.openOut o).1 = j) ↔
      ∀ j, j ∈ range Y.closedOut ∨ ∃ o, (Y.openOut o).1 = j := by
    constructor
    · intro hX j
      rcases hX (σ.symm j) with ⟨c, hc⟩ | ⟨o, ho⟩
      · refine Or.inl ⟨c, ?_⟩
        rw [(hcl c).1, hc, Equiv.apply_symm_apply]
      · refine Or.inr ⟨o, ?_⟩
        rw [hout o]
        show σ (X.openOut o).1 = j
        rw [ho, Equiv.apply_symm_apply]
    · intro hY j
      rcases hY (σ j) with ⟨c, hc⟩ | ⟨o, ho⟩
      · refine Or.inl ⟨c, σ.injective ?_⟩
        rw [← hc, (hcl c).1]
      · refine Or.inr ⟨o, σ.injective ?_⟩
        rw [← ho, hout o]
  refine ⟨hiff, fun hX => ?_⟩
  have hbi := bijOn_interior_of_boundary hb hbd
  have hempty : (⋃ i ∈ {i | X.IsExceptionalAnnulus i}, connectedComponent (X.coords.point i)) =
      (∅ : Set X.carrier) := by
    ext x
    simp only [mem_iUnion, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists]
    intro i hi _
    rcases hX i with hc | ho
    · exact X.not_isExceptionalAnnulus_of_mem_range_closedOut hc hi
    · exact X.not_isExceptionalAnnulus_of_openOut ho hi
  rw [hempty, sdiff_empty] at hd
  refine ⟨Φ, Ψ, hb, hinv, hΦ, hΨ, hbi, hd,
    RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn isOpen_interior
      isOpen_interior hd hbi (hinv.mono interior_subset interior_subset)
      (hΨ.mono interior_subset), fun o => ?_, fun c => ?_⟩
  · rw [hbd, hout o]
  · rw [hbd, (hcl c).1, (hcl c).2]

/-- Surfaces with the same class are related by `ClosedMarkRel`. -/
theorem Moduli.closedMarkRel_of_mk_eq {S T : BorderedNodalSurface α β}
    (h : Moduli.mk S = Moduli.mk T) : ClosedMarkRel S T := by
  have h' : Relation.EqvGen Iso S T := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel _ _ h => exact h.closedMarkRel
  | refl _ => exact closedMarkRel_refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- The class remembers the marked point of a closed circle. Let every boundary circle of `S` be
closed outgoing or carry an outgoing open marked point, and let `S` and `T` have coordinates `f`,
`g`: bijections of the surfaces onto the closed annulus `1/2 ≤ |z| ≤ 2`, continuous, holomorphic
inside, mapping the interiors onto the open annulus and the outgoing open marked point `o` to
`1/2`. If `S` and `T` are the same point of `N(α, β)`, the marked point of every closed circle
has the same coordinate on `S` and on `T`. -/
theorem Moduli.closedMark_coordinate_eq_of_mk_eq (S T : BorderedNodalSurface α β)
    (hS : ∀ j, j ∈ range S.closedOut ∨ ∃ o, (S.openOut o).1 = j)
    (f : S.carrier → ℂ) (g : T.carrier → ℂ)
    (hf : BijOn f S.coords.surface {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2})
    (hfc : ContinuousOn f S.coords.surface)
    (hfi : BijOn f (interior S.coords.surface) {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2})
    (hfd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (interior S.coords.surface))
    (hg : BijOn g T.coords.surface {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2})
    (hgc : ContinuousOn g T.coords.surface)
    (hgi : BijOn g (interior T.coords.surface) {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2})
    (hgd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g (interior T.coords.surface))
    (o : Fin β.numOpen)
    (hfo : f (S.coords.boundaryParam (S.openOut o).1 (S.openOut o).2) = 1 / 2)
    (hgo : g (T.coords.boundaryParam (T.openOut o).1 (T.openOut o).2) = 1 / 2)
    (h : Moduli.mk S = Moduli.mk T) (c : Fin β.numClosed) :
    f (S.coords.boundaryParam (S.closedOut c) (S.closedMark c)) =
      g (T.coords.boundaryParam (T.closedOut c) (T.closedMark c)) := by
  obtain ⟨Φ, Ψ, hb, hinv, hΦ, hΨ, hbi, hdΦ, hdΨ, hm, hm'⟩ :=
    (Moduli.closedMarkRel_of_mk_eq h).2 hS
  -- the inverse `e` of the coordinate `f`
  have hne : Nonempty S.carrier := ⟨S.coords.boundaryParam (S.openOut o).1 (S.openOut o).2⟩
  have hopen : IsOpen {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hsub : {z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} ⊆ {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} :=
    fun z hz => ⟨hz.1.le, hz.2.le⟩
  set e : ℂ → S.carrier := Function.invFunOn f S.coords.surface with he
  have hinve : InvOn e f S.coords.surface {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} := hf.invOn_invFunOn
  have hemaps : MapsTo e {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} S.coords.surface :=
    hf.surjOn.mapsTo_invFunOn
  have hemapsi : MapsTo e {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} (interior S.coords.surface) :=
    fun z hz => by
      obtain ⟨x, hx, rfl⟩ := hfi.surjOn hz
      rw [hinve.1 (interior_subset hx)]; exact hx
  have hcomp : CompactSpace S.carrier := S.compactSpace
  have hec : ContinuousOn e {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} :=
    RiemannSurfaceHoles.continuousOn_of_invOn_of_isCompact S.coords.isClosed_surface.isCompact hfc
      hf hinve
  have hed : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) e {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} :=
    RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn isOpen_interior hopen
      hfd hfi (hinve.mono interior_subset hsub) (hec.mono hsub)
  have heb : BijOn e {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} S.coords.surface :=
    hinve.symm.bijOn hemaps hf.mapsTo
  have hebi : BijOn e {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} (interior S.coords.surface) :=
    (hinve.symm.mono hsub interior_subset).bijOn hemapsi hfi.mapsTo
  -- the map `g ∘ Φ ∘ e` of the closed annulus fixes `1/2`, so it is the identity
  have hfix : (g ∘ Φ ∘ e) (1 / 2) = 1 / 2 := by
    have h1 : e (1 / 2) = S.coords.boundaryParam (S.openOut o).1 (S.openOut o).2 := by
      rw [← hfo]
      exact hinve.1 (BoundaryCoordinates.boundaryParam_mem_surface _ _ _)
    simp only [Function.comp_apply]
    rw [h1, hm o, hgo]
  have hmem := hf.mapsTo (BoundaryCoordinates.boundaryParam_mem_surface S.coords (S.closedOut c)
    (S.closedMark c))
  have hid := Complex.eq_self_of_bijOn_annulus_half_two (g ∘ Φ ∘ e) (hg.comp (hb.comp heb))
    (hgc.comp (hΦ.comp hec hemaps) (hb.mapsTo.comp hemaps)) (hgi.comp (hbi.comp hebi))
    ((hgd.comp (hdΦ.comp hed hemapsi) (hbi.mapsTo.comp hemapsi)).differentiableOn) hfix
    hmem.1 hmem.2
  simp only [Function.comp_apply] at hid
  rw [hinve.1 (BoundaryCoordinates.boundaryParam_mem_surface _ _ _), hm' c] at hid
  exact hid.symm

end BorderedNodalSurface

namespace RiemannSurfaceModuliModels

open OnePoint Canon.Models.RiemannSphereOnePoint RiemannSphereDisc
open scoped Canon.Models.RiemannSphereOnePoint

/-- The object `(1, 1)` of `M_Λ` over `Λ = Fin 2`: one closed boundary, and one open boundary
from the D-brane `0` back to the D-brane `0`. -/
abbrev closedOneOpenOneBoundary : OpenClosedBoundary (Fin 2) where
  numClosed := 1
  numOpen := 1
  src _ := 0
  tgt _ := 0

open BorderedNodalSurface (specialPoints) in
/-- The annulus `1/2 ≤ |z| ≤ 2` of `ℙ¹` with the circle `|z| = 2` closed outgoing and marked at
`ζ` (the point `z = 2 ζ`), one outgoing open marked point on the free circle `|z| = 1/2`, at
`z = 1/2`, no node, and the free boundary labelled by the D-brane `0`. -/
def closedMarkAnnulus (ζ : Circle) :
    BorderedNodalSurface emptyBoundaryFin2 closedOneOpenOneBoundary where
  numClosed_in_eq_zero := rfl
  carrier := OnePoint ℂ
  holes := 2
  coords := sphereAnnulus 2 one_lt_two
  nodes := 0
  node k := k.elim0
  closedOut := ⟨fun _ => 1, fun a b _ => Subsingleton.elim a b⟩
  closedMark _ := ζ
  openIn o := o.elim0
  openOut _ := (0, 1)
  label _ := 0
  injective_special := by
    rintro (a | a | ⟨k, b⟩) (a' | a' | ⟨k', b'⟩) h
    · exact a.elim0
    · exact a.elim0
    · exact a.elim0
    · exact a'.elim0
    · exact congrArg (Sum.inr ∘ Sum.inl) (Subsingleton.elim a a')
    · exact k'.elim0
    · exact k.elim0
    · exact k.elim0
    · exact k.elim0
  special_not_closed := by
    rintro (a | a | ⟨k, b⟩)
    · exact a.elim0
    · rintro ⟨c, hc⟩
      exact (by decide : (1 : Fin 2) ≠ 0) hc
    · exact k.elim0
  label_locallyConstant _ _ _ _ := Eventually.of_forall fun _ => rfl
  label_openIn o := o.elim0
  label_openOut _ := Eventually.of_forall fun _ => ⟨rfl, rfl⟩
  label_node k := k.elim0
  free_boundary x := by
    refine ⟨0, Circle.exp Real.pi, fun ⟨c, hc⟩ => (by decide : (1 : Fin 2) ≠ 0) hc, ?_, ?_⟩
    · rintro ⟨s, hs⟩
      rcases s with a | a | ⟨k, b⟩
      · exact a.elim0
      · exact one_ne_circleExp_pi (congrArg Prod.snd hs)
      · exact k.elim0
    · exact Relation.EqvGen.rel _ _ (Or.inl (by rw [connectedComponent_sphere]; trivial))
  stable _ _ _ := by
    rintro ⟨s, ⟨p, rfl⟩, -⟩
    exact p.1.elim0

/-- The class sees the marked point of a closed circle: the annuli `1/2 ≤ |z| ≤ 2` with an
outgoing open marked point at `z = 1/2` and the closed circle `|z| = 2` marked at `2 ζ` are
pairwise different points of `N(α, β)`, one for each `ζ`. An isomorphism between two of them is
a holomorphic map of the annulus fixing `1/2`, so the identity. -/
theorem closedMarkAnnulus_mk_injective :
    Function.Injective fun ζ : Circle => BorderedNodalSurface.Moduli.mk (closedMarkAnnulus ζ) := by
  intro ζ ζ' h
  have hs : ∀ η : Circle, (closedMarkAnnulus η).coords.surface =
      ((↑) : ℂ → OnePoint ℂ) '' {z | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} := fun _ =>
    sphereAnnulus_surface_eq 2 one_lt_two
  have hi : ∀ η : Circle, interior (closedMarkAnnulus η).coords.surface =
      ((↑) : ℂ → OnePoint ℂ) '' {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 2} := fun _ =>
    interior_sphereAnnulus_surface 2 one_lt_two
  have ho : ∀ η : Circle, chartZero ((closedMarkAnnulus η).coords.boundaryParam
      ((closedMarkAnnulus η).openOut 0).1 ((closedMarkAnnulus η).openOut 0).2) = 1 / 2 := by
    intro η
    show chartZero ((sphereAnnulus 2 one_lt_two).boundaryParam 0 1) = 1 / 2
    rw [(sphereAnnulus_boundaryParam 2 one_lt_two 1).1, chartZero_coe, Circle.coe_one, inv_one,
      mul_one, one_div]
  have hS : ∀ j, j ∈ range (closedMarkAnnulus ζ).closedOut ∨
      ∃ o, ((closedMarkAnnulus ζ).openOut o).1 = j := by
    intro j
    have hcases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases hcases j with rfl | rfl
    · exact Or.inr ⟨0, rfl⟩
    · exact Or.inl ⟨0, rfl⟩
  have key := BorderedNodalSurface.Moduli.closedMark_coordinate_eq_of_mk_eq (closedMarkAnnulus ζ)
    (closedMarkAnnulus ζ') hS chartZero chartZero
    (by rw [hs]; exact bijOn_chartZero_image _) (by rw [hs]; exact continuousOn_chartZero_image _)
    (by rw [hi]; exact bijOn_chartZero_image _)
    (by rw [hi]; exact mdifferentiableOn_chartZero_image _)
    (by rw [hs]; exact bijOn_chartZero_image _) (by rw [hs]; exact continuousOn_chartZero_image _)
    (by rw [hi]; exact bijOn_chartZero_image _)
    (by rw [hi]; exact mdifferentiableOn_chartZero_image _) 0 (ho ζ) (ho ζ') h 0
  have key' : chartZero ((sphereAnnulus 2 one_lt_two).boundaryParam 1 ζ) =
      chartZero ((sphereAnnulus 2 one_lt_two).boundaryParam 1 ζ') := key
  rw [(sphereAnnulus_boundaryParam 2 one_lt_two ζ).2,
    (sphereAnnulus_boundaryParam 2 one_lt_two ζ').2, chartZero_coe, chartZero_coe] at key'
  exact Circle.ext (mul_left_cancel₀ (by norm_num) key')

end RiemannSurfaceModuliModels

/-! ### Labels, special points and stability, clause by clause

The label changes only at special points, so it is constant along a free boundary circle that
carries none (`label_eq_of_no_special`). A node joins boundary arcs with equal labels: two
boundary circles labelled by one D-brane each and joined by a node carry the same D-brane
(`label_eq_of_node`). The special points keep off the closed outgoing circles
(`special_fst_eq_of_holes_eq`), and a disc with a node needs a third special point
(`numOpen_pos_of_selfNode_disc`). -/

namespace BorderedNodalSurface

variable {Λ : Type*} {α β : OpenClosedBoundary Λ}

/-- The label is constant along a free boundary circle without special points: the circle is
connected and the label changes only at special points. -/
theorem label_eq_of_no_special (S : BorderedNodalSurface α β) (i : Fin S.holes)
    (hi : i ∉ range S.closedOut) (hs : ∀ s, (specialPoints S.openIn S.openOut S.node s).1 ≠ i)
    (ζ η : Circle) : S.label (i, ζ) = S.label (i, η) := by
  have hloc : IsLocallyConstant fun ξ : Circle => S.label (i, ξ) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro ξ
    exact S.label_locallyConstant i ξ hi fun ⟨s, h⟩ => hs s (congrArg Prod.fst h)
  have hpre : PreconnectedSpace Circle := by
    have hr : (univ : Set Circle) = range Circle.exp := by
      rw [eq_comm, range_eq_univ]
      exact Circle.exp_surjective
    exact ⟨hr ▸ isPreconnected_range Circle.exp.continuous⟩
  exact hloc.apply_eq_of_preconnectedSpace ζ η

/-- A node joins equal labels: if the two branches of a node lie on boundary circles labelled
by the D-brane `a` throughout and by `b` throughout, then `a = b`. -/
theorem label_eq_of_node (S : BorderedNodalSurface α β) (k : Fin S.nodes) {a b : Λ}
    (ha : ∀ ζ, S.label ((S.node k).1.1, ζ) = a) (hb : ∀ ζ, S.label ((S.node k).2.1, ζ) = b) :
    a = b := by
  obtain ⟨t, ht⟩ := (S.label_node k).exists
  rw [← ha, ← hb]
  exact ht.1

/-- The special points keep off the closed outgoing circles: when all boundary circles but one
are closed outgoing, the open marked points and the branches of the nodes lie on one circle. -/
theorem special_fst_eq_of_holes_eq (S : BorderedNodalSurface α β)
    (h : S.holes = β.numClosed + 1) (s s' : Fin α.numOpen ⊕ Fin β.numOpen ⊕ Fin S.nodes × Bool) :
    (specialPoints S.openIn S.openOut S.node s).1 =
      (specialPoints S.openIn S.openOut S.node s').1 := by
  have hr : (range S.closedOut).ncard = β.numClosed := by
    rw [← image_univ, ncard_image_of_injective _ S.closedOut.injective, ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hc : (range S.closedOut)ᶜ.ncard = 1 := by
    have := ncard_add_ncard_compl (range S.closedOut)
    rw [hr, Nat.card_eq_fintype_card, Fintype.card_fin] at this
    omega
  obtain ⟨i, hi⟩ := ncard_eq_one.1 hc
  have h1 : (specialPoints S.openIn S.openOut S.node s).1 ∈ (range S.closedOut)ᶜ :=
    S.special_not_closed s
  have h2 : (specialPoints S.openIn S.openOut S.node s').1 ∈ (range S.closedOut)ᶜ :=
    S.special_not_closed s'
  rw [hi] at h1 h2
  exact h1.trans h2.symm

/-- Stability: a disc carrying a node carries a third special point. A surface with one boundary
circle and one node, on a component of genus `0`, has an open marked point, incoming or
outgoing. -/
theorem numOpen_pos_of_selfNode_disc (S : BorderedNodalSurface α β) (h1 : S.holes = 1)
    (hn : S.nodes = 1) (i : Fin S.holes)
    (hg : Surface.HasGenus (connectedComponent (S.coords.point i)) 0) :
    0 < α.numOpen + β.numOpen := by
  let k0 : Fin S.nodes := ⟨0, by omega⟩
  have hst := S.stable i hg (fun j _ => Fin.ext (by have := j.2; have := i.2; omega))
    ⟨.inr (.inr (k0, false)), ⟨_, rfl⟩, Fin.ext (by
      have := (specialPoints S.openIn S.openOut S.node (.inr (.inr (k0, false)))).1.2
      have := i.2
      omega)⟩
  have hc : Nat.card (Fin α.numOpen ⊕ Fin β.numOpen ⊕ Fin S.nodes × Bool) =
      α.numOpen + β.numOpen + 2 := by
    simp [Nat.card_eq_fintype_card, hn, add_assoc]
  have := hst.trans ((Finite.card_subtype_le _).trans hc.le)
  omega

end BorderedNodalSurface

/-! ### Compactness, and where the incoming points and the nodes sit

The surface of a point of `N(α, β)` is compact (`isCompact_surface`). The class remembers which
incoming open marked points share a boundary circle (`Moduli.openIn_fst_eq_iff_of_mk_eq`,
`inMarkedAnnulus_mk_ne`) and whether the nodes join a circle to itself
(`Moduli.forall_node_fst_eq_iff_of_mk_eq`, `nodalAnnulus_mk_ne`). -/

namespace BorderedNodalSurface

variable {Λ : Type*} {α β : OpenClosedBoundary Λ}

/-- The surface `Σ̃` minus its open discs is compact: it is closed in a compact Riemann
surface. -/
theorem isCompact_surface (S : BorderedNodalSurface α β) : IsCompact S.coords.surface :=
  have : CompactSpace S.carrier := S.compactSpace
  S.coords.isClosed_surface.isCompact

/-- An isomorphism keeps the incoming open marked points on their boundary circles: two of them
lie on one circle of `S` exactly when they lie on one circle of `T`. -/
theorem Iso.openIn_fst_eq_iff {S T : BorderedNodalSurface α β} (h : S.Iso T)
    (o o' : Fin α.numOpen) :
    (S.openIn o).1 = (S.openIn o').1 ↔ (T.openIn o).1 = (T.openIn o').1 := by
  obtain ⟨Φ, Ψ, σ, ψ, τ, -, -, -, -, -, -, -, -, hin, -, -⟩ := h
  rw [hin o, hin o']
  exact σ.injective.eq_iff.symm

/-- The class remembers which incoming open marked points share a boundary circle. -/
theorem Moduli.openIn_fst_eq_iff_of_mk_eq {S T : BorderedNodalSurface α β}
    (h : Moduli.mk S = Moduli.mk T) (o o' : Fin α.numOpen) :
    (S.openIn o).1 = (S.openIn o').1 ↔ (T.openIn o).1 = (T.openIn o').1 := by
  have h' : Relation.EqvGen Iso S T := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel _ _ h => exact h.openIn_fst_eq_iff o o'
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- An isomorphism keeps the nodes in place: every node of `S` joins a boundary circle to itself
exactly when every node of `T` does. -/
theorem Iso.forall_node_fst_eq_iff {S T : BorderedNodalSurface α β} (h : S.Iso T) :
    (∀ k, (S.node k).1.1 = (S.node k).2.1) ↔ ∀ k, (T.node k).1.1 = (T.node k).2.1 := by
  obtain ⟨Φ, Ψ, σ, ψ, τ, -, -, -, -, -, -, hnode, -⟩ := h
  constructor
  · intro hS k
    obtain ⟨k', rfl⟩ := τ.surjective k
    rcases hnode k' with hk | hk
    · rw [hk]
      exact congrArg σ (hS k')
    · rw [hk]
      exact congrArg σ (hS k').symm
  · intro hT k
    have h1 := hT (τ k)
    rcases hnode k with hk | hk
    · rw [hk] at h1
      exact σ.injective h1
    · rw [hk] at h1
      exact (σ.injective h1).symm

/-- The class remembers whether the nodes join a boundary circle to itself. -/
theorem Moduli.forall_node_fst_eq_iff_of_mk_eq {S T : BorderedNodalSurface α β}
    (h : Moduli.mk S = Moduli.mk T) :
    (∀ k, (S.node k).1.1 = (S.node k).2.1) ↔ ∀ k, (T.node k).1.1 = (T.node k).2.1 := by
  have h' : Relation.EqvGen Iso S T := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel _ _ h => exact h.forall_node_fst_eq_iff
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end BorderedNodalSurface

namespace RiemannSurfaceModuliModels

open OnePoint Canon.Models.RiemannSphereOnePoint RiemannSphereDisc
open scoped Canon.Models.RiemannSphereOnePoint

/-- Two incoming open boundaries from the D-brane `0` back to the D-brane `0`. -/
abbrev inBoundaryTwo : OpenClosedBoundary (Fin 2) where
  numClosed := 0
  numOpen := 2
  src _ := 0
  tgt _ := 0

open BorderedNodalSurface (specialPoints) in
/-- The annulus `1/2 ≤ |z| ≤ 2` of `ℙ¹` with two incoming open marked points, the first at
`ζ = 1` on the inner circle and the second at `ζ = -1` on the circle `i`; no node, and the
boundary labelled by the D-brane `0`. -/
def inMarkedAnnulus (i : Fin 2) : BorderedNodalSurface inBoundaryTwo emptyBoundaryFin2 where
  numClosed_in_eq_zero := rfl
  carrier := OnePoint ℂ
  holes := 2
  coords := sphereAnnulus 2 one_lt_two
  nodes := 0
  node k := k.elim0
  closedOut := ⟨fun c => c.elim0, fun c => c.elim0⟩
  closedMark c := c.elim0
  openIn := ![(0, 1), (i, Circle.exp Real.pi)]
  openOut o := o.elim0
  label _ := 0
  injective_special := by
    rintro (a | a | ⟨k, b⟩) (a' | a' | ⟨k', b'⟩) h
    · refine congrArg Sum.inl ?_
      have h' := congrArg Prod.snd h
      fin_cases a <;> fin_cases a'
      · rfl
      · exact absurd h' one_ne_circleExp_pi
      · exact absurd h'.symm one_ne_circleExp_pi
      · rfl
    · exact a'.elim0
    · exact k'.elim0
    · exact a.elim0
    · exact a.elim0
    · exact a.elim0
    · exact k.elim0
    · exact k.elim0
    · exact k.elim0
  special_not_closed := by
    rintro s ⟨c, -⟩
    exact c.elim0
  label_locallyConstant _ _ _ _ := Eventually.of_forall fun _ => rfl
  label_openIn _ := Eventually.of_forall fun _ => ⟨rfl, rfl⟩
  label_openOut o := o.elim0
  label_node k := k.elim0
  free_boundary x := by
    refine ⟨0, Circle.exp (Real.pi / 2), fun ⟨c, _⟩ => c.elim0, ?_, ?_⟩
    · rintro ⟨s, hs⟩
      rcases s with a | a | ⟨k, b⟩
      · have h' := congrArg Prod.snd hs
        fin_cases a
        · exact circleExp_pi_div_two_ne_one h'.symm
        · exact circleExp_pi_div_two_ne_pi h'.symm
      · exact a.elim0
      · exact k.elim0
    · exact Relation.EqvGen.rel _ _ (Or.inl (by rw [connectedComponent_sphere]; trivial))
  stable _ _ _ := by
    rintro ⟨s, ⟨p, rfl⟩, -⟩
    exact p.1.elim0

/-- The class sees where the incoming open marked points sit: the annulus with both incoming
points on its inner circle and the annulus with one incoming point on each circle are different
points of `N(α, β)`. -/
theorem inMarkedAnnulus_mk_ne :
    BorderedNodalSurface.Moduli.mk (inMarkedAnnulus 0) ≠
      BorderedNodalSurface.Moduli.mk (inMarkedAnnulus 1) := by
  intro h
  have h01 : (0 : Fin 2) = 1 :=
    (BorderedNodalSurface.Moduli.openIn_fst_eq_iff_of_mk_eq h 0 1).1 rfl
  exact absurd h01 (by decide)

open BorderedNodalSurface (specialPoints) in
/-- The annulus `1/2 ≤ |z| ≤ 2` of `ℙ¹` with one node, joining the point `ζ = 1` of the inner
circle to the point `ζ = -1` of the circle `i`; no marked point, and the boundary labelled by
the D-brane `0`. -/
def nodalAnnulus (i : Fin 2) : BorderedNodalSurface emptyBoundaryFin2 emptyBoundaryFin2 where
  numClosed_in_eq_zero := rfl
  carrier := OnePoint ℂ
  holes := 2
  coords := sphereAnnulus 2 one_lt_two
  nodes := 1
  node _ := ((0, 1), (i, Circle.exp Real.pi))
  closedOut := ⟨fun c => c.elim0, fun c => c.elim0⟩
  closedMark c := c.elim0
  openIn o := o.elim0
  openOut o := o.elim0
  label _ := 0
  injective_special := by
    rintro (a | a | ⟨k, b⟩) (a' | a' | ⟨k', b'⟩) h
    · exact a.elim0
    · exact a.elim0
    · exact a.elim0
    · exact a'.elim0
    · exact a.elim0
    · exact a.elim0
    · exact a'.elim0
    · exact a'.elim0
    · have hk : k = k' := Subsingleton.elim k k'
      subst hk
      have hb : b = b' := by
        cases b <;> cases b'
        · rfl
        · exact absurd (show (1 : Circle) = Circle.exp Real.pi from congrArg Prod.snd h)
            one_ne_circleExp_pi
        · exact absurd (show Circle.exp Real.pi = (1 : Circle) from congrArg Prod.snd h)
            one_ne_circleExp_pi.symm
        · rfl
      rw [hb]
  special_not_closed := by
    rintro s ⟨c, -⟩
    exact c.elim0
  label_locallyConstant _ _ _ _ := Eventually.of_forall fun _ => rfl
  label_openIn o := o.elim0
  label_openOut o := o.elim0
  label_node _ := Eventually.of_forall fun _ => ⟨rfl, rfl⟩
  free_boundary x := by
    refine ⟨0, Circle.exp (Real.pi / 2), fun ⟨c, _⟩ => c.elim0, ?_, ?_⟩
    · rintro ⟨s, hs⟩
      rcases s with a | a | ⟨k, b⟩
      · exact a.elim0
      · exact a.elim0
      · cases b
        · exact circleExp_pi_div_two_ne_one (congrArg Prod.snd hs).symm
        · exact circleExp_pi_div_two_ne_pi (congrArg Prod.snd hs).symm
    · exact Relation.EqvGen.rel _ _ (Or.inl (by rw [connectedComponent_sphere]; trivial))
  stable j _ h := by
    intro _
    have hne : ∀ l : Fin 2, l + 1 ≠ l := by decide
    exact absurd (h (j + 1) (by rw [connectedComponent_sphere]; trivial)) (hne j)

/-- The class sees where the nodes sit: the annulus whose node joins its inner circle to itself
and the annulus whose node joins its two circles are different points of `N(α, β)`. -/
theorem nodalAnnulus_mk_ne :
    BorderedNodalSurface.Moduli.mk (nodalAnnulus 0) ≠
      BorderedNodalSurface.Moduli.mk (nodalAnnulus 1) := by
  intro h
  have h01 : (0 : Fin 2) = 1 :=
    (BorderedNodalSurface.Moduli.forall_node_fst_eq_iff_of_mk_eq h).1 (fun _ => rfl) (0 : Fin 1)
  exact absurd h01 (by decide)

end RiemannSurfaceModuliModels

/-! ### The objects in the category of open-closed surfaces with D-branes

Objects are added by putting their boundaries side by side. This is strictly associative with the
empty object as strict unit, and it is not strictly commutative: the two sums are joined by a thin
morphism exchanging the boundaries, whose square is the identity. The morphisms between objects see
the labels. -/

namespace OpenClosedBoundary

variable {Λ : Type*}

/-- Two objects side by side, the boundaries of the first one first. -/
def juxtapose (α β : OpenClosedBoundary Λ) : OpenClosedBoundary Λ :=
  ⟨α.numClosed + β.numClosed, α.numOpen + β.numOpen, Fin.append α.src β.src,
    Fin.append α.tgt β.tgt⟩

/-- Objects with the same numbers and, index by index, the same labels are equal. -/
theorem ext_of_labels {α β : OpenClosedBoundary Λ} (hC : α.numClosed = β.numClosed)
    (hO : α.numOpen = β.numOpen) (hs : ∀ o, α.src o = β.src (Fin.cast hO o))
    (ht : ∀ o, α.tgt o = β.tgt (Fin.cast hO o)) : α = β := by
  obtain ⟨C, O, s, t⟩ := α
  obtain ⟨C', O', s', t'⟩ := β
  cases hC
  cases hO
  exact congrArg₂ (mk C O) (funext hs) (funext ht)

/-- The sum of objects is strictly associative. -/
theorem juxtapose_assoc (α β γ : OpenClosedBoundary Λ) :
    (α.juxtapose β).juxtapose γ = α.juxtapose (β.juxtapose γ) := by
  refine ext_of_labels (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _) (fun o => ?_) fun o => ?_
  · exact congrFun (Fin.append_assoc α.src β.src γ.src) o
  · exact congrFun (Fin.append_assoc α.tgt β.tgt γ.tgt) o

/-- The empty object is a strict unit for the sum, on both sides. -/
theorem juxtapose_empty (α : OpenClosedBoundary Λ) :
    α.juxtapose ⟨0, 0, Fin.elim0, Fin.elim0⟩ = α ∧
      (⟨0, 0, Fin.elim0, Fin.elim0⟩ : OpenClosedBoundary Λ).juxtapose α = α :=
  ⟨ext_of_labels (Nat.add_zero _) (Nat.add_zero _)
      (fun o => congrFun (Fin.append_elim0 α.src) o)
      (congrFun (Fin.append_elim0 α.tgt)),
    ext_of_labels (Nat.zero_add _) (Nat.zero_add _)
      (fun o => congrFun (Fin.elim0_append α.src) o)
      (congrFun (Fin.elim0_append α.tgt))⟩

/-- The sum is not strictly commutative: the order of the labels matters. -/
theorem exists_juxtapose_ne : ∃ α β : OpenClosedBoundary Bool, α.juxtapose β ≠ β.juxtapose α := by
  refine ⟨⟨0, 1, fun _ => false, fun _ => false⟩, ⟨0, 1, fun _ => true, fun _ => true⟩, fun h => ?_⟩
  have hs : (Fin.append (fun _ : Fin 1 => false) fun _ : Fin 1 => true) =
      Fin.append (fun _ : Fin 1 => true) fun _ : Fin 1 => false := by
    simpa [juxtapose] using h
  exact Bool.false_ne_true (congrFun hs 0)

/-- The exchange of the boundaries of two objects: a thin annulus of the identity at each closed
boundary and a thin disc at each open one. -/
def exchange (α β : OpenClosedBoundary Λ) :
    DBraneSurface.Thin (α.juxtapose β) (β.juxtapose α) where
  annulus c := some (finAddFlip c, 1)
  annulus_injective _ _ _ _ _ h h' := by
    exact finAddFlip.injective
      ((congrArg Prod.fst (Option.some.inj h)).trans (congrArg Prod.fst (Option.some.inj h')).symm)
  disc o := some (finAddFlip o)
  disc_injective _ _ _ h h' :=
    finAddFlip.injective ((Option.some.inj h).trans (Option.some.inj h').symm)
  disc_src o p h := by
    obtain rfl := Option.some.inj h
    exact Fin.addCases (fun i => by simp [juxtapose]) (fun i => by simp [juxtapose]) o
  disc_tgt o p h := by
    obtain rfl := Option.some.inj h
    exact Fin.addCases (fun i => by simp [juxtapose]) (fun i => by simp [juxtapose]) o

/-- Exchanging twice is the identity morphism of the sum. -/
theorem exchange_comp_exchange (α β : OpenClosedBoundary Λ) :
    (exchange β α).comp (exchange α β) = (DBraneSurface.identity (α.juxtapose β)).thin := by
  have hc : ((exchange β α).comp (exchange α β)).annulus =
      (DBraneSurface.identity (α.juxtapose β)).thin.annulus := by
    funext c
    refine congrArg some (Prod.ext ?_ (one_mul 1))
    exact Fin.addCases (fun i => by simp [juxtapose]) (fun i => by simp [juxtapose]) c
  have ho : ((exchange β α).comp (exchange α β)).disc =
      (DBraneSurface.identity (α.juxtapose β)).thin.disc := by
    funext o
    refine congrArg some ?_
    exact Fin.addCases (fun i => by simp [juxtapose]) (fun i => by simp [juxtapose]) o
  revert hc ho
  generalize (exchange β α).comp (exchange α β) = P
  generalize (DBraneSurface.identity (α.juxtapose β)).thin = Q
  intro hc ho
  cases P
  cases Q
  cases hc
  cases ho
  rfl

open RiemannSurfaceModuliModels in
/-- The sphere with four holes is a morphism between the two objects of the entry's example: it is
connected and carries both branes. No morphism between these objects has a thin disc, as the open
boundaries have other branes, while each object has its identity, all thin. -/
theorem exists_morphism_fourHolesIn_fourHolesOut :
    (∃ S : DBraneSurface fourHolesIn fourHolesOut,
      PreconnectedSpace S.surface.carrier ∧ S.thin.disc (0 : Fin 1) = none ∧
        (∃ x, S.ordinary.label x = false) ∧ ∃ x, S.ordinary.label x = true) ∧
      (∀ S : DBraneSurface fourHolesIn fourHolesOut, ∀ o, S.thin.disc o = none) ∧
      ∀ o, (DBraneSurface.identity fourHolesIn).thin.disc o = some o := by
  have h : ∀ S : DBraneSurface fourHolesIn fourHolesOut, ∀ o, S.thin.disc o = none := fun S o => by
    cases hp : S.thin.disc o with
    | none => rfl
    | some p => exact absurd (S.thin.disc_src o p hp) (Bool.false_ne_true ∘ Eq.symm)
  exact ⟨⟨DBraneSurface.fourHoles, DBraneSurface.fourHoles_spec.1, h DBraneSurface.fourHoles _,
    DBraneSurface.fourHoles_spec.2.1, DBraneSurface.fourHoles_spec.2.2⟩, h, fun _ => rfl⟩

end OpenClosedBoundary
