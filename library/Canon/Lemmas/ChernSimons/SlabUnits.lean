/-
The bundle of the lattice and the units of the real numbers over the two-torus.
-/
import Canon.Lemmas.ChernSimons.TorusSlab
import Canon.Lemmas.ChernSimons.UnitsTorus
import Canon.Lemmas.Gauge.TrivializationForm

/-!
# A bundle whose group has infinitely many components

The product of the bundle of the lattice over the two-torus with the units of `ℝ` is a smooth
principal bundle. The Lie algebra of its group is a line, and the group has infinitely many
components. The coordinate `x` of the plane is a function on the total space whose derivative `dx`
is a translation of the connections, although the lattice moves the function.

## Main definitions

* `ChernSimons.SlabUnits.bundle`: the bundle.
* `ChernSimons.SlabUnits.form`: the connections with the potentials `c dx`.

## Main results

* `PrincipalBundle.isConnection_comp_mfderiv_of_hom`: the pullback of a connection by a map of
  bundles along a homomorphism of their groups.
* `ChernSimons.SlabUnits.isSmooth_bundle`, `ChernSimons.SlabUnits.isConnection_form`
* `ChernSimons.SlabUnits.not_exists_invariant_primitive`: the form `dx` has no invariant primitive.
-/

open Bundle MulOpposite Manifold
open scoped Manifold ContDiff

noncomputable section

namespace PrincipalBundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  [IsManifold IB ∞ B]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {EQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type*} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Q : PrincipalBundle G B} [ChartedSpace HQ Q.E]
  [IsManifold IQ ∞ Q.E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G']
  [LieGroup I' ∞ G']
  {EQ' : Type*} [NormedAddCommGroup EQ'] [NormedSpace ℝ EQ'] {HQ' : Type*} [TopologicalSpace HQ']
  {IQ' : ModelWithCorners ℝ EQ' HQ'} {Q' : PrincipalBundle G' B} [ChartedSpace HQ' Q'.E]
  [IsManifold IQ' ∞ Q'.E]

/-- Let `φ` be a map of principal bundles along a homomorphism `κ` of their groups, and `ι` a map of
the Lie algebras that inverts `κ` and commutes with the adjoint actions. The pullback of a
connection by `φ`, followed by `ι`, is a connection. -/
theorem isConnection_comp_mfderiv_of_hom (hQ' : Q'.IsSmooth IB I' IQ') {hQ : Q.IsSmooth IB I IQ}
    {φ : Q'.E → Q.E} (hφ : ContMDiff IQ' IQ ∞ φ) {κ : G' →* G} (hκ : ContMDiff I' I ∞ κ)
    (hφκ : ∀ (g : G') (x : Q'.E), φ (op g • x) = op (κ g) • φ x)
    (ι : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I' G')
    (hι : ∀ g v, LieGroup.adjoint I' G' g (ι v) = ι (LieGroup.adjoint I G (κ g) v))
    (hικ : ∀ ξ : GroupLieAlgebra I' G', ι (mfderiv I' I κ 1 ξ : E) = ξ)
    {Θ : ∀ p : Q.E, TangentSpace IQ p →L[ℝ] GroupLieAlgebra I G}
    (hΘ : Q.IsConnection I IQ hQ Θ) :
    Q'.IsConnection I' IQ' hQ' fun x => ι ∘L Θ (φ x) ∘L mfderiv IQ' IQ φ x := by
  have hd : MDifferentiable IQ' IQ φ := hφ.mdifferentiable (by simp)
  refine ⟨(show E →L[ℝ] E' from ι).contMDiff.comp
    (hΘ.contMDiff.comp (hφ.contMDiff_tangentMap le_rfl)), fun g x v => ?_, fun x ξ => ?_⟩
  · have e1 := mfderiv_comp_apply_of_eq (g := φ) (f := fun q : Q'.E => op g • q) x
      (hd (op g • x))
      ((hQ'.contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt
        (by simp)) rfl v
    have e2 := mfderiv_comp_apply_of_eq (g := fun q : Q.E => op (κ g) • q) (f := φ) x
      ((hQ.contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt
        (by simp)) (hd x) rfl v
    have e3 : (φ ∘ fun q : Q'.E => op g • q) = (fun q : Q.E => op (κ g) • q) ∘ φ :=
      funext fun q => hφκ g q
    rw [e3] at e1
    refine Eq.trans (congrArg ι (((congrArg (fun c : EQ => Θ (φ (op g • x)) c)
      (e1.symm.trans e2)).trans (form_apply_congr Θ (hφκ g x) _)).trans
        (hΘ.equivariant (κ g) (φ x) (mfderiv IQ' IQ φ x v)))) ?_
    rw [← map_inv]
    exact (hι g⁻¹ _).symm
  · have e1 := mfderiv_comp_apply_of_eq (g := φ) (f := fun a : G' => op a • x) 1 (hd x)
      ((hQ'.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
        (by simp)) (by simp) ξ
    have e2 := mfderiv_comp_apply_of_eq (g := fun a : G => op a • φ x) (f := κ) 1
      ((hQ.contMDiff_smul.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
        (by simp)) (hκ.mdifferentiableAt (by simp)) (map_one κ) ξ
    have e3 : (φ ∘ fun a : G' => op a • x) = (fun a : G => op a • φ x) ∘ κ :=
      funext fun a => hφκ a x
    rw [e3] at e1
    exact (congrArg ι ((congrArg (fun c : EQ => Θ (φ x) c) (e1.symm.trans e2)).trans
      (hΘ.vertical (φ x) (mfderiv I' I κ 1 ξ)))).trans (hικ ξ)

end PrincipalBundle

namespace ChernSimons.SlabUnits

open ThreeLattice UnitsTorus

attribute [local instance] charts lieGroup intCharts isManifold_int slabAction
  PrincipalBundle.rightMulAction

/-- The lattice times the units of `ℝ`. -/
abbrev StructureGroup : Type := Lattice × ℝˣ

/-- The model of the group. -/
abbrev groupModel := (𝓡 0).prod 𝓘(ℝ, ℝ)

/-- The model of the Lie algebra, a line. -/
abbrev Line : Type := EuclideanSpace ℝ (Fin 0) × ℝ

/-- The total space. -/
abbrev Total : Type := Slab × ℝˣ

/-- The model of the total space. -/
abbrev totalModel := ((𝓡 2).prod (𝓡 0)).prod 𝓘(ℝ, ℝ)

/-- Each factor acts on its factor. -/
@[instance_reducible]
def totalAction : MulAction StructureGroupᵐᵒᵖ Total where
  smul g p := (op (unop g).1 • p.1, p.2 * (unop g).2)
  one_smul p := Prod.ext (one_smul _ p.1) (mul_one p.2)
  mul_smul g h p := Prod.ext (mul_smul (op (unop g).1) (op (unop h).1) p.1)
    (mul_assoc p.2 (unop h).2 (unop g).2).symm

attribute [local instance] totalAction

/-- A trivialization of the bundle of the lattice gives one of the product. -/
def prodTrivialization (e : Trivialization Lattice slabProj) :
    Trivialization StructureGroup fun p : Total => slabProj p.1 where
  toOpenPartialHomeomorph := (e.toOpenPartialHomeomorph.prod
    (OpenPartialHomeomorph.refl ℝˣ)).transHomeomorph (Homeomorph.prodAssoc _ _ _)
  baseSet := e.baseSet
  open_baseSet := e.open_baseSet
  source_eq := by
    ext p
    simp [e.source_eq]
  target_eq := by
    ext p
    simp [e.target_eq, Homeomorph.prodAssoc]
  proj_toFun p hp := e.proj_toFun p.1 hp.1

/-- The bundle of the lattice and the units of `ℝ` over the two-torus. -/
abbrev bundle : PrincipalBundle.{0} StructureGroup (FlatTorus 2) where
  E := Total
  mulAction := totalAction
  continuousSMul := by
    have := slab.continuousSMul
    refine @ContinuousSMul.mk _ _ totalAction.toSMul _ _ ?_
    exact (((continuous_op.comp (continuous_fst.comp (continuous_unop.comp continuous_fst))).smul
      (continuous_fst.comp continuous_snd)).prodMk ((continuous_snd.comp continuous_snd).mul
        (continuous_snd.comp (continuous_unop.comp continuous_fst))))
  proj p := slabProj p.1
  proj_smul g p := slabProj_smul (op (unop g).1) p.1
  exists_trivialization b := by
    obtain ⟨e, hb, he⟩ := slab.exists_trivialization b
    exact ⟨prodTrivialization e, hb, fun p hp g =>
      Prod.ext (he p.1 hp.1 g.1) rfl⟩

/-- The bundle is smooth. -/
theorem isSmooth_bundle : bundle.IsSmooth (𝓡 2) groupModel totalModel where
  contMDiff_proj := isSmooth_slab.contMDiff_proj.comp contMDiff_fst
  exists_trivialization b := by
    obtain ⟨e, hb, he, h1, h2⟩ := isSmooth_slab.exists_trivialization b
    refine ⟨prodTrivialization e, hb, fun p hp g => Prod.ext (he p.1 hp.1 g.1) rfl, ?_, ?_⟩
    · have h := h1.comp (contMDiff_fst (I := (𝓡 2).prod (𝓡 0)) (J := 𝓘(ℝ, ℝ)) (M := Slab)
        (N := ℝˣ)).contMDiffOn (s := e.source ×ˢ Set.univ) fun p hp => hp.1
      exact (contMDiff_fst.comp_contMDiffOn h).prodMk
        ((contMDiff_snd.comp_contMDiffOn h).prodMk contMDiff_snd.contMDiffOn)
    · have h : ContMDiffOn ((𝓡 2).prod groupModel) ((𝓡 2).prod (𝓡 0)) ∞
          (fun q : FlatTorus 2 × StructureGroup => e.toOpenPartialHomeomorph.symm (q.1, q.2.1))
          (prodTrivialization e).target :=
        h2.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).contMDiffOn
          fun _ hq => hq.1
      exact h.prodMk (contMDiff_snd.comp contMDiff_snd).contMDiffOn
  contMDiff_smul :=
    (isSmooth_slab.contMDiff_smul.comp ((contMDiff_fst.comp contMDiff_fst).prodMk
      (contMDiff_fst.comp contMDiff_snd))).prodMk
        ((contMDiff_snd.comp contMDiff_fst).mul (contMDiff_snd.comp contMDiff_snd))

/-- The map to the product of the torus with the units of `ℝ`. -/
def toProduct (p : Total) : (product ℝ).E := (slabProj p.1, p.2)

/-- It is smooth. -/
theorem contMDiff_toProduct : ContMDiff totalModel ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ toProduct :=
  (isSmooth_slab.contMDiff_proj.comp contMDiff_fst).prodMk contMDiff_snd

/-- It is equivariant for the projection of the groups. -/
theorem toProduct_smul (g : StructureGroup) (p : Total) :
    toProduct (op g • p) = op g.2 • toProduct p :=
  Prod.ext (slabProj_smul (op g.1) p.1) rfl

/-- The units of `ℝ` and the lattice commute, so the adjoint action is trivial. -/
theorem adjoint_apply (g : StructureGroup) (v : GroupLieAlgebra groupModel StructureGroup) :
    LieGroup.adjoint groupModel StructureGroup g v = v := by
  have h : (fun h : StructureGroup => g * h * g⁻¹) = id := funext fun h => mul_inv_cancel_comm g h
  rw [LieGroup.adjoint, h, mfderiv_id]
  rfl

/-- The Lie algebra is a line, so its bracket vanishes. -/
theorem lie_eq_zero (v w : GroupLieAlgebra groupModel StructureGroup) : ⁅v, w⁆ = 0 := by
  let e : GroupLieAlgebra groupModel StructureGroup := ((0, 1) : Line)
  have h : ∀ u : GroupLieAlgebra groupModel StructureGroup, ∃ t : ℝ, u = t • e := fun u =>
    ⟨(@id Line u).2, Prod.ext (Subsingleton.elim _ _) (mul_one _).symm⟩
  obtain ⟨s, rfl⟩ := h v
  obtain ⟨t, rfl⟩ := h w
  rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

/-- A connection with a potential, pulled back. -/
def form (A : FlatTorus 2 → Plane →L[ℝ] ℝ) (p : Total) :
    TangentSpace totalModel p →L[ℝ] GroupLieAlgebra groupModel StructureGroup :=
  (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) ℝ).comp
    ((UnitsTorus.form A (toProduct p)).comp (mfderiv totalModel ((𝓡 2).prod 𝓘(ℝ, ℝ)) toProduct p))

/-- It is a connection. -/
theorem isConnection_form {A : FlatTorus 2 → Plane →L[ℝ] ℝ}
    (hA : ContMDiff (𝓡 2) 𝓘(ℝ, Plane →L[ℝ] ℝ) ∞ A) :
    bundle.IsConnection groupModel totalModel isSmooth_bundle (form A) := by
  refine PrincipalBundle.isConnection_comp_mfderiv_of_hom isSmooth_bundle contMDiff_toProduct
    (κ := MonoidHom.snd Lattice ℝˣ) contMDiff_snd toProduct_smul
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) ℝ) (fun g v => ?_) (fun ξ => ?_)
    (UnitsTorus.isConnection_form hA)
  · rw [adjoint_apply]
    refine congrArg (fun x : ℝ => ((0, x) : Line)) ?_
    refine Eq.trans ?_ (LieGroup.adjoint_units_apply g.2 v).symm
    show @id ℝ v = (g.2 : ℝ) * @id ℝ v * ((g.2⁻¹ : ℝˣ) : ℝ)
    rw [mul_right_comm, Units.mul_inv, one_mul]
  · have h : mfderiv groupModel 𝓘(ℝ, ℝ) (MonoidHom.snd Lattice ℝˣ) 1 =
      ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 0)) ℝ := mfderiv_snd
    rw [h]
    exact Prod.ext (Subsingleton.elim _ _) rfl

/-- The potential `dx`. -/
abbrev potential : Plane →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)

/-- The difference `dx` of two connections is a translation of the connections. -/
theorem form_sub_mem_direction :
    form (fun _ => potential) - form (fun _ => 0) ∈
      (bundle.connections groupModel totalModel isSmooth_bundle).direction := by
  have h := AffineSubspace.vsub_mem_direction
    (s := bundle.connections groupModel totalModel isSmooth_bundle)
    (isConnection_form (A := fun _ => potential) contMDiff_const)
    (isConnection_form (A := fun _ => 0) contMDiff_const)
  rwa [vsub_eq_sub] at h

/-- The coordinate `x` of the plane, with values in the Lie algebra. -/
def coordinate (p : Total) : Line := (0, p.1.1 0)

/-- It is smooth. -/
theorem contMDiff_coordinate : ContMDiff totalModel 𝓘(ℝ, Line) ∞ coordinate :=
  contMDiff_const.prodMk_space (potential.contMDiff.comp (contMDiff_fst.comp contMDiff_fst))

/-- The derivative of the coordinate is the difference of the connections with the potentials `dx`
and `0`. -/
theorem mfderiv_coordinate (p : Total) (v : TangentSpace totalModel p) :
    @id Line (mfderiv totalModel 𝓘(ℝ, Line) coordinate p v) =
      @id Line ((form (fun _ => potential) - form fun _ => 0) p v) := by
  let w : (Plane × EuclideanSpace ℝ (Fin 0)) × ℝ := v
  have hs : HasMFDerivAt totalModel (𝓡 2) (fun p : Total => slabProj p.1) p
      ((ContinuousLinearMap.id ℝ Plane).comp ((ContinuousLinearMap.fst ℝ Plane
        (EuclideanSpace ℝ (Fin 0))).comp (ContinuousLinearMap.fst ℝ
          (Plane × EuclideanSpace ℝ (Fin 0)) ℝ))) :=
    (((FlatTorus.contMDiff_proj 1 _).mdifferentiableAt one_ne_zero).hasMFDerivAt.congr_mfderiv
      (FlatTorus.mfderiv_proj _)).comp p ((hasMFDerivAt_fst p.1).comp p (hasMFDerivAt_fst p))
  have ht : (mfderiv totalModel ((𝓡 2).prod 𝓘(ℝ, ℝ)) toProduct p v : Plane × ℝ) = (w.1.1, w.2) :=
    congrArg (fun L : (Plane × EuclideanSpace ℝ (Fin 0)) × ℝ →L[ℝ] Plane × ℝ => L w)
      (hs.prodMk (hasMFDerivAt_snd p)).mfderiv
  let L : Plane →L[ℝ] Line :=
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) ℝ).comp potential
  have hc : HasMFDerivAt totalModel 𝓘(ℝ, Line) (L ∘ Prod.fst ∘ Prod.fst) p
      (L.comp ((ContinuousLinearMap.fst ℝ Plane (EuclideanSpace ℝ (Fin 0))).comp
        (ContinuousLinearMap.fst ℝ (Plane × EuclideanSpace ℝ (Fin 0)) ℝ))) :=
    (L.hasMFDerivAt (x := p.1.1)).comp p ((hasMFDerivAt_fst p.1).comp p (hasMFDerivAt_fst p))
  have h1 : @id Line (mfderiv totalModel 𝓘(ℝ, Line) coordinate p v) = (0, w.1.1 0) :=
    congrArg (fun L : (Plane × EuclideanSpace ℝ (Fin 0)) × ℝ →L[ℝ] Line => L w) hc.mfderiv
  rw [h1]
  refine Prod.ext (Subsingleton.elim _ _) ?_
  have h2 := form_sub_apply (fun _ => potential) (fun _ => 0) (toProduct p) (w.1.1, w.2)
  let M : Plane × ℝ →L[ℝ] ℝ :=
    (UnitsTorus.form (fun _ => potential) (toProduct p) : Plane × ℝ →L[ℝ] ℝ) -
      (UnitsTorus.form (fun _ => (0 : Plane →L[ℝ] ℝ)) (toProduct p) : Plane × ℝ →L[ℝ] ℝ)
  refine Eq.symm (Eq.trans (congrArg M ht) (Eq.trans h2 ?_))
  rw [mul_comm, mul_assoc, Units.mul_inv, mul_one]
  exact sub_zero _

/-- A smooth function on the total space that the group leaves unchanged does not have the
derivative `dx`: it takes the same value at the ends of a segment that the lattice identifies. -/
theorem not_exists_invariant_primitive :
    ¬ ∃ ξ : Total → Line,
      ContMDiff totalModel 𝓘(ℝ, Line) ∞ ξ ∧
        (∀ (g : StructureGroup) p, ξ (op g • p) = ξ p) ∧
        ∀ p (v : TangentSpace totalModel p),
          @id Line (mfderiv totalModel 𝓘(ℝ, Line) ξ p v) =
            @id Line ((form (fun _ => potential) - form fun _ => 0) p v) := by
  rintro ⟨ξ, hξ, hg, hd⟩
  let c : ℝ → Total := fun t => ((t • (EuclideanSpace.single 0 1 : Plane), 0), 1)
  have hc : ContMDiff 𝓘(ℝ, ℝ) totalModel ∞ c :=
    ((((ContinuousLinearMap.id ℝ ℝ).smulRight
      (EuclideanSpace.single 0 1 : Plane)).contMDiff.prodMk contMDiff_const).prodMk contMDiff_const)
  have hf : Differentiable ℝ fun t => ξ (c t) - coordinate (c t) :=
    ((hξ.comp hc).contDiff.differentiable (by simp)).sub
      ((contMDiff_coordinate.comp hc).contDiff.differentiable (by simp))
  have h0 : ∀ t, deriv (fun t => ξ (c t) - coordinate (c t)) t = 0 := fun t => by
    have h : ∀ f : Total → Line,
        ContMDiff totalModel 𝓘(ℝ, Line) ∞ f →
        HasDerivAt (fun t => f (c t)) (@id Line
          (mfderiv totalModel 𝓘(ℝ, Line) f (c t)
            (mfderiv 𝓘(ℝ, ℝ) totalModel c t (1 : ℝ)))) t := fun f hf => by
      let M : ℝ →L[ℝ] Line :=
        (mfderiv totalModel 𝓘(ℝ, Line) f (c t)).comp
          (mfderiv 𝓘(ℝ, ℝ) totalModel c t)
      have h1 : HasFDerivAt (fun t => f (c t)) M t := hasMFDerivAt_iff_hasFDerivAt.1
        ((hf.mdifferentiable (by simp) (c t)).hasMFDerivAt.comp t
          (hc.mdifferentiable (by simp) t).hasMFDerivAt)
      exact h1.hasDerivAt
    exact ((h ξ hξ).sub (h _ contMDiff_coordinate)).deriv.trans 
      (sub_eq_zero.2 ((hd (c t) _).trans (mfderiv_coordinate (c t) _).symm))
  obtain ⟨g, h⟩ := bundle.exists_smul_eq (p := c 0) (q := c 1) (by
    refine FlatTorus.proj_eq_proj_iff.2 fun i => ?_
    fin_cases i
    · exact ⟨1, by simp [c]⟩
    · exact ⟨0, by simp [c]⟩)
  have h1 := is_const_of_deriv_eq_zero hf h0 1 0
  have h2 : ξ (c 1) = ξ (c 0) := by rw [← h, hg]
  rw [h2, sub_right_inj] at h1
  exact absurd (congrArg Prod.snd h1) (by simp [coordinate, c])

end ChernSimons.SlabUnits
