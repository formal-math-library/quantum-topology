/-
Maps and actions on manifolds used to test principal bundles with finite structure group.
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Maps and actions on manifolds for tests of principal bundles

* Every map between discrete manifolds is a local diffeomorphism, and so is the first projection
  of the product of a manifold with a discrete one.
* `FiniteGauge.DiscreteLine`: the real line with the discrete topology, a manifold of dimension
  zero, whose identity map to the real line is smooth and bijective but not open.
* `FiniteGauge.TwistedLine`: three copies of the real line, on which the group with three
  elements permutes the copies cyclically, in one direction over the negative numbers and in the
  other direction over the rest. The action is free and its orbits are the fibres of the
  projection to the line, but the generator does not act continuously.
* `FiniteGauge.AntipodalSphere n`: the unit sphere of dimension `n` with the free action of the
  group with two elements through the antipodal map.
-/

open scoped Manifold ContDiff
open Set MulOpposite Metric

noncomputable section

namespace FiniteGauge

section LocalDiffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (I' : ModelWithCorners ℝ E' H')
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] (n : WithTop ℕ∞)

/-- Every map between discrete manifolds is a local diffeomorphism. -/
theorem isLocalDiffeomorph_of_discreteTopology [DiscreteTopology P] [DiscreteTopology M]
    (f : P → M) : IsLocalDiffeomorph I' I n f := by
  intro x
  exact ⟨
    { toFun := f
      invFun := fun _ => x
      source := {x}
      target := {f x}
      map_source' := fun y hy => by rw [mem_singleton_iff.mp hy]; exact mem_singleton _
      map_target' := fun _ _ => mem_singleton _
      left_inv' := fun y hy => (mem_singleton_iff.mp hy).symm
      right_inv' := fun y hy => (mem_singleton_iff.mp hy).symm
      open_source := isOpen_discrete _
      open_target := isOpen_discrete _
      contMDiffOn_toFun := contMDiff_of_discreteTopology.contMDiffOn
      contMDiffOn_invFun := contMDiff_of_discreteTopology.contMDiffOn }, mem_singleton _,
    fun _ _ => rfl⟩

/-- The first projection of the product of a manifold with a discrete manifold is a local
diffeomorphism. -/
theorem isLocalDiffeomorph_fst_of_discreteTopology [DiscreteTopology P] :
    IsLocalDiffeomorph (I.prod I') I n (Prod.fst : M × P → M) := by
  rintro ⟨x, a⟩
  exact ⟨
    { toFun := Prod.fst
      invFun := fun y => (y, a)
      source := univ ×ˢ {a}
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := fun _ _ => ⟨mem_univ _, rfl⟩
      left_inv' := fun y hy => Prod.ext rfl (mem_singleton_iff.mp hy.2).symm
      right_inv' := fun _ _ => rfl
      open_source := isOpen_univ.prod (isOpen_discrete _)
      open_target := isOpen_univ
      contMDiffOn_toFun := contMDiff_fst.contMDiffOn
      contMDiffOn_invFun := (contMDiff_id.prodMk contMDiff_const).contMDiffOn },
    ⟨mem_univ _, rfl⟩, fun _ _ => rfl⟩

end LocalDiffeomorph

section DiscreteLine

/-- The real line with the discrete topology. -/
def DiscreteLine : Type := ℝ

/-- The discrete topology on the discrete line. -/
instance : TopologicalSpace DiscreteLine := ⊥

/-- The topology of the discrete line is discrete. -/
instance : DiscreteTopology DiscreteLine := ⟨rfl⟩

/-- The discrete line is a manifold of dimension zero. -/
instance : ChartedSpace PUnit.{1} DiscreteLine := ChartedSpace.ofDiscreteTopology

/-- The discrete line is a smooth manifold of dimension zero. -/
instance : IsManifold 𝓘(ℝ, PUnit.{1}) ∞ DiscreteLine := IsManifold.of_discreteTopology ∞

/-- The trivial group acts on the discrete line. -/
instance : MulAction Unitᵐᵒᵖ DiscreteLine where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The identity map from the discrete line to the real line. -/
def DiscreteLine.toReal : DiscreteLine → ℝ := id

/-- The identity map from the discrete line to the real line is bijective. -/
theorem DiscreteLine.bijective_toReal : Function.Bijective DiscreteLine.toReal :=
  Function.bijective_id

/-- The trivial group fixes every point of the discrete line. -/
theorem DiscreteLine.smul_eq (g : Unitᵐᵒᵖ) (x : DiscreteLine) : g • x = x := rfl

/-- The identity map from the discrete line to the real line is not open. -/
theorem DiscreteLine.not_isOpenMap_toReal : ¬ IsOpenMap DiscreteLine.toReal := by
  intro h
  have h0 : IsOpen (DiscreteLine.toReal '' ({(0 : ℝ)} : Set DiscreteLine)) :=
    h _ (isOpen_discrete _)
  have h1 : DiscreteLine.toReal '' ({(0 : ℝ)} : Set DiscreteLine) = {(0 : ℝ)} :=
    image_singleton
  rw [h1] at h0
  exact not_isOpen_singleton _ h0

end DiscreteLine

section TwistedLine

/-- Three copies of the real line. -/
def TwistedLine : Type := ℝ × ZMod 3

/-- The topology of the three copies of the real line is the product topology of `ℝ × ZMod 3`. -/
instance : TopologicalSpace TwistedLine := inferInstanceAs (TopologicalSpace (ℝ × ZMod 3))

attribute [local instance] ChartedSpace.ofDiscreteTopology in
/-- The charts of the three copies of the real line, those of the product of the line with the
discrete space `ZMod 3`. -/
instance : ChartedSpace (ModelProd ℝ PUnit.{1}) TwistedLine :=
  inferInstanceAs (ChartedSpace (ModelProd ℝ PUnit.{1}) (ℝ × ZMod 3))

attribute [local instance] ChartedSpace.ofDiscreteTopology in
/-- The three copies of the real line form a smooth manifold of dimension one. -/
instance : IsManifold (𝓘(ℝ, ℝ).prod 𝓘(ℝ, PUnit.{1})) ∞ TwistedLine :=
  haveI : IsManifold 𝓘(ℝ, PUnit.{1}) ∞ (ZMod 3) := IsManifold.of_discreteTopology ∞
  inferInstanceAs (IsManifold (𝓘(ℝ, ℝ).prod 𝓘(ℝ, PUnit.{1})) ∞ (ℝ × ZMod 3))

namespace TwistedLine

/-- The direction in which the copies are permuted over a point of the line. -/
def direction (x : ℝ) : ZMod 3 := if x < 0 then 1 else -1

/-- The square of the direction over a point of the line is `1` in `ZMod 3`. -/
theorem direction_mul_self (x : ℝ) : direction x * direction x = 1 := by
  unfold direction
  split_ifs <;> decide

/-- The permutation of the copies by `a`, in the direction given over each point. -/
def act (a : ZMod 3) (p : ℝ × ZMod 3) : ℝ × ZMod 3 := (p.1, p.2 + direction p.1 * a)

/-- The permutation of the copies by `0` is the identity. -/
theorem act_zero (p : ℝ × ZMod 3) : act 0 p = p := by
  unfold act
  rw [mul_zero, add_zero]

/-- The permutation of the copies by `a + b` is the permutation by `a` followed by the permutation
by `b`. -/
theorem act_add (a b : ZMod 3) (p : ℝ × ZMod 3) : act (a + b) p = act b (act a p) := by
  unfold act
  rw [mul_add, add_assoc]

/-- The group with three elements permutes the copies, in the direction given over each point. -/
instance : MulAction (Multiplicative (ZMod 3))ᵐᵒᵖ TwistedLine where
  smul g p := act (Multiplicative.toAdd g.unop) p
  one_smul p := act_zero p
  mul_smul g h p := by
    change act (Multiplicative.toAdd (g * h).unop) p =
      act (Multiplicative.toAdd g.unop) (act (Multiplicative.toAdd h.unop) p)
    rw [unop_mul, toAdd_mul]
    exact act_add _ _ p

/-- A group element acts on the three copies of the line by the permutation `act` of its exponent.
-/
theorem smul_def (g : (Multiplicative (ZMod 3))ᵐᵒᵖ) (p : TwistedLine) :
    g • p = act (Multiplicative.toAdd g.unop) p :=
  rfl

/-- The projection of the three copies onto the line. -/
def proj : TwistedLine → ℝ := Prod.fst

/-- The projection of the three copies of the line onto the line is surjective. -/
theorem surjective_proj : Function.Surjective proj := fun x => ⟨(x, 0), rfl⟩

attribute [local instance] ChartedSpace.ofDiscreteTopology in
/-- The projection of the three copies of the line onto the line is a local diffeomorphism. -/
theorem isLocalDiffeomorph_proj :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, PUnit.{1})) 𝓘(ℝ, ℝ) ∞ proj :=
  isLocalDiffeomorph_fst_of_discreteTopology 𝓘(ℝ, ℝ) 𝓘(ℝ, PUnit.{1}) ∞

/-- The action is free. -/
theorem eq_one_of_smul_eq (g : (Multiplicative (ZMod 3))ᵐᵒᵖ) (p : TwistedLine) (h : g • p = p) :
    g = 1 := by
  obtain ⟨x, b⟩ := p
  have h2 : b + direction x * Multiplicative.toAdd g.unop = b := congrArg Prod.snd h
  have h3 : direction x * (direction x * Multiplicative.toAdd g.unop) = 0 := by
    rw [add_eq_left.mp h2, mul_zero]
  rw [← mul_assoc, direction_mul_self, one_mul] at h3
  exact unop_injective (Multiplicative.toAdd.injective h3)

/-- The orbits of the action are the fibres of the projection. -/
theorem proj_eq_iff_mem_orbit (p q : TwistedLine) :
    proj p = proj q ↔ p ∈ MulAction.orbit (Multiplicative (ZMod 3))ᵐᵒᵖ q := by
  obtain ⟨x, b⟩ := p
  obtain ⟨y, c⟩ := q
  constructor
  · intro h
    refine ⟨op (Multiplicative.ofAdd (direction y * (b - c))), ?_⟩
    refine Prod.ext h.symm ?_
    change c + direction y * (direction y * (b - c)) = b
    rw [← mul_assoc, direction_mul_self, one_mul, add_sub_cancel]
  · rintro ⟨g, hg⟩
    exact (congrArg Prod.fst hg).symm

/-- The generator of the group does not act continuously. -/
theorem not_continuous_smul :
    ¬ Continuous fun p : TwistedLine => op (Multiplicative.ofAdd (1 : ZMod 3)) • p := by
  intro h
  have hc : Continuous fun x : ℝ => direction x := by
    have h1 : Continuous fun x : ℝ => ((x, 0) : ℝ × ZMod 3) :=
      continuous_id.prodMk continuous_const
    have h2 := (continuous_snd (X := ℝ) (Y := ZMod 3)).comp (h.comp h1)
    refine h2.congr fun x => ?_
    change (0 : ZMod 3) + direction x * 1 = direction x
    rw [mul_one, zero_add]
  have hclopen : IsClopen ((fun x : ℝ => direction x) ⁻¹' {1}) :=
    (isClopen_discrete ({1} : Set (ZMod 3))).preimage hc
  have hmem : (-1 : ℝ) ∈ (fun x : ℝ => direction x) ⁻¹' {1} := by
    change direction (-1) = 1
    unfold direction
    rw [if_pos (by norm_num)]
  have hnot : (0 : ℝ) ∉ (fun x : ℝ => direction x) ⁻¹' {1} := by
    change ¬ direction 0 = 1
    unfold direction
    rw [if_neg (lt_irrefl 0)]
    decide
  rcases isClopen_iff.mp hclopen with h0 | h0
  · rw [h0] at hmem
    exact hmem
  · rw [h0] at hnot
    exact hnot (mem_univ _)

end TwistedLine

end TwistedLine

section AntipodalSphere

/-- The unit sphere of dimension `n`, on which the group with two elements acts through the
antipodal map. -/
def AntipodalSphere (n : ℕ) : Type := sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

namespace AntipodalSphere

variable (n : ℕ)

/-- The topology of the antipodal sphere is that of the unit sphere. -/
instance : TopologicalSpace (AntipodalSphere n) :=
  inferInstanceAs (TopologicalSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))

/-- The antipodal sphere is a Hausdorff space. -/
instance : T2Space (AntipodalSphere n) :=
  inferInstanceAs (T2Space (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))

/-- The antipodal sphere is compact. -/
instance : CompactSpace (AntipodalSphere n) :=
  inferInstanceAs (CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))

/-- The charts of the antipodal sphere are those of the unit sphere. -/
instance : ChartedSpace (EuclideanSpace ℝ (Fin n)) (AntipodalSphere n) :=
  inferInstanceAs
    (ChartedSpace (EuclideanSpace ℝ (Fin n)) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))

/-- The antipodal sphere is a smooth manifold of dimension `n`. -/
instance : IsManifold (𝓡 n) ∞ (AntipodalSphere n) :=
  inferInstanceAs (IsManifold (𝓡 n) ∞ (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))

/-- The antipodal map. -/
def antipode (x : AntipodalSphere n) : AntipodalSphere n :=
  show sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 from
    -(show sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 from x)

/-- The antipodal map is an involution. -/
theorem antipode_antipode (x : AntipodalSphere n) : antipode n (antipode n x) = x :=
  neg_neg (show sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 from x)

/-- The antipodal map has no fixed point. -/
theorem antipode_ne (x : AntipodalSphere n) : antipode n x ≠ x := fun h =>
  ne_neg_of_mem_unit_sphere ℝ (show sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 from x) h.symm

/-- The antipodal map is smooth. -/
theorem contMDiff_antipode : ContMDiff (𝓡 n) (𝓡 n) ∞ (antipode n) :=
  haveI := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  contMDiff_neg_sphere (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)

/-- An element of `ZMod 2` is `0` or `1`. -/
theorem zmod_two_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

/-- The group with two elements acts on the sphere, its generator through the antipodal map. -/
instance : MulAction (Multiplicative (ZMod 2))ᵐᵒᵖ (AntipodalSphere n) where
  smul g x := if Multiplicative.toAdd g.unop = 0 then x else antipode n x
  one_smul x := if_pos rfl
  mul_smul g h x := by
    change (if Multiplicative.toAdd (g * h).unop = 0 then x else antipode n x) =
      if Multiplicative.toAdd g.unop = 0 then
        (if Multiplicative.toAdd h.unop = 0 then x else antipode n x)
      else antipode n (if Multiplicative.toAdd h.unop = 0 then x else antipode n x)
    rw [unop_mul, toAdd_mul]
    rcases zmod_two_cases (Multiplicative.toAdd g.unop) with ha | ha <;>
      rcases zmod_two_cases (Multiplicative.toAdd h.unop) with hb | hb <;>
      rw [ha, hb] <;> simp (config := { decide := true }) [antipode_antipode]

/-- A group element acts on the antipodal sphere by the identity when its exponent is `0` and by the
antipodal map otherwise. -/
theorem smul_def (g : (Multiplicative (ZMod 2))ᵐᵒᵖ) (x : AntipodalSphere n) :
    g • x = if Multiplicative.toAdd g.unop = 0 then x else antipode n x :=
  rfl

/-- The generator acts through the antipodal map. -/
theorem generator_smul (x : AntipodalSphere n) :
    op (Multiplicative.ofAdd (1 : ZMod 2)) • x = antipode n x :=
  if_neg (by decide)

/-- Every element of the group with two elements acts on the antipodal sphere by a smooth map. -/
theorem contMDiff_smul (g : (Multiplicative (ZMod 2))ᵐᵒᵖ) :
    ContMDiff (𝓡 n) (𝓡 n) ∞ fun x : AntipodalSphere n => g • x := by
  by_cases hg : Multiplicative.toAdd g.unop = 0
  · simp only [smul_def, if_pos hg]
    exact contMDiff_id
  · simp only [smul_def, if_neg hg]
    exact contMDiff_antipode n

/-- Every element of the group with two elements acts on the antipodal sphere by a continuous map.
-/
instance : ContinuousConstSMul (Multiplicative (ZMod 2))ᵐᵒᵖ (AntipodalSphere n) :=
  ⟨fun g => (contMDiff_smul n g).continuous⟩

/-- The action is free. -/
theorem eq_one_of_smul_eq (g : (Multiplicative (ZMod 2))ᵐᵒᵖ) (x : AntipodalSphere n)
    (h : g • x = x) : g = 1 := by
  apply unop_injective
  apply Multiplicative.toAdd.injective
  rw [smul_def] at h
  by_contra hg
  rw [if_neg (show ¬ Multiplicative.toAdd g.unop = 0 from hg)] at h
  exact antipode_ne n x h

/-- The action of the group with two elements on the antipodal sphere can be cancelled on both
sides: it is free. -/
instance : IsCancelSMul (Multiplicative (ZMod 2))ᵐᵒᵖ (AntipodalSphere n) where
  left_cancel' g x y h := by
    have := congrArg (fun z => g⁻¹ • z) h
    simpa using this
  right_cancel' g h x hgh := by
    have h1 : (h⁻¹ * g) • x = x := by rw [mul_smul, hgh, inv_smul_smul]
    exact inv_mul_eq_one.mp (eq_one_of_smul_eq n _ x h1) |>.symm ▸ rfl

/-- In positive dimension the sphere is connected. -/
instance : ConnectedSpace (AntipodalSphere (n + 1)) :=
  isConnected_iff_connectedSpace.mp (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n + 1 + 1)) _ zero_le_one)

end AntipodalSphere

end AntipodalSphere

end FiniteGauge
