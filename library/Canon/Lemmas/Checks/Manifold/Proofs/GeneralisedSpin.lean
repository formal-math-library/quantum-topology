/-
Generalised spin structures as cohomology classes of the bundle of oriented orthonormal frames.
-/
import Canon.Bridge.Proofs.Spin.PlaneRotation
import Canon.Lemmas.FundamentalGroup.RepresentsLoopHomotopic
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.RotationClass
import Canon.Lemmas.Links3.Manifold.FrameLoops
import Canon.Lemmas.FurtherNotions.SpinReduction.FrameAction
import Canon.Lemmas.FurtherNotions.SpinReduction.Frames
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Manifold.GeneralisedSpinStructure
import Canon.Published3.Manifold.SpinCohomology

/-!
# Generalised spin structures as cohomology classes

For an abelian group `K` and an element `v` of `K` with `2 v = 0`, a `(K, v)`-generalised spin
structure on an oriented manifold of dimension `n ≥ 3` is a class in the first cohomology, with
coefficients in `K`, of the bundle of oriented orthonormal frames, a principal bundle for the
special orthogonal group `SO(n)`, whose restriction to the fibre is the class of `v` under the
isomorphism of `H¹(SO(n); K)` with the 2-torsion of `K`.  This file proves that isomorphism, and
that these classes are the homomorphisms of `Manifold.GeneralisedSpinStructure`.

## Main definitions

* `Checks.GeneralisedSpin.turnValue`: the isomorphism of `H¹(SO(n); K)` with the 2-torsion of `K`,
  the value on a loop that turns a coordinate plane once around.
* `Checks.GeneralisedSpin.fibreInclusion`: the inclusion of `SO(n)` in the frame bundle as a fibre.

## Main result

* `Checks.GeneralisedSpin.exists_equiv_frameBundleClass`: the generalised spin structures of a
  connected manifold are the classes with the given restriction to the fibres.
-/

open AlgebraicTopology Bundle FundamentalGroup Manifold Matrix Module FurtherNotions.SpinReduction
open scoped ContDiff Manifold

noncomputable section

universe u

namespace Checks.GeneralisedSpin

/-- The pull-back by a map `f` of the cohomology class of a homomorphism has on a loop `ℓ` the
value of the homomorphism on the loop `f ∘ ℓ`. -/
theorem evalLoop_map_equivHom_symm {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace Y] {K : Type*} [AddCommGroup K] {y₀ : Y} (f : C(X, Y))
    (ψ : Additive (FundamentalGroup Y y₀) →+ K) (ℓ : C(Circle, X)) {g : FundamentalGroup Y y₀}
    (hg : RepresentsLoop g (f.comp ℓ)) :
    singularCohomologyB.evalLoop ℤ K (circleLoop ℓ) (singularCohomologyB.map ℤ K 1 f
      ((singularCohomologyOneEquivHom ℤ Y K y₀).symm ψ)) = ψ (.ofMul g) := by
  have h := singularCohomologyB.evalLoop_circleLoop (R := ℤ) ψ hg
  rw [singularCohomologyB.evalLoop_map]
  exact h

section Rotations

variable {n : ℕ} (hn : 3 ≤ n)

/-- The rotations of a coordinate plane are special orthogonal. -/
theorem planeRotation_mem {i j : Fin n} (h : i ≠ j) (z : Circle) :
    planeRotation i j (z : ℂ) ∈ specialOrthogonalGroup (Fin n) ℝ := by
  obtain ⟨δ, hδ⟩ := exists_path_planeRotation i j h
  obtain ⟨t, rfl⟩ := exists_unitInterval_exp_eq z
  rw [← hδ]
  exact (rotation n (δ t)).2

/-- The loop in the special orthogonal group that turns the coordinate plane of `i` and `j` once
around. -/
def turnLoop (i j : Fin n) (h : i ≠ j) : C(Circle, specialOrthogonalGroup (Fin n) ℝ) where
  toFun z := ⟨planeRotation i j (z : ℂ), planeRotation_mem h z⟩
  continuous_toFun := (continuous_planeRotation i j).subtype_mk _

include hn in
/-- In dimension at least three all turns of coordinate planes have one class. -/
theorem rotationClass_eq {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) :
    rotationClass i j hij = rotationClass k l hkl := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  obtain ⟨g, hg, h⟩ := exists_detPos_planeRotation_mul hn hij
  obtain ⟨g', hg', h'⟩ := exists_detPos_planeRotation_mul hn hkl
  exact (HandleCalculus.Wall.rotationClass_eq_of_conj hij h01 hg h).trans
    (HandleCalculus.Wall.rotationClass_eq_of_conj hkl h01 hg' h').symm

/-- The class of a turn of a coordinate plane represents the loop of its rotations. -/
theorem representsLoop_rotationClass {i j : Fin n} (hij : i ≠ j) :
    RepresentsLoop (rotationClass i j hij) (Matrix.rotationLoop i j hij) :=
  representsLoop_cast_circleLoop _ (rotationLoop_one i j hij).symm

variable (n) in
/-- The matrices of positive determinant are path-connected. -/
theorem pathConnectedSpace_detPos : PathConnectedSpace ↥(DetPos (Fin n)) :=
  isPathConnected_iff_pathConnectedSpace.1 isPathConnected_detPos

attribute [local instance] pathConnectedSpace_detPos

variable (n) in
/-- The special orthogonal group is path-connected. -/
theorem pathConnectedSpace_specialOrthogonalGroup :
    PathConnectedSpace (specialOrthogonalGroup (Fin n) ℝ) :=
  (Function.RightInverse.surjective (g := toDetPos n)
    orthogonalize_toDetPos).pathConnectedSpace (map_continuous (orthogonalize n))

attribute [local instance] pathConnectedSpace_specialOrthogonalGroup

include hn in
/-- In dimension at least three all turns of coordinate planes are freely homotopic. -/
theorem homotopic_matrixRotationLoop {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) :
    (Matrix.rotationLoop i j hij).Homotopic (Matrix.rotationLoop k l hkl) :=
  (representsLoop_rotationClass hij).homotopic
    (rotationClass_eq hn hij hkl ▸ representsLoop_rotationClass hkl)

variable {K : Type*} [AddCommGroup K]

/-- A class of the special orthogonal group is the restriction of one of the matrices of positive
determinant. -/
theorem map_toDetPos_map_orthogonalize
    (w : singularCohomologyB ℤ (specialOrthogonalGroup (Fin n) ℝ) K 1) :
    singularCohomologyB.map ℤ K 1 (toDetPos n)
      (singularCohomologyB.map ℤ K 1 (orthogonalize n) w) = w := by
  have h : (orthogonalize n).comp (toDetPos n) = ContinuousMap.id _ :=
    ContinuousMap.ext orthogonalize_toDetPos
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp ℤ K, h, singularCohomologyB.map_id]
  rfl

/-- The value of a class of the special orthogonal group on a turn of a coordinate plane. -/
theorem evalLoop_turnLoop {i j : Fin n} (hij : i ≠ j)
    (w : singularCohomologyB ℤ (specialOrthogonalGroup (Fin n) ℝ) K 1) :
    singularCohomologyB.evalLoop ℤ K (circleLoop (turnLoop i j hij)) w =
      singularCohomologyOneEquivHom ℤ ↥(DetPos (Fin n)) K 1
        (singularCohomologyB.map ℤ K 1 (orthogonalize n) w)
          (.ofMul (rotationClass i j hij)) := by
  set u := singularCohomologyB.map ℤ K 1 (orthogonalize n) w with hu
  rw [← map_toDetPos_map_orthogonalize w, ← hu, singularCohomologyB.evalLoop_map]
  refine Eq.trans ?_ (singularCohomologyB.evalLoop_circleLoop (R := ℤ)
    (singularCohomologyOneEquivHom ℤ ↥(DetPos (Fin n)) K 1 u) (representsLoop_rotationClass hij))
  rw [LinearEquiv.symm_apply_apply]
  rfl

include hn in
/-- In dimension at least three the turn of a coordinate plane, run through twice, is
contractible. -/
theorem rotationClass_mul_self {i j : Fin n} (hij : i ≠ j) :
    rotationClass i j hij * rotationClass i j hij = 1 :=
  mul_eq_one_iff_eq_inv.2 ((rotationClass_eq hn hij hij.symm).trans
    (HandleCalculus.Wall.rotationClass_swap hij))

include hn in
/-- The value of a class on a turn of a coordinate plane is annihilated by two. -/
theorem evalLoop_turnLoop_mem {i j : Fin n} (hij : i ≠ j)
    (w : singularCohomologyB ℤ (specialOrthogonalGroup (Fin n) ℝ) K 1) :
    singularCohomologyB.evalLoop ℤ K (circleLoop (turnLoop i j hij)) w ∈
      Submodule.torsionBy ℤ K 2 := by
  rw [Submodule.mem_torsionBy_iff, evalLoop_turnLoop, two_smul, ← map_add, ← ofMul_mul,
    rotationClass_mul_self hn, ofMul_one, map_zero]

include hn in
/-- A class with the value zero on a turn of a coordinate plane is zero. -/
theorem eq_zero_of_evalLoop_turnLoop {i j : Fin n} (hij : i ≠ j)
    {w : singularCohomologyB ℤ (specialOrthogonalGroup (Fin n) ℝ) K 1}
    (hw : singularCohomologyB.evalLoop ℤ K (circleLoop (turnLoop i j hij)) w = 0) : w = 0 := by
  rw [evalLoop_turnLoop] at hw
  rw [← map_toDetPos_map_orthogonalize w]
  set u := singularCohomologyB.map ℤ K 1 (orthogonalize n) w
  suffices h : singularCohomologyOneEquivHom ℤ ↥(DetPos (Fin n)) K 1 u = 0 by
    rw [(LinearEquiv.map_eq_zero_iff _).1 h, map_zero]
  refine AddMonoidHom.toMultiplicativeRight.injective
    (MonoidHom.eq_of_eqOn_dense (DetPos.closure_rotationClass n) ?_)
  rintro _ ⟨q, rfl⟩
  refine Eq.trans ?_ hw
  exact congrArg (singularCohomologyOneEquivHom ℤ ↥(DetPos (Fin n)) K 1 u)
    (rotationClass_eq hn q.2 hij)

/-- Every element annihilated by two is the value of a class on the turns of the coordinate
planes: the class tells whether a loop lifts to a loop in the spin group. -/
theorem exists_evalLoop_turnLoop_eq {v : K} (hv : v ∈ Submodule.torsionBy ℤ K 2) {i j : Fin n}
    (hij : i ≠ j) : ∃ w : singularCohomologyB ℤ (specialOrthogonalGroup (Fin n) ℝ) K 1,
      singularCohomologyB.evalLoop ℤ K (circleLoop (turnLoop i j hij)) w = v := by
  let f : ZMod 2 →+ K := ZMod.lift 2 ⟨zmultiplesHom K v, by simpa using hv⟩
  obtain ⟨δ, hδ⟩ := exists_path_planeRotation i j hij
  have h1 : (1 : specialOrthogonalGroup (Fin n) ℝ) = turnLoop i j hij 1 :=
    Subtype.ext (by simp [turnLoop, planeRotation_one])
  refine ⟨(singularCohomologyOneEquivHom ℤ _ K 1).symm ((f.comp
    Published3.signBit.toAddMonoidHom).comp (coverCharacter n).toAdditive), ?_⟩
  refine (singularCohomologyB.evalLoop_circleLoop _ (representsLoop_cast_circleLoop _ h1)).trans ?_
  have h2 := coverCharacter_eq (-1) δ ((circleLoop (turnLoop i j hij)).cast h1 h1) fun t =>
    Subtype.ext (hδ t).symm
  change f (Published3.signBit (.ofMul (coverCharacter n _))) = v
  rw [toMul_ofMul, h2]
  change f ((1 : ℤ) : ZMod 2) = v
  rw [ZMod.lift_coe]
  exact one_zsmul v

variable (K) in
/-- **The first cohomology of the special orthogonal group** in dimension at least three: a class
is determined by its value on a turn of the first two coordinates, which is any element `v` of the
coefficient group with `2 v = 0`. -/
def turnValue : singularCohomologyB ℤ (specialOrthogonalGroup (Fin n) ℝ) K 1 ≃ₗ[ℤ]
    Submodule.torsionBy ℤ K 2 :=
  LinearEquiv.ofBijective (LinearMap.codRestrict _ (singularCohomologyB.evalLoop ℤ K
    (circleLoop (turnLoop (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ (by simp))))
      (evalLoop_turnLoop_mem hn _)) ⟨(injective_iff_map_eq_zero _).2 fun w hw =>
        eq_zero_of_evalLoop_turnLoop hn _ (congrArg Subtype.val hw), fun v => by
          obtain ⟨w, hw⟩ := exists_evalLoop_turnLoop_eq v.2 _
          exact ⟨w, Subtype.ext hw⟩⟩

end Rotations

section Frames

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {o : Manifold.Orientation I M}

/-- The inclusion of the special orthogonal group in the bundle of oriented orthonormal frames as
the fibre through the frame `p`: the matrix `A` goes to the frame `p` turned by `A`. -/
def fibreInclusion (p : OrientedOrthonormalFrameBundle o) :
    C(specialOrthogonalGroup (Fin (finrank ℝ E)) ℝ, OrientedOrthonormalFrameBundle o) :=
  ⟨turn p, continuous_turn.comp (Continuous.prodMk_right p)⟩

variable [ConnectedSpace M]

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- In a connected manifold of dimension at least three all turns of planes of frames are freely
homotopic. -/
theorem homotopic_rotationLoop (hn : 3 ≤ finrank ℝ E) (p q : OrientedFrameBundle o)
    {i j k l : Fin (finrank ℝ E)} (hij : i ≠ j) (hkl : k ≠ l) :
    (OrientedFrameBundle.rotationLoop p i j hij).Homotopic
      (OrientedFrameBundle.rotationLoop q k l hkl) := by
  have h1 : ∀ (r : OrientedFrameBundle o) (a b : Fin (finrank ℝ E)) (h : a ≠ b),
      OrientedFrameBundle.rotationLoop r a b h =
        (OrientedFrameBundle.frameOfMatrix r).comp (Matrix.rotationLoop a b h) :=
    fun r a b h => ContinuousMap.ext fun z =>
      (OrientedFrameBundle.frameOfMatrix_rotationLoop r a b h z).symm
  obtain ⟨γ⟩ := OrientedFrameBundle.joined p q
  have h2 : (OrientedFrameBundle.rotationLoop p i j hij).Homotopic
      (OrientedFrameBundle.rotationLoop q i j hij) :=
    ⟨{ toFun := fun z => OrientedFrameBundle.rotateMap i j hij (γ z.1, z.2)
       continuous_toFun := by fun_prop
       map_zero_left := fun z => by simp
       map_one_left := fun z => by simp }⟩
  refine h2.trans ?_
  rw [h1, h1]
  exact (ContinuousMap.Homotopic.refl _).comp (homotopic_matrixRotationLoop hn hij hkl)

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {K : Type*} [AddCommGroup K]

/-- **Generalised spin structures as cohomology classes.**  Let `M` be a connected oriented
Riemannian manifold of dimension `n ≥ 3` and `v` an element of `K` with `2 v = 0`, which is a class
in `H¹(SO(n); K)` by the isomorphism `turnValue`.  The generalised spin structures of `M` for `v`,
defined as homomorphisms from the fundamental group of the bundle of all oriented frames, correspond
one to one to the classes `σ` in the first cohomology of the bundle of oriented orthonormal frames
whose restriction to every fibre is `v`.  The value of `σ` on a loop of orthonormal frames is the
value of the homomorphism on it. -/
theorem exists_equiv_frameBundleClass (hn : 3 ≤ finrank ℝ E) (p₀ : OrientedFrameBundle o)
    (v : Submodule.torsionBy ℤ K 2) :
    ∃ e : GeneralisedSpinStructure o p₀ (Multiplicative.ofAdd (v : K)) ≃
        {σ : singularCohomologyB ℤ (OrientedOrthonormalFrameBundle o) K 1 //
          ∀ p, singularCohomologyB.map ℤ K 1 (fibreInclusion p) σ = (turnValue hn K).symm v},
      ∀ ξ (ℓ : C(Circle, OrientedOrthonormalFrameBundle o))
        (g : FundamentalGroup (OrientedFrameBundle o) p₀),
        RepresentsLoop g ((orthonormalInclusion o).comp ℓ) →
          singularCohomologyB.evalLoop ℤ K (circleLoop ℓ) (e ξ).1 = (ξ.1 g).toAdd := by
  have : PathConnectedSpace (OrientedFrameBundle o) := ⟨⟨p₀⟩, OrientedFrameBundle.joined⟩
  let Φ : (FundamentalGroup (OrientedFrameBundle o) p₀ →* Multiplicative K) ≃
      singularCohomologyB ℤ (OrientedOrthonormalFrameBundle o) K 1 :=
    (MonoidHom.toAdditiveLeft.trans
      (singularCohomologyOneEquivHom ℤ (OrientedFrameBundle o) K p₀).symm.toEquiv).trans
      (singularCohomologyB.equivOfHomotopyEquiv ℤ K 1 (orthonormalHomotopyEquiv o)).toEquiv
  have hΦ : ∀ (ξ : FundamentalGroup (OrientedFrameBundle o) p₀ →* Multiplicative K)
      (ℓ : C(Circle, OrientedOrthonormalFrameBundle o))
      (g : FundamentalGroup (OrientedFrameBundle o) p₀),
      RepresentsLoop g ((orthonormalInclusion o).comp ℓ) →
        singularCohomologyB.evalLoop ℤ K (circleLoop ℓ) (Φ ξ) = (ξ g).toAdd := by
    intro ξ ℓ g hg
    exact evalLoop_map_equivHom_symm (orthonormalInclusion o) (MonoidHom.toAdditiveLeft ξ) ℓ hg
  have h01 : (⟨0, by omega⟩ : Fin (finrank ℝ E)) ≠ ⟨1, by omega⟩ := by simp
  have hiff : ∀ (ξ : FundamentalGroup (OrientedFrameBundle o) p₀ →* Multiplicative K)
      (p : OrientedOrthonormalFrameBundle o) (g : FundamentalGroup (OrientedFrameBundle o) p₀),
      RepresentsLoop g (OrientedFrameBundle.rotationLoop p.1 _ _ h01) →
        (singularCohomologyB.map ℤ K 1 (fibreInclusion p) (Φ ξ) = (turnValue hn K).symm v ↔
          ξ g = Multiplicative.ofAdd (v : K)) := by
    intro ξ p g hg
    have h1 : (orthonormalInclusion o).comp ((fibreInclusion p).comp (turnLoop _ _ h01)) =
        OrientedFrameBundle.rotationLoop p.1 _ _ h01 := ContinuousMap.ext fun z =>
      OrientedFrameBundle.frameOfMatrix_rotationLoop p.1 _ _ h01 z
    have h2 := hΦ ξ ((fibreInclusion p).comp (turnLoop _ _ h01)) g (h1 ▸ hg)
    have h3 : (turnValue hn K (singularCohomologyB.map ℤ K 1 (fibreInclusion p) (Φ ξ)) : K) =
        (ξ g).toAdd :=
      (singularCohomologyB.evalLoop_map (fibreInclusion p) _ _).trans h2
    rw [LinearEquiv.eq_symm_apply, Subtype.ext_iff, h3]
    exact Iff.rfl
  refine ⟨Φ.subtypeEquiv fun ξ => ⟨fun h p => ?_, fun h p i j hij g hg => ?_⟩, fun ξ => hΦ ξ.1⟩
  · obtain ⟨g, hg⟩ := exists_representsLoop p₀ (OrientedFrameBundle.rotationLoop p.1 _ _ h01)
    exact (hiff ξ p g hg).2 (h p.1 _ _ h01 g hg)
  · exact (hiff ξ (orthonormalFrame o p) g (hg.of_homotopic
      (homotopic_rotationLoop hn _ _ hij h01))).1 (h _)

end Frames

end Checks.GeneralisedSpin
