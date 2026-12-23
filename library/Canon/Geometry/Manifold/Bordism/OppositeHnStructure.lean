/-
The opposite of an `Hₙ`-structure on a Riemannian manifold.
-/
import Canon.Geometry.Manifold.Bordism.HnStructure
import Canon.Lemmas.SymmetryType.ExtendedGroup

/-!
# The opposite of an `Hₙ`-structure

Let `ρ : G → O(n)` be a continuous homomorphism and let `(P, θ)` be a structure for it on a
Riemannian manifold `X` of dimension `n`: a principal `G`-bundle `P → X` with an isomorphism `θ`
from the bundle of orthonormal frames of `X` to the bundle `P ×_G O(n)`.  Following Freed and
Hopkins (Definition 4.1), a stage of the group three dimensions up gives a second structure on
`X`, the opposite one.

The stage is a group `G₃` with a homomorphism `ρ₃ : G₃ → O(n + 3)` whose image contains
`SO(n + 3)`, such that `G` is the preimage of `O(n)` under `ρ₃` and `ρ` is the restriction of
`ρ₃`; here `O(n)` sits in `O(n + 3)` as the matrices `diag(A, I₃)`.  Let `Ĝ` be the preimage
under `ρ₃` of the group of the matrices `diag(A, ε·I₃)` with `ε = ±1`.  It contains `G` as the
kernel of the sign `ε`, and for `n > 0` the sign `-1` occurs.  The bundle `P` extends to the
principal `Ĝ`-bundle `P ×_G Ĝ`, on which the sign is a function, and the points of sign `1` form
a copy of `P`.  The opposite structure has as its bundle the points of sign `-1`, on which `G`
acts through `Ĝ`, and as its isomorphism the one which sends the class of `([p, y], C)` to the
class of `(p, A·C)`, where `y` lies over `diag(A, -I₃)`.

## Main definitions

* `SymmetryType.IsThreeStage ρ ρ₃ i`: `ρ₃ : G₃ → O(n + 3)` with `i : G → G₃` is a stage of
  `ρ : G → O(n)` three dimensions up.
* `SymmetryType.extendedStageGroup ρ₃`: the group `Ĝ`.
* `SymmetryType.IsThreeStage.extendedIncl`: the inclusion of `G` in `Ĝ`.
* `SymmetryType.IsThreeStage.oppositeBundle`: the principal `G`-bundle of the points of sign `-1`
  of `P ×_G Ĝ`.
* `HnStructure.opposite`: the opposite structure.
-/

open Bundle MulOpposite Topology Matrix

noncomputable section

universe u v w

namespace SymmetryType

variable {n : ℕ} {G : Type v} [Group G] [TopologicalSpace G] {G₃ : Type w} [Group G₃]
  [TopologicalSpace G₃]

/-- The continuous homomorphism `ρ₃ : G₃ → O(n + 3)`, with the continuous homomorphism
`i : G → G₃`, is a **stage three dimensions up** of the continuous homomorphism `ρ : G → O(n)`:
the image of `ρ₃` contains `SO(n + 3)`, the homomorphism `i` is a topological embedding, `ρ₃`
restricted to `G` is `ρ` followed by the embedding `A ↦ diag(A, I₃)` of `O(n)` in `O(n + 3)`, and
`G` is the whole preimage of `O(n)`: for `g` in `G₃` and `A` in `O(n)` with `ρ₃(g) = diag(A, I₃)`
there is exactly one `h` in `G` with `i(h) = g` and `ρ(h) = A`. -/
def IsThreeStage (ρ : G →ₜ* orthogonalGroup (Fin n) ℝ)
    (ρ₃ : G₃ →ₜ* orthogonalGroup (Fin (n + 3)) ℝ) (i : G →ₜ* G₃) : Prop :=
  IsInducing i ∧ (∀ h, ρ₃ (i h) = signBlock n (1, ρ h)) ∧
    (∀ g A, ρ₃ g = signBlock n (1, A) → ∃! h, i h = g ∧ ρ h = A) ∧
      ∀ A ∈ specialOrthogonalGroup (Fin (n + 3)) ℝ,
        ∃ g, (ρ₃ g : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) = A

/-- The group `Ĝ` of a homomorphism `ρ₃ : G₃ → O(n + 3)`: the fibre product of `ρ₃` and of the
injective homomorphism `{±1} × O(n) → O(n + 3)`, `(ε, A) ↦ diag(A, ε·I₃)`.  It is the subgroup of
`G₃ × {±1} × O(n)` of the triples `(g, ε, A)` with `ρ₃(g) = diag(A, ε·I₃)`; the first projection
identifies it with the preimage under `ρ₃` of the group of the matrices `diag(A, ε·I₃)`. -/
def extendedStageGroup (ρ₃ : G₃ →ₜ* orthogonalGroup (Fin (n + 3)) ℝ) :
    Subgroup (G₃ × ℤˣ × orthogonalGroup (Fin n) ℝ) :=
  (ρ₃.toMonoidHom.comp (MonoidHom.fst _ _)).eqLocus ((signBlock n).comp (MonoidHom.snd _ _))

namespace IsThreeStage

variable {ρ : G →ₜ* orthogonalGroup (Fin n) ℝ} {ρ₃ : G₃ →ₜ* orthogonalGroup (Fin (n + 3)) ℝ}
  {i : G →ₜ* G₃} (hs : IsThreeStage ρ ρ₃ i)

include hs in
/-- The group `G` has the topology induced from `G₃`. -/
theorem isInducing : IsInducing i :=
  And.left hs

include hs in
/-- On `G` the homomorphism `ρ₃` is `ρ` followed by `A ↦ diag(A, I₃)`. -/
theorem hom_apply (h : G) : ρ₃ (i h) = signBlock n (1, ρ h) :=
  (And.right hs).1 h

include hs in
/-- The group `G` is the preimage of `O(n)` under `ρ₃`, and `ρ` is the restriction of `ρ₃`. -/
theorem existsUnique_eq (g : G₃) (A : orthogonalGroup (Fin n) ℝ)
    (h : ρ₃ g = signBlock n (1, A)) : ∃! h, i h = g ∧ ρ h = A :=
  (And.right hs).2.1 g A h

include hs in
/-- The image of `ρ₃` contains the special orthogonal group. -/
theorem specialOrthogonal_le (A : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ)
    (hA : A ∈ specialOrthogonalGroup (Fin (n + 3)) ℝ) :
    ∃ g, (ρ₃ g : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) = A :=
  (And.right hs).2.2 A hA

/-- The inclusion `j : G → Ĝ` of a stage, `h ↦ (h, 1, ρ(h))`. -/
def extendedIncl : G →ₜ* extendedStageGroup ρ₃ where
  toFun h := ⟨(i h, 1, ρ h), hs.hom_apply h⟩
  map_one' := Subtype.ext (by simp only [map_one]; rfl)
  map_mul' a b := Subtype.ext (by simp only [map_mul]; rfl)
  continuous_toFun := (i.continuous.prodMk (continuous_const.prodMk ρ.continuous)).subtype_mk _

/-- The inclusion of `G` in `Ĝ` is injective. -/
theorem extendedIncl_injective : Function.Injective hs.extendedIncl := fun a b hab ↦ by
  have h1 : i b = i a := (congrArg (fun y : extendedStageGroup ρ₃ ↦ y.1.1) hab).symm
  have h2 : ρ b = ρ a := (congrArg (fun y : extendedStageGroup ρ₃ ↦ y.1.2.2) hab).symm
  exact (hs.existsUnique_eq (i a) (ρ a) (hs.hom_apply a)).unique ⟨rfl, rfl⟩ ⟨h1, h2⟩

/-- The group `G` has the topology induced from `Ĝ`. -/
theorem isInducing_extendedIncl : IsInducing hs.extendedIncl :=
  .of_comp hs.extendedIncl.continuous (continuous_fst.comp continuous_subtype_val)
    hs.isInducing

/-- The image of `G` in `Ĝ` contains every element of sign `1`. -/
theorem exists_extendedIncl_eq (y : extendedStageGroup ρ₃) (hy : y.1.2.1 = 1) :
    ∃ h, hs.extendedIncl h = y := by
  obtain ⟨⟨g, ε, A⟩, hg⟩ := y
  obtain rfl : ε = 1 := hy
  obtain ⟨h, ⟨rfl, rfl⟩, -⟩ := hs.existsUnique_eq g A hg
  exact ⟨h, rfl⟩

include hs in
/-- In positive dimension the group `Ĝ` has an element of sign `-1`: for a reflection `A` of
`ℝⁿ` the matrix `diag(A, -I₃)` has determinant `1`, so it is in the image of `ρ₃`. -/
theorem exists_sign_eq_neg_one (hn : 0 < n) : ∃ γ : extendedStageGroup ρ₃, γ.1.2.1 = -1 := by
  obtain ⟨A, hA⟩ : ∃ A : orthogonalGroup (Fin n) ℝ, (A : Matrix (Fin n) (Fin n) ℝ).det = -1 := by
    refine ⟨⟨diagonal (Function.update (fun _ ↦ 1) ⟨0, hn⟩ (-1)), ?_⟩, ?_⟩
    · rw [mem_orthogonalGroup_iff, diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      by_cases h : i = ⟨0, hn⟩
      · rw [h]; simp
      · simp [Function.update_of_ne h]
    · rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
      simp
  obtain ⟨g, hg⟩ := hs.specialOrthogonal_le (signBlock n (-1, A))
    (mem_specialOrthogonalGroup_iff.2 ⟨(signBlock n (-1, A)).2, by
      rw [coe_signBlock, det_blockDiagThree, hA]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      norm_num⟩)
  exact ⟨⟨(g, -1, A), Subtype.ext hg⟩, rfl⟩

variable {B : Type*} [TopologicalSpace B]

/-- The sign of a point of the bundle `P ×_G Ĝ`: the class of `(p, y)` has the sign of `y`. -/
def extendSign (P : PrincipalBundle.{u} G B) : P.extendGroup hs.extendedIncl → ℤˣ :=
  Quot.lift (fun x : P.E × extendedStageGroup ρ₃ ↦ x.2.1.2.1)
    (by rintro _ _ ⟨h, rfl⟩; exact (one_mul _).symm)

/-- The points of sign `-1` of the bundle `P ×_G Ĝ`: the complement of the copy of `P` formed by
the points of sign `1`. -/
def OppositeSpace (P : PrincipalBundle.{u} G B) : Type (max u w) :=
  {z : P.extendGroup hs.extendedIncl // hs.extendSign P z = -1}

/-- The map from `P ×_G Ĝ` to `P ×_G O(n)` which sends the class of `(p, y)` to the class of
`(p, A)`, for `y` over `diag(A, ε·I₃)`. -/
def framesOfExtend (P : PrincipalBundle.{u} G B) :
    P.extendGroup hs.extendedIncl → P.extendGroup ρ :=
  Quot.lift
    (fun x : P.E × extendedStageGroup ρ₃ ↦ PrincipalBundle.extendGroup.mk ρ (x.1, x.2.1.2.2))
    (by rintro _ _ ⟨h, rfl⟩; exact Quot.sound ⟨h, rfl⟩)

/-- The map from `P ×_G Ĝ` to `P ×_G O(n)` is continuous. -/
theorem continuous_framesOfExtend (P : PrincipalBundle.{u} G B) :
    Continuous (hs.framesOfExtend P) :=
  continuous_quot_lift _ <| continuous_quot_mk.comp <|
    continuous_fst.prodMk <| continuous_snd.comp <| continuous_snd.comp <|
      continuous_subtype_val.comp continuous_snd

variable [IsTopologicalGroup G₃] {hs}

/-- The points of sign `-1` have the topology induced from `P ×_G Ĝ`. -/
instance OppositeSpace.instTopologicalSpace (P : PrincipalBundle.{u} G B) :
    TopologicalSpace (hs.OppositeSpace P) :=
  inferInstanceAs (TopologicalSpace {z : P.extendGroup hs.extendedIncl // hs.extendSign P z = -1})

/-- The group `G` acts on the right on the points of sign `-1` of `P ×_G Ĝ`, through its
inclusion in `Ĝ`: `h` sends the class of `(p, y)` to the class of `(p, y * j(h))`. -/
instance OppositeSpace.instMulAction (P : PrincipalBundle.{u} G B) :
    MulAction Gᵐᵒᵖ (hs.OppositeSpace P) where
  smul h z := ⟨op (hs.extendedIncl h.unop) • z.1, by
    obtain ⟨⟨x⟩, hx⟩ := z; exact (mul_one _).trans hx⟩
  one_smul z := Subtype.ext <| by
    show op (hs.extendedIncl (1 : Gᵐᵒᵖ).unop) • z.1 = z.1
    rw [unop_one, map_one, op_one, one_smul]
  mul_smul a b z := Subtype.ext <| by
    show op (hs.extendedIncl (a * b).unop) • z.1 =
      op (hs.extendedIncl a.unop) • op (hs.extendedIncl b.unop) • z.1
    rw [unop_mul, map_mul, op_mul, mul_smul]

/-- The action of `G` on the points of sign `-1` is continuous. -/
instance OppositeSpace.instContinuousSMul (P : PrincipalBundle.{u} G B) :
    ContinuousSMul Gᵐᵒᵖ (hs.OppositeSpace P) :=
  ⟨continuous_induced_rng.2 <| continuous_smul.comp <|
    (continuous_op.comp
      (hs.extendedIncl.continuous.comp (continuous_unop.comp continuous_fst))).prodMk
      (continuous_subtype_val.comp continuous_snd)⟩

variable (hs)

/-- The points of sign `-1` of `P ×_G Ĝ` form a locally trivial principal `G`-bundle: over the
base set of a trivialization of `P`, right multiplication by an element of sign `-1` of `Ĝ`
identifies them with the points of sign `1`, which form a copy of `P`. -/
theorem exists_oppositeTrivialization (hn : 0 < n) (P : PrincipalBundle.{u} G B) (b : B) :
    ∃ e : Trivialization G (fun z : hs.OppositeSpace P ↦ PrincipalBundle.extendGroup.proj z.1),
      b ∈ e.baseSet ∧ ∀ z ∈ e.source, ∀ g : G, (e (op g • z)).2 = (e z).2 * g := by
  classical
  obtain ⟨γ, hγ⟩ := hs.exists_sign_eq_neg_one hn
  obtain ⟨e, hb, he⟩ := P.exists_trivialization b
  let J := hs.extendedIncl
  let T := PrincipalBundle.extendGroup.trivialization (ρ := J) e he
  have hT : ∀ q y, T.toPartialEquiv.symm (q, y) =
      PrincipalBundle.extendGroup.mk J (e.toPartialEquiv.symm (q, 1), y) := fun _ _ ↦ rfl
  have hind : IsInducing J := hs.isInducing_extendedIncl
  have hinj : Function.Injective J := hs.extendedIncl_injective
  have hJ : ∀ y : extendedStageGroup ρ₃, y.1.2.1 = 1 → J (Function.invFun J y) = y := fun y hy ↦
    Function.invFun_eq (hs.exists_extendedIncl_eq y hy)
  have hsign : ∀ z : hs.OppositeSpace P, z.1 ∈ T.source → (T z.1).2.1.2.1 = -1 := fun z hz ↦ by
    have h := z.2
    rw [← T.symm_apply_mk_proj hz] at h
    exact h
  let g : extendedStageGroup ρ₃ → G := fun y ↦ Function.invFun J (γ⁻¹ * y)
  have hgJ : ∀ y : extendedStageGroup ρ₃, y.1.2.1 = -1 → J (g y) = γ⁻¹ * y :=
    fun y hy ↦ hJ _ (by
      show γ.1.2.1⁻¹ * y.1.2.1 = 1
      rw [hγ, hy]; rfl)
  have hg : ContinuousOn g {y | y.1.2.1 = -1} :=
    hind.continuousOn_iff.2 <| (continuous_const_mul γ⁻¹).continuousOn.congr
      fun y hy ↦ hgJ y hy
  have hTc : ContinuousOn (fun z : hs.OppositeSpace P ↦ T z.1)
      (Subtype.val ⁻¹' T.source) :=
    T.toOpenPartialHomeomorph.continuousOn.comp continuous_subtype_val.continuousOn
      fun _ hz ↦ hz
  refine ⟨{ toFun := fun z ↦ ((T z.1).1, g (T z.1).2)
            invFun := fun q ↦ ⟨T.toPartialEquiv.symm (q.1, γ * J q.2), by
              rw [hT]; exact (mul_one _).trans hγ⟩
            source := Subtype.val ⁻¹' T.source
            target := T.baseSet ×ˢ Set.univ
            map_source' := fun z hz ↦ ⟨by rw [T.coe_fst hz]; exact T.mem_source.1 hz, trivial⟩
            map_target' := fun q hq ↦ T.map_target (T.mem_target.2 hq.1)
            left_inv' := fun z hz ↦ Subtype.ext <| by
              show T.toPartialEquiv.symm ((T z.1).1, γ * J (g (T z.1).2)) = z.1
              rw [hgJ _ (hsign z hz), mul_inv_cancel_left]
              exact T.toOpenPartialHomeomorph.left_inv (show z.1 ∈ T.source from hz)
            right_inv' := fun q hq ↦ by
              show ((T (T.toPartialEquiv.symm (q.1, γ * J q.2))).1,
                g (T (T.toPartialEquiv.symm (q.1, γ * J q.2))).2) = q
              rw [show T (T.toPartialEquiv.symm (q.1, γ * J q.2)) = (q.1, γ * J q.2) from
                T.apply_symm_apply' hq.1]
              exact Prod.ext rfl <|
                (congrArg (Function.invFun J) (inv_mul_cancel_left γ _)).trans
                  (Function.leftInverse_invFun hinj q.2)
            open_source := T.open_source.preimage continuous_subtype_val
            open_target := T.open_baseSet.prod isOpen_univ
            continuousOn_toFun := (continuous_fst.comp_continuousOn hTc).prodMk <|
              hg.comp (continuous_snd.comp_continuousOn hTc) fun z hz ↦ hsign z hz
            continuousOn_invFun := IsInducing.subtypeVal.continuousOn_iff.2 <|
              T.toOpenPartialHomeomorph.continuousOn_symm.comp (continuous_fst.prodMk
                (continuous_const.mul (J.continuous.comp continuous_snd))).continuousOn
                fun q hq ↦ T.mem_target.2 hq.1
            baseSet := T.baseSet
            open_baseSet := T.open_baseSet
            source_eq := by rw [T.source_eq]; rfl
            target_eq := rfl
            proj_toFun := fun z hz ↦ T.coe_fst hz }, hb, fun z hz h ↦ ?_⟩
  have key : T (op (J h) • z.1) =
      (PrincipalBundle.extendGroup.proj z.1, (T z.1).2 * J h) := by
    rw [show op (J h) • z.1 = T.toPartialEquiv.symm
        (PrincipalBundle.extendGroup.proj z.1, (T z.1).2 * J h) by
      conv_lhs => rw [← T.symm_apply_mk_proj hz]
      rfl]
    exact T.apply_symm_apply' (T.mem_source.1 hz)
  show g (T (op (J h) • z.1)).2 = g (T z.1).2 * h
  rw [key]
  show Function.invFun J (γ⁻¹ * ((T z.1).2 * J h)) = g (T z.1).2 * h
  rw [← mul_assoc, ← hgJ _ (hsign z hz), ← map_mul]
  exact Function.leftInverse_invFun hinj _

/-- The principal `G`-bundle `P′` over the base of `P` formed by the points of sign `-1` of
`P ×_G Ĝ`, the complement of `P` in this bundle, on which `G` acts through its inclusion in `Ĝ`.
The dimension is positive, so that `Ĝ` has elements of sign `-1`. -/
def oppositeBundle (hn : 0 < n) (P : PrincipalBundle.{u} G B) : PrincipalBundle.{max u w} G B where
  E := hs.OppositeSpace P
  proj z := PrincipalBundle.extendGroup.proj z.1
  proj_smul _ z := by obtain ⟨⟨x⟩, _⟩ := z; rfl
  exists_trivialization := hs.exists_oppositeTrivialization hn P

/-- The map from `P′ ×_G O(n)` to `P ×_G O(n)` which sends the class of `([p, y], C)`, for `y` in
`Ĝ` over `diag(A, -I₃)`, to the class of `(p, A * C)`. -/
def oppositeFrameMap (hn : 0 < n) (P : PrincipalBundle.{u} G B) :
    (hs.oppositeBundle hn P).extendGroup ρ → P.extendGroup ρ :=
  Quot.lift (fun w : hs.OppositeSpace P × orthogonalGroup (Fin n) ℝ ↦
    (hs.framesOfExtend P w.1.1).smul w.2) (by
      rintro ⟨⟨⟨x⟩, hx⟩, C⟩ _ ⟨k, rfl⟩
      show PrincipalBundle.extendGroup.mk ρ (x.1, x.2.1.2.2 * C) =
        PrincipalBundle.extendGroup.mk ρ (x.1, x.2.1.2.2 * ρ k⁻¹ * (ρ k * C))
      rw [map_inv, mul_assoc, inv_mul_cancel_left])

/-- The map from `P′ ×_G O(n)` to `P ×_G O(n)` is continuous. -/
theorem continuous_oppositeFrameMap (hn : 0 < n) (P : PrincipalBundle.{u} G B) :
    Continuous (hs.oppositeFrameMap hn P) :=
  continuous_quot_lift _ <| continuous_smul.comp <|
    (continuous_op.comp continuous_snd).prodMk <| (hs.continuous_framesOfExtend P).comp <|
      continuous_subtype_val.comp continuous_fst

/-- The map from `P′ ×_G O(n)` to `P ×_G O(n)` is bijective, with a continuous inverse: for `γ`
in `Ĝ` over `diag(σ, -I₃)`, the inverse sends the class of `(p, C)` to the class of
`([p, γ], σ⁻¹ * C)`. -/
theorem exists_rightInverse_oppositeFrameMap (hn : 0 < n) (P : PrincipalBundle.{u} G B) :
    Function.Bijective (hs.oppositeFrameMap hn P) ∧
      ∃ L : P.extendGroup ρ → (hs.oppositeBundle hn P).extendGroup ρ,
        Continuous L ∧ Function.RightInverse L (hs.oppositeFrameMap hn P) := by
  obtain ⟨γ, hγ⟩ := hs.exists_sign_eq_neg_one hn
  let J := hs.extendedIncl
  let P' := hs.oppositeBundle hn P
  let Ψ := hs.oppositeFrameMap hn P
  have hJ : ∀ y : extendedStageGroup ρ₃, y.1.2.1 = 1 → J (Function.invFun J y) = y := fun y hy ↦
    Function.invFun_eq (hs.exists_extendedIncl_eq y hy)
  let σ := γ.1.2.2
  have hsγ : ∀ y : extendedStageGroup ρ₃, y.1.2.1 = -1 →
      J (Function.invFun J (γ⁻¹ * y)) = γ⁻¹ * y := fun y hy ↦ hJ _ (by
    show γ.1.2.1⁻¹ * y.1.2.1 = 1
    rw [hγ, hy]; rfl)
  have hM : ∀ (z : P'.E) (k : G) D, PrincipalBundle.extendGroup.mk ρ (op k • z, D) =
      PrincipalBundle.extendGroup.mk ρ (z, ρ k * D) := fun z k D ↦ (Quot.sound ⟨k⁻¹, Prod.ext
    (by rw [inv_inv]) (by
      show D = ρ k⁻¹ * (ρ k * D)
      rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul])⟩).symm
  have hMJ : ∀ (p : P.E) (h : G) y, PrincipalBundle.extendGroup.mk J (op h • p, y) =
      PrincipalBundle.extendGroup.mk J (p, J h * y) := fun p h y ↦ (Quot.sound ⟨h⁻¹, Prod.ext
    (by rw [inv_inv]) (by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul])⟩).symm
  let L : P.extendGroup ρ → P'.extendGroup ρ := Quot.lift
    (fun y ↦ PrincipalBundle.extendGroup.mk (P := P') ρ
      (⟨PrincipalBundle.extendGroup.mk J (y.1, γ), hγ⟩, σ⁻¹ * y.2)) (by
      rintro ⟨p, C⟩ _ ⟨h, rfl⟩
      obtain ⟨k, hk⟩ : ∃ k, J k = γ⁻¹ * (J h⁻¹ * γ) := ⟨_, hsγ (J h⁻¹ * γ) (by
        show (J h⁻¹).1.2.1 * γ.1.2.1 = -1
        rw [hγ]; exact one_mul _)⟩
      have e1 : @id P'.E ⟨PrincipalBundle.extendGroup.mk J (op h⁻¹ • p, γ), hγ⟩ =
          op k • @id P'.E ⟨PrincipalBundle.extendGroup.mk J (p, γ), hγ⟩ := Subtype.ext <| by
        show PrincipalBundle.extendGroup.mk J (op h⁻¹ • p, γ) =
          PrincipalBundle.extendGroup.mk J (p, γ * J k)
        rw [hMJ, hk, mul_inv_cancel_left]
      refine Eq.trans ?_ ((congrArg (fun z ↦ PrincipalBundle.extendGroup.mk (P := P') ρ
        (z, σ⁻¹ * (ρ h * C))) e1).trans (hM _ _ _)).symm
      refine congrArg (fun D ↦ PrincipalBundle.extendGroup.mk (P := P') ρ
        (⟨PrincipalBundle.extendGroup.mk J (p, γ), hγ⟩, D)) ?_
      rw [show ρ k = σ⁻¹ * (ρ h⁻¹ * σ) from
        congrArg (fun y : extendedStageGroup ρ₃ ↦ y.1.2.2) hk, map_inv]
      simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left])
  have h1 : Continuous fun p : P.E ↦
      @id P'.E ⟨PrincipalBundle.extendGroup.mk J (p, γ), hγ⟩ :=
    continuous_induced_rng.2 (continuous_quot_mk.comp (continuous_id.prodMk continuous_const))
  have hL : Continuous L := continuous_quot_lift _ <| continuous_quot_mk.comp <|
    (h1.comp continuous_fst).prodMk (continuous_const.mul continuous_snd)
  have ΨL : Function.RightInverse L Ψ := by
    rintro ⟨⟨p, C⟩⟩
    exact congrArg (PrincipalBundle.extendGroup.mk ρ) (Prod.ext rfl (mul_inv_cancel_left σ C))
  have LΨ : Function.LeftInverse L Ψ := by
    rintro ⟨⟨⟨⟨x⟩, hx⟩, C⟩⟩
    obtain ⟨k, hk⟩ : ∃ k, J k = γ⁻¹ * x.2 := ⟨_, hsγ x.2 hx⟩
    have e1 : @id P'.E ⟨Quot.mk _ x, hx⟩ =
        op k • @id P'.E ⟨PrincipalBundle.extendGroup.mk J (x.1, γ), hγ⟩ := Subtype.ext <| by
      show Quot.mk _ x = PrincipalBundle.extendGroup.mk J (x.1, γ * J k)
      rw [hk, mul_inv_cancel_left]; rfl
    refine Eq.trans ?_ ((congrArg (fun z ↦ PrincipalBundle.extendGroup.mk (P := P') ρ (z, C))
      e1).trans (hM _ _ _)).symm
    refine congrArg (fun D ↦ PrincipalBundle.extendGroup.mk (P := P') ρ
      (⟨PrincipalBundle.extendGroup.mk J (x.1, γ), hγ⟩, D)) ?_
    rw [show ρ k = σ⁻¹ * x.2.1.2.2 from
      congrArg (fun y : extendedStageGroup ρ₃ ↦ y.1.2.2) hk]
    exact (mul_assoc _ _ _).symm
  exact ⟨⟨LΨ.injective, ΨL.surjective⟩, L, hL, ΨL⟩

/-- The homeomorphism from `P′ ×_G O(n)` to `P ×_G O(n)` which sends the class of
`([p, y], C)`, for `y` in `Ĝ` over `diag(A, -I₃)`, to the class of `(p, A * C)`. -/
def oppositeFrameHomeomorph (hn : 0 < n) (P : PrincipalBundle.{u} G B) :
    (hs.oppositeBundle hn P).extendGroup ρ ≃ₜ P.extendGroup ρ where
  toEquiv := Equiv.ofBijective (hs.oppositeFrameMap hn P)
    (hs.exists_rightInverse_oppositeFrameMap hn P).1
  continuous_toFun := hs.continuous_oppositeFrameMap hn P
  continuous_invFun := by
    obtain ⟨L, hL, hLΨ⟩ := (hs.exists_rightInverse_oppositeFrameMap hn P).2
    refine hL.congr fun y ↦ ?_
    exact ((Equiv.ofBijective (hs.oppositeFrameMap hn P)
      (hs.exists_rightInverse_oppositeFrameMap hn P).1).symm_apply_eq.2 (hLΨ y).symm).symm

/-- The map from `P′ ×_G O(n)` to `P ×_G O(n)` lies over the identity of the base. -/
theorem proj_oppositeFrameMap (hn : 0 < n) (P : PrincipalBundle.{u} G B)
    (w : (hs.oppositeBundle hn P).extendGroup ρ) :
    PrincipalBundle.extendGroup.proj (hs.oppositeFrameMap hn P w) =
      PrincipalBundle.extendGroup.proj w := by
  obtain ⟨⟨⟨⟨x⟩, _⟩, C⟩⟩ := w; rfl

/-- The map from `P′ ×_G O(n)` to `P ×_G O(n)` commutes with the right actions of `O(n)`. -/
theorem oppositeFrameMap_smul (hn : 0 < n) (P : PrincipalBundle.{u} G B)
    (w : (hs.oppositeBundle hn P).extendGroup ρ) (A : orthogonalGroup (Fin n) ℝ) :
    hs.oppositeFrameMap hn P (w.smul A) = (hs.oppositeFrameMap hn P w).smul A := by
  obtain ⟨⟨⟨⟨x⟩, _⟩, C⟩⟩ := w
  exact congrArg (PrincipalBundle.extendGroup.mk ρ) (Prod.ext rfl (mul_assoc _ _ _).symm)

end IsThreeStage

end SymmetryType

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {X : Type*} [TopologicalSpace X]
  [ChartedSpace H X] [RiemannianBundle (fun x : X ↦ TangentSpace I x)] [IsManifold I 1 X]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun x : X ↦ TangentSpace I x)]
  {G : Type v} [Group G] [TopologicalSpace G] {ρ : G →ₜ* orthogonalGroup (Fin n) ℝ}
  {G₃ : Type w} [Group G₃] [TopologicalSpace G₃] [IsTopologicalGroup G₃]
  {ρ₃ : G₃ →ₜ* orthogonalGroup (Fin (n + 3)) ℝ} {i : G →ₜ* G₃}

/-- The **opposite** of a structure `(P, θ)` for `ρ : G → O(n)` on a Riemannian manifold `X` of
dimension `n > 0`, with respect to a stage `ρ₃ : G₃ → O(n + 3)`, `i : G → G₃` of `ρ` three
dimensions up (`SymmetryType.IsThreeStage`).  Let `Ĝ` be the group of the elements of `G₃` over
the matrices `diag(A, ε·I₃)`, `ε = ±1`, with its sign `ε` and its homomorphism `(ε, A)` to
`{±1} × O(n)`; the group `G` is the kernel of the sign.  The opposite structure `(P′, θ′)`
consists of

* the principal `G`-bundle `P′`: the points of sign `-1` of the principal `Ĝ`-bundle `P ×_G Ĝ`,
  that is the complement of `P`, with `G` acting through `Ĝ`;
* the isomorphism `θ′` from the bundle of orthonormal frames of `X` to `P′ ×_G O(n)`: the frame
  which `θ` sends to the class of `(p, A * C)` goes to the class of `([p, y], C)`, for `y` in `Ĝ`
  over `diag(A, -I₃)`.

In other words `θ′` is the restriction to the sign `-1` of the isomorphism
`{±1} × BO(X) → (P ×_G Ĝ) ×_Ĝ ({±1} × O(n))` which extends `θ`.  When `ρ₃` has its image in
`SO(n + 3)` the matrices `A` above have determinant `-1`, and the frames of `P′` are the frames
of `P` with the other orientation.

The total space of `P′` lies in the universe of `P` and `G₃`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.26
See more: freed-hopkins-reflection-positivity-invertible-phases p.26
Convention: the groups need not be compact Lie groups; the stage is a group `G₃` with `ρ₃` and an embedding `i` of `G` onto the preimage of `O(n)`, embedded in `O(n + 3)` as `A ↦ diag(A, I₃)`; `Ĝ` is the fibre product of `ρ₃` and `(ε, A) ↦ diag(A, ε·I₃)`, with `{±1} = ℤˣ`. -/
def HnStructure.opposite (hs : SymmetryType.IsThreeStage ρ ρ₃ i) (hn : 0 < n)
    (str : HnStructure.{u} I X ρ) : HnStructure.{max u w} I X ρ where
  bundle := hs.oppositeBundle hn str.bundle
  θ := str.θ.trans (hs.oppositeFrameHomeomorph hn str.bundle).symm
  proj_θ b := (hs.proj_oppositeFrameMap hn str.bundle _).symm.trans <|
    (congrArg PrincipalBundle.extendGroup.proj
      ((hs.oppositeFrameHomeomorph hn str.bundle).apply_symm_apply (str.θ b))).trans
        (str.proj_θ b)
  θ_smul b A := by
    show (hs.oppositeFrameHomeomorph hn str.bundle).symm (str.θ (b.smul A)) =
      PrincipalBundle.extendGroup.smul
        ((hs.oppositeFrameHomeomorph hn str.bundle).symm (str.θ b)) A
    rw [str.θ_smul, Homeomorph.symm_apply_eq]
    show _ = hs.oppositeFrameMap hn str.bundle _
    rw [hs.oppositeFrameMap_smul]
    exact congrArg (PrincipalBundle.extendGroup.smul · A)
      ((hs.oppositeFrameHomeomorph hn str.bundle).apply_symm_apply (str.θ b)).symm
