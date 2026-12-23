import Canon.CategoryTheory.Groupoid.CrossedModule
import Mathlib.Algebra.Module.PUnit
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Subgroup.Center

open CategoryTheory

namespace CrossedModuleSanity

/-- Letting `K` act on a one-point set gives `BK` as action
groupoid, that is, one object whose endomorphism group is isomorphic to `K`.
Checks qt-def-transformation-groupoid. -/
theorem actionCategory_punit_eq_BG (K : Type) [Group K] :
    Subsingleton (ActionCategory K PUnit) ∧ Nonempty
      (End (ActionCategory.objEquiv K PUnit PUnit.unit) ≃* K) := by
  refine ⟨⟨fun a b => ?_⟩, ⟨?_⟩⟩
  · exact (ActionCategory.back_coe a).symm.trans (ActionCategory.back_coe b)
  · exact {
      toFun := fun u => u.val
      invFun := fun k => ⟨k, rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }

/-- If `K` acts trivially on `S`, then
`p` and `q` are joined by a morphism only when they are equal, while each object still has
`K` as its vertex group. Hence `S//K` is `S × BK`, and not the discrete category on `S`.
Catalogue: qt-def-transformation-groupoid. -/
theorem actionCategory_trivial_action (K S : Type) [Group K] [MulAction K S]
    (fixed : ∀ (k : K) (s : S), k • s = s) (p q : S) :
    (Nonempty (ActionCategory.objEquiv K S p ⟶ ActionCategory.objEquiv K S q) ↔
      p = q) ∧ Nonempty (End (ActionCategory.objEquiv K S p) ≃* K) := by
  refine ⟨⟨?_, fun e => ?_⟩, ⟨?_⟩⟩
  · rintro ⟨u⟩
    have moved : u.val • p = q := u.property
    exact (fixed _ p).symm.trans moved
  · exact ⟨⟨1, show (1 : K) • p = q from (one_smul K p).trans e⟩⟩
  · exact {
      toFun := fun u => u.val
      invFun := fun k => ⟨k, fixed k p⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }

/-- Agreement: for a group `K` acting on `S`, EGNO's transformation groupoid
`T(K, S)` is Mathlib's `ActionCategory K S`. The clauses say, in order:
objects correspond to points of `S`; there is a morphism `p ⟶ q` labelled `k` precisely when
`k p = q`; the label determines the morphism, so that morphisms amount to triples `(k, p, q)`
with `q = k p`, having source `s(k, p) = p` and target `t(k, p) = k p`; labels multiply under
composition, `(k', q, r) ∘ (k, p, q) = (k' k, p, r)`; the unit is `u(p) = (1, p)`; and
inversion is `i(k, p) = (k⁻¹, k p)`.
Catalogue: qt-def-transformation-groupoid. -/
theorem actionCategory_mathlib_agreement (K S : Type) [Group K] [MulAction K S]
    (p q r : S) :
    (∀ a : ActionCategory K S, ∃! s : S, ActionCategory.objEquiv K S s = a) ∧
    (∀ k : K, Nonempty
      {u : ActionCategory.objEquiv K S p ⟶ ActionCategory.objEquiv K S q // u.val = k} ↔
        k • p = q) ∧
    (∀ u v : ActionCategory.objEquiv K S p ⟶ ActionCategory.objEquiv K S q,
      u.val = v.val → u = v) ∧
    (∀ (u : ActionCategory.objEquiv K S p ⟶ ActionCategory.objEquiv K S q)
      (v : ActionCategory.objEquiv K S q ⟶ ActionCategory.objEquiv K S r),
      (u ≫ v).val = v.val * u.val) ∧
    Subtype.val (𝟙 (ActionCategory.objEquiv K S p)) = 1 ∧
    ∀ u : ActionCategory.objEquiv K S p ⟶ ActionCategory.objEquiv K S q,
      (Groupoid.inv u).val = u.val⁻¹ := by
  refine ⟨fun a => (ActionCategory.objEquiv K S).bijective.existsUnique a,
    fun k => ⟨?_, fun e => ⟨⟨⟨k, e⟩, rfl⟩⟩⟩, fun _ _ e => Subtype.ext e,
    fun _ _ => rfl, rfl, fun u => ?_⟩
  · rintro ⟨⟨u, rfl⟩⟩
    exact u.property
  · have cancel : (Groupoid.inv u).val * u.val = 1 :=
      congrArg Subtype.val (Groupoid.comp_inv u)
    exact eq_inv_of_mul_eq_one_left cancel

/-- The basic example of a crossed module: a normal subgroup `M ⊴ K`, whose boundary is the
inclusion and on which `K` acts by conjugation. It detects conventions: conjugating on the
wrong side would break equivariance, and reversing the conjugation in the Peiffer identity
would break that identity.
Checks qt-def-crossed-module. -/
theorem exists_crossedModule_of_normal (K : Type) [Group K] (M : Subgroup K) [M.Normal] :
    ∃ Y : CrossedModule K M,
      Y.boundary = M.subtype ∧ Y.act = MulAut.conjNormal := by
  refine ⟨{ act := MulAut.conjNormal
            boundary := M.subtype
            boundary_act := fun k a => MulAut.conjNormal_apply k a
            peiffer := fun a b => ?_ }, rfl, rfl⟩
  apply Subtype.ext
  exact MulAut.conjNormal_apply (a : K) b

/-- Peiffer does not come for free. Over the trivial group, `S₃` is a pre-crossed module
with trivial action and boundary, yet it admits no crossed module structure, since the
Peiffer identity would make `S₃` commutative.
Checks qt-def-crossed-module. -/
theorem preCrossed_not_crossed_perm_three : Nonempty
      (PreCrossedModule PUnit (Equiv.Perm (Fin 3))) ∧ IsEmpty
      (CrossedModule PUnit (Equiv.Perm (Fin 3))) := by
  refine ⟨⟨{ act := 1, boundary := 1, boundary_act := fun _ _ => Subsingleton.elim _ _ }⟩,
    ⟨fun Y => ?_⟩⟩
  have key := Y.peiffer (Equiv.swap 0 1) (Equiv.swap 1 2)
  rw [Subsingleton.elim (Y.boundary _) 1, map_one, MulAut.one_apply] at key
  exact absurd key (by decide)

/-- The boundary of a crossed module has central kernel: an element `a` with `∂ a = 1`
commutes with all of `A`.
Checks qt-def-crossed-module. -/
theorem CrossedModule.ker_boundary_le_center {K A : Type} [Group K] [Group A]
    (Y : CrossedModule K A) :
    Y.boundary.ker ≤ Subgroup.center A := by
  intro a ha
  refine Subgroup.mem_center_iff.mpr fun b => ?_
  have key := Y.peiffer a b
  rw [MonoidHom.mem_ker.mp ha, map_one, MulAut.one_apply] at key
  exact eq_mul_inv_iff_mul_eq.mp key

/-- The boundary of a pre-crossed module has normal image, because the conjugate
`k ∂(a) k⁻¹` is again a boundary, namely `∂(ᵏa)`.
Checks qt-def-crossed-module. -/
theorem PreCrossedModule.range_boundary_normal {K A : Type} [Group K] [Group A]
    (Y : PreCrossedModule K A) : Y.boundary.range.Normal :=
  ⟨by
    rintro _ ⟨a, rfl⟩ k
    exact ⟨Y.act k a, Y.boundary_act k a⟩⟩

/-- The pre-crossed module of `A₃ ⊴ S₃`: `S₃` acts by conjugation and the boundary is the
inclusion. -/
def altThreePreCrossedModule : PreCrossedModule (Equiv.Perm (Fin 3))
    (alternatingGroup (Fin 3)) where
  act := MulAut.conjNormal
  boundary := Subgroup.subtype (alternatingGroup (Fin 3))
  boundary_act τ b := MulAut.conjNormal_apply τ b

/-- The crossed module of `A₃ ⊴ S₃`. Peiffer holds since elements of `A₃` act on `A₃` by
their own conjugation inside `S₃`. -/
def altThreeCrossedModule : CrossedModule (Equiv.Perm (Fin 3))
    (alternatingGroup (Fin 3)) where
  act := MulAut.conjNormal
  boundary := Subgroup.subtype (alternatingGroup (Fin 3))
  boundary_act τ b := MulAut.conjNormal_apply τ b
  peiffer b d := Subtype.ext (MulAut.conjNormal_apply (b : Equiv.Perm (Fin 3)) d)

/-- There are 6 elements in `S₃`. -/
theorem card_perm_fin_three :
    Fintype.card (Equiv.Perm (Fin 3)) = 6 :=
  calc Fintype.card (Equiv.Perm (Fin 3))
      = (Fintype.card (Fin 3)).factorial := Fintype.card_perm
    _ = 6 := by
      rw [Fintype.card_fin]
      rfl

/-- There are 3 elements in `A₃`. -/
theorem card_alternatingGroup_fin_three :
    Fintype.card (alternatingGroup (Fin 3)) = 3 := by
  rw [card_alternatingGroup, Fintype.card_fin]
  rfl

/-- Two transpositions of `S₃` fail to commute, so the base group of the model is
not abelian. -/
theorem perm_fin_three_not_comm : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠
    Equiv.swap 1 2 * Equiv.swap 0 1 := by
  decide

/-- `altThreeCrossedModule` has a non-surjective boundary, as the transposition
`(0 1)` is not the image of any element of `A₃`. -/
theorem altThreeCrossedModule_boundary_ne_swap (b : alternatingGroup (Fin 3)) :
    altThreeCrossedModule.boundary b ≠ Equiv.swap 0 1 := by
  intro e
  have isEven : altThreeCrossedModule.boundary b ∈ alternatingGroup (Fin 3) := b.2
  rw [e, Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap (by decide)] at isEven
  exact absurd isEven (by decide)

/-- The element of `A₃` given by the 3-cycle `(0 1) (1 2)`. -/
def threeCycle : alternatingGroup (Fin 3) where
  val := Equiv.swap 0 1 * Equiv.swap 1 2
  property := by
    refine Equiv.Perm.mem_alternatingGroup.mpr ?_
    decide

/-- `S₃` acts non-trivially in `altThreeCrossedModule`, for `(0 1)` does not fix the
3-cycle but conjugates it to its inverse. -/
theorem altThreeCrossedModule_act_ne : altThreeCrossedModule.act
    (Equiv.swap 0 1) threeCycle ≠ threeCycle := by
  intro e
  have conj_eq : Equiv.swap 0 1 * (threeCycle : Equiv.Perm (Fin 3)) * (Equiv.swap 0 1)⁻¹ =
      (threeCycle : Equiv.Perm (Fin 3)) :=
    (MulAut.conjNormal_apply (Equiv.swap 0 1) threeCycle).symm.trans (congrArg Subtype.val e)
  exact absurd conj_eq (by decide)

/-- The pre-crossed module on `S₃` over `A₃` in which both the action and the boundary are
trivial. The next theorem shows that it is NOT a crossed module, so the two structures are
told apart on a pair of non-trivial groups; `preCrossed_not_crossed_perm_three` separates
them over the trivial group. -/
def permThreeTrivialPreCrossedModule : PreCrossedModule
    (alternatingGroup (Fin 3)) (Equiv.Perm (Fin 3)) where
  act := 1
  boundary := 1
  boundary_act b _ := by simp [MonoidHom.one_apply]

/-- `permThreeTrivialPreCrossedModule` does not underlie any crossed module on
`(A₃, S₃)`; with trivial boundary, Peiffer would make `S₃` abelian. -/
theorem permThreeTrivialPreCrossedModule_not_crossed (Z : CrossedModule
    (alternatingGroup (Fin 3)) (Equiv.Perm (Fin 3))) :
    Z.toPreCrossedModule ≠ permThreeTrivialPreCrossedModule := by
  intro e
  have bdry : Z.boundary = 1 := congrArg PreCrossedModule.boundary e
  have key := Z.peiffer (Equiv.swap 0 1) (Equiv.swap 1 2)
  rw [bdry, MonoidHom.one_apply, map_one, MulAut.one_apply] at key
  exact absurd key (by decide)

/-- The crossed module on `ℤ/2` over `ℤ/2` with trivial action and trivial boundary. It
presents the 2-group having `π₁ = ℤ/2` and `π₂ = ℤ/2`, and is an instance of an abelian group
`C` with a `G`-action and `∂ = 1`, where commutativity of `C` gives Peiffer. Neither group is
trivial, although the boundary is. -/
def zmodTwoTrivialCrossedModule : CrossedModule
    (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) where
  act := 1
  boundary := 1
  boundary_act b _ := by simp [MonoidHom.one_apply]
  peiffer b d := by
    simp only [MulAut.one_apply, MonoidHom.one_apply]
    exact (mul_inv_cancel_comm b d).symm

/-- `zmodTwoTrivialCrossedModule` lives on a non-trivial group, since `ofAdd 1`
differs from the identity. -/
theorem zmodTwoTrivialCrossedModule_ofAdd_one_ne_one : (Multiplicative.ofAdd
    (1 : ZMod 2) : Multiplicative (ZMod 2)) ≠ 1 := by
  decide

end CrossedModuleSanity

namespace CrossedModuleFurtherSanity

open CrossedModuleSanity (threeCycle altThreeCrossedModule altThreePreCrossedModule)

/-- Tests `PreCrossedModule`: once the boundary on `(S₃, A₃)` is the inclusion `A₃ → S₃`,
equivariance leaves no choice for the action. It factors through the sign character, with even
permutations fixing `A₃` pointwise and odd ones inverting each of its elements. -/
theorem preCrossedModule_alternatingGroup_subtype_act_eq_sign (Y : PreCrossedModule
    (Equiv.Perm (Fin 3)) (alternatingGroup (Fin 3)))
    (incl : Y.boundary = (alternatingGroup (Fin 3)).subtype) (τ : Equiv.Perm (Fin 3))
    (b : alternatingGroup (Fin 3)) :
    Y.act τ b = if Equiv.Perm.sign τ = 1 then b else b⁻¹ := by
  have table : ∀ (ρ : Equiv.Perm (Fin 3)) (d : alternatingGroup (Fin 3)),
      ρ * (d : Equiv.Perm (Fin 3)) * ρ⁻¹ =
        ((if Equiv.Perm.sign ρ = 1 then d else d⁻¹ : alternatingGroup (Fin 3)) :
          Equiv.Perm (Fin 3)) := by
    decide
  have equivariant := Y.boundary_act τ b
  rw [incl] at equivariant
  apply Subtype.ext
  exact equivariant.trans (table τ b)

/-- The previous result applied to `altThreePreCrossedModule`, the example `A₃ ⊴ S₃` with
conjugation action and inclusion as boundary: elements of `A₃` are fixed by even permutations
and inverted by odd ones. -/
theorem altThreePreCrossedModule_act_eq_sign
    (τ : Equiv.Perm (Fin 3)) (b : alternatingGroup (Fin 3)) :
    altThreePreCrossedModule.act τ b =
      if Equiv.Perm.sign τ = 1 then b else b⁻¹ :=
  preCrossedModule_alternatingGroup_subtype_act_eq_sign
    altThreePreCrossedModule rfl τ b

/-- A single value of this action: `(0 1)` carries `threeCycle` to `threeCycle⁻¹`. -/
theorem altThreePreCrossedModule_act_swap_threeCycle : altThreePreCrossedModule.act
    (Equiv.swap 0 1) threeCycle = threeCycle⁻¹ :=
  (altThreePreCrossedModule_act_eq_sign (Equiv.swap 0 1) threeCycle).trans
    (if_neg (by decide))

/-- Tests `CrossedModule` against `PreCrossedModule`: when the boundary is injective, as for
the inclusion of a normal subgroup, the Peiffer identity follows from equivariance and the
pre-crossed module underlies a crossed module. Peiffer is thus a further condition only in the
presence of a kernel. -/
theorem exists_crossedModule_of_boundary_injective {K A : Type} [Group K] [Group A]
    (Y : PreCrossedModule K A) (inj : Function.Injective Y.boundary) :
    ∃ Z : CrossedModule K A, Z.toPreCrossedModule = Y := by
  refine ⟨⟨Y, fun b d => inj ?_⟩, rfl⟩
  simp only [Y.boundary_act, map_mul, map_inv]

/-- The previous result for `altThreePreCrossedModule`, whose boundary `A₃ → S₃` is an
inclusion: it underlies a `CrossedModule`, and `altThreeCrossedModule` is one such. -/
theorem exists_crossedModule_altThreePreCrossedModule : ∃ Z : CrossedModule
    (Equiv.Perm (Fin 3)) (alternatingGroup (Fin 3)),
    Z.toPreCrossedModule = altThreePreCrossedModule :=
  ⟨altThreeCrossedModule, rfl⟩

/-- Equivariance can fail outright. Take `(S₃, S₃)` with the identity as boundary and let `S₃`
act trivially: this is not a `PreCrossedModule`. Applied to the transpositions `(0 1)` and
`(1 2)`, equivariance would read `(1 2) = (0 1)(1 2)(0 1)⁻¹`, so the two transpositions would
commute, which they do not: tests `PreCrossedModule`. -/
theorem not_exists_preCrossedModule_perm_id_trivial : ¬ ∃ Y : PreCrossedModule
    (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)),
    Y.boundary = MonoidHom.id (Equiv.Perm (Fin 3)) ∧
      Y.act = 1 := by
  rintro ⟨Y, bdry, triv⟩
  have equivariant := Y.boundary_act (Equiv.swap 0 1) (Equiv.swap 1 2)
  rw [triv, bdry] at equivariant
  have conj_eq : (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) =
      Equiv.swap 0 1 * Equiv.swap 1 2 * (Equiv.swap 0 1)⁻¹ := equivariant
  exact absurd conj_eq (by decide)

/-- Pins down on which side `PreCrossedModule.boundary_act` puts the inverse. For any
pre-crossed module on `(S₃, S₃)` with identity boundary, acting by the 3-cycle
`g = (0 1)(1 2)` on `(0 1)` gives `g (0 1) g⁻¹ = (1 2)`; the opposite convention
`g⁻¹ (0 1) g` would give `(0 2)`. -/
theorem preCrossedModule_perm_id_act_threeCycle (Y : PreCrossedModule
    (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)))
    (bdry : Y.boundary = MonoidHom.id (Equiv.Perm (Fin 3))) :
    Y.act (Equiv.swap 0 1 * Equiv.swap 1 2) (Equiv.swap 0 1) =
      Equiv.swap 1 2 := by
  have equivariant := Y.boundary_act (Equiv.swap 0 1 * Equiv.swap 1 2) (Equiv.swap 0 1)
  rw [bdry] at equivariant
  calc Y.act (Equiv.swap 0 1 * Equiv.swap 1 2) (Equiv.swap 0 1)
      = (Equiv.swap 0 1 * Equiv.swap 1 2) * Equiv.swap 0 1 *
          (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ := equivariant
    _ = Equiv.swap 1 2 := by decide

/-- The quotient map `ℤ/4 → ℤ/2`, as a homomorphism of multiplicative groups. -/
def zmodFourRed :
    Multiplicative (ZMod 4) →* Multiplicative (ZMod 2) :=
  (ZMod.castHom (show 2 ∣ 4 by decide)
    (ZMod 2)).toAddMonoidHom.toMultiplicative

/-- The action of `ℤ/2` on `ℤ/4` in which the non-trivial element inverts. -/
def zmodFourInvAct :
    Multiplicative (ZMod 2) →*
      MulAut (Multiplicative (ZMod 4)) where
  toFun k := if k = 1 then 1 else MulEquiv.inv _
  map_one' := if_pos rfl
  map_mul' := by
    have two_elements : ∀ k : Multiplicative (ZMod 2),
        k = 1 ∨ k = Multiplicative.ofAdd 1 := by decide
    intro k l
    rcases two_elements k with rfl | rfl <;> rcases two_elements l with rfl | rfl
    · simp
    · simp
    · simp
    · -- inverting twice is the identity
      rw [if_pos (by decide), if_neg (by decide)]
      exact MulEquiv.ext fun a => (inv_inv a).symm

/-- The pre-crossed module `ℤ/4 → ℤ/2` given by reduction mod 2, with `ℤ/2` inverting `ℤ/4`.
Equivariance amounts to `c` and `-c` being congruent mod 2. -/
def zmodFourInvPreCrossedModule : PreCrossedModule
    (Multiplicative (ZMod 2)) (Multiplicative (ZMod 4)) where
  act := zmodFourInvAct
  boundary := zmodFourRed
  boundary_act := by decide

/-- The crossed module `ℤ/4 → ℤ/2` given by reduction mod 2, with trivial action. It comes from
the central extension `ℤ/2 → ℤ/4 → ℤ/2`, and neither the kernel nor the image of its boundary
is trivial. -/
def zmodFourCrossedModule : CrossedModule
    (Multiplicative (ZMod 2)) (Multiplicative (ZMod 4)) where
  act := 1
  boundary := zmodFourRed
  boundary_act k a := (mul_inv_cancel_comm k (zmodFourRed a)).symm
  peiffer a b := (mul_inv_cancel_comm a b).symm

/-- Even for abelian `C`, the Peiffer identity of `CrossedModule` restricts the action. Over
`(ℤ/2, ℤ/4)`, reduction mod 2 with trivial action is a crossed module with surjective boundary,
and reduction mod 2 with `ℤ/2` inverting `ℤ/4` is a pre-crossed module with surjective boundary
and non-trivial action. Since a surjective boundary forces the action of a crossed module here to
be trivial, the latter example is not crossed. -/
theorem zmod_four_over_zmod_two_peiffer : (∃ Y : CrossedModule
      (Multiplicative (ZMod 2)) (Multiplicative (ZMod 4)),
      Function.Surjective Y.boundary) ∧
    (∃ Y : PreCrossedModule
      (Multiplicative (ZMod 2)) (Multiplicative (ZMod 4)),
      Function.Surjective Y.boundary ∧ Y.act ≠ 1) ∧
    ∀ Y : CrossedModule
      (Multiplicative (ZMod 2)) (Multiplicative (ZMod 4)),
      Function.Surjective Y.boundary → Y.act = 1 := by
  refine ⟨⟨zmodFourCrossedModule, by decide⟩,
    ⟨zmodFourInvPreCrossedModule, by decide, fun triv => ?_⟩, fun Y surj => ?_⟩
  · -- a trivial action would fix the generator of `ℤ/4`
    have fixed : zmodFourInvPreCrossedModule.act (Multiplicative.ofAdd 1)
        (Multiplicative.ofAdd 1) = Multiplicative.ofAdd 1 := by
      rw [triv]
      rfl
    exact absurd fixed (by decide)
  · -- every `k` is a boundary, so it acts by conjugation in an abelian group
    refine MonoidHom.ext fun k => MulEquiv.ext fun b => ?_
    obtain ⟨a, rfl⟩ := surj k
    exact (Y.peiffer a b).trans (mul_inv_cancel_comm a b)

end CrossedModuleFurtherSanity
