import Canon.AlgebraicGeometry.CharacterVariety.OutAction
import Canon.AlgebraicGeometry.CharacterVariety.Goldman
import Canon.Geometry.Manifold.GeometricStructure.Basic.Sanity
import Canon.Goldman.LiouvilleMeasure
import Canon.Lemmas.Supplements.PointwiseConjugate
import Canon.Skein.CharacterVariety.Representation
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Analysis.Complex.Circle
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the action of outer automorphisms on conjugacy classes of homomorphisms

* The formula: the class of `σ` sends the class of `φ` to the class of `φ ∘ σ⁻¹`; the operation
  is a left action, and it is induced by the action of `Aut(π) × G` on `Hom(π, G)` in which
  `(σ, γ)` sends `φ` to `x ↦ γ φ(σ⁻¹ x) γ⁻¹`. Conjugations of `π` fix every class.
* The set `Hom(π, G)/G`: two homomorphisms have the same class exactly when they are conjugate;
  for the infinite cyclic group the classes are the conjugacy classes of `G`, and for a
  commutative `G` they are the homomorphisms themselves. Two homomorphisms whose values are
  conjugate at each element may have different classes.
* Values. The inversion of the infinite cyclic group sends the class of `g` to the class of
  `g⁻¹`, and moves a class when `G` is cyclic of order three. For the group `ℤ × ℤ` of the torus
  and a commutative `G`, the classes are the pairs `(a, b)` of elements of `G`; the shear
  `(k, l) ↦ (k, k + l)` sends `(a, b)` to `(a b⁻¹, b)`, and with the circle group for `G` it
  moves the pair `(1, -1)`.
* Without the inverse there is no left action: on the four-group, composition with the product
  of two automorphisms is not the composite in this order.
* On the set of classes `CharacterVariety.HomQuotient` of the library, the class of an
  automorphism `s` acts by the pull-back of classes along `s⁻¹`.
* The set is `Skein.HomConjQuotient`, and with `Goldman.homConjTopology` it is the quotient space
  of the space of homomorphisms.
* Homeomorphisms of a path-connected space act on the classes of homomorphisms from its
  fundamental group through their outer classes, compatibly with composition, and homotopic
  homeomorphisms act alike.
-/

namespace CharacterVariety

namespace OutActionSanity

variable {π G : Type*} [Group π] [Group G]

/-! ### The formula and the action laws -/

/-- Value: the class of an automorphism `s` sends the class of `φ` to the class of `φ ∘ s⁻¹`. -/
theorem outAction_mk (s : MulAut π) (φ : π →* G) :
    outAction (QuotientGroup.mk s) (HomConj.mk φ) =
      HomConj.mk (φ.comp (s⁻¹ : MulAut π).toMonoidHom) :=
  rfl

/-- The trivial class acts as the identity. -/
theorem outAction_one (x : HomConj π G) : outAction 1 x = x := by
  show (HomConj.outComapHom π G 1⁻¹).unop x = x
  rw [inv_one, map_one]
  rfl

/-- A product acts as the composite, the right factor first: the operation is a left action. -/
theorem outAction_mul (σ τ : OuterMulAut π) (x : HomConj π G) :
    outAction (σ * τ) x = outAction σ (outAction τ x) := by
  show (HomConj.outComapHom π G (σ * τ)⁻¹).unop x = _
  rw [mul_inv_rev, map_mul]
  rfl

/-- The operation as an action of the group `Out(π)` in Mathlib's sense. -/
@[reducible] def mulAction : MulAction (OuterMulAut π) (HomConj π G) where
  smul := outAction
  one_smul := outAction_one
  mul_smul := outAction_mul

/-- Every class acts by a bijection. -/
theorem outAction_bijective (σ : OuterMulAut π) :
    Function.Bijective (outAction σ : HomConj π G → HomConj π G) :=
  Function.bijective_iff_has_inverse.2 ⟨outAction σ⁻¹,
    fun x => by rw [← outAction_mul, inv_mul_cancel, outAction_one],
    fun x => by rw [← outAction_mul, mul_inv_cancel, outAction_one]⟩

/-- The class of the trivial homomorphism is fixed by every class. -/
theorem outAction_mk_one (σ : OuterMulAut π) :
    outAction σ (HomConj.mk (1 : π →* G)) = HomConj.mk 1 :=
  QuotientGroup.induction_on σ fun _ => rfl

/-! ### The action of `Aut(π) × G` on homomorphisms -/

/-- The action of `Aut(π) × G` on `Hom(π, G)` of the source: the pair `(σ, γ)` sends `φ` to
`x ↦ γ * φ (σ⁻¹ x) * γ⁻¹`. -/
def autProdSMul (σ : MulAut π) (γ : G) (φ : π →* G) : π →* G :=
  ((MulAut.conj γ).toMonoidHom.comp φ).comp (σ⁻¹ : MulAut π).toMonoidHom

/-- Value of the action of `Aut(π) × G`. -/
theorem autProdSMul_apply (σ : MulAut π) (γ : G) (φ : π →* G) (x : π) :
    autProdSMul σ γ φ x = γ * φ (σ⁻¹ x) * γ⁻¹ :=
  rfl

/-- The pair of the identities fixes every homomorphism. -/
theorem autProdSMul_one (φ : π →* G) : autProdSMul 1 1 φ = φ :=
  MonoidHom.ext fun x => by
    simp only [autProdSMul_apply, inv_one, one_mul, mul_one, MulAut.one_apply]

/-- The action of `Aut(π) × G` is a left action of the product group. -/
theorem autProdSMul_mul (σ τ : MulAut π) (γ δ : G) (φ : π →* G) :
    autProdSMul (σ * τ) (γ * δ) φ = autProdSMul σ γ (autProdSMul τ δ φ) :=
  MonoidHom.ext fun x => by
    rw [autProdSMul_apply, autProdSMul_apply, autProdSMul_apply, mul_inv_rev, MulAut.mul_apply,
      mul_inv_rev]
    simp only [mul_assoc]

/-- The action of `Out(π)` on classes is the one induced by the action of `Aut(π) × G` on
homomorphisms: the class of `(σ, γ) • φ` is the image of the class of `φ` under the class of
`σ`. In particular `G` acts trivially on classes. -/
theorem mk_autProdSMul (σ : MulAut π) (γ : G) (φ : π →* G) :
    HomConj.mk (autProdSMul σ γ φ) = outAction (QuotientGroup.mk σ) (HomConj.mk φ) :=
  Quotient.sound (IsHomConj.symm ⟨γ, rfl⟩)

/-- Composition with the inverse of the conjugation by `y` is conjugation by `(φ y)⁻¹`. -/
theorem comp_conj_inv (φ : π →* G) (y : π) :
    φ.comp ((MulAut.conj y)⁻¹ : MulAut π).toMonoidHom =
      (MulAut.conj (φ y)⁻¹).toMonoidHom.comp φ :=
  MonoidHom.ext fun x => by
    show φ ((MulAut.conj y)⁻¹ x) = (φ y)⁻¹ * φ x * (φ y)⁻¹⁻¹
    rw [MulAut.conj_inv_apply, map_mul, map_mul, map_inv, inv_inv]

/-- Conjugations of `π` fix every class. -/
theorem outAction_mk_conj (y : π) (x : HomConj π G) :
    outAction (QuotientGroup.mk (MulAut.conj y)) x = x := by
  rw [OuterAutSanity.mk_conj, outAction_one]

/-! ### The set of conjugacy classes of homomorphisms -/

/-- Two homomorphisms have the same class exactly when one is the other followed by a conjugation
of `G`. -/
theorem mk_eq_mk_iff (φ ψ : π →* G) :
    HomConj.mk φ = HomConj.mk ψ ↔ ∃ γ : G, ∀ x, ψ x = γ * φ x * γ⁻¹ := by
  constructor
  · intro h
    obtain ⟨γ, rfl⟩ := Quotient.exact h
    exact ⟨γ, fun _ => rfl⟩
  · rintro ⟨γ, h⟩
    exact Quotient.sound ⟨γ, MonoidHom.ext h⟩

/-- Every class is the class of a homomorphism. -/
theorem mk_surjective : Function.Surjective (HomConj.mk : (π →* G) → HomConj π G) :=
  Quotient.mk_surjective

/-- Value: for the infinite cyclic group, the classes of homomorphisms are the conjugacy classes
of `G`: the homomorphisms with `1 ↦ g` and `1 ↦ h` have the same class exactly when `g` and `h`
are conjugate. -/
theorem mk_zpowersHom_eq_iff (g h : G) :
    HomConj.mk (zpowersHom G g) = HomConj.mk (zpowersHom G h) ↔ IsConj g h := by
  rw [mk_eq_mk_iff, isConj_iff]
  constructor
  · rintro ⟨γ, hγ⟩
    refine ⟨γ, ?_⟩
    have h1 := hγ (Multiplicative.ofAdd 1)
    rw [zpowersHom_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one, zpow_one] at h1
    exact h1.symm
  · rintro ⟨γ, rfl⟩
    refine ⟨γ, fun x => ?_⟩
    rw [zpowersHom_apply, zpowersHom_apply, conj_zpow]

/-- For a commutative group `G` the classes are the homomorphisms themselves. -/
theorem mk_injective_of_comm {A : Type*} [CommGroup A] :
    Function.Injective (HomConj.mk : (π →* A) → HomConj π A) := fun φ ψ h => by
  obtain ⟨γ, hγ⟩ := (mk_eq_mk_iff φ ψ).1 h
  exact MonoidHom.ext fun x => by rw [hγ x, mul_comm, inv_mul_cancel_left]

/-- One element has to conjugate all values at once: two embeddings of the four-group in the
permutations of six letters have conjugate values at each element and different classes. -/
theorem mk_short_ne_mk_long :
    HomConj.mk Supplements.FourGroup.short ≠ HomConj.mk Supplements.FourGroup.long := fun h =>
  Supplements.FourGroup.not_conj ((mk_eq_mk_iff _ _).1 h)

/-! ### The infinite cyclic group -/

/-- Value: the class of the inversion of the infinite cyclic group sends the class of `1 ↦ g` to
the class of `1 ↦ g⁻¹`. -/
theorem outAction_inv_zpowersHom (g : G) :
    outAction (QuotientGroup.mk (MulEquiv.inv (Multiplicative ℤ))) (HomConj.mk (zpowersHom G g)) =
      HomConj.mk (zpowersHom G g⁻¹) := by
  rw [outAction_mk]
  congr 1
  refine MonoidHom.ext fun x => ?_
  show zpowersHom G g ((MulEquiv.inv (Multiplicative ℤ))⁻¹ x) = zpowersHom G g⁻¹ x
  rw [MulAut.inv_def, MulEquiv.inv_symm, MulEquiv.inv_apply, map_inv, zpowersHom_apply,
    zpowersHom_apply, inv_zpow]

/-- The action is not trivial: for the cyclic group of order three, the class of the inversion of
the infinite cyclic group moves the class of `1 ↦ 1`. -/
theorem outAction_inv_ne :
    outAction (QuotientGroup.mk (MulEquiv.inv (Multiplicative ℤ)))
        (HomConj.mk (zpowersHom (Multiplicative (ZMod 3)) (Multiplicative.ofAdd 1))) ≠
      HomConj.mk (zpowersHom (Multiplicative (ZMod 3)) (Multiplicative.ofAdd 1)) := by
  rw [outAction_inv_zpowersHom]
  intro h
  have h1 := congrArg (fun φ : Multiplicative ℤ →* Multiplicative (ZMod 3) =>
    φ (Multiplicative.ofAdd 1)) (mk_injective_of_comm h)
  simp only [zpowersHom_apply, toAdd_ofAdd, zpow_one] at h1
  exact absurd h1 (by decide)

/-- Classes are taken up to conjugation in `G`: for the permutations of three letters, the class
of the inversion of the infinite cyclic group fixes the class of `1 ↦ c`, for `c` the cyclic
permutation `0 ↦ 1 ↦ 2 ↦ 0`, although the homomorphisms `1 ↦ c` and `1 ↦ c⁻¹` differ: a
transposition conjugates `c⁻¹` to `c`. -/
theorem outAction_inv_threeCycle :
    outAction (QuotientGroup.mk (MulEquiv.inv (Multiplicative ℤ)))
        (HomConj.mk (zpowersHom (Equiv.Perm (Fin 3)) (finRotate 3))) =
      HomConj.mk (zpowersHom (Equiv.Perm (Fin 3)) (finRotate 3)) := by
  rw [outAction_inv_zpowersHom]
  exact (mk_zpowersHom_eq_iff _ _).2 (isConj_iff.2 ⟨Equiv.swap 1 2, by decide⟩)

/-! ### The group of the torus -/

/-- The shear `(k, l) ↦ (k, k l)` of the product of a commutative group with itself. For the
infinite cyclic group it is the automorphism `(k, l) ↦ (k, k + l)` of `ℤ × ℤ`, the group of the
torus. -/
def shear (A : Type*) [CommGroup A] : MulAut (A × A) where
  toFun p := (p.1, p.1 * p.2)
  invFun p := (p.1, p.1⁻¹ * p.2)
  left_inv p := by simp only [inv_mul_cancel_left]
  right_inv p := by simp only [mul_inv_cancel_left]
  map_mul' p q := by simp only [Prod.fst_mul, Prod.snd_mul, Prod.mk_mul_mk, mul_mul_mul_comm]

/-- Value: for commutative groups `A` and `B`, the class of the shear of `A × A` sends the class
of the pair `(f, g)` of homomorphisms `A →* B` to the class of the pair `(f / g, g)`. For the
group `ℤ × ℤ` of the torus this is `(a, b) ↦ (a b⁻¹, b)` on pairs of elements of `B`. -/
theorem outAction_shear {A B : Type*} [CommGroup A] [CommGroup B] (f g : A →* B) :
    outAction (QuotientGroup.mk (shear A)) (HomConj.mk (f.coprod g)) =
      HomConj.mk ((f / g).coprod g) := by
  rw [outAction_mk]
  congr 1
  refine MonoidHom.ext fun p => ?_
  show f p.1 * g (p.1⁻¹ * p.2) = f p.1 / g p.1 * g p.2
  rw [map_mul, map_inv, div_eq_mul_inv, mul_assoc]

/-- For the torus and the circle group: the class of the shear moves the class of the pair
`(1, -1)` of elements of the circle, to that of `(-1, -1)`. -/
theorem outAction_shear_circle_ne :
    outAction (QuotientGroup.mk (shear (Multiplicative ℤ)))
        (HomConj.mk ((1 : Multiplicative ℤ →* Circle).coprod
          (zpowersHom Circle (Circle.exp Real.pi)))) ≠
      HomConj.mk ((1 : Multiplicative ℤ →* Circle).coprod
        (zpowersHom Circle (Circle.exp Real.pi))) := by
  rw [outAction_shear]
  intro h
  have hg : zpowersHom Circle (Circle.exp Real.pi) (Multiplicative.ofAdd 1) =
      Circle.exp Real.pi := by
    rw [zpowersHom_apply, toAdd_ofAdd, zpow_one]
  have h1 := congrArg (fun φ : Multiplicative ℤ × Multiplicative ℤ →* Circle =>
    φ (Multiplicative.ofAdd 1, 1)) (mk_injective_of_comm h)
  simp only [MonoidHom.coprod_apply, MonoidHom.one_apply, map_one, mul_one, one_div,
    MonoidHom.inv_apply, hg, inv_eq_one] at h1
  exact Circle.exp_pi_ne_one h1

/-! ### Without the inverse there is no left action -/

/-- Composition with `σ` itself, which is the operation at `σ⁻¹`, is not a left action: on the
four-group, with the exchange of the factors for `σ` and the shear for `τ`, the class of the
identity is sent by the product `σ τ` and by `σ` after `τ` to different classes. -/
theorem exists_outAction_inv_mul_ne :
    ∃ (σ τ : OuterMulAut (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)))
      (x : HomConj (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))
        (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))),
      outAction (σ * τ)⁻¹ x ≠ outAction σ⁻¹ (outAction τ⁻¹ x) := by
  refine ⟨QuotientGroup.mk (MulEquiv.prodComm : MulAut (Multiplicative (ZMod 2) ×
      Multiplicative (ZMod 2))), QuotientGroup.mk (shear (Multiplicative (ZMod 2))),
    HomConj.mk (MonoidHom.id _), fun h => ?_⟩
  have h' : HomConj.mk ((MonoidHom.id (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))).comp
        (((MulEquiv.prodComm : MulAut (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) *
          shear (Multiplicative (ZMod 2)))⁻¹⁻¹ : MulAut _).toMonoidHom) =
      HomConj.mk (((MonoidHom.id (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))).comp
        ((shear (Multiplicative (ZMod 2)))⁻¹⁻¹ : MulAut _).toMonoidHom).comp
          ((MulEquiv.prodComm : MulAut (Multiplicative (ZMod 2) ×
            Multiplicative (ZMod 2)))⁻¹⁻¹ : MulAut _).toMonoidHom) := h
  rw [inv_inv, inv_inv, inv_inv] at h'
  have h1 := congrArg (fun φ : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →*
    Multiplicative (ZMod 2) × Multiplicative (ZMod 2) => φ (Multiplicative.ofAdd 1, 1))
    (mk_injective_of_comm h')
  exact absurd h1 (by decide)

/-! ### The set of classes of the library -/

/-- The set of classes is the set `CharacterVariety.HomQuotient π G` of the library: both are the
quotient of the homomorphisms by conjugation. -/
def homConjEquiv (π G : Type*) [Group π] [Group G] : HomConj π G ≃ HomQuotient π G :=
  Quotient.congr (ra := homConjSetoid π G) (rb := Skein.homConjSetoid π G) (Equiv.refl _)
    fun _ _ => ⟨fun ⟨γ, h⟩ => ⟨γ, fun x => by rw [h]; rfl⟩, fun ⟨γ, h⟩ => ⟨γ, MonoidHom.ext h⟩⟩

/-- The comparison sends the class of a homomorphism to its class. -/
theorem homConjEquiv_mk (φ : π →* G) : homConjEquiv π G (HomConj.mk φ) = repClass φ :=
  rfl

/-- On the set of classes of the library the class of an automorphism `s` acts by the pull-back
of classes along `s⁻¹`, which sends the class of `φ` to the class of `φ ∘ s⁻¹`. -/
theorem homConjEquiv_outAction (s : MulAut π) (φ : π →* G) :
    homConjEquiv π G (outAction (QuotientGroup.mk s) (HomConj.mk φ)) =
      repClass (φ.comp (s⁻¹ : MulAut π).toMonoidHom) :=
  rfl

/-- The set of classes is `Skein.HomConjQuotient π G`, the set on which trace functions live. -/
def homConjQuotientEquiv (π G : Type*) [Group π] [Group G] :
    HomConj π G ≃ Skein.HomConjQuotient π G :=
  Quotient.congr (ra := homConjSetoid π G) (rb := Skein.homConjSetoid π G) (Equiv.refl _)
    fun _ _ => ⟨fun ⟨γ, h⟩ => ⟨γ, fun x => by rw [h]; rfl⟩, fun ⟨γ, h⟩ => ⟨γ, MonoidHom.ext h⟩⟩

/-- With its topology the set of classes is the quotient space of the homomorphisms with
pointwise convergence, and every class of automorphisms acts on it continuously. -/
theorem isQuotientMap_mk_and_continuous_outAction [TopologicalSpace G] :
    @Topology.IsQuotientMap _ _ (Goldman.homTopology π G) (Goldman.homConjTopology π G)
        (HomConj.mk (π := π) (G := G)) ∧
      ∀ s : MulAut π,
        @Continuous _ _ (Goldman.homConjTopology π G) (Goldman.homConjTopology π G)
          (outAction (QuotientGroup.mk s) : HomConj π G → HomConj π G) := by
  let _ := Goldman.homTopology π G
  let _ := Goldman.homConjTopology π G
  have hq : Topology.IsQuotientMap (HomConj.mk (π := π) (G := G)) := ⟨⟨rfl⟩, mk_surjective⟩
  refine ⟨hq, fun s => hq.continuous_iff.2 ?_⟩
  have hc : Continuous fun φ : π →* G => φ.comp (s⁻¹ : MulAut π).toMonoidHom :=
    continuous_induced_rng.2 (continuous_pi fun x =>
      (continuous_apply ((s⁻¹ : MulAut π) x)).comp
        (continuous_induced_dom (f := fun φ : π →* G => (φ : π → G))))
  exact hq.continuous.comp hc

/-! ### Homeomorphisms -/

/-- Homeomorphisms of a path-connected space act on the classes of homomorphisms from its
fundamental group through their outer classes, and a composite acts as the composite. -/
theorem outAction_toOuterMulAut_mul {M : Type*} [TopologicalSpace M] [PathConnectedSpace M]
    (x : M) (f g : M ≃ₜ M) (c : HomConj (FundamentalGroup.Concat M x) G) :
    outAction ((f * g).toOuterMulAut x) c =
      outAction (f.toOuterMulAut x) (outAction (g.toOuterMulAut x) c) := by
  rw [OuterAutSanity.toOuterMulAut_mul, outAction_mul]

/-- Homotopic homeomorphisms act alike: the action of homeomorphisms passes to mapping
classes. -/
theorem outAction_toOuterMulAut_of_homotopic {M : Type*} [TopologicalSpace M]
    [PathConnectedSpace M] (x : M) (f g : M ≃ₜ M)
    (h : ContinuousMap.Homotopic (f : C(M, M)) (g : C(M, M)))
    (c : HomConj (FundamentalGroup.Concat M x) G) :
    outAction (f.toOuterMulAut x) c = outAction (g.toOuterMulAut x) c := by
  rw [OuterAutSanity.toOuterMulAut_eq_of_homotopic x f g h]

end OutActionSanity

end CharacterVariety
