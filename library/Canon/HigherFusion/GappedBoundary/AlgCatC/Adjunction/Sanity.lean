/-
Tests for adjoints of 1-morphisms of Alg₁(Cat_k).
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Adjunction
import Canon.HigherFusion.GappedBoundary.AlgCatC.Composite.Sanity
import Canon.Lemmas.HigherFusion.GappedBoundary.AdjointVanishing
import Canon.Lemmas.HigherFusion.GappedBoundary.FinToAlgCatC.Chains
import Canon.Lemmas.HigherFusion.GappedBoundary.FinToAlgCatC.FullDualizability
import Canon.Lemmas.HigherFusion.GappedBoundary.RegularLeftAdjoint
import Canon.Lemmas.HigherFusion.GappedBoundary.RegularTwoDualizable
import Canon.Lemmas.HigherFusion.GappedBoundary.TwoDualizableSemisimple
import Canon.Lemmas.TensorCat.FiniteModules.VectGenerator
import Canon.TensorCat.TC.Adjunction.Sanity
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Tests for adjunctions in `Alg₁(Cat_k)`

* The identity is adjoint to itself, lies in a chain whose units and counits lie in chains, and
  is 2-dualizable.
* A 1-morphism with a zero right or left adjoint is zero: the identity of `vect k` has neither,
  so the zigzags are conditions.
* A chain passes through its 1-morphism and continues on both sides of it.
* The modules over a commutative algebra are adjoint to themselves, with the unit and the
  counit of the 3-category of finite tensor categories; for the dual numbers the counit lacks
  adjoints, so their constant chain is one whose units and counits do not lie in chains.
* The modules over `k × k` are 2-dualizable, with a category that is not that of `vect k`. Over
  a perfect field the modules over a finite-dimensional algebra are 2-dualizable exactly when
  the algebra is semisimple, and exactly when they have a right adjoint whose unit has adjoints
  on both sides.
* The right adjoint of the regular left module of a tensor category is free on one object, and unit
  and counit are dual to one another; the modules over `k × k` are neither right nor left adjoint to
  the identity of `vect k`.
* A 2-dualizable 1-morphism from `vect k` to itself is a semisimple finite abelian category:
  the modules over the dual numbers are adjoint to themselves and not 2-dualizable.
* Over an algebraically closed field the regular left module of the modules over the dual
  numbers, which are not rigid, is not 2-dualizable.
* The regular left module of the vector spaces over an infinite extension of the field has no
  left adjoint, so lies in no chain of adjunctions and is not 2-dualizable.
* Adjunctions of semisimple finite bimodule categories are adjunctions here, sides exchanged, and
  chains of adjunctions of finite bimodule categories are chains here, read backwards.
-/

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe w

namespace BimodCatC

variable {k : Type w} [Field k] {A B : TensorCatC k}

/-- The identity 1-morphism is adjoint to itself. -/
def Adjunction.refl (A : TensorCatC k) : Adjunction (regular A) (regular A) where
  GF := regular A
  compGF := Composite.leftUnit (regular A)
  FG := regular A
  compFG := Composite.leftUnit (regular A)
  unit := 𝟙 (regular A)
  counit := 𝟙 (regular A)
  left_zigzag :=
    ⟨regular A, regular A, Composite.leftUnit (regular A), Composite.leftUnit (regular A),
      𝟙 (regular A), 𝟙 (regular A), 𝟙 (regular A), 𝟙 (regular A),
      Composite.isInduced_id (Composite.leftUnit (regular A)),
      Composite.isAssociator_regular A, ⟨Bicategory.leftUnitor _⟩, ⟨Bicategory.leftUnitor _⟩,
      Composite.isInduced_id (Composite.leftUnit (regular A)),
      ⟨Bicategory.leftUnitor _ ≪≫ Bicategory.leftUnitor _⟩⟩
  right_zigzag :=
    ⟨regular A, regular A, Composite.leftUnit (regular A), Composite.leftUnit (regular A),
      𝟙 (regular A), 𝟙 (regular A), 𝟙 (regular A),
      Composite.isInduced_id (Composite.leftUnit (regular A)),
      Composite.isAssociator_regular A,
      Composite.isInduced_id (Composite.leftUnit (regular A)),
      ⟨Bicategory.leftUnitor _ ≪≫ Bicategory.leftUnitor _⟩⟩

/-- The constant chain through the identity. -/
def AdjunctionChain.refl (A : TensorCatC k) : AdjunctionChain (regular A) where
  forward _ := regular A
  backward _ := regular A
  forward_zero := rfl
  adjunction _ := Adjunction.refl A
  adjunction' _ := Adjunction.refl A

/-- The units and counits of the constant chain lie in chains. -/
theorem AdjunctionChain.refl_hasAdjointChains (A : TensorCatC k) :
    (AdjunctionChain.refl A).HasAdjointChains := fun _ =>
  ⟨hasAdjointChain_id _, hasAdjointChain_id _, hasAdjointChain_id _, hasAdjointChain_id _⟩

/-- The identity 1-morphism is 2-dualizable. -/
theorem isTwoDualizable_regular (A : TensorCatC k) : (regular A).IsTwoDualizable :=
  (AdjunctionChain.refl A).isTwoDualizable (AdjunctionChain.refl_hasAdjointChains A)

/-- If `F ⊣ G` and `G` is zero, then `F` is zero. -/
theorem Adjunction.isZero_of_isZero_right {F : BimodCatC k A B} {G : BimodCatC k B A}
    (adj : Adjunction F G) (hG : ∀ g : G.carrier, IsZero g) (m : F.carrier) : IsZero m := by
  obtain ⟨X, Y, cX, cY, h₁, a, a', h₂, -, -, -, -, -, ⟨φ⟩⟩ := adj.left_zigzag
  have hX : ∀ x : X.carrier, IsZero x :=
    cX.isZero_of_isZero_factor (Or.inl (adj.compGF.isZero_of_isZero_factor (Or.inr hG)))
  have h2 : IsZero ((h₁ ≫ a' ≫ h₂).toFunctor.obj m) := by
    have := a'.isRightExactLinear.1
    have := h₂.isRightExactLinear.1
    exact h₂.toFunctor.map_isZero (a'.toFunctor.map_isZero (hX _))
  exact h2.of_iso
    { hom := φ.inv.1.app m
      inv := φ.hom.1.app m
      hom_inv_id := congrArg (fun t => t.1.app m) φ.inv_hom_id
      inv_hom_id := congrArg (fun t => t.1.app m) φ.hom_inv_id }

/-- If `F ⊣ G` and `F` is zero, then `G` is zero. -/
theorem Adjunction.isZero_of_isZero_left {F : BimodCatC k A B} {G : BimodCatC k B A}
    (adj : Adjunction F G) (hF : ∀ f : F.carrier, IsZero f) (g : G.carrier) : IsZero g := by
  obtain ⟨X, Y, cX, cY, h₁, a, h₂, -, -, -, ⟨φ⟩⟩ := adj.right_zigzag
  have hX : ∀ x : X.carrier, IsZero x :=
    cX.isZero_of_isZero_factor (Or.inr (adj.compGF.isZero_of_isZero_factor (Or.inl hF)))
  have h2 : IsZero ((h₁ ≫ a ≫ h₂).toFunctor.obj g) := by
    have := a.isRightExactLinear.1
    have := h₂.isRightExactLinear.1
    exact h₂.toFunctor.map_isZero (a.toFunctor.map_isZero (hX _))
  exact h2.of_iso
    { hom := φ.inv.1.app g
      inv := φ.hom.1.app g
      hom_inv_id := congrArg (fun t => t.1.app g) φ.inv_hom_id
      inv_hom_id := congrArg (fun t => t.1.app g) φ.hom_inv_id }

/-- Non-examples: the identity of `vect k` has no zero adjoint on either side. -/
theorem Adjunction.isEmpty_regular_vect_punit (k : Type w) [Field k] :
    IsEmpty (Adjunction (regular (TensorCatC.vect k)) (modules k PUnit.{w + 1})) ∧
      IsEmpty (Adjunction (modules k PUnit.{w + 1}) (regular (TensorCatC.vect k))) :=
  ⟨⟨fun adj => TensorCatC.not_isZero_unit_vect k
      (adj.isZero_of_isZero_right (fun _ => isZero_fgModuleCat_punit _) _)⟩,
    ⟨fun adj => TensorCatC.not_isZero_unit_vect k
      (adj.isZero_of_isZero_left (fun _ => isZero_fgModuleCat_punit _) _)⟩⟩

/-- A chain continues on both sides of its 1-morphism: `backward 0` is right adjoint to it and
`backward (-1)` left adjoint. -/
theorem AdjunctionChain.nonempty_adjunctions {F : BimodCatC k A B} (c : AdjunctionChain F) :
    Nonempty (Adjunction F (c.backward 0)) ∧ Nonempty (Adjunction (c.backward (-1)) F) := by
  refine ⟨?_, ?_⟩
  · have h := c.adjunction 0
    rw [c.forward_zero] at h
    exact ⟨h⟩
  have h := c.adjunction' (-1)
  rw [show (-1 : ℤ) + 1 = 0 from rfl, c.forward_zero] at h
  exact ⟨h⟩

/-- Two steps on either side: a zero member next but one makes the 1-morphism zero. -/
theorem AdjunctionChain.isZero_of_isZero_forward {F : BimodCatC k A B} (c : AdjunctionChain F)
    (h : (∀ g : (c.forward 1).carrier, IsZero g) ∨ ∀ g : (c.forward (-1)).carrier, IsZero g)
    (m : F.carrier) : IsZero m := by
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := c.nonempty_adjunctions
  rcases h with h | h
  · exact a.isZero_of_isZero_right ((c.adjunction' 0).isZero_of_isZero_right h) m
  · exact b.isZero_of_isZero_left ((c.adjunction (-1)).isZero_of_isZero_left h) m

end BimodCatC

namespace BimodCatC

section Modules

open scoped TensorProduct

variable (k : Type w) [Field k]

attribute [local instance] FiniteModules.vectRightAction FiniteModules.vectLeftAction
  FiniteModules.vectBimoduleCategory

/-- Between 1-morphisms from `vect k` to itself an isomorphism of functors is one of
2-morphisms. -/
def isoOfNatIso {M N : BimodCatC k (TensorCatC.vect k) (TensorCatC.vect k)} {f g : M ⟶ N}
    (e : f.toFunctor ≅ g.toFunctor) : f ≅ g where
  hom := ⟨e.hom, isBimoduleTransformation_of_vect k e.hom⟩
  inv := ⟨e.inv, isBimoduleTransformation_of_vect k e.inv⟩
  hom_inv_id := BimoduleFunctor.hom_ext e.hom_inv_id
  inv_hom_id := BimoduleFunctor.hom_ext e.inv_hom_id

variable (R : Type w) [CommRing R] [Algebra k R] [Module.Finite k R]

/-- The modules over a commutative finite-dimensional algebra are adjoint to themselves. -/
noncomputable def Adjunction.modules :
    Adjunction (BimodCatC.modules k R) (BimodCatC.modules k R) where
  GF := BimodCatC.modules k (R ⊗[k] R)
  compGF := Composite.modules k R R
  FG := BimodCatC.modules k (R ⊗[k] R)
  compFG := Composite.modules k R R
  unit := FinBimodCat.selfDualUnit k R
  counit := FinBimodCat.selfDualCounit k R
  left_zigzag := by
    refine ⟨BimodCatC.modules k (R ⊗[k] (R ⊗[k] R)), BimodCatC.modules k ((R ⊗[k] R) ⊗[k] R),
      Composite.modules k R (R ⊗[k] R), Composite.modules k (R ⊗[k] R) R,
      FinBimodCat.tensorMulRight k R, FinBimodCat.reassociate k R R R,
      FinBimodCat.reassociateInv k R R R, FinBimodCat.coinvariantsLeft k R, ?_,
      FinBimodCat.isAssociator_reassociate k R R R, ?_, ?_, ?_, ?_⟩
    · refine FinBimodCat.Composite.isInduced_of_fgModuleCat k
        (FinBimodCat.Composite.rightUnit (FinBimodCat.fgModuleCat k R))
        (FinBimodCat.Composite.fgModuleCat k R (R ⊗[k] R)) (𝟙 _) (FinBimodCat.selfDualUnit k R)
        (FinBimodCat.tensorMulRight k R) ?e ?he
      case e =>
        exact fun M V => FiniteModules.leftLineatorIso k V M (FiniteModules.mulModule k R) ≪≫
          (FiniteModules.rightLineatorIso k M (FiniteModules.mulModule k R) V).symm
      case he =>
        intro _ _ _ _ f g
        exact FiniteModules.tensorObj_actObj_hom_ext k fun _ _ _ => rfl
    · exact (FinBimodCat.nonempty_reassociateInv_comp_reassociate_iso k R R R).map
        fun e => ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
    · exact (FinBimodCat.nonempty_reassociate_comp_reassociateInv_iso k R R R).map
        fun e => ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩
    · refine FinBimodCat.Composite.isInduced_of_fgModuleCat k
        (FinBimodCat.Composite.fgModuleCat k (R ⊗[k] R) R)
        (FinBimodCat.Composite.leftUnit (FinBimodCat.fgModuleCat k R))
        (FinBimodCat.selfDualCounit k R) (𝟙 _) (FinBimodCat.coinvariantsLeft k R) ?e₂ ?he₂
      case e₂ => exact fun Q M => FiniteModules.coinvariantsLeftIso k Q M
      case he₂ =>
        intro _ _ _ _ f g
        exact FiniteModules.coinvariantsLeft_tensorObj_hom_ext k fun _ _ => rfl
    · exact ⟨isoOfNatIso k (FiniteModules.zigzagRightIso k R)⟩
  right_zigzag := by
    refine ⟨BimodCatC.modules k ((R ⊗[k] R) ⊗[k] R), BimodCatC.modules k (R ⊗[k] (R ⊗[k] R)),
      Composite.modules k (R ⊗[k] R) R, Composite.modules k R (R ⊗[k] R),
      FinBimodCat.tensorMulLeft k R, FinBimodCat.reassociate k R R R,
      FinBimodCat.coinvariantsRight k R,
      FinBimodCat.Composite.isInduced_actHom_id k R (R ⊗[k] R) (FiniteModules.mulModule k R),
      FinBimodCat.isAssociator_reassociate k R R R, ?_, ?_⟩
    · refine FinBimodCat.Composite.isInduced_of_fgModuleCat k
        (FinBimodCat.Composite.fgModuleCat k R (R ⊗[k] R))
        (FinBimodCat.Composite.rightUnit (FinBimodCat.fgModuleCat k R))
        (𝟙 _) (FinBimodCat.selfDualCounit k R) (FinBimodCat.coinvariantsRight k R) ?e₃ ?he₃
      case e₃ => exact fun M Q => FiniteModules.coinvariantsRightIso k M Q
      case he₃ =>
        intro _ _ _ _ f g
        exact FiniteModules.coinvariantsRight_tensorObj_hom_ext k fun _ _ => rfl
    · exact ⟨isoOfNatIso k (FiniteModules.zigzagLeftIso k R)⟩

/-- The self-adjunction of the modules over `R` has the unit and the counit of that in the
3-category of finite tensor categories. -/
theorem Adjunction.modules_toFunctor :
    (Adjunction.modules k R).unit.toFunctor =
        (FinBimodCat.Adjunction.fgModuleCat k R).unit.toFunctor ∧
      (Adjunction.modules k R).counit.toFunctor =
        (FinBimodCat.Adjunction.fgModuleCat k R).counit.toFunctor :=
  ⟨rfl, rfl⟩

/-- The constant chain through the modules over a commutative finite-dimensional algebra. -/
noncomputable def AdjunctionChain.modules : AdjunctionChain (BimodCatC.modules k R) where
  forward _ := BimodCatC.modules k R
  backward _ := BimodCatC.modules k R
  forward_zero := rfl
  adjunction _ := Adjunction.modules k R
  adjunction' _ := Adjunction.modules k R

attribute [local instance] FiniteModules.finite_dualNumber

/-- An adjunction whose counit does not have both adjoints: the coinvariants over the dual
numbers are not exact. -/
theorem Adjunction.not_hasBothAdjoints_counit_modules_dualNumber :
    ¬ HasBothAdjoints (Adjunction.modules k (DualNumber k)).counit := fun h =>
  FinBimodCat.not_preservesFiniteLimits_counit_fgModuleCat_dualNumber k h.preservesFiniteLimits

/-- Non-example: the units and counits of the constant chain through the modules over the dual
numbers do not lie in chains. -/
theorem AdjunctionChain.not_hasAdjointChains_modules_dualNumber :
    ¬ (AdjunctionChain.modules k (DualNumber k)).HasAdjointChains := fun h =>
  Adjunction.not_hasBothAdjoints_counit_modules_dualNumber k (h 0).2.1.hasBothAdjoints

/-- A chain of 1-morphisms does not make its units and counits lie in chains. -/
theorem AdjunctionChain.exists_not_hasAdjointChains :
    ∃ (F : BimodCatC k (TensorCatC.vect k) (TensorCatC.vect k)) (c : AdjunctionChain F),
      ¬ c.HasAdjointChains :=
  ⟨_, _, not_hasAdjointChains_modules_dualNumber k⟩

end Modules

/-- An adjunction of semisimple finite bimodule categories over semisimple middles is an
adjunction here, with the sides exchanged and unit and counit in chains. -/
theorem exists_adjunction_finBimodToCatC {k : Type w} [Field k] [PerfectField k]
    {A B : FinTensorCat.{w, w, w + 1} k} (hA : IsSemisimpleMiddle A) (hB : IsSemisimpleMiddle B)
    [IsSemisimple A.carrier] [IsSemisimple B.carrier] {F : FinBimodCat k A B}
    {G : FinBimodCat k B A} [IsSemisimple F.carrier] [IsSemisimple G.carrier]
    (a : FinBimodCat.Adjunction F G) :
    ∃ b : Adjunction (finBimodToCatC G) (finBimodToCatC F),
      HasAdjointChain b.unit ∧ HasAdjointChain b.counit :=
  exists_adjunction_of_finAdjunction hA hB a

end BimodCatC

namespace BimodCatC

/-- A 2-dualizable 1-morphism from `vect k` to itself is a semisimple finite abelian category. -/
theorem IsTwoDualizable.isFiniteAbelian_and_isSemisimple {k : Type w} [Field k]
    {M : BimodCatC k (TensorCatC.vect k) (TensorCatC.vect k)} (h : M.IsTwoDualizable) :
    IsFiniteAbelian k M.carrier ∧ IsSemisimple M.carrier := by
  obtain ⟨⟨_, a, hu, -⟩, -⟩ := h
  exact isFiniteAbelian_and_isSemisimple_of_adjunction a hu

/-- The modules over `k × k` have two simple objects without morphisms between them, so their
category is not that of the vector spaces. -/
theorem isEmpty_modules_prod_equivalence_vect (k : Type w) [Field k] :
    IsEmpty ((modules k (k × k)).carrier ≌ (TensorCatC.vect k).carrier) := by
  refine ⟨fun e => ?_⟩
  have : IsNoetherianRing (k × k) := IsNoetherianRing.of_finite k (k × k)
  let I := Submodule.span (k × k) {((1, 0) : k × k)}
  let J := Submodule.span (k × k) {((0, 1) : k × k)}
  have : Module.Finite (k × k) I := Module.Finite.iff_fg.2 (IsNoetherian.noetherian I)
  have : Module.Finite (k × k) J := Module.Finite.iff_fg.2 (IsNoetherian.noetherian J)
  let F : FGModuleCat.{w} (k × k) ≌ FGModuleCat.{w} k := e
  let v : I := ⟨(1, 0), Submodule.mem_span_singleton_self _⟩
  let u : J := ⟨(0, 1), Submodule.mem_span_singleton_self _⟩
  let M := FGModuleCat.of (k × k) I
  let N := FGModuleCat.of (k × k) J
  have hz : ∀ g : M ⟶ N, g = 0 := fun g => by
    refine InducedCategory.hom_ext (ModuleCat.hom_ext (LinearMap.ext fun (x : I) => ?_))
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 x.2
    have hx : ((1, 0) : k × k) • x = x := Subtype.ext <| by
      rw [Submodule.coe_smul, ← ha]; ext <;> simp
    have hy : ∀ y : J, ((1, 0) : k × k) • y = 0 := fun y => Subtype.ext <| by
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 y.2
      rw [Submodule.coe_smul, ← hb]; ext <;> simp
    change g.hom.hom x = 0
    rw [← hx, map_smul]
    exact hy _
  have nz : ∀ {X : FGModuleCat.{w} (k × k)} (x : X), x ≠ 0 →
      ∃ y : F.functor.obj X, y ≠ 0 := fun {X} x hx => by
    by_contra h
    push Not at h
    have h0 : 𝟙 (F.functor.obj X) = 0 := by
      ext y
      exact h y
    have hX : 𝟙 X = 0 := F.functor.map_injective (by rw [F.functor.map_id, h0, Functor.map_zero])
    exact hx (congrArg (fun f : X ⟶ X => f.hom.hom x) hX)
  have hv : v ≠ 0 := fun h => one_ne_zero (congrArg (fun t : I => t.1.1) h)
  have hw : u ≠ 0 := fun h => one_ne_zero (congrArg (fun t : J => t.1.2) h)
  obtain ⟨p, hp⟩ := nz (X := M) v hv
  obtain ⟨q, hq⟩ := nz (X := N) u hw
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k hp
  obtain ⟨g, hg⟩ := F.functor.map_surjective (FGModuleCat.ofHom (φ.smulRight q))
  rw [hz g, Functor.map_zero] at hg
  have h0 := congrArg (fun f => f.hom.hom p) hg
  exact smul_ne_zero hφ hq h0.symm

/-- Example: the modules over `k × k` are 2-dualizable. Their category has two simple objects
without morphisms between them, so it is not that of the identity 1-morphism of `vect k`. -/
theorem isTwoDualizable_modules_prod (k : Type w) [Field k] [PerfectField k] :
    (modules k (k × k)).IsTwoDualizable ∧
      IsEmpty ((modules k (k × k)).carrier ≌ (TensorCatC.vect k).carrier) := by
  refine ⟨?_, isEmpty_modules_prod_equivalence_vect k⟩
  have : IsSemisimple (FinTensorCat.vect k).carrier := fgModuleCat_isSemisimple
  have : IsSemisimple (FinBimodCat.fgModuleCat k (k × k)).carrier :=
    FiniteModules.isSemisimple_iff_isSemisimpleRing.2 inferInstance
  exact isTwoDualizable_finBimodToCatC isSemisimpleMiddle_vect isSemisimpleMiddle_vect
    (FinBimodCat.fgModuleCat k (k × k))

/-- The right adjoint of the regular left module of a tensor category is the regular right
module: it is free on one object. -/
theorem Adjunction.exists_free_generator {k : Type w} [Field k] {A : TensorCatC k}
    {M : BimodCatC k (TensorCatC.vect k) A} (hM : M.IsLeftRegular)
    {G : BimodCatC k A (TensorCatC.vect k)} (a : Adjunction M G) :
    ∃ g : G.carrier,
      ((MonoidalRightAction.curriedAction A.carrier G.carrier).flip.obj g).IsEquivalence := by
  obtain ⟨e, _, he⟩ := hM
  obtain ⟨g, -, -, hg⟩ :=
    exists_regular_adjoint_generator e he a (e.functor.objObjPreimageIso (𝟙_ A.carrier))
  exact ⟨g, hg⟩

/-- Non-example: the modules over `k × k`, of which the vector spaces are a retract, are not right
adjoint to the identity of `vect k`. -/
theorem Adjunction.isEmpty_regular_vect_modules_prod (k : Type w) [Field k] :
    IsEmpty (Adjunction (regular (TensorCatC.vect k)) (BimodCatC.modules k (k × k))) :=
  ⟨fun a => by
    obtain ⟨g, hg⟩ := a.exists_free_generator isLeftRegular_regular_vect
    exact (isEmpty_modules_prod_equivalence_vect k).false
      ((MonoidalRightAction.curriedAction (TensorCatC.vect k).carrier
        (BimodCatC.modules k (k × k)).carrier).flip.obj g).asEquivalence.symm⟩

/-- A left adjoint of the identity of a tensor category is generated by one object as a left module
category. -/
theorem Adjunction.exists_left_generator {k : Type w} [Field k] {A : TensorCatC k}
    {F : BimodCatC k A A} (a : Adjunction F (regular A)) :
    ∃ f₀ : F.carrier, ∀ f : F.carrier, ∃ x : A.carrier, Nonempty (f ≅ x ⊙ₗ f₀) :=
  a.exists_iso_action

/-- Non-example: nor are the modules over `k × k`, which have two simple objects, left adjoint to
the identity of `vect k`. -/
theorem Adjunction.isEmpty_modules_prod_regular_vect (k : Type w) [Field k] :
    IsEmpty (Adjunction (BimodCatC.modules k (k × k)) (regular (TensorCatC.vect k))) :=
  ⟨fun a => FiniteModules.not_exists_generator_prod k a.exists_left_generator⟩

/-- The unit and the counit of an adjunction `M ⊣ G` with a regular left module `M` are dual to one
another: there are objects with `g ⊠ m` under the unit and with the unit of the tensor category
under `m ⊠ g`. -/
theorem Adjunction.exists_dual_objects {k : Type w} [Field k] {A : TensorCatC k}
    {M : BimodCatC k (TensorCatC.vect k) A} (hM : M.IsLeftRegular)
    {G : BimodCatC k A (TensorCatC.vect k)} (a : Adjunction M G) :
    ∃ (m : M.carrier) (g : G.carrier),
      Nonempty (a.unit.toFunctor.obj (𝟙_ (TensorCatC.vect k).carrier) ≅
        (a.compGF.functor.functor.obj g).obj m) ∧
      Nonempty (a.counit.toFunctor.obj ((a.compFG.functor.functor.obj m).obj g) ≅
        𝟙_ A.carrier) := by
  obtain ⟨e, _, he⟩ := hM
  obtain ⟨g, hu, hc, -⟩ :=
    exists_regular_adjoint_generator e he a (e.functor.objObjPreimageIso (𝟙_ A.carrier))
  exact ⟨_, g, hu, hc⟩

/-- Over a perfect field the modules over a finite-dimensional algebra are 2-dualizable exactly
when the algebra is semisimple. -/
theorem isTwoDualizable_modules_iff (k : Type w) [Field k] [PerfectField k] (R : Type w) [Ring R]
    [Algebra k R] [Module.Finite k R] :
    (modules k R).IsTwoDualizable ↔ IsSemisimpleRing R := by
  have : IsNoetherianRing R := IsNoetherianRing.of_finite k R
  refine ⟨fun h => FiniteModules.isSemisimple_iff_isSemisimpleRing.1
    h.isFiniteAbelian_and_isSemisimple.2, fun hR => ?_⟩
  have : IsSemisimple (FinTensorCat.vect k).carrier := fgModuleCat_isSemisimple
  have : IsSemisimple (FinBimodCat.fgModuleCat k R).carrier :=
    FiniteModules.isSemisimple_iff_isSemisimpleRing.2 hR
  exact isTwoDualizable_finBimodToCatC isSemisimpleMiddle_vect isSemisimpleMiddle_vect
    (FinBimodCat.fgModuleCat k R)

/-- For modules one adjunction suffices: over a perfect field the modules over a
finite-dimensional algebra are 2-dualizable exactly when they have a right adjoint whose unit has
adjoints on both sides. -/
theorem isTwoDualizable_modules_iff_exists_adjunction (k : Type w) [Field k] [PerfectField k]
    (R : Type w) [Ring R] [Algebra k R] [Module.Finite k R] :
    (modules k R).IsTwoDualizable ↔
      ∃ (G : BimodCatC k (TensorCatC.vect k) (TensorCatC.vect k))
        (a : Adjunction (modules k R) G), HasBothAdjoints a.unit := by
  have : IsNoetherianRing R := IsNoetherianRing.of_finite k R
  refine ⟨fun h => ?_, fun ⟨_, a, hu⟩ => (isTwoDualizable_modules_iff k R).2 <|
    FiniteModules.isSemisimple_iff_isSemisimpleRing.1
      (isFiniteAbelian_and_isSemisimple_of_adjunction a hu).2⟩
  obtain ⟨⟨G, a, hu, -⟩, -⟩ := h
  exact ⟨G, a, hu⟩

attribute [local instance] FiniteModules.finite_dualNumber in
/-- Non-example: the modules over the dual numbers, which have adjoints on both sides, are not
2-dualizable. -/
theorem not_isTwoDualizable_modules_dualNumber (k : Type w) [Field k] :
    ¬ (BimodCatC.modules k (DualNumber k)).IsTwoDualizable := fun h =>
  FiniteModules.not_isSemisimple_dualNumber k h.isFiniteAbelian_and_isSemisimple.2

/-- Non-example: over an algebraically closed field no regular left module of the modules over
the dual numbers is 2-dualizable, these not being rigid. -/
theorem not_isTwoDualizable_dualNumberModules (k : Type w) [Field k] [IsAlgClosed k]
    {M : BimodCatC k (TensorCatC.vect k) (TensorCatC.dualNumberModules k)}
    (hM : M.IsLeftRegular) : ¬ M.IsTwoDualizable := fun h =>
  TensorCatC.not_rigid_dualNumberModules k (isMultifusion_of_isTwoDualizable hM h).rigid

end BimodCatC

namespace TensorCatC

/-- Example: the vector spaces over a field extension `K` of `k`. -/
noncomputable def extensionModules (k K : Type w) [Field k] [Field K] [Algebra k K] :
    TensorCatC k :=
  haveI := fgModuleCat_monoidalLinear_of_commRing k K
  { carrier := FGModuleCat.{w} K
    tensor_bilinear :=
      ⟨fun X => ⟨inferInstanceAs (tensorLeft X).Additive,
          inferInstanceAs ((tensorLeft X).Linear k),
          haveI := preservesFiniteColimits_tensorRight_fgModuleCat X
          preservesFiniteColimits_of_natIso
            (BraidedCategory.tensorLeftIsoTensorRight X).symm⟩,
        fun Y => ⟨inferInstanceAs (tensorRight Y).Additive,
          inferInstanceAs ((tensorRight Y).Linear k),
          preservesFiniteColimits_tensorRight_fgModuleCat Y⟩⟩ }

/-- The unit of `extensionModules k K` is not zero. -/
theorem not_isZero_unit_extensionModules (k K : Type w) [Field k] [Field K] [Algebra k K] :
    ¬ IsZero (𝟙_ (extensionModules k K).carrier) :=
  fun h => fgModuleCat_id_unit_ne_zero K (h.eq_of_src _ _)

/-- The field `K` acts on the unit of `extensionModules k K` by scalars. -/
noncomputable def extensionScalars (k K : Type w) [Field k] [Field K] [Algebra k K] :
    K →ₐ[k] End (𝟙_ (extensionModules k K).carrier) :=
  haveI : IsScalarTower k K (𝟙_ (FGModuleCat.{w} K) ⟶ 𝟙_ (FGModuleCat.{w} K)) :=
    ⟨fun c r f => by
      apply FGModuleCat.hom_ext
      refine LinearMap.ext fun x => ?_
      change (c • r) • f.hom.hom x = algebraMap k K c • (r • f.hom.hom x)
      rw [smul_smul, Algebra.smul_def c r]⟩
  haveI : IsScalarTower k K (End (𝟙_ (FGModuleCat.{w} K))) :=
    inferInstanceAs (IsScalarTower k K (𝟙_ (FGModuleCat.{w} K) ⟶ 𝟙_ (FGModuleCat.{w} K)))
  show K →ₐ[k] End (𝟙_ (FGModuleCat.{w} K)) from
    (Algebra.ofId K (End (𝟙_ (FGModuleCat.{w} K)))).restrictScalars k

/-- The rational functions are an infinite extension. -/
theorem not_finite_ratFunc (k : Type w) [Field k] : ¬ Module.Finite k (RatFunc k) := fun h => by
  have := Module.Finite.of_injective
    (IsScalarTower.toAlgHom k (Polynomial k) (RatFunc k)).toLinearMap
    (IsFractionRing.injective (Polynomial k) (RatFunc k))
  exact Polynomial.not_finite this

end TensorCatC

namespace BimodCatC

variable {k : Type w} [Field k]

/-- Non-example: the regular left module of vector spaces over an infinite extension has no left
adjoint. -/
theorem isEmpty_leftAdjoint_extensionModules {K : Type w} [Field K] [Algebra k K]
    (hK : ¬ Module.Finite k K)
    {M : BimodCatC k (TensorCatC.vect k) (TensorCatC.extensionModules k K)}
    (hM : M.IsLeftRegular) (G : BimodCatC k (TensorCatC.extensionModules k K) (TensorCatC.vect k)) :
    IsEmpty (Adjunction G M) :=
  ⟨fun a => by
    obtain ⟨m, hm⟩ := hM.exists_not_isZero (TensorCatC.not_isZero_unit_extensionModules k K)
    exact hm (a.isZero_of_isZero_left
      (a.isZero_of_infinite_extension hK (Iso.refl _) (TensorCatC.extensionScalars k K)) m)⟩

/-- Non-example: that module lies in no chain of adjunctions. -/
theorem isEmpty_adjunctionChain_extensionModules {K : Type w} [Field K] [Algebra k K]
    (hK : ¬ Module.Finite k K)
    {M : BimodCatC k (TensorCatC.vect k) (TensorCatC.extensionModules k K)}
    (hM : M.IsLeftRegular) : IsEmpty (AdjunctionChain M) :=
  ⟨fun c => c.nonempty_adjunctions.2.elim
    (isEmpty_leftAdjoint_extensionModules hK hM _).false⟩

/-- Non-example: nor is it 2-dualizable. -/
theorem not_isTwoDualizable_extensionModules {K : Type w} [Field K] [Algebra k K]
    (hK : ¬ Module.Finite k K)
    {M : BimodCatC k (TensorCatC.vect k) (TensorCatC.extensionModules k K)}
    (hM : M.IsLeftRegular) : ¬ M.IsTwoDualizable := fun ⟨_, G, a, _⟩ =>
  (isEmpty_leftAdjoint_extensionModules hK hM G).false a

/-- Non-example: over every field some 1-morphism lies in no chain of adjunctions, the regular
left module of the vector spaces over the rational functions. -/
theorem AdjunctionChain.exists_isEmpty (k : Type w) [Field k] :
    ∃ (A : TensorCatC k) (M : BimodCatC k (TensorCatC.vect k) A), IsEmpty (AdjunctionChain M) := by
  obtain ⟨M, hM⟩ := exists_isLeftRegular (TensorCatC.extensionModules k (RatFunc k))
  exact ⟨_, M, isEmpty_adjunctionChain_extensionModules (TensorCatC.not_finite_ratFunc k) hM⟩

/-- Over every field some 1-morphism is not 2-dualizable. -/
theorem exists_not_isTwoDualizable (k : Type w) [Field k] :
    ∃ (A : TensorCatC k) (M : BimodCatC k (TensorCatC.vect k) A),
      M.IsLeftRegular ∧ ¬ M.IsTwoDualizable := by
  obtain ⟨M, hM⟩ := exists_isLeftRegular (TensorCatC.extensionModules k (RatFunc k))
  exact ⟨_, M, hM, not_isTwoDualizable_extensionModules (TensorCatC.not_finite_ratFunc k) hM⟩

/-- The link with the 3-category of finite tensor categories: a chain of adjunctions through a
finite bimodule category is one here. It is read backwards, as source and target are exchanged. -/
theorem AdjunctionChain.exists_of_finBimodCat {A B : FinTensorCat.{w, w, w + 1} k}
    {M : FinBimodCat k A B} (c : FinBimodCat.AdjunctionChain M) :
    ∃ d : AdjunctionChain (finBimodToCatC M), ∀ n : ℤ,
      d.forward n = finBimodToCatC (c.forward (-n)) ∧
        d.backward n = finBimodToCatC (c.backward (-n - 1)) :=
  ⟨finAdjunctionChainToCatC c, fun _ => ⟨rfl, rfl⟩⟩

end BimodCatC

end HigherFusion
