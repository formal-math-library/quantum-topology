import Canon.AlgebraicTopology.TQFT.FiniteGauge
import Canon.AlgebraicTopology.EilenbergMacLane.KG1
import Canon.Lemmas.Covering.SemilocallySimplyConnected
import Canon.Lemmas.FiniteGauge.BaseChange
import Canon.Lemmas.FiniteGauge.PartitionFunction
import Canon.Lemmas.FiniteGauge.SimplyConnected
import Canon.Lemmas.FiniteGauge.SmoothBundleMap
import Canon.Lemmas.FiniteGauge.Torus
import Canon.Lemmas.FiniteGauge.TrivializationBridge
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Analysis.Complex.Circle
import Mathlib.Data.ZMod.Basic

open CategoryTheory MulOpposite Topology.Homotopy
open scoped ENNReal Topology

universe u v

noncomputable section

namespace PrincipalBundle

variable (F : Type) [Group F] [TopologicalSpace F] [DiscreteTopology F]

/-- The trivial principal `F`-bundle `pt × F → pt` over a point. -/
abbrev trivialOverPoint : PrincipalBundle.{0} F PUnit :=
  letI : MulAction Fᵐᵒᵖ (PUnit × F) :=
    { smul a x := (x.1, x.2 * a.unop)
      one_smul x := Prod.ext rfl (mul_one x.2)
      mul_smul a b x := Prod.ext rfl (mul_assoc _ _ _).symm }
  haveI : ContinuousSMul Fᵐᵒᵖ (PUnit × F) := ⟨continuous_of_discreteTopology⟩
  { E := PUnit × F
    proj := Prod.fst
    proj_smul := fun _ _ => rfl
    exists_trivialization := fun _ => ⟨
      { toOpenPartialHomeomorph := (Homeomorph.refl (PUnit × F)).toOpenPartialHomeomorph
        baseSet := Set.univ
        open_baseSet := isOpen_univ
        source_eq := by
          simp only [Homeomorph.refl_toOpenPartialHomeomorph,
            OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_source, Set.preimage_univ]
        target_eq := by
          simp only [Homeomorph.refl_toOpenPartialHomeomorph,
            OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_target, Set.univ_prod_univ]
        proj_toFun := fun _ _ => rfl }, trivial, fun _ _ _ => rfl⟩ }

/-- Left translation by `g` on the trivial bundle over a point. -/
def leftMul (g : F) : trivialOverPoint F ⟶ trivialOverPoint F :=
  Hom.mk ⟨fun x : PUnit × F => (x.1, g * x.2), continuous_of_discreteTopology⟩ (fun _ => rfl)
    (fun _ _ => Prod.ext rfl (mul_assoc _ _ _).symm)

/-- `F ≃ Aut(pt × F)` in `BunF(pt)`, `g ↦` left translation by `g`. -/
def autEquiv : F ≃ ((⟨trivialOverPoint F⟩ : Bun F PUnit) ⟶ ⟨trivialOverPoint F⟩) where
  toFun g := ⟨{ hom := leftMul F g, inv := leftMul F g⁻¹
                hom_inv_id := Hom.ext (ContinuousMap.ext fun x =>
                  Prod.ext rfl (inv_mul_cancel_left g x.2))
                inv_hom_id := Hom.ext (ContinuousMap.ext fun x =>
                  Prod.ext rfl (mul_inv_cancel_left g x.2)) }⟩
  invFun α := (Hom.toFun α.iso.hom ((PUnit.unit, (1 : F)) : PUnit × F)).2
  left_inv g := mul_one g
  right_inv α := Core.hom_ext (Hom.ext (ContinuousMap.ext fun x => by
    have h := Hom.map_smul α.iso.hom (op x.2) ((PUnit.unit, (1 : F)) : PUnit × F)
    have hx : (op x.2 • ((PUnit.unit, (1 : F)) : PUnit × F) : (trivialOverPoint F).E) = x :=
      Prod.ext rfl (one_mul x.2)
    rw [hx] at h
    exact Prod.ext rfl (congrArg Prod.snd h).symm))

/-- Test (`π₁ BunF(pt) = F`): the automorphism group of the trivial `F`-bundle over a point has
the order of `F`. Catches morphisms that are not required to be equivariant (all permutations of
the fibre), a groupoid recording only isomorphism classes, and morphisms moving the base.
Catalogue: qt-def-category-groupoid-of-bundles-over-m-and-its-set-of-equivalen. -/
theorem natCard_aut_trivialOverPoint :
    Nat.card ((⟨trivialOverPoint F⟩ : Bun F PUnit) ⟶ ⟨trivialOverPoint F⟩) = Nat.card F :=
  (Nat.card_congr (autEquiv F)).symm

/-- Non-instance of discreteness: for `g ≠ 1`, left translation by `g` is an automorphism of the
trivial bundle over a point different from the identity (`BunF(pt)` is not a set).
Catalogue: qt-def-category-groupoid-of-bundles-over-m-and-its-set-of-equivalen. -/
theorem autEquiv_ne_id {g : F} (hg : g ≠ 1) : autEquiv F g ≠ 𝟙 _ := fun h => hg <| by
  have := congrArg (autEquiv F).symm h
  rw [Equiv.symm_apply_apply] at this
  exact this

end PrincipalBundle

namespace PrincipalBundle

section Helpers

variable {F : Type} [Group F] [TopologicalSpace F] {X : Type} [TopologicalSpace X]

/-- An `F`-equivariant homeomorphism of total spaces over the base is an isomorphism of
principal bundles. -/
def isoOfHomeomorph {P Q : PrincipalBundle.{0} F X} (φ : P.E ≃ₜ Q.E)
    (hproj : ∀ p, Q.proj (φ p) = P.proj p) (hsmul : ∀ (g : Fᵐᵒᵖ) p, φ (g • p) = g • φ p) :
    P ≅ Q where
  hom := Hom.mk ⟨φ, φ.continuous⟩ hproj hsmul
  inv := Hom.mk ⟨φ.symm, φ.symm.continuous⟩
    (fun q => (hproj (φ.symm q)).symm.trans (congrArg Q.proj (φ.apply_symm_apply q)))
    (fun g q => φ.injective (by
      change φ (φ.symm (g • q)) = φ (g • φ.symm q)
      rw [hsmul, φ.apply_symm_apply, φ.apply_symm_apply]))
  hom_inv_id := Hom.ext (ContinuousMap.ext fun p => φ.symm_apply_apply p)
  inv_hom_id := Hom.ext (ContinuousMap.ext fun q => φ.apply_symm_apply q)

/-- Principal bundles over an empty base are all isomorphic (their total spaces are
empty). -/
def isoOfIsEmpty [IsEmpty X] (P Q : PrincipalBundle.{0} F X) : P ≅ Q :=
  haveI : IsEmpty P.E := ⟨fun p => isEmptyElim (P.proj p)⟩
  haveI : IsEmpty Q.E := ⟨fun q => isEmptyElim (Q.proj q)⟩
  isoOfHomeomorph (Homeomorph.empty) (fun p => isEmptyElim p) (fun _ p => isEmptyElim p)

/-- Over an empty base there is at most one map between two bundles. -/
instance subsingleton_hom_of_isEmpty [DiscreteTopology F] [IsEmpty X] (P Q : Bun F X) :
    Subsingleton (P ⟶ Q) :=
  ⟨fun _ _ => Core.hom_ext (Hom.ext (ContinuousMap.ext fun p => isEmptyElim (P.of.proj p)))⟩

variable (F X) in
/-- The principal bundle over an empty base with total space the base. -/
def ofIsEmpty [IsEmpty X] : PrincipalBundle.{0} F X :=
  letI : MulAction Fᵐᵒᵖ X :=
    { smul _ p := p
      one_smul _ := rfl
      mul_smul _ _ _ := rfl }
  haveI : ContinuousSMul Fᵐᵒᵖ X := ⟨continuous_snd⟩
  { E := X
    proj := id
    proj_smul := fun _ _ => rfl
    exists_trivialization := fun b => isEmptyElim b }

/-- Over an empty base, `BunF` has exactly one isomorphism class. -/
instance uniqueIsoClassesOfIsEmpty [DiscreteTopology F] [IsEmpty X] :
    Unique (Quotient (isIsomorphicSetoid (Bun F X))) where
  default := Quotient.mk _ ⟨ofIsEmpty F X⟩
  uniq c := Quotient.inductionOn c fun P =>
    Quotient.sound ⟨asIso (⟨isoOfIsEmpty P.of (ofIsEmpty F X)⟩ : P ⟶ ⟨ofIsEmpty F X⟩)⟩

/-- A map between the restrictions of two bundles to the whole base is the restriction
of a map between the bundles. -/
def homOfRestrictUniv {P Q : PrincipalBundle.{0} F X}
    (ρ : (restrictFunctor Set.univ).obj P ⟶ (restrictFunctor Set.univ).obj Q) : P ⟶ Q :=
  Hom.mk ⟨fun p => (Hom.toFun ρ ⟨p, trivial⟩).1,
      continuous_subtype_val.comp ((Hom.toFun ρ).continuous.comp
        (continuous_id.subtype_mk fun _ => trivial))⟩
    (fun p => congrArg Subtype.val (Hom.proj_comp ρ ⟨p, trivial⟩))
    (fun g p => congrArg Subtype.val (Hom.map_smul ρ g ⟨p, trivial⟩))

/-- Restricting `homOfRestrictUniv ρ` to the whole base gives `ρ` back. -/
theorem restrictFunctor_map_homOfRestrictUniv {P Q : PrincipalBundle.{0} F X}
    (ρ : (restrictFunctor Set.univ).obj P ⟶ (restrictFunctor Set.univ).obj Q) :
    (restrictFunctor Set.univ).map (homOfRestrictUniv ρ) = ρ :=
  Hom.ext (ContinuousMap.ext fun _ => rfl)

/-- A map of bundles is determined by its restriction to the whole base. -/
theorem eq_of_restrictFunctor_univ_map_eq {P Q : PrincipalBundle.{0} F X} {f g : P ⟶ Q}
    (h : (restrictFunctor Set.univ).map f = (restrictFunctor Set.univ).map g) : f = g :=
  Hom.ext (ContinuousMap.ext fun p =>
    congrArg Subtype.val (DFunLike.congr_fun (congrArg Hom.toFun h)
      (⟨p, trivial⟩ : P.proj ⁻¹' Set.univ)))

/-- An isomorphism between the restrictions of two bundles to the whole base is the
restriction of an isomorphism between the bundles. -/
def isoOfRestrictUniv {P Q : PrincipalBundle.{0} F X}
    (ρ : (restrictFunctor Set.univ).obj P ≅ (restrictFunctor Set.univ).obj Q) : P ≅ Q where
  hom := homOfRestrictUniv ρ.hom
  inv := homOfRestrictUniv ρ.inv
  hom_inv_id := eq_of_restrictFunctor_univ_map_eq (by
    rw [Functor.map_comp, restrictFunctor_map_homOfRestrictUniv,
      restrictFunctor_map_homOfRestrictUniv, ρ.hom_inv_id, CategoryTheory.Functor.map_id])
  inv_hom_id := eq_of_restrictFunctor_univ_map_eq (by
    rw [Functor.map_comp, restrictFunctor_map_homOfRestrictUniv,
      restrictFunctor_map_homOfRestrictUniv, ρ.inv_hom_id, CategoryTheory.Functor.map_id])

/-- Two principal bundles over a base with at most one point are isomorphic, through
their local trivialisations at the point. -/
theorem nonempty_iso_of_subsingleton [Subsingleton X] (P Q : PrincipalBundle.{0} F X) :
    Nonempty (P ≅ Q) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨b⟩⟩
  · exact ⟨isoOfIsEmpty P Q⟩
  obtain ⟨e, hb, he⟩ := P.exists_trivialization b
  obtain ⟨e', hb', he'⟩ := Q.exists_trivialization b
  have hbase : e.baseSet = Set.univ :=
    Set.eq_univ_of_forall fun c => Subsingleton.elim b c ▸ hb
  have hbase' : e'.baseSet = Set.univ :=
    Set.eq_univ_of_forall fun c => Subsingleton.elim b c ▸ hb'
  have hs : e.source = Set.univ := by rw [e.source_eq, hbase, Set.preimage_univ]
  have ht : e.target = Set.univ := by rw [e.target_eq, hbase, Set.univ_prod_univ]
  have hs' : e'.source = Set.univ := by rw [e'.source_eq, hbase', Set.preimage_univ]
  have ht' : e'.target = Set.univ := by rw [e'.target_eq, hbase', Set.univ_prod_univ]
  let φ := e.toOpenPartialHomeomorph.toHomeomorphOfSourceEqUnivTargetEqUniv hs ht
  let φ' := e'.toOpenPartialHomeomorph.toHomeomorphOfSourceEqUnivTargetEqUniv hs' ht'
  have hφ (g : Fᵐᵒᵖ) (p : P.E) : φ (g • p) = ((φ p).1, (φ p).2 * g.unop) :=
    Prod.ext (Subsingleton.elim _ _) (he p (hs ▸ Set.mem_univ p) g.unop)
  have hφ' (g : Fᵐᵒᵖ) (q : Q.E) : φ' (g • q) = ((φ' q).1, (φ' q).2 * g.unop) :=
    Prod.ext (Subsingleton.elim _ _) (he' q (hs' ▸ Set.mem_univ q) g.unop)
  refine ⟨isoOfHomeomorph (φ.trans φ'.symm) (fun _ => Subsingleton.elim _ _) fun g p => ?_⟩
  apply φ'.injective
  rw [hφ', Homeomorph.trans_apply, Homeomorph.trans_apply, φ'.apply_symm_apply,
    φ'.apply_symm_apply, hφ]

end Helpers

variable (F : Type) [Group F] [TopologicalSpace F] [DiscreteTopology F]

/-- Every principal `F`-bundle over a point is isomorphic to the trivial one, through
its local trivialisation at the point. -/
def isoTrivialOverPoint (P : PrincipalBundle.{0} F PUnit) : P ≅ trivialOverPoint F :=
  let h := P.exists_trivialization PUnit.unit
  have hb : h.choose.baseSet = Set.univ := Set.eq_univ_of_forall fun _ => h.choose_spec.1
  have hs : h.choose.source = Set.univ := by rw [h.choose.source_eq, hb, Set.preimage_univ]
  have ht : h.choose.target = Set.univ := by rw [h.choose.target_eq, hb, Set.univ_prod_univ]
  isoOfHomeomorph (h.choose.toOpenPartialHomeomorph.toHomeomorphOfSourceEqUnivTargetEqUniv hs ht)
    (fun _ => rfl) (fun g p => Prod.ext rfl (h.choose_spec.2 p (hs ▸ Set.mem_univ p) g.unop))

/-- `F ≃ Aut P` for every bundle `P` over a point, transported from `autEquiv`. -/
def autEquivPoint (P : Bun F PUnit.{1}) : F ≃ (P ⟶ P) :=
  let e := asIso (⟨isoTrivialOverPoint F P.of⟩ : P ⟶ ⟨trivialOverPoint F⟩)
  (autEquiv F).trans (e.homCongr e).symm

/-- Test (`C̄_M` is finite for a compact manifold `M`, at the compact `0`-manifold `M = pt`):
every principal `F`-bundle over a point is trivial, so `BunF(pt)` has one isomorphism class.
Catches a carrier with more objects over a point than the principal bundles (for instance
`F`-spaces over `pt` without local trivialisations, such as `F ⊔ F`).
Catalogue: qt-def-category-groupoid-of-bundles-over-m-and-its-set-of-equivalen. -/
instance subsingleton_isoClasses_point :
    Subsingleton (Quotient (isIsomorphicSetoid (Bun F PUnit.{1}))) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun P Q => Quotient.sound
    ⟨asIso (⟨(isoTrivialOverPoint F P.of).trans (isoTrivialOverPoint F Q.of).symm⟩ : P ⟶ Q)⟩⟩

/-- Degenerate case (empty base): `BunF(∅)` has exactly one isomorphism class (the empty bundle).
Catches a groupoid with no objects over the empty space (which would make `Z_F(∅) = 0`).
Catalogue: qt-def-category-groupoid-of-bundles-over-m-and-its-set-of-equivalen. -/
theorem natCard_isoClasses_pempty :
    Nat.card (Quotient (isIsomorphicSetoid (Bun F PEmpty.{1}))) = 1 :=
  Nat.card_unique

end PrincipalBundle

namespace DijkgraafWitten

open PrincipalBundle

variable (F : Type) [Group F] [TopologicalSpace F] [DiscreteTopology F]

/-- `BunF(pt)` has one isomorphism class. -/
instance uniqueIsoClassesPoint : Unique (Quotient (isIsomorphicSetoid (Bun F PUnit.{1}))) :=
  uniqueOfSubsingleton (Quotient.mk _ ⟨trivialOverPoint F⟩)

/-- `Z_F(pt) = 1/|F|`, the groupoid cardinality of `BunF(pt) ≃ BF`.
Catches the count of isomorphism classes (`1`), weighting by `|Aut P|` (`|F|`) and automorphisms
that are not the deck transformations of the bundle.
Catalogue: qt-con-finite-gauge-theory-untwisted-dijkgraaf-witten-theory. -/
theorem partitionFunction_point [Fintype F] :
    partitionFunction F PUnit.{1} = (Fintype.card F : ℝ≥0∞)⁻¹ := by
  rw [partitionFunction, Groupoid.card, tsum_fintype, Fintype.sum_unique,
    ← ENat.card_congr (autEquivPoint F _), ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]

/-- Degenerate case: `Z_F(∅) = 1` for the empty manifold (one bundle, with one automorphism).
Catalogue: qt-con-finite-gauge-theory-untwisted-dijkgraaf-witten-theory. -/
theorem partitionFunction_pempty : partitionFunction F PEmpty.{1} = 1 := by
  rw [partitionFunction, Groupoid.card, tsum_fintype, Fintype.sum_unique]
  let _ (P : Bun F PEmpty.{1}) : Unique (P ⟶ P) := uniqueOfSubsingleton (𝟙 P)
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_unique, Nat.cast_one, ENat.toENNReal_one,
    inv_one]

/-- Test (the point as a bordism from itself to the empty set): `Z_F(pt) : Z_F(pt) → Z_F(∅)`
sends the constant function `1` to `1/|F|` (one bundle over `pt`, whose `|F|` automorphisms are
all trivial over the empty outgoing boundary). Catches swapping the incoming and outgoing
boundaries (which gives `1`) and restrictions that ignore the subspace.
Catalogue: qt-con-finite-gauge-theory-untwisted-dijkgraaf-witten-theory. -/
theorem bordismMap_point_empty [Fintype F] (y) :
    bordismMap F (Set.univ : Set PUnit.{1}) ∅ (fun _ => 1) y = (Fintype.card F : ℂ)⁻¹ := by
  let r := (restrictFunctor (F := F) (∅ : Set PUnit.{1})).core
  let a : CostructuredArrow r y.out :=
    CostructuredArrow.mk (⟨isoOfIsEmpty _ _⟩ : r.obj ⟨trivialOverPoint F⟩ ⟶ y.out)
  let _ : Unique (Quotient (isIsomorphicSetoid (CostructuredArrow r y.out))) :=
    { default := Quotient.mk _ a
      uniq := fun c => Quotient.inductionOn c fun b => Quotient.sound
        ⟨CostructuredArrow.isoMk (asIso (⟨(isoTrivialOverPoint F b.left.of).trans
          (isoTrivialOverPoint F (trivialOverPoint F)).symm⟩ : b.left ⟶ a.left))
          (Subsingleton.elim _ _)⟩ }
  have hcard (b : CostructuredArrow r y.out) : Nat.card (b ⟶ b) = Fintype.card F := by
    let e : (b ⟶ b) ≃ (b.left ⟶ b.left) :=
      { toFun := fun m => m.left
        invFun := fun α => CostructuredArrow.homMk α (Subsingleton.elim _ _)
        left_inv := fun m => CostructuredArrow.hom_ext _ _ rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr (e.trans (autEquivPoint F b.left).symm), Nat.card_eq_fintype_card]
  change Groupoid.pushPull _ r _ y = _
  rw [Groupoid.pushPull, tsum_fintype, Fintype.sum_unique, hcard, mul_one]

/-- Pull-push along a functor `r₀` and the restriction to the whole point. The pairs
`(Q, φ)` of a bundle `Q` over the point and an isomorphism `φ` from the restriction of `Q` to a
given bundle form one isomorphism class, and a pair has no automorphism but the identity, so the
sum has one term, of weight `1`. -/
theorem pushPull_restrictFunctor_univ_point {G : Type 1} [Groupoid.{0} G]
    (r₀ : Bun F PUnit.{1} ⥤ G) (f : Quotient (isIsomorphicSetoid G) → ℂ)
    (y : Quotient (isIsomorphicSetoid (Bun F (Set.univ : Set PUnit.{1})))) :
    ∃ Q : Bun F PUnit.{1},
      Nonempty ((restrictFunctor (Set.univ : Set PUnit.{1})).core.obj Q ⟶ y.out) ∧
      Groupoid.pushPull r₀ (restrictFunctor (Set.univ : Set PUnit.{1})).core f y =
        f (Quotient.mk _ (r₀.obj Q)) := by
  let r := (restrictFunctor (F := F) (Set.univ : Set PUnit.{1})).core
  have hfull (A B : Bun F PUnit.{1}) (ρ : r.obj B ⟶ r.obj A) : ∃ ψ : B ⟶ A, r.map ψ = ρ :=
    ⟨⟨isoOfRestrictUniv (P := B.of) (Q := A.of) ρ.iso⟩,
      Core.hom_ext (restrictFunctor_map_homOfRestrictUniv (P := B.of) (Q := A.of) ρ.iso.hom)⟩
  have hfaithful (A B : Bun F PUnit.{1}) (ψ ψ' : B ⟶ A) (h : r.map ψ = r.map ψ') : ψ = ψ' :=
    Core.hom_ext (eq_of_restrictFunctor_univ_map_eq (congrArg (fun m => m.iso.hom) h))
  obtain ⟨e₀⟩ := nonempty_iso_of_subsingleton
    ((restrictFunctor Set.univ).obj (trivialOverPoint F)) y.out.of
  let a : CostructuredArrow r y.out :=
    CostructuredArrow.mk (Y := (⟨trivialOverPoint F⟩ : Bun F PUnit.{1})) ⟨e₀⟩
  have hiso (b : CostructuredArrow r y.out) : Nonempty (b ≅ a) := by
    obtain ⟨ψ, hψ⟩ := hfull a.left b.left (b.hom ≫ Groupoid.inv a.hom)
    refine ⟨CostructuredArrow.isoMk (asIso ψ) ?_⟩
    change r.map ψ ≫ a.hom = b.hom
    rw [hψ, Category.assoc, Groupoid.inv_comp, Category.comp_id]
  let _ : Unique (Quotient (isIsomorphicSetoid (CostructuredArrow r y.out))) :=
    { default := Quotient.mk _ a
      uniq := fun c => Quotient.inductionOn c fun b => Quotient.sound (hiso b) }
  have haut (b : CostructuredArrow r y.out) : Nat.card (b ⟶ b) = 1 := by
    have : Nonempty (b ⟶ b) := ⟨𝟙 b⟩
    have : Subsingleton (b ⟶ b) := ⟨fun α β => by
      refine CostructuredArrow.hom_ext _ _ (hfaithful _ _ _ _ ?_)
      have hα := CostructuredArrow.w α
      have hβ := CostructuredArrow.w β
      have h := congrArg (· ≫ Groupoid.inv b.hom) (hα.trans hβ.symm)
      simpa only [Category.assoc, Groupoid.comp_inv, Category.comp_id] using h⟩
    exact Nat.card_unique
  let c := Quotient.out (default : Quotient (isIsomorphicSetoid (CostructuredArrow r y.out)))
  refine ⟨c.left, ⟨c.hom⟩, ?_⟩
  rw [Groupoid.pushPull, tsum_fintype, Fintype.sum_unique, haut, Nat.cast_one, inv_one, one_mul]

/-- The point as a bordism from the empty set to itself: `Z_F(pt) : Z_F(∅) → Z_F(pt)` sends a
function `f` to the constant function with the value of `f` at the bundle over the empty set.
Over the point there is one class of pairs `(Q, φ)`, a bundle `Q` with an isomorphism `φ` from
`Q` to the given bundle on the outgoing boundary, and an automorphism of `Q` that is the
identity over the outgoing boundary, here all of the point, is the identity: the weight is `1`
and not `1 / #F`, the weight of `Q` with all of its automorphisms. -/
theorem bordismMap_empty_point (f : stateSpace F (∅ : Set PUnit.{1}))
    (y : Quotient (isIsomorphicSetoid (Bun F (Set.univ : Set PUnit.{1})))) :
    bordismMap F ∅ Set.univ f y = f default := by
  obtain ⟨Q, -, hQ⟩ := pushPull_restrictFunctor_univ_point F
    (restrictFunctor (F := F) (∅ : Set PUnit.{1})).core f y
  exact hQ.trans (congrArg f (Subsingleton.elim _ _))

/-- The point as a bordism from itself to itself, with the whole point as incoming and as
outgoing part: `Z_F` of it is the identity map of `Z_F(pt)`, as for a cylinder. With each bundle
weighted by all of its automorphisms the map would be the division by `#F`. -/
theorem bordismMap_point_point (f : stateSpace F (Set.univ : Set PUnit.{1}))
    (y : Quotient (isIsomorphicSetoid (Bun F (Set.univ : Set PUnit.{1})))) :
    bordismMap F Set.univ Set.univ f y = f y := by
  obtain ⟨Q, ⟨e⟩, hQ⟩ := pushPull_restrictFunctor_univ_point F
    (restrictFunctor (F := F) (Set.univ : Set PUnit.{1})).core f y
  have hy : Quotient.mk (isIsomorphicSetoid (Bun F (Set.univ : Set PUnit.{1})))
      ((restrictFunctor (Set.univ : Set PUnit.{1})).core.obj Q) = y :=
    (Quotient.sound (⟨asIso e⟩ : IsIsomorphic _ _)).trans (Quotient.out_eq y)
  exact hQ.trans (congrArg f hy)

/-- The value on a closed connected manifold `M` of any dimension `n`, for a finite group `F`:
`Z_F(M) = #Hom(π₁(M, x), F) / #F`, the count of the group homomorphisms `π₁(M, x) →* F` over
the order of `F`. The bundles given by local trivialisations are compared with the quotient
coverings of `FiniteGauge.PrincipalBundleB`, which over `M` are classified by their holonomy. -/
theorem partitionFunction_eq_card_monoidHom_div_card [Finite F] (n : ℕ) (M : Type)
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (x : M) :
    partitionFunction F M =
      (Nat.card (FundamentalGroup M x →* F) : ℝ≥0∞) / (Nat.card F : ℝ≥0∞) := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have hS : SemilocallySimplyConnected M :=
    ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin n)) M
  have : Finite (Quotient (isIsomorphicSetoid (FiniteGauge.PrincipalBundleB F M))) :=
    FiniteGauge.PrincipalBundleB.finite_isoClass_of_compactSpace F n M
  have : Finite (ConnectedComponents M) :=
    ChartedSpace.finite_connectedComponents (EuclideanSpace ℝ (Fin n)) M
  rw [partitionFunction_eq_ofReal_finiteGauge F M fun Q => Q.finite_aut,
    FiniteGauge.partitionFunction_eq_card_div_card hS x]
  have hF : (0 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast Nat.card_pos
  push_cast
  rw [ENNReal.ofReal_div_of_pos hF, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

/-- The value on the circle is `1`, for every finite group `F`: a homomorphism from the
fundamental group `ℤ` is the choice of an element of `F`. -/
theorem partitionFunction_circle [Finite F] : partitionFunction F Circle = 1 := by
  rw [partitionFunction_eq_card_monoidHom_div_card F 1 Circle 1,
    Nat.card_congr ((Circle.fundamentalGroupEquiv 1).monoidHomCongrLeftEquiv.trans
      (zpowersHom F).symm)]
  exact ENNReal.div_self (Nat.cast_ne_zero.2 Nat.card_pos.ne') (ENNReal.natCast_ne_top _)

/-- The value on the torus is the number of conjugacy classes of `F`, for every finite group
`F`: there are `#F` times as many commuting pairs of elements of `F`. -/
theorem partitionFunction_torus [Finite F] :
    partitionFunction F (Circle × Circle) = (Nat.card (ConjClasses F) : ℝ≥0∞) := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (Circle × Circle) :=
    prodChartedSpace (EuclideanSpace ℝ (Fin 1)) Circle (EuclideanSpace ℝ (Fin 1)) Circle
  have : LocallyPathConnectedSpace (Circle × Circle) :=
    ChartedSpace.locallyPathConnectedSpace
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (Circle × Circle)
  have hS : SemilocallySimplyConnected (Circle × Circle) :=
    ChartedSpace.semilocallySimplyConnected
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (Circle × Circle)
  have : Finite (FundamentalGroup (Circle × Circle) (1, 1) →* F) :=
    ChartedSpace.finite_monoidHom_fundamentalGroup
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (Circle × Circle) (1, 1) F
  let _ := MonoidHom.conjMulAction (FundamentalGroup (Circle × Circle) (1, 1)) F
  have : Finite (MulAction.orbitRel.Quotient F
      (FundamentalGroup (Circle × Circle) (1, 1) →* F)) :=
    Quotient.finite _
  have : Finite (Quotient (isIsomorphicSetoid
      (FiniteGauge.PrincipalBundleB F (Circle × Circle)))) :=
    Finite.of_equiv _
      (FiniteGauge.PrincipalBundleB.isoClassEquivConjClass hS ((1, 1) : Circle × Circle)).symm
  rw [partitionFunction_eq_ofReal_finiteGauge F _ fun Q => Q.finite_aut,
    FiniteGauge.partitionFunction_torus]
  push_cast
  exact ENNReal.ofReal_natCast _

end DijkgraafWitten

namespace CategoryTheory.Groupoid

/-- `BG` has a single isomorphism class. -/
instance uniqueIsoClassesSingleObj (G : Type) [Group G] :
    Unique (_root_.Quotient (isIsomorphicSetoid (SingleObj G))) where
  default := _root_.Quotient.mk _ (SingleObj.star G)
  uniq c := _root_.Quotient.inductionOn c fun _ => rfl

/-- The groupoid cardinality of `BG` is `1/|G|` (the value of finite gauge theory on a
point). Catches the count of isomorphism classes (`1`) and the unweighted `|Aut|` (`|G|`).
Catalogue: qt-con-finite-gauge-theory-untwisted-dijkgraaf-witten-theory. -/
theorem card_singleObj (G : Type) [Group G] [Fintype G] :
    card (SingleObj G) = (Fintype.card G : ℝ≥0∞)⁻¹ := by
  rw [card, tsum_fintype, Fintype.sum_unique]
  change ((ENat.card G : ℕ∞) : ℝ≥0∞)⁻¹ = _
  rw [ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]

/-- A morphism of a groupoid as an isomorphism. -/
def homIso {G : Type u} [Groupoid.{v} G] {x y : G} (f : x ⟶ y) : x ≅ y :=
  ⟨f, Groupoid.inv f, Groupoid.comp_inv f, Groupoid.inv_comp f⟩

/-- The cylinder is the identity: pull-push along the identity span `G ← G → G` is the identity
map on functions. Catches weighting by all automorphisms of `h` rather than those trivial on the
outgoing boundary (which divides by `|Aut y|`), and summing over objects instead of classes.
Catalogue: qt-con-finite-gauge-theory-untwisted-dijkgraaf-witten-theory. -/
theorem pushPull_id {G : Type u} [Groupoid.{v} G]
    (f : _root_.Quotient (isIsomorphicSetoid G) → ℂ) :
    pushPull (𝟭 G) (𝟭 G) f = f := by
  funext y
  let a : CostructuredArrow (𝟭 G) y.out := CostructuredArrow.mk (𝟙 y.out)
  have hiso (b : CostructuredArrow (𝟭 G) y.out) : Nonempty (b ≅ a) :=
    ⟨CostructuredArrow.isoMk (homIso b.hom : b.left ≅ a.left) (Category.comp_id b.hom)⟩
  let _ : Unique (_root_.Quotient (isIsomorphicSetoid (CostructuredArrow (𝟭 G) y.out))) :=
    { default := _root_.Quotient.mk _ a
      uniq := fun c => _root_.Quotient.inductionOn c fun b => _root_.Quotient.sound (hiso b) }
  have haut (b : CostructuredArrow (𝟭 G) y.out) : Nat.card (b ⟶ b) = 1 := by
    have : Nonempty (b ⟶ b) := ⟨𝟙 b⟩
    have : Subsingleton (b ⟶ b) := ⟨fun α β => by
      ext
      have hα := CostructuredArrow.w α
      have hβ := CostructuredArrow.w β
      simp only [Functor.id_map] at hα hβ
      have h := congrArg (· ≫ Groupoid.inv b.hom) (hα.trans hβ.symm)
      simpa only [Functor.id_obj, inv_eq_inv, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id] using h⟩
    exact Nat.card_unique
  rw [pushPull, tsum_fintype, Fintype.sum_unique, haut, Nat.cast_one, inv_one, one_mul]
  let c := _root_.Quotient.out
    (default : _root_.Quotient (isIsomorphicSetoid (CostructuredArrow (𝟭 G) y.out)))
  exact congrArg f ((_root_.Quotient.sound (s := isIsomorphicSetoid G)
    (⟨homIso c.hom⟩ : Nonempty (c.left ≅ y.out))).trans (_root_.Quotient.out_eq y))

end CategoryTheory.Groupoid

section HomotopyType

/-- Points of a discrete space joined by a path are equal. -/
theorem eq_of_joined_of_discrete {Y : Type*} [TopologicalSpace Y] [DiscreteTopology Y] {a b : Y}
    (h : Joined a b) : a = b := by
  obtain ⟨γ⟩ := h
  simpa only [Path.source, Path.target] using
    PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)

/-- Non-instance: `ℕ` (discrete) has infinitely many path components, so it is not a finite
homotopy type although all its homotopy groups are trivial. Catches dropping `π₀` finiteness.
Catalogue: qt-con-gauge-theory-of-a-finite-homotopy-type. -/
theorem not_isFiniteHomotopyType_nat (D : ℕ) : ¬ IsFiniteHomotopyType ℕ D := fun h => by
  have : Finite (ZerothHomotopy ℕ) := h.1
  have hinj : Function.Injective (ZerothHomotopy.mk : ℕ → ZerothHomotopy ℕ) := fun a b hab =>
    eq_of_joined_of_discrete (Quotient.exact hab)
  have := Finite.of_injective _ hinj
  exact not_finite ℕ

/-- Test (`D = 0`, `X` a two-point set): `Z_X(pt) = |π₀ Map(pt, X)| = 2`. Catches a product
over homotopy groups starting at `π₀` (which would give `4`), and weights inverted on `π₀`.
Catalogue: qt-con-gauge-theory-of-a-finite-homotopy-type. -/
theorem partitionFunction_zero_point_finTwo :
    HomotopyGaugeTheory.partitionFunction 0 PUnit (Fin 2) = 2 := by
  let e : ZerothHomotopy C(PUnit, Fin 2) ≃ Fin 2 :=
    { toFun := Quotient.lift (s := pathSetoid C(PUnit, Fin 2)) (fun g => g PUnit.unit)
        fun a b h => by
          obtain ⟨γ⟩ := h
          exact eq_of_joined_of_discrete ⟨γ.map (continuous_eval_const PUnit.unit)⟩
      invFun := fun i => ZerothHomotopy.mk (ContinuousMap.const PUnit i)
      left_inv := fun c => Quotient.inductionOn c fun _ => rfl
      right_inv := fun _ => rfl }
  let _ : Fintype (ZerothHomotopy C(PUnit, Fin 2)) := Fintype.ofEquiv _ e.symm
  rw [HomotopyGaugeTheory.partitionFunction, tsum_fintype, Finset.Icc_eq_empty (by norm_num)]
  simp only [Finset.prod_empty, Finset.sum_const, Finset.card_univ, Fintype.card_congr e,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one]

/-- A point has one path component. -/
instance subsingleton_zerothHomotopy_punit : Subsingleton (ZerothHomotopy PUnit.{1}) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun p q => by rw [Subsingleton.elim p q]⟩

/-- Every homotopy group of a subsingleton space is trivial. -/
instance subsingleton_homotopyGroup_of_subsingleton {Y : Type} [TopologicalSpace Y]
    [Subsingleton Y] (N : Type) (y : Y) : Subsingleton (HomotopyGroup N Y y) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun p q => by
    rw [DFunLike.ext p q fun _ => Subsingleton.elim _ _]⟩

/-- Degenerate case: a point is a finite homotopy type in every dimension `D`. Catches a
predicate that admits no space (for instance one asking for a non-trivial `π_n`).
Catalogue: qt-con-gauge-theory-of-a-finite-homotopy-type. -/
theorem isFiniteHomotopyType_punit (D : ℕ) : IsFiniteHomotopyType PUnit.{1} D :=
  ⟨inferInstance, fun _ _ => ⟨inferInstance, fun _ => inferInstance⟩⟩

namespace HomotopyGaugeTheory

/-- Degenerate case: `Z_X(∅) = 1` for the empty manifold, every `D` and every `X` (`Map(∅, X)` is
a point, all of whose homotopy groups are trivial). Catches an empty sum over `π₀` and weights
that are not `1` on trivial groups.
Catalogue: qt-con-gauge-theory-of-a-finite-homotopy-type. -/
theorem partitionFunction_pempty (D : ℕ) (X : Type) [TopologicalSpace X] :
    partitionFunction D PEmpty X = 1 := by
  have : Subsingleton C(PEmpty, X) := ⟨fun f g => ContinuousMap.ext fun p => p.elim⟩
  let f₀ : C(PEmpty, X) := ⟨fun p => p.elim, continuous_of_discreteTopology⟩
  let _ : Unique (ZerothHomotopy C(PEmpty, X)) :=
    { default := ZerothHomotopy.mk f₀
      uniq := fun c => Quotient.inductionOn c fun f => by rw [Subsingleton.elim f f₀]; rfl }
  have hcard (i : ℕ) (f : C(PEmpty, X)) : ENat.card (π_ i C(PEmpty, X) f) = 1 := by
    let _ : Unique (π_ i C(PEmpty, X) f) := uniqueOfSubsingleton (Quotient.mk _ GenLoop.const)
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_unique, Nat.cast_one]
  rw [partitionFunction, tsum_fintype, Fintype.sum_unique]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [hcard, ENat.toENNReal_one, inv_one, ite_self]

/-- Test (`D = 1`, `X` a `K(F,1)`, Teleman (1.11) recovering `Z_F(pt) = 1/|F|`): `Map(pt, X) ≅ X`
is path-connected with `π₁ ≅ F`, and `π₁` enters inverted, so `Z_X(pt) = 1/|F|`. Catches a
parity flip of the exponent `(-1)^i` (which gives `|F|`) and a product that skips `π₁`.
Catalogue: qt-con-gauge-theory-of-a-finite-homotopy-type. -/
theorem partitionFunction_one_point_of_isEilenbergMacLaneOne (F : Type) [Group F] [Fintype F]
    (X : Type) [TopologicalSpace X] (hX : IsEilenbergMacLaneOne F X) :
    partitionFunction 1 PUnit.{1} X = (Fintype.card F : ℝ≥0∞)⁻¹ := by
  have := hX.pathConnectedSpace
  let h : X ≃ₜ C(PUnit.{1}, X) := Homeomorph.continuousMapOfUnique
  have : PathConnectedSpace C(PUnit.{1}, X) := h.surjective.pathConnectedSpace h.continuous
  let _ : Unique (ZerothHomotopy C(PUnit.{1}, X)) :=
    { default := ZerothHomotopy.mk (h (Classical.arbitrary X))
      uniq := fun c => Quotient.inductionOn c fun f =>
        Quotient.sound (PathConnectedSpace.joined f _) }
  have hcard (f : C(PUnit.{1}, X)) : ENat.card (π_ 1 C(PUnit.{1}, X) f) = Fintype.card F := by
    let e := FundamentalGroupoidFunctor.equivOfHomotopyEquiv h.symm.toHomotopyEquiv
    have hF : FundamentalGroup X (f PUnit.unit) ≃ F := hX.nonempty_mulEquiv _ |>.some.toEquiv
    rw [ENat.card_congr ((HomotopyGroup.pi1EquivFundamentalGroup).trans
      ((e.fullyFaithfulFunctor.homEquiv (X := ⟨f⟩) (Y := ⟨f⟩)).trans
        (show (e.functor.obj ⟨f⟩ ⟶ e.functor.obj ⟨f⟩) ≃ F from hF))),
      ENat.card_eq_coe_fintype_card]
  rw [partitionFunction, tsum_fintype, Fintype.sum_unique, Finset.Icc_self,
    Finset.prod_singleton, if_neg Nat.not_even_one, hcard, ENat.toENNReal_coe]

/-- On a nonempty preconnected space the locally constant functions are the constants,
a line. -/
theorem finrank_locallyConstant_of_preconnectedSpace {Y : Type*} [TopologicalSpace Y]
    [PreconnectedSpace Y] (y : Y) : Module.finrank ℂ (LocallyConstant Y ℂ) = 1 := by
  let e : LocallyConstant Y ℂ ≃ₗ[ℂ] ℂ :=
    { LocallyConstant.evalₗ ℂ y with
      invFun := LocallyConstant.const Y
      left_inv := fun f => (f.eq_const y).symm
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_self]

/-- Test (`N = pt`, `X = [0, 1]`): `Map(pt, [0, 1]) ≅ [0, 1]` is connected, so its locally
constant functions are the constants and `Z_X(pt)` is a line. Catches all functions on the
mapping space (infinite-dimensional) in place of the locally constant ones.
Catalogue: qt-con-gauge-theory-of-a-finite-homotopy-type. -/
theorem finrank_stateSpace_punit_unitInterval :
    Module.finrank ℂ (stateSpace PUnit.{1} unitInterval) = 1 := by
  let h : unitInterval ≃ₜ C(PUnit.{1}, unitInterval) := Homeomorph.continuousMapOfUnique
  have : PreconnectedSpace C(PUnit.{1}, unitInterval) :=
    h.surjective.denseRange.preconnectedSpace h.continuous
  exact finrank_locallyConstant_of_preconnectedSpace (h 0)

/-- Degenerate case (empty manifold): `Map(∅, X)` is a point, so `Z_X(∅)` is a line for every
`X`. Catches a state space that is not built on the mapping space `Map(N, X)`.
Catalogue: qt-con-gauge-theory-of-a-finite-homotopy-type. -/
theorem finrank_stateSpace_pempty (X : Type) [TopologicalSpace X] :
    Module.finrank ℂ (stateSpace PEmpty.{1} X) = 1 := by
  let f₀ : C(PEmpty.{1}, X) := ⟨fun p => p.elim, continuous_of_discreteTopology⟩
  have : Subsingleton C(PEmpty.{1}, X) := ⟨fun f g => ContinuousMap.ext fun p => p.elim⟩
  have : PreconnectedSpace C(PEmpty.{1}, X) :=
    Function.Surjective.denseRange (f := fun _ : PUnit.{1} => f₀)
      (fun _ => ⟨PUnit.unit, Subsingleton.elim _ _⟩) |>.preconnectedSpace continuous_const
  exact finrank_locallyConstant_of_preconnectedSpace f₀

end HomotopyGaugeTheory

end HomotopyType

section DoubleLoop

/-- Non-instance: the constant local system with infinite-dimensional fibre `ℂ^(ℕ)` on `Ω²(pt)` is
not in `BX`. Catches dropping the finite-rank condition on flat vector bundles.
Catalogue: qt-con-the-category-bx-of-flat-vector-bundles-on-the-double-loop-sp. -/
theorem not_isFinSuppLocalSystem_infiniteRank :
    ¬ isFinSuppLocalSystem
      ((Functor.const (FundamentalGroupoid (Ω^ (Fin 2) PUnit.{1} PUnit.unit))).obj
        (ModuleCat.of ℂ (ℕ →₀ ℂ))) := fun h => by
  have hfin : Module.Finite ℂ (ℕ →₀ ℂ) := h.1 ⟨GenLoop.const⟩
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℂ) (ι := ℕ))
  exact not_finite ℕ

/-- Degenerate case (`X = pt`): the constant line bundle on `Ω²(pt)` is an object of `BX`.
Catches a support condition that cannot be met on a connected double loop space.
Catalogue: qt-con-the-category-bx-of-flat-vector-bundles-on-the-double-loop-sp. -/
theorem isFinSuppLocalSystem_const_point :
    isFinSuppLocalSystem
      ((Functor.const (FundamentalGroupoid (Ω^ (Fin 2) PUnit.{1} PUnit.unit))).obj
        (ModuleCat.of ℂ ℂ)) := by
  have : Subsingleton (Ω^ (Fin 2) PUnit.{1} PUnit.unit) :=
    ⟨fun _ _ => Subtype.ext (ContinuousMap.ext fun _ => rfl)⟩
  have : Finite (ZerothHomotopy (Ω^ (Fin 2) PUnit.{1} PUnit.unit)) :=
    Finite.of_surjective _ ZerothHomotopy.mk_surjective
  exact ⟨fun _ => (inferInstance : Module.Finite ℂ ℂ), Set.univ, Set.toFinite _,
    fun _ h => (h (Set.mem_univ _)).elim⟩

/-- The constant line bundle on `Ω²(pt)`, as an object of `BX`. -/
abbrev constLinePoint : DoubleLoopLocalSystem PUnit.{1} PUnit.unit :=
  ⟨(Functor.const _).obj (ModuleCat.of ℂ ℂ), isFinSuppLocalSystem_const_point⟩

/-- The homotopy class of paths between two points of a subsingleton space. -/
def FundamentalGroupoid.homOfSubsingleton {Y : Type*} [TopologicalSpace Y] [Subsingleton Y]
    (a b : FundamentalGroupoid Y) : a ⟶ b :=
  ⟦(Path.refl a.as).cast rfl (Subsingleton.elim _ _)⟧

/-- In the fundamental groupoid of a subsingleton space there is at most one morphism
between two objects. -/
instance FundamentalGroupoid.subsingleton_hom {Y : Type*} [TopologicalSpace Y] [Subsingleton Y]
    (a b : FundamentalGroupoid Y) : Subsingleton (a ⟶ b) :=
  ⟨fun p q => Quotient.inductionOn₂ p q fun _ _ =>
    congrArg _ (Path.ext (funext fun _ => Subsingleton.elim _ _))⟩

/-- `Ω²(pt)` is a point. -/
instance subsingleton_doubleLoop_point : Subsingleton (Ω^ (Fin 2) PUnit.{1} PUnit.unit) :=
  ⟨fun _ _ => Subtype.ext (ContinuousMap.ext fun _ => rfl)⟩

namespace DoubleLoopLocalSystem

open Limits

/-- Test (`m` induces the group law of `π₂`): on path components, `⟦p⟧ * ⟦q⟧ = ⟦m(p, q)⟧` in
`π₂(X, x)` (Mathlib's product is `⟦transAt i q p⟧`; `π₂` is commutative). Catches a loop
multiplication that is a projection (`⟦p⟧ * ⟦q⟧ = ⟦p⟧` fails for `q` non-trivial) or a
concatenation that is not based at `x`.
Catalogue: qt-con-the-category-bx-of-flat-vector-bundles-on-the-double-loop-sp. -/
theorem loopMul_spec (X : Type*) [TopologicalSpace X] (x : X) (p q : Ω^ (Fin 2) X x) :
    ((· * ·) : HomotopyGroup (Fin 2) X x → _ → _) ⟦p⟧ ⟦q⟧ = ⟦loopMul X x (p, q)⟧ :=
  (@mul_comm (HomotopyGroup (Fin 2) X x) _ ⟦p⟧ ⟦q⟧).trans HomotopyGroup.mul_spec

/-- Test (`X = pt`): the convolution square `m_*(U ⊠ U)` of the constant line `U` on `Ω²(pt)`
has a line as fibre (`ℂ ⊗ ℂ`; the comma category of `m` over the point has a terminal object).
Catches the external tensor product replaced by a direct sum (fibre `ℂ ⊕ ℂ`, rank `2`) and a
pushforward that is not the fibrewise `H₀`.
Catalogue: qt-con-the-category-bx-of-flat-vector-bundles-on-the-double-loop-sp. -/
theorem finrank_tensorObj_constLinePoint :
    Module.finrank ℂ ((tensorObj constLinePoint constLinePoint).obj ⟨GenLoop.const⟩) = 1 := by
  let L := loopMulFunctor PUnit.{1} PUnit.unit
  let y : FundamentalGroupoid (Ω^ (Fin 2) PUnit.{1} PUnit.unit) := ⟨GenLoop.const⟩
  let a : CostructuredArrow L y :=
    CostructuredArrow.mk (Y := (y, y)) (FundamentalGroupoid.homOfSubsingleton _ _)
  have ta : IsTerminal a := IsTerminal.ofUniqueHom
    (fun b => CostructuredArrow.homMk
      (FundamentalGroupoid.homOfSubsingleton _ _, FundamentalGroupoid.homOfSubsingleton _ _)
      (Subsingleton.elim _ _))
    (fun b m => CostructuredArrow.hom_ext _ _ (Prod.ext (Subsingleton.elim _ _)
      (Subsingleton.elim _ _)))
  let G := prodFunctor.obj (constLinePoint.obj, constLinePoint.obj) ⋙
    MonoidalCategory.tensor (ModuleCat.{0} ℂ)
  let e : (tensorObj constLinePoint constLinePoint).obj y ≅
      ModuleCat.of ℂ (TensorProduct ℂ ℂ ℂ) :=
    L.leftKanExtensionObjIsoColimit G y ≪≫
      colimit.isoColimitCocone ⟨_, colimitOfDiagramTerminal ta (CostructuredArrow.proj L y ⋙ G)⟩
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_tensorProduct, Module.finrank_self, mul_one]

end DoubleLoopLocalSystem

/-- Non-instance: the constant line bundle on the discrete space `ℕ` (infinitely many path
components) is not finitely supported. Catches dropping the finite-support condition.
Catalogue: qt-con-the-category-bx-of-flat-vector-bundles-on-the-double-loop-sp. -/
theorem not_isFinSuppLocalSystem_nat :
    ¬ isFinSuppLocalSystem (Y := ℕ)
      ((Functor.const (FundamentalGroupoid ℕ)).obj (ModuleCat.of ℂ ℂ)) := fun h => by
  obtain ⟨s, hs, hsupp⟩ := h.2
  have hmem (n : ℕ) : ZerothHomotopy.mk n ∈ s := by
    by_contra hn
    have : Subsingleton ℂ := hsupp ⟨n⟩ hn
    exact zero_ne_one (Subsingleton.elim (0 : ℂ) 1)
  have hinj : Function.Injective fun n : ℕ => (⟨ZerothHomotopy.mk n, hmem n⟩ : s) :=
    fun a b hab => eq_of_joined_of_discrete (Quotient.exact (congrArg Subtype.val hab))
  have := hs.to_subtype
  have := Finite.of_injective _ hinj
  exact not_finite ℕ

end DoubleLoop

namespace PrincipalBundle

namespace PrepWitness

/-- The cyclic group `ℤ/n`, written multiplicatively, with the discrete topology. -/
def Cyclic (n : ℕ) : Type := Multiplicative (ZMod n)

instance (n : ℕ) : Group (Cyclic n) := inferInstanceAs (Group (Multiplicative (ZMod n)))

instance (n : ℕ) : DecidableEq (Cyclic n) :=
  inferInstanceAs (DecidableEq (Multiplicative (ZMod n)))

instance (n : ℕ) : TopologicalSpace (Cyclic n) := ⊥

instance (n : ℕ) : DiscreteTopology (Cyclic n) := ⟨rfl⟩

/-- The generator `1 ∈ ℤ/n` of the cyclic group. -/
def Cyclic.gen (n : ℕ) : Cyclic n := Multiplicative.ofAdd (1 : ZMod n)

/-- The generator of `ℤ/2` is not the identity. -/
theorem Cyclic.gen_two_ne_one : Cyclic.gen 2 ≠ 1 := by decide

variable (F : Type) [Group F] [TopologicalSpace F] [DiscreteTopology F]
variable (X : Type) [TopologicalSpace X]

/-- The trivial principal `F`-bundle `X × F → X` over `X`, `F` acting by right
translation in the fibre, trivialised by the identity over the whole base. -/
abbrev trivialBundle : PrincipalBundle.{0} F X :=
  letI : MulAction Fᵐᵒᵖ (X × F) :=
    { smul a x := (x.1, x.2 * a.unop)
      one_smul x := Prod.ext rfl (mul_one x.2)
      mul_smul a b x := Prod.ext rfl (mul_assoc _ _ _).symm }
  haveI : ContinuousSMul Fᵐᵒᵖ (X × F) :=
    ⟨continuous_snd.fst.prodMk (continuous_snd.snd.mul (continuous_unop.comp continuous_fst))⟩
  { E := X × F
    proj := Prod.fst
    proj_smul := fun _ _ => rfl
    exists_trivialization := fun _ => ⟨
      { toOpenPartialHomeomorph := (Homeomorph.refl (X × F)).toOpenPartialHomeomorph
        baseSet := Set.univ
        open_baseSet := isOpen_univ
        source_eq := by
          simp only [Homeomorph.refl_toOpenPartialHomeomorph,
            OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_source, Set.preimage_univ]
        target_eq := by
          simp only [Homeomorph.refl_toOpenPartialHomeomorph,
            OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_target, Set.univ_prod_univ]
        proj_toFun := fun _ _ => rfl }, trivial, fun _ _ _ => rfl⟩ }

/-- Left translation by `g` in the fibre of the trivial bundle over `X`, a gauge
transformation, equivariant for the right action and covering the identity of `X`. -/
def leftMul (g : F) : Hom (trivialBundle F X) (trivialBundle F X) :=
  Hom.mk
    ⟨fun x : X × F => (x.1, g * x.2), continuous_fst.prodMk (continuous_const.mul continuous_snd)⟩
    (fun _ => rfl) (fun _ _ => Prod.ext rfl (mul_assoc _ _ _).symm)

/-- The fibre component of `leftMul F X g` at `(x, f)` is `g * f`. -/
theorem leftMul_toFun_snd (g : F) (x : X) (f : F) :
    ((leftMul F X g).toFun (x, f)).2 = g * f := rfl

/-- The identity morphism of the trivial bundle acts trivially on the fibre. -/
theorem id_toFun_snd (x : X) (f : F) :
    ((𝟙 (trivialBundle F X) : Hom _ _).toFun (x, f)).2 = f := rfl

/-- Left translation by `g ≠ 1` is not the identity morphism of the trivial bundle, as
soon as the base is non-empty. -/
theorem leftMul_ne_id [Nonempty X] {g : F} (hg : g ≠ 1) :
    leftMul F X g ≠ (𝟙 (trivialBundle F X) : Hom _ _) := fun h => hg <| by
  obtain ⟨x⟩ := ‹Nonempty X›
  have h1 : ((leftMul F X g).toFun (x, (1 : F))).2 =
      ((𝟙 (trivialBundle F X) : Hom _ _).toFun (x, (1 : F))).2 := by rw [h]
  rwa [leftMul_toFun_snd, id_toFun_snd, mul_one] at h1

end PrepWitness

open PrepWitness in
/-- An element of `PrincipalBundle.Hom`: the gauge transformation of the trivial `ℤ/2`-bundle
`S¹ × ℤ/2 → S¹` over the circle given by left translation by the generator in the fibre, the
non-identity automorphism of the `ℤ/2`-bundle over `S¹` with trivial holonomy (Freed, The
cobordism hypothesis, pp. 17–18, Figure 16 at `x = e`).
Catalogue: qt-def-category-groupoid-of-bundles-over-m-and-its-set-of-equivalen. -/
def gaugeCircle_prepWitness :
    Hom (trivialBundle (Cyclic 2) Circle) (trivialBundle (Cyclic 2) Circle) :=
  PrepWitness.leftMul (Cyclic 2) Circle (Cyclic.gen 2)

open PrepWitness in
/-- The model `gaugeCircle_prepWitness` is not the identity morphism.
Catalogue: qt-def-category-groupoid-of-bundles-over-m-and-its-set-of-equivalen. -/
theorem gaugeCircle_prepWitness_ne_id :
    gaugeCircle_prepWitness ≠ (𝟙 (trivialBundle (Cyclic 2) Circle) : Hom _ _) :=
  PrepWitness.leftMul_ne_id (Cyclic 2) Circle Cyclic.gen_two_ne_one

variable (F : Type) [Group F] [TopologicalSpace F] [DiscreteTopology F]

/-- Test (equivariance under the whole structure group): left translation by `g` in the fibre
of `pt × F` is a bundle map because it commutes with the right action of EVERY `a : Fᵐᵒᵖ`
(`g * (f * a) = (g * f) * a`), and it sends `(pt, f)` to `(pt, g * f)`. The map is built here
from that law for all `a : Fᵐᵒᵖ`, as a map of principal `F`-bundles must satisfy. Catches a `Hom`
whose equivariance is demanded only on part of the group (for instance on the centre, which
agrees with the source for abelian `F` only): the law stated here is then not `Hom`'s field.
Catalogue: qt-def-category-groupoid-of-bundles-over-m-and-its-set-of-equivalen. -/
theorem hom_mk_leftTranslation_apply (g f : F) :
    (Hom.mk (P := trivialOverPoint F) (Q := trivialOverPoint F)
      ⟨fun x : PUnit × F => (x.1, g * x.2), continuous_of_discreteTopology⟩ (fun _ => rfl)
      (fun (_ : Fᵐᵒᵖ) (_ : PUnit × F) => Prod.ext rfl (mul_assoc _ _ _).symm)).toFun
        (PUnit.unit, f) = (PUnit.unit, g * f) := rfl

end PrincipalBundle

namespace PrincipalBundle

variable (F : Type) [Group F] [TopologicalSpace F] [DiscreteTopology F]

/-- Test (`Aut(pt × F) = F` acting by left translations): every endomorphism `φ` of the trivial
`F`-bundle over a point is left translation by the fibre coordinate of `φ (pt, 1)`, the map being
a bundle map through its equivariance under EVERY `a : Fᵐᵒᵖ`. Catches a `Hom` whose equivariance
is demanded only on part of the group (e.g. the centre): for non-abelian `F` (such as `S₃`, with
trivial centre) fibre inversion is then an endomorphism that is no left translation.
Catalogue: qt-def-category-groupoid-of-bundles-over-m-and-its-set-of-equivalen. -/
theorem eq_hom_mk_leftTranslation (φ : Hom (trivialOverPoint F) (trivialOverPoint F)) :
    φ = Hom.mk (P := trivialOverPoint F) (Q := trivialOverPoint F)
      ⟨fun x : PUnit × F => (x.1, (Hom.toFun φ ((PUnit.unit, (1 : F)) : PUnit × F)).2 * x.2),
        continuous_of_discreteTopology⟩ (fun _ => rfl)
      (fun (_ : Fᵐᵒᵖ) (_ : PUnit × F) => Prod.ext rfl (mul_assoc _ _ _).symm) :=
  Hom.ext (ContinuousMap.ext fun x => by
    have h := Hom.map_smul φ (op x.2) ((PUnit.unit, (1 : F)) : PUnit × F)
    have hx : (op x.2 • ((PUnit.unit, (1 : F)) : PUnit × F) : (trivialOverPoint F).E) = x :=
      Prod.ext rfl (one_mul x.2)
    rw [hx] at h
    exact Prod.ext rfl (congrArg Prod.snd h))

end PrincipalBundle

namespace CategoryTheory.Groupoid

variable {H G G' : Type u} [Groupoid.{v} H] [Groupoid.{v} G] [Groupoid.{v} G']

/-- The term of a pair `(Q, φ)` in the pull-push sum, the inverse of the number of its
automorphisms times the value of the function at the class of the image of `Q`, is the same for
isomorphic pairs. -/
theorem pushPull_term_congr (r : H ⥤ G) (r' : H ⥤ G')
    (f : _root_.Quotient (isIsomorphicSetoid G) → ℂ) {y : G'} {a b : CostructuredArrow r' y}
    (h : IsIsomorphic a b) :
    (Nat.card (a ⟶ a) : ℂ)⁻¹ * f (_root_.Quotient.mk _ (r.obj a.left)) =
      (Nat.card (b ⟶ b) : ℂ)⁻¹ * f (_root_.Quotient.mk _ (r.obj b.left)) := by
  obtain ⟨i⟩ := h
  have h1 : Nat.card (a ⟶ a) = Nat.card (b ⟶ b) := Nat.card_congr (i.homCongr i)
  have h2 : _root_.Quotient.mk (isIsomorphicSetoid G) (r.obj a.left) =
      _root_.Quotient.mk _ (r.obj b.left) :=
    _root_.Quotient.sound ⟨r.mapIso ((CostructuredArrow.proj r' y).mapIso i)⟩
  rw [h1, h2]

/-- No choice of representatives enters the pull-push. Its value at the class of an object `y`
is the sum over the classes of the pairs `(Q, φ)`, `φ` a morphism from `r' Q` to `y` itself
(any member of the class, not a chosen one), and the term of a class may be read at any of its
members: `s` is an arbitrary system of representatives of the classes of pairs. -/
theorem pushPull_mk_eq_tsum (r : H ⥤ G) (r' : H ⥤ G')
    (f : _root_.Quotient (isIsomorphicSetoid G) → ℂ) (y : G')
    (s : _root_.Quotient (isIsomorphicSetoid (CostructuredArrow r' y)) → CostructuredArrow r' y)
    (hs : ∀ c, _root_.Quotient.mk _ (s c) = c) :
    pushPull r r' f (_root_.Quotient.mk _ y) =
      ∑' c, (Nat.card (s c ⟶ s c) : ℂ)⁻¹ * f (_root_.Quotient.mk _ (r.obj (s c).left)) := by
  obtain ⟨e⟩ : IsIsomorphic (_root_.Quotient.mk (isIsomorphicSetoid G') y).out y :=
    _root_.Quotient.exact (s := isIsomorphicSetoid G')
      (_root_.Quotient.out_eq (_root_.Quotient.mk (isIsomorphicSetoid G') y))
  let E := CostructuredArrow.mapIso (S := r') e
  let φ : _root_.Quotient (isIsomorphicSetoid
        (CostructuredArrow r' (_root_.Quotient.mk (isIsomorphicSetoid G') y).out)) ≃
      _root_.Quotient (isIsomorphicSetoid (CostructuredArrow r' y)) :=
    { toFun := _root_.Quotient.map E.functor.obj fun _ _ h =>
        h.elim fun i => ⟨E.functor.mapIso i⟩
      invFun := _root_.Quotient.map E.inverse.obj fun _ _ h =>
        h.elim fun i => ⟨E.inverse.mapIso i⟩
      left_inv := fun c => _root_.Quotient.inductionOn c fun a =>
        _root_.Quotient.sound ⟨(E.unitIso.app a).symm⟩
      right_inv := fun c => _root_.Quotient.inductionOn c fun a =>
        _root_.Quotient.sound ⟨E.counitIso.app a⟩ }
  refine (tsum_congr fun c' => ?_).trans (φ.tsum_eq _)
  have hiso : IsIsomorphic (s (φ c')) (E.functor.obj c'.out) := by
    apply _root_.Quotient.exact (s := isIsomorphicSetoid (CostructuredArrow r' y))
    rw [hs]
    conv_lhs => rw [← _root_.Quotient.out_eq c']
    rfl
  rw [pushPull_term_congr r r' f hiso,
    ← Nat.card_congr (E.fullyFaithfulFunctor.homEquiv (X := c'.out) (Y := c'.out))]
  rfl

/-- Pull-push along a fully faithful functor `r'`: at the class of the image of an object `Q`
all pairs are isomorphic to `(Q, φ)` and a pair has no automorphism but the identity, so the
sum has one term, of weight `1`: the value of the function at the class of `r Q`. -/
theorem pushPull_eq_of_full_of_faithful (r : H ⥤ G) (r' : H ⥤ G') [r'.Full] [r'.Faithful]
    (f : _root_.Quotient (isIsomorphicSetoid G) → ℂ)
    (y : _root_.Quotient (isIsomorphicSetoid G')) (Q : H) (e : r'.obj Q ⟶ y.out) :
    pushPull r r' f y = f (_root_.Quotient.mk _ (r.obj Q)) := by
  let a : CostructuredArrow r' y.out := CostructuredArrow.mk e
  have hiso (b : CostructuredArrow r' y.out) : Nonempty (b ≅ a) := by
    obtain ⟨ψ, hψ⟩ := r'.map_surjective (b.hom ≫ Groupoid.inv a.hom)
    refine ⟨CostructuredArrow.isoMk (asIso ψ) ?_⟩
    change r'.map ψ ≫ a.hom = b.hom
    rw [hψ, Category.assoc, Groupoid.inv_comp, Category.comp_id]
  let _ : Unique (_root_.Quotient (isIsomorphicSetoid (CostructuredArrow r' y.out))) :=
    { default := _root_.Quotient.mk _ a
      uniq := fun c => _root_.Quotient.inductionOn c fun b => _root_.Quotient.sound (hiso b) }
  have haut (b : CostructuredArrow r' y.out) : Nat.card (b ⟶ b) = 1 := by
    have : Nonempty (b ⟶ b) := ⟨𝟙 b⟩
    have : Subsingleton (b ⟶ b) := ⟨fun α β => by
      refine CostructuredArrow.hom_ext _ _ (r'.map_injective ?_)
      have hα := CostructuredArrow.w α
      have hβ := CostructuredArrow.w β
      have h := congrArg (· ≫ Groupoid.inv b.hom) (hα.trans hβ.symm)
      simpa only [Category.assoc, Groupoid.comp_inv, Category.comp_id] using h⟩
    exact Nat.card_unique
  rw [pushPull, tsum_fintype, Fintype.sum_unique, haut, Nat.cast_one, inv_one, one_mul]
  obtain ⟨i⟩ := hiso
    (default : _root_.Quotient (isIsomorphicSetoid (CostructuredArrow r' y.out))).out
  exact congrArg f (_root_.Quotient.sound ⟨r.mapIso ((CostructuredArrow.proj r' y.out).mapIso i)⟩)

/-- Pull-push when the target of `r'` has exactly one morphism between any two of its objects,
as the groupoid of the bundles over the empty space has: a pair `(Q, φ)` is then the object `Q`
alone, and the pull-push is the sum over the classes of the objects `Q` of `H`, each with the
inverse of the number of its automorphisms. -/
theorem pushPull_eq_tsum_of_unique_hom (r : H ⥤ G) (r' : H ⥤ G')
    (hsub : ∀ a b : G', Subsingleton (a ⟶ b)) (hne : ∀ a b : G', Nonempty (a ⟶ b))
    (f : _root_.Quotient (isIsomorphicSetoid G) → ℂ)
    (y : _root_.Quotient (isIsomorphicSetoid G')) :
    pushPull r r' f y = ∑' c : _root_.Quotient (isIsomorphicSetoid H),
      (Nat.card (c.out ⟶ c.out) : ℂ)⁻¹ * f (_root_.Quotient.mk _ (r.obj c.out)) := by
  let mkA : H → CostructuredArrow r' y.out := fun Q =>
    CostructuredArrow.mk (hne (r'.obj Q) y.out).some
  have hmk (Q Q' : H) (i : Q ≅ Q') : IsIsomorphic (mkA Q) (mkA Q') :=
    ⟨CostructuredArrow.isoMk i ((hsub _ _).elim _ _)⟩
  have hb (b : CostructuredArrow r' y.out) : IsIsomorphic (mkA b.left) b :=
    ⟨CostructuredArrow.isoMk (Iso.refl _) ((hsub _ _).elim _ _)⟩
  let φ : _root_.Quotient (isIsomorphicSetoid H) ≃
      _root_.Quotient (isIsomorphicSetoid (CostructuredArrow r' y.out)) :=
    { toFun := _root_.Quotient.map mkA fun _ _ h => h.elim fun i => hmk _ _ i
      invFun := _root_.Quotient.map (fun b => b.left) fun _ _ h =>
        h.elim fun i => ⟨(CostructuredArrow.proj r' y.out).mapIso i⟩
      left_inv := fun c => _root_.Quotient.inductionOn c fun _ => rfl
      right_inv := fun c => _root_.Quotient.inductionOn c fun b => _root_.Quotient.sound (hb b) }
  rw [pushPull, ← φ.tsum_eq]
  refine tsum_congr fun d => ?_
  have hiso : IsIsomorphic (φ d).out (mkA d.out) := by
    apply _root_.Quotient.exact (s := isIsomorphicSetoid (CostructuredArrow r' y.out))
    rw [_root_.Quotient.out_eq]
    conv_lhs => rw [← _root_.Quotient.out_eq d]
    rfl
  rw [pushPull_term_congr r r' f hiso]
  have hcard : Nat.card (mkA d.out ⟶ mkA d.out) = Nat.card (d.out ⟶ d.out) :=
    Nat.card_congr
      { toFun := fun m => m.left
        invFun := fun α => CostructuredArrow.homMk α ((hsub _ _).elim _ _)
        left_inv := fun m => CostructuredArrow.hom_ext _ _ rfl
        right_inv := fun _ => rfl }
  rw [hcard]
  rfl

/-- Pull-push along a faithful functor `r'` out of a groupoid `H` in which any two objects are
isomorphic: a pair `(Q, φ)` has no automorphism but the identity, the pairs over `y` form as
many classes as the automorphisms of an object `T` of `H` have orbits on the morphisms from
`r' T` to `y`, and these orbits are free. So the number of the morphisms from `r' T` to `y`
times the value of the function at the class of `r T` is the pull-push times the number of the
automorphisms of `T`. -/
theorem pushPull_mul_card_of_faithful (r : H ⥤ G) (r' : H ⥤ G') [r'.Faithful]
    (hconn : ∀ Q Q' : H, Nonempty (Q ⟶ Q')) (f : _root_.Quotient (isIsomorphicSetoid G) → ℂ)
    (y : _root_.Quotient (isIsomorphicSetoid G')) (T : H) :
    pushPull r r' f y * (Nat.card (T ⟶ T) : ℂ) =
      (Nat.card (r'.obj T ⟶ y.out) : ℂ) * f (_root_.Quotient.mk _ (r.obj T)) := by
  have haut (b : CostructuredArrow r' y.out) : Nat.card (b ⟶ b) = 1 := by
    have : Nonempty (b ⟶ b) := ⟨𝟙 b⟩
    have : Subsingleton (b ⟶ b) := ⟨fun α β => by
      refine CostructuredArrow.hom_ext _ _ (r'.map_injective ?_)
      have hα := CostructuredArrow.w α
      have hβ := CostructuredArrow.w β
      have h := congrArg (· ≫ Groupoid.inv b.hom) (hα.trans hβ.symm)
      simpa only [Category.assoc, Groupoid.comp_inv, Category.comp_id] using h⟩
    exact Nat.card_unique
  have hterm (c : _root_.Quotient (isIsomorphicSetoid (CostructuredArrow r' y.out))) :
      (Nat.card (c.out ⟶ c.out) : ℂ)⁻¹ * f (_root_.Quotient.mk _ (r.obj c.out.left)) =
        f (_root_.Quotient.mk _ (r.obj T)) := by
    obtain ⟨ι⟩ := hconn c.out.left T
    rw [haut, Nat.cast_one, inv_one, one_mul]
    exact congrArg f (_root_.Quotient.sound ⟨r.mapIso (asIso ι)⟩)
  -- the chosen isomorphisms from `T` to the bundles of the chosen pairs
  let ι (c : _root_.Quotient (isIsomorphicSetoid (CostructuredArrow r' y.out))) :
      T ⟶ c.out.left := (hconn T c.out.left).some
  let Φ : _root_.Quotient (isIsomorphicSetoid (CostructuredArrow r' y.out)) × (T ⟶ T) →
      (r'.obj T ⟶ y.out) := fun p => r'.map (p.2 ≫ ι p.1) ≫ p.1.out.hom
  have hclass (p : _root_.Quotient (isIsomorphicSetoid (CostructuredArrow r' y.out)) × (T ⟶ T)) :
      _root_.Quotient.mk (isIsomorphicSetoid (CostructuredArrow r' y.out))
        (CostructuredArrow.mk (Φ p)) = p.1 :=
    (_root_.Quotient.sound (s := isIsomorphicSetoid (CostructuredArrow r' y.out))
      (⟨CostructuredArrow.isoMk (asIso (p.2 ≫ ι p.1)) rfl⟩ :
        IsIsomorphic (CostructuredArrow.mk (Φ p)) p.1.out)).trans (_root_.Quotient.out_eq p.1)
  have hΦ : Function.Bijective Φ := by
    constructor
    · rintro ⟨c, ψ⟩ ⟨c', ψ'⟩ h
      have hc : c = c' :=
        (hclass (c, ψ)).symm.trans ((congrArg (fun φ => _root_.Quotient.mk
          (isIsomorphicSetoid (CostructuredArrow r' y.out)) (CostructuredArrow.mk φ)) h).trans
            (hclass (c', ψ')))
      subst hc
      have h1 : r'.map (ψ ≫ ι c) = r'.map (ψ' ≫ ι c) := by
        have h2 := congrArg (· ≫ Groupoid.inv c.out.hom) h
        simpa only [Φ, Category.assoc, Groupoid.comp_inv, Category.comp_id] using h2
      have h3 := congrArg (· ≫ Groupoid.inv (ι c)) (r'.map_injective h1)
      simp only [Category.assoc, Groupoid.comp_inv, Category.comp_id] at h3
      rw [h3]
    · intro φ
      obtain ⟨θ⟩ : IsIsomorphic (_root_.Quotient.mk (isIsomorphicSetoid
          (CostructuredArrow r' y.out)) (CostructuredArrow.mk φ)).out (CostructuredArrow.mk φ) :=
        _root_.Quotient.exact (s := isIsomorphicSetoid (CostructuredArrow r' y.out))
          (_root_.Quotient.out_eq _)
      refine ⟨(_root_.Quotient.mk _ (CostructuredArrow.mk φ),
        Groupoid.inv θ.hom.left ≫ Groupoid.inv (ι _)), ?_⟩
      have hw := CostructuredArrow.w θ.hom
      change r'.map θ.hom.left ≫ φ = _ at hw
      change r'.map ((Groupoid.inv θ.hom.left ≫ Groupoid.inv (ι _)) ≫ ι _) ≫ _ = φ
      rw [Category.assoc, Groupoid.inv_comp, Category.comp_id, ← hw, ← Category.assoc,
        ← Functor.map_comp, Groupoid.inv_comp, Functor.map_id, Category.id_comp]
  rw [pushPull, tsum_congr hterm, tsum_const, ← Nat.card_congr (Equiv.ofBijective Φ hΦ),
    Nat.card_prod]
  push_cast
  simp only [nsmul_eq_mul]
  ring

end CategoryTheory.Groupoid

namespace DijkgraafWitten

open PrincipalBundle PrepWitness unitInterval

variable (F : Type) [Group F] [TopologicalSpace F] [DiscreteTopology F]

/-- The matrix entries do not depend on the bundle chosen in the class on the outgoing part,
nor on the pairs chosen in their classes. For every bundle `P₁` over `S₁`, the value of
`Z_F(M) f` at the class of `P₁` is the sum over the classes of the pairs `(Q, φ)`, a bundle `Q`
over `M` with an isomorphism `φ` from the restriction of `Q` to `S₁` to `P₁` itself, of
`f [Q|S₀] / #Aut (Q, φ)`, each class being read at the member that an arbitrary system `s` of
representatives picks. -/
theorem bordismMap_mk_eq_tsum {M : Type} [TopologicalSpace M] (S₀ S₁ : Set M)
    (f : stateSpace F S₀) (P₁ : Bun F S₁)
    (s : Quotient (isIsomorphicSetoid (CostructuredArrow (restrictFunctor S₁).core P₁)) →
      CostructuredArrow (restrictFunctor S₁).core P₁)
    (hs : ∀ c, Quotient.mk _ (s c) = c) :
    bordismMap F S₀ S₁ f (Quotient.mk _ P₁) =
      ∑' c, (Nat.card (s c ⟶ s c) : ℂ)⁻¹ *
        f (Quotient.mk _ ((restrictFunctor S₀).core.obj (s c).left)) :=
  Groupoid.pushPull_mk_eq_tsum _ _ f P₁ s hs

/-- `Z_F(M)` is homogeneous, for every space `M` with its two parts: it carries `c • f` to
`c • Z_F(M) f`. -/
theorem bordismMap_smul {M : Type} [TopologicalSpace M] (S₀ S₁ : Set M) (c : ℂ)
    (f : stateSpace F S₀) : bordismMap F S₀ S₁ (c • f) = c • bordismMap F S₀ S₁ f := by
  funext y
  change ∑' a, _ * (c * f _) = c * ∑' a, _ * f _
  rw [← tsum_mul_left]
  exact tsum_congr fun _ => mul_left_comm _ _ _

/-- `Z_F(M)` is additive when, for every bundle `P₁` over the outgoing part, the pairs `(Q, φ)`
form finitely many classes: with `bordismMap_smul`, `Z_F(M)` is then a linear map, as on the
source's compact bordisms with a finite group. -/
theorem bordismMap_add {M : Type} [TopologicalSpace M] (S₀ S₁ : Set M)
    (hfin : ∀ P₁ : Bun F S₁, Finite (Quotient (isIsomorphicSetoid
      (CostructuredArrow (restrictFunctor S₁).core P₁))))
    (f g : stateSpace F S₀) :
    bordismMap F S₀ S₁ (f + g) = bordismMap F S₀ S₁ f + bordismMap F S₀ S₁ g := by
  funext y
  have := hfin y.out
  have := Fintype.ofFinite (Quotient (isIsomorphicSetoid
    (CostructuredArrow (restrictFunctor (F := F) S₁).core y.out)))
  change ∑' a, _ * (f _ + g _) = ∑' a, _ * f _ + ∑' a, _ * g _
  rw [tsum_fintype, tsum_fintype, tsum_fintype, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => mul_add _ _ _

/-- The bundles over `X` given by local trivialisations form finitely many classes, each
bundle with finitely many automorphisms, when the quotient coverings of `X` do. -/
theorem finite_isoClasses_and_finite_aut (X : Type) [TopologicalSpace X]
    [Finite (Quotient (isIsomorphicSetoid (FiniteGauge.PrincipalBundleB F X)))]
    (haut : ∀ Q : FiniteGauge.PrincipalBundleB F X, Finite (Aut Q)) :
    Finite (Quotient (isIsomorphicSetoid (Bun F X))) ∧ ∀ Q : Bun F X, Finite (Q ⟶ Q) :=
  ⟨Finite.of_equiv _ (isoClassEquivCovering F X).symm, fun Q =>
    haveI := haut (toCovering Q.of)
    Finite.of_equiv _ (autEquivCovering Q).symm⟩

/-- The two assignments of the theory agree. A space `M` with empty incoming and outgoing parts,
as a closed manifold is a bordism from the empty set to itself, gives the multiplication by the
number `Z_F(M)` of `partitionFunction`, when the bundles over `M` form finitely many classes
with finite automorphism groups: a pair `(Q, φ)` is a bundle `Q` alone, weighted by all of its
automorphisms. Over the empty set the bundles form one class, at which `f` has its value. -/
theorem bordismMap_empty_empty {M : Type} [TopologicalSpace M]
    [Finite (Quotient (isIsomorphicSetoid (Bun F M)))] [∀ Q : Bun F M, Finite (Q ⟶ Q)]
    (S : Set M) (hS : S = ∅) (f : stateSpace F S)
    (x y : Quotient (isIsomorphicSetoid (Bun F S))) :
    bordismMap F S S f y = ((partitionFunction F M).toReal : ℂ) * f x := by
  subst hS
  have h := Groupoid.pushPull_eq_tsum_of_unique_hom (restrictFunctor (F := F) (∅ : Set M)).core
    (restrictFunctor (F := F) (∅ : Set M)).core (fun _ _ => inferInstance)
    (fun P Q => ⟨⟨isoOfIsEmpty P.of Q.of⟩⟩) f y
  have hf (c : Quotient (isIsomorphicSetoid (Bun F M))) :
      (Nat.card (c.out ⟶ c.out) : ℂ)⁻¹ *
        f (Quotient.mk _ ((restrictFunctor (F := F) (∅ : Set M)).core.obj c.out)) =
      (Nat.card (c.out ⟶ c.out) : ℂ)⁻¹ * f x := by
    rw [Subsingleton.elim (Quotient.mk _ ((restrictFunctor (F := F) (∅ : Set M)).core.obj c.out))
      x]
  let _ := Fintype.ofFinite (Quotient (isIsomorphicSetoid (Bun F M)))
  have hpos (c : Quotient (isIsomorphicSetoid (Bun F M))) : Nat.card (c.out ⟶ c.out) ≠ 0 :=
    haveI : Nonempty (c.out ⟶ c.out) := ⟨𝟙 _⟩
    Nat.card_pos.ne'
  change Groupoid.pushPull _ _ f y = _
  rw [h, tsum_congr hf, tsum_mul_right, partitionFunction, Groupoid.card, tsum_fintype,
    tsum_fintype, ENNReal.toReal_sum fun c _ => by
      rw [ENat.card_eq_coe_natCard, ENat.toENNReal_coe]
      exact ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 (hpos c)), Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ENat.card_eq_coe_natCard, ENat.toENNReal_coe, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Complex.ofReal_inv, Complex.ofReal_natCast]

/-- A closed connected manifold `M` of any dimension `n`, as a bordism from the empty set to
itself, for a finite group `F`: `Z_F(M)` is the multiplication by `#Hom(π₁(M, x), F) / #F`. -/
theorem bordismMap_empty_empty_eq_card_monoidHom_div_card [Finite F] (n : ℕ) (M : Type)
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (p : M) (S : Set M) (hS : S = ∅)
    (f : stateSpace F S) (x y : Quotient (isIsomorphicSetoid (Bun F S))) :
    bordismMap F S S f y =
      (Nat.card (FundamentalGroup M p →* F) : ℂ) / (Nat.card F : ℂ) * f x := by
  have : Finite (Quotient (isIsomorphicSetoid (FiniteGauge.PrincipalBundleB F M))) :=
    FiniteGauge.PrincipalBundleB.finite_isoClass_of_compactSpace F n M
  have : Finite (ConnectedComponents M) :=
    ChartedSpace.finite_connectedComponents (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨h1, h2⟩ := finite_isoClasses_and_finite_aut F M fun Q => Q.finite_aut
  rw [bordismMap_empty_empty F S hS f x y, partitionFunction_eq_card_monoidHom_div_card F n M p,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  push_cast
  rfl

/-- The torus as a bordism from the empty set to itself, for a finite group `F`: `Z_F` of it is
the multiplication by the number of conjugacy classes of `F`. -/
theorem bordismMap_empty_empty_torus [Finite F] (S : Set (Circle × Circle)) (hS : S = ∅)
    (f : stateSpace F S) (x y : Quotient (isIsomorphicSetoid (Bun F S))) :
    bordismMap F S S f y = (Nat.card (ConjClasses F) : ℂ) * f x := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (Circle × Circle) :=
    prodChartedSpace (EuclideanSpace ℝ (Fin 1)) Circle (EuclideanSpace ℝ (Fin 1)) Circle
  have : LocallyPathConnectedSpace (Circle × Circle) :=
    ChartedSpace.locallyPathConnectedSpace
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (Circle × Circle)
  have hsc : SemilocallySimplyConnected (Circle × Circle) :=
    ChartedSpace.semilocallySimplyConnected
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (Circle × Circle)
  have : Finite (FundamentalGroup (Circle × Circle) (1, 1) →* F) :=
    ChartedSpace.finite_monoidHom_fundamentalGroup
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (Circle × Circle) (1, 1) F
  let _ := MonoidHom.conjMulAction (FundamentalGroup (Circle × Circle) (1, 1)) F
  have : Finite (MulAction.orbitRel.Quotient F
      (FundamentalGroup (Circle × Circle) (1, 1) →* F)) :=
    Quotient.finite _
  have : Finite (Quotient (isIsomorphicSetoid
      (FiniteGauge.PrincipalBundleB F (Circle × Circle)))) :=
    Finite.of_equiv _
      (FiniteGauge.PrincipalBundleB.isoClassEquivConjClass hsc ((1, 1) : Circle × Circle)).symm
  obtain ⟨h1, h2⟩ := finite_isoClasses_and_finite_aut F (Circle × Circle) fun Q => Q.finite_aut
  rw [bordismMap_empty_empty F S hS f x y, partitionFunction_torus, ENNReal.toReal_natCast]
  push_cast
  rfl

/-- An instance of the gluing law, the one that these tests reach. The point with both parts
empty, a closed manifold, is cut along itself into two bordisms: the point as a bordism from
the empty set `S` to the whole point `U`, and the point as a bordism from `U` to `S`. `Z_F` of
the closed point is the composite of the maps of the two pieces: their weights `1` and `1 / #F`
multiply to the weight `1 / #F` of the closed point. With every bundle weighted by all of its
automorphisms the composite would be the multiplication by `1 / #F ^ 2`. -/
theorem bordismMap_point_comp [Finite F] (S U : Set PUnit.{1}) (hS : S = ∅) (hU : U = Set.univ)
    (f : stateSpace F S) (y : Quotient (isIsomorphicSetoid (Bun F S))) :
    bordismMap F U S (bordismMap F S U f) y = bordismMap F S S f y := by
  subst hS hU
  have := Fintype.ofFinite F
  have h1 : bordismMap F ∅ Set.univ f = f default • fun _ => (1 : ℂ) := funext fun z => by
    rw [bordismMap_empty_point, Pi.smul_apply, smul_eq_mul, mul_one]
  have : Finite (Quotient (isIsomorphicSetoid (Bun F PUnit.{1}))) := Finite.of_subsingleton
  have (Q : Bun F PUnit.{1}) : Finite (Q ⟶ Q) := Finite.of_equiv _ (autEquivPoint F Q)
  rw [h1, bordismMap_smul, Pi.smul_apply, bordismMap_point_empty,
    bordismMap_empty_empty F ∅ rfl f default y, partitionFunction_point, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, mul_comm]
  push_cast
  rfl

/-- An isomorphism of principal bundles over the interval `[0, 1]` is determined by its
restriction to a part `S` of the interval that has a point, the interval being connected. -/
theorem faithful_restrictFunctor_core_of_mem {S : Set I} {b : I} (hb : b ∈ S) :
    ((restrictFunctor (F := F) S).core).Faithful where
  map_injective {B A} ψ ψ' h := by
    obtain ⟨p⟩ := (toCovering B.of).nonempty_fiber b
    have hp' : B.of.proj p.1 = b := p.2
    have hpS : B.of.proj (p.1 : B.of.E) ∈ S := hp'.symm ▸ hb
    have hp : Hom.toFun ψ.iso.hom p.1 = Hom.toFun ψ'.iso.hom p.1 :=
      congrArg (fun m : (restrictFunctor S).core.obj B ⟶
        (restrictFunctor S).core.obj A => (Hom.toFun m.iso.hom ⟨p.1, hpS⟩).1) h
    refine Core.hom_ext (Hom.ext (ContinuousMap.ext fun q => ?_))
    exact FiniteGauge.PrincipalBundleB.hom_apply_eq_of_mem_connectedComponent
      (homEquivCovering _ _ ψ.iso.hom) (homEquivCovering _ _ ψ'.iso.hom) hp
      (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)

/-- An isomorphism of principal bundles over the interval `[0, 1]` is determined by its
restriction to a point `b` of the interval. -/
instance faithful_restrictFunctor_core_unitInterval (b : I) :
    ((restrictFunctor (F := F) ({b} : Set I)).core).Faithful :=
  faithful_restrictFunctor_core_of_mem F (Set.mem_singleton b)

/-- Any two principal bundles over the interval `[0, 1]` are isomorphic, the interval
being simply connected. -/
theorem nonempty_hom_unitInterval (Q Q' : Bun F I) : Nonempty (Q ⟶ Q') := by
  have : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, unitInterval.zero_mem⟩
  have : SimplyConnectedSpace I := SimplyConnectedSpace.ofContractible I
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  obtain ⟨β⟩ := FiniteGauge.PrincipalBundleB.isIsomorphic_of_simplyConnectedSpace
    (toCovering Q.of) (toCovering Q'.of)
  exact ⟨⟨(isoEquivCovering _ _).symm β⟩⟩

/-- Left translation by `g` in the fibre of the trivial bundle over `X`, as an
isomorphism of principal bundles, with inverse the left translation by `g⁻¹`. -/
def leftMulIso (X : Type) [TopologicalSpace X] (g : F) :
    trivialBundle F X ≅ trivialBundle F X where
  hom := leftMul F X g
  inv := leftMul F X g⁻¹
  hom_inv_id := Hom.ext (ContinuousMap.ext fun x => Prod.ext rfl (inv_mul_cancel_left g x.2))
  inv_hom_id := Hom.ext (ContinuousMap.ext fun x => Prod.ext rfl (mul_inv_cancel_left g x.2))

/-- Left translation by `h x` in the fibre over each point `x` of a part `S` of the
base with the discrete topology, on the restriction of the trivial bundle to `S`. -/
def leftMulRestrict {X : Type} [TopologicalSpace X] (S : Set X) [DiscreteTopology S]
    (h : S → F) : (restrictFunctor S).obj (trivialBundle F X) ⟶
      (restrictFunctor S).obj (trivialBundle F X) :=
  Hom.mk ⟨fun x => ⟨(x.1.1, h ⟨x.1.1, x.2⟩ * x.1.2), x.2⟩,
      ((continuous_fst.comp continuous_subtype_val).prodMk
        (((continuous_of_discreteTopology (f := h)).comp
          ((continuous_fst.comp continuous_subtype_val).subtype_mk fun x => x.2)).mul
          (continuous_snd.comp continuous_subtype_val))).subtype_mk fun x => x.2⟩
    (fun _ => rfl) (fun _ _ => Subtype.ext (Prod.ext rfl (mul_assoc _ _ _).symm))

/-- The automorphisms of the restriction of the trivial bundle to a part `S` of the base
with the discrete topology are the left translations by the functions from `S` to `F`. -/
def autRestrictEquiv {X : Type} [TopologicalSpace X] (S : Set X) [DiscreteTopology S] :
    (S → F) ≃ ((restrictFunctor S).core.obj (⟨trivialBundle F X⟩ : Bun F X) ⟶
      (restrictFunctor S).core.obj ⟨trivialBundle F X⟩) where
  toFun h := ⟨{ hom := leftMulRestrict F S h
                inv := leftMulRestrict F S fun x => (h x)⁻¹
                hom_inv_id := Hom.ext (ContinuousMap.ext fun x =>
                  Subtype.ext (Prod.ext rfl (inv_mul_cancel_left _ x.1.2)))
                inv_hom_id := Hom.ext (ContinuousMap.ext fun x =>
                  Subtype.ext (Prod.ext rfl (mul_inv_cancel_left _ x.1.2))) }⟩
  invFun ρ x := (Hom.toFun ρ.iso.hom ⟨(x.1, (1 : F)), x.2⟩).1.2
  left_inv h := funext fun x => mul_one (h x)
  right_inv ρ := by
    refine Core.hom_ext (Hom.ext (ContinuousMap.ext fun x => ?_))
    obtain ⟨⟨t, g⟩, ht⟩ := x
    let x₁ : ((restrictFunctor S).obj (trivialBundle F X)).E := ⟨(t, (1 : F)), ht⟩
    have h1 := Hom.map_smul ρ.iso.hom (op g) x₁
    have hx : (op g • x₁ : ((restrictFunctor S).obj (trivialBundle F X)).E) =
        ⟨(t, g), ht⟩ := Subtype.ext (Prod.ext rfl (one_mul g))
    have h2 := Hom.proj_comp ρ.iso.hom x₁
    have h3 : ρ.iso.hom.toFun ⟨(t, g), ht⟩ = op g • ρ.iso.hom.toFun x₁ :=
      (congrArg _ hx.symm).trans h1
    refine Eq.trans ?_ h3.symm
    exact Subtype.ext (Prod.ext (congrArg Subtype.val h2).symm rfl)

/-- Every isomorphism between the restrictions of two principal bundles over the
interval `[0, 1]` to a point `b` is the restriction of an isomorphism of the bundles. The
interval is simply connected, so both bundles are trivial, and an isomorphism of the trivial
bundle over the point is a left translation in the fibre, which extends over the interval. -/
instance full_restrictFunctor_core_unitInterval (b : I) :
    ((restrictFunctor (F := F) ({b} : Set I)).core).Full where
  map_surjective {B A} ρ := by
    let T : Bun F I := ⟨trivialBundle F I⟩
    obtain ⟨bB⟩ := nonempty_hom_unitInterval F B T
    obtain ⟨bA⟩ := nonempty_hom_unitInterval F A T
    let r := (restrictFunctor (F := F) ({b} : Set I)).core
    let ρ' : r.obj T ⟶ r.obj T := Groupoid.inv (r.map bB) ≫ ρ ≫ r.map bA
    let h := (autRestrictEquiv F ({b} : Set I)).symm ρ'
    let l : T ⟶ T := ⟨leftMulIso F I (h ⟨b, rfl⟩)⟩
    have hl : r.map l = ρ' := by
      rw [← (autRestrictEquiv F ({b} : Set I)).apply_symm_apply ρ']
      refine Core.hom_ext (Hom.ext (ContinuousMap.ext fun x => Subtype.ext (Prod.ext rfl ?_)))
      obtain ⟨⟨t, g⟩, ht⟩ := x
      obtain rfl : t = b := ht
      rfl
    refine ⟨bB ≫ l ≫ Groupoid.inv bA, ?_⟩
    change r.map (bB ≫ l ≫ Groupoid.inv bA) = ρ
    rw [Functor.map_comp, Functor.map_comp, hl]
    simp [ρ']

/-- Over a base with at most one point the principal bundles form one class at most. -/
instance subsingleton_isoClasses_of_subsingleton (X : Type) [TopologicalSpace X]
    [Subsingleton X] : Subsingleton (Quotient (isIsomorphicSetoid (Bun F X))) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun P Q =>
    (nonempty_iso_of_subsingleton P.of Q.of).elim fun i =>
      Quotient.sound ⟨asIso (⟨i⟩ : P ⟶ Q)⟩⟩

/-- A bordism that is not a point: the interval `[0, 1]` from a point `a` of it to a point `b`;
for `a = 0` and `b = 1` it is the cylinder over a point, from one end to the other. Over each
of the two points the bundles form one class, and `Z_F` of the interval carries a function on
the class over `a` to the function with the same value on the class over `b`: the cylinder
gives the identity. Every bundle over the interval is trivial, the pairs `(Q, φ)` form one
class, and an automorphism of `Q` that is the identity over `b` is the identity; with each
bundle weighted by all of its automorphisms the value would be divided by `#F`. -/
theorem bordismMap_unitInterval (a b : unitInterval) (f : stateSpace F ({a} : Set unitInterval))
    (x : Quotient (isIsomorphicSetoid (Bun F ({a} : Set unitInterval))))
    (y : Quotient (isIsomorphicSetoid (Bun F ({b} : Set unitInterval)))) :
    bordismMap F {a} {b} f y = f x := by
  let T : Bun F I := ⟨trivialBundle F I⟩
  obtain ⟨e⟩ := nonempty_iso_of_subsingleton ((restrictFunctor ({b} : Set I)).obj T.of) y.out.of
  exact (Groupoid.pushPull_eq_of_full_of_faithful (restrictFunctor ({a} : Set I)).core
    (restrictFunctor ({b} : Set I)).core f y T ⟨e⟩).trans (congrArg f (Subsingleton.elim _ _))

/-- Every principal bundle over a part `S` of the base with the discrete topology is
isomorphic to the restriction of the trivial bundle to `S`: a point chosen in each fibre gives a
map of bundles from the trivial one, and a map of principal bundles is an isomorphism. -/
theorem nonempty_iso_restrict_trivialBundle {X : Type} [TopologicalSpace X] (S : Set X)
    [DiscreteTopology S] (P : PrincipalBundle.{0} F S) :
    Nonempty ((restrictFunctor S).obj (trivialBundle F X) ≅ P) := by
  let p : ∀ x : S, P.proj ⁻¹' {x} := fun x => ((toCovering P).nonempty_fiber x).some
  let m : (restrictFunctor S).obj (trivialBundle F X) ⟶ P :=
    Hom.mk ⟨fun x => op x.1.2 • ((p ⟨x.1.1, x.2⟩).1 : P.E),
        (continuous_op.comp (continuous_snd.comp continuous_subtype_val)).smul
          ((continuous_of_discreteTopology (f := fun x : S => ((p x).1 : P.E))).comp
            ((continuous_fst.comp continuous_subtype_val).subtype_mk fun x => x.2))⟩
      (fun x => (P.proj_smul _ _).trans (p ⟨x.1.1, x.2⟩).2)
      (fun g x => by
        change op (x.1.2 * g.unop) • ((p ⟨x.1.1, x.2⟩).1 : P.E) =
          g • (op x.1.2 • ((p ⟨x.1.1, x.2⟩).1 : P.E))
        rw [MulOpposite.op_mul, MulOpposite.op_unop, mul_smul])
  exact ⟨(isoEquivCovering _ _).symm (asIso (homEquivCovering _ _ m))⟩

/-- A case where the identification `φ` counts: the interval `[0, 1]` as a bordism from the
empty set to two of its points `a ≠ b`; for `a = 0` and `b = 1` both ends are outgoing. Every
bundle `Q` over the interval is trivial and has `#F` automorphisms, an identification of its
restriction to the two points with a given bundle can be chosen in `#F ^ 2` ways, and the
automorphisms of `Q` act freely on these: the pairs `(Q, φ)` form `#F` classes, each of weight
`1`, and `Z_F` of the interval is the multiplication by `#F`. Counting the bundles `Q` alone,
without `φ`, would give `1`. -/
theorem bordismMap_unitInterval_pair [Finite F] (a b : unitInterval) (hab : a ≠ b)
    (S : Set unitInterval) (hS : S = ∅) (f : stateSpace F S)
    (x : Quotient (isIsomorphicSetoid (Bun F S)))
    (y : Quotient (isIsomorphicSetoid (Bun F ({a, b} : Set unitInterval)))) :
    bordismMap F S {a, b} f y = (Nat.card F : ℂ) * f x := by
  subst hS
  let T : Bun F I := ⟨trivialBundle F I⟩
  let r' := (restrictFunctor (F := F) ({a, b} : Set I)).core
  have : r'.Faithful := faithful_restrictFunctor_core_of_mem F (Set.mem_insert a {b})
  have key := Groupoid.pushPull_mul_card_of_faithful
    (restrictFunctor (F := F) (∅ : Set I)).core r' (nonempty_hom_unitInterval F) f y T
  have hT : Nat.card (T ⟶ T) = Nat.card F := by
    rw [Nat.card_congr ((Functor.FullyFaithful.ofFullyFaithful
      (restrictFunctor (F := F) ({a} : Set I)).core).homEquiv.trans
        ((autRestrictEquiv F ({a} : Set I)).symm.trans (Equiv.funUnique _ _)))]
  obtain ⟨j⟩ := nonempty_iso_restrict_trivialBundle F ({a, b} : Set I) y.out.of
  have hy : Nat.card (r'.obj T ⟶ y.out) = Nat.card F ^ 2 := by
    have e : (r'.obj T ⟶ r'.obj T) ≃ (r'.obj T ⟶ y.out) :=
      (Iso.refl _).homCongr (asIso (⟨j⟩ : r'.obj T ⟶ y.out))
    rw [← Nat.card_congr e, ← Nat.card_congr (autRestrictEquiv F ({a, b} : Set I)),
      Nat.card_fun, Nat.card_coe_set_eq, Set.ncard_pair hab]
  have hF : (Nat.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [hT, hy] at key
  have hx : f (Quotient.mk _ ((restrictFunctor (F := F) (∅ : Set I)).core.obj T)) = f x :=
    congrArg f (Subsingleton.elim _ _)
  change Groupoid.pushPull _ r' f y = _
  apply mul_right_cancel₀ hF
  rw [key, hx]
  push_cast
  ring


end DijkgraafWitten

namespace PrincipalBundle

variable {F : Type} [Group F] [TopologicalSpace F] [DiscreteTopology F] {X : Type}
  [TopologicalSpace X]

/-- Every morphism of principal bundles over `X` is invertible, for a discrete group `F`, and
its inverse is again a morphism: an equivariant continuous map over the identity of `X`. The
two bundles are quotient coverings of `X` by the group, and an equivariant map over `X`
between them is a homeomorphism. -/
theorem isIso_hom_of_discreteTopology {P Q : PrincipalBundle.{0} F X} (f : P ⟶ Q) :
    IsIso f :=
  have : IsIso ((toCoveringFunctor F X).map f) := inferInstance
  (fullyFaithfulToCoveringFunctor F X).isIso_of_isIso_map f

/-- The inverse of a morphism of principal bundles, read on the total spaces: a morphism the
other way that undoes the given one on both sides. -/
theorem exists_hom_leftInverse_rightInverse {P Q : PrincipalBundle.{0} F X} (f : P ⟶ Q) :
    ∃ g : Q ⟶ P, (∀ p, Hom.toFun g (Hom.toFun f p) = p) ∧
      ∀ q, Hom.toFun f (Hom.toFun g q) = q := by
  have := isIso_hom_of_discreteTopology f
  exact ⟨inv f, fun p => DFunLike.congr_fun (congrArg Hom.toFun (IsIso.hom_inv_id f)) p,
    fun q => DFunLike.congr_fun (congrArg Hom.toFun (IsIso.inv_hom_id f)) q⟩

open PrepWitness in
/-- The source's map `(z, g) ↦ (z², g)` of the trivial `ℤ/2`-bundle over the circle covers
`z ↦ z²` and not the identity of the circle: it is a map of bundles and no morphism, so no
`Hom` has it as its map of total spaces. -/
theorem not_exists_hom_toFun_eq_sq :
    ¬ ∃ f : Hom (trivialBundle (Cyclic 2) Circle) (trivialBundle (Cyclic 2) Circle),
      ∀ (z : Circle) (g : Cyclic 2), Hom.toFun f (z, g) = (z ^ 2, g) := by
  rintro ⟨f, hf⟩
  have hz : Circle.exp Real.pi ≠ 1 := fun h => by
    have h2 := congrArg (fun z : Circle => (z : ℂ)) h
    simp only [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_one] at h2
    norm_num at h2
  have h1 := Hom.proj_comp f ((Circle.exp Real.pi, 1) : Circle × Cyclic 2)
  rw [hf] at h1
  change Circle.exp Real.pi ^ 2 = Circle.exp Real.pi at h1
  rw [sq, mul_eq_left] at h1
  exact hz h1

end PrincipalBundle

namespace PrincipalBundle

section Connected

variable (F : Type) [Group F] [TopologicalSpace F] [DiscreteTopology F]

/-- Over a connected base two morphisms of principal bundles that agree at one point are
equal. -/
theorem hom_eq_of_apply_eq {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    {P Q : PrincipalBundle.{0} F X} (f g : P ⟶ Q) (p : P.E)
    (h : Hom.toFun f p = Hom.toFun g p) : f = g :=
  Hom.ext (ContinuousMap.ext fun q =>
    FiniteGauge.PrincipalBundleB.hom_apply_eq_of_mem_connectedComponent
      (homEquivCovering P Q f) (homEquivCovering P Q g) h
      (by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact Set.mem_univ _))

/-- A principal bundle over the interval receives a map from the trivial bundle that
sends `(0, 1)` to a given point over `0`: the identity path of the interval lifts to a section
through that point, and the section is spread over the fibres by the group. -/
theorem exists_hom_trivialBundle_unitInterval (P : PrincipalBundle.{0} F unitInterval)
    (q : P.E) (hq : P.proj q = 0) :
    ∃ τ : PrepWitness.trivialBundle F unitInterval ⟶ P,
      Hom.toFun τ ((0, 1) : unitInterval × F) = q := by
  have cov : IsCoveringMap P.proj := P.isPrincipalBundle_proj.isQuotientCoveringMap.isCoveringMap
  have h0 : ContinuousMap.id unitInterval 0 = P.proj q := hq.symm
  let s : C(unitInterval, P.E) := cov.liftPath (ContinuousMap.id unitInterval) q h0
  have hs (t : unitInterval) : P.proj (s t) = t :=
    congr_fun (cov.liftPath_lifts (ContinuousMap.id unitInterval) q h0) t
  have hs0 : s 0 = q := cov.liftPath_zero (ContinuousMap.id unitInterval) q h0
  refine ⟨Hom.mk ⟨fun x : unitInterval × F => op x.2 • s x.1,
      (continuous_op.comp continuous_snd).smul (s.continuous.comp continuous_fst)⟩
    (fun x => (P.proj_smul _ _).trans (hs _)) (fun a x => ?_), ?_⟩
  · change op (x.2 * a.unop) • s x.1 = a • op x.2 • s x.1
    rw [op_mul, op_unop, mul_smul]
  · change op (1 : F) • s 0 = q
    rw [op_one, one_smul, hs0]

/-- Every principal bundle over the interval is isomorphic to the trivial one, in the groupoid
`Bun_F([0, 1])`. -/
theorem nonempty_hom_trivialBundle_unitInterval (Q : Bun F unitInterval) :
    Nonempty ((⟨PrepWitness.trivialBundle F unitInterval⟩ : Bun F unitInterval) ⟶ Q) := by
  obtain ⟨q, hq⟩ := Q.of.isPrincipalBundle_proj.surjective (0 : unitInterval)
  obtain ⟨τ, -⟩ := exists_hom_trivialBundle_unitInterval F Q.of q hq
  exact ⟨⟨@asIso _ _ _ _ τ (isIso_hom_of_discreteTopology τ)⟩⟩

/-- The automorphisms of the trivial bundle over the interval are the translations by
the elements of the group, the same at every point of the interval: `F ≃ Aut([0, 1] × F)`. -/
def autEquivTrivialUnitInterval :
    F ≃ ((⟨PrepWitness.trivialBundle F unitInterval⟩ : Bun F unitInterval) ⟶
      ⟨PrepWitness.trivialBundle F unitInterval⟩) where
  toFun g := ⟨@asIso _ _ _ _ (PrepWitness.leftMul F unitInterval g)
    (isIso_hom_of_discreteTopology (PrepWitness.leftMul F unitInterval g))⟩
  invFun α := (Hom.toFun α.iso.hom ((0, 1) : unitInterval × F)).2
  left_inv g := mul_one g
  right_inv α := Core.hom_ext (hom_eq_of_apply_eq F _ _ ((0, 1) : unitInterval × F)
    (Prod.ext (Hom.proj_comp α.iso.hom ((0, 1) : unitInterval × F)).symm (mul_one _)))

/-- In the groupoid `Bun_F([0, 1])` every bundle has exactly `#F` automorphisms: an automorphism
is fixed by what it does over one point, since the interval is connected, and every element of
the group occurs. A groupoid that remembered only which bundles are isomorphic would have one
automorphism here; over two separate points there are `#F * #F`. -/
theorem natCard_aut_unitInterval (Q : Bun F unitInterval) : Nat.card (Q ⟶ Q) = Nat.card F := by
  obtain ⟨θ⟩ := nonempty_hom_trivialBundle_unitInterval F Q
  exact (Nat.card_congr ((autEquivTrivialUnitInterval F).trans
    ((asIso θ).homCongr (asIso θ)))).symm

/-- All principal bundles over the interval are isomorphic: `Bun_F([0, 1])` has one class. -/
theorem natCard_isoClasses_unitInterval :
    Nat.card (Quotient (isIsomorphicSetoid (Bun F unitInterval))) = 1 := by
  have : Subsingleton (Quotient (isIsomorphicSetoid (Bun F unitInterval))) :=
    ⟨fun c d => Quotient.inductionOn₂ c d fun P Q => by
      obtain ⟨θ⟩ := nonempty_hom_trivialBundle_unitInterval F P
      obtain ⟨θ'⟩ := nonempty_hom_trivialBundle_unitInterval F Q
      exact Quotient.sound ⟨(asIso θ).symm.trans (asIso θ')⟩⟩
  have : Nonempty (Quotient (isIsomorphicSetoid (Bun F unitInterval))) :=
    ⟨Quotient.mk _ ⟨PrepWitness.trivialBundle F unitInterval⟩⟩
  exact Nat.card_unique

/-- Over the circle the classes of principal `F`-bundles are as many as the conjugacy classes of
`F`, the class of the holonomy around the circle: for `F ≠ 1` there are bundles that are not
isomorphic to the trivial one, and `Bun_F(S¹)` is not connected. -/
theorem natCard_isoClasses_circle :
    Nat.card (Quotient (isIsomorphicSetoid (Bun F Circle))) = Nat.card (ConjClasses F) :=
  (Nat.card_congr (isoClassEquivCovering F Circle)).trans
    (FiniteGauge.PrincipalBundleB.card_isoClass_circle F)

/-- The listed example: left translation by the generator on the trivial `ℤ/2`-bundle
`S¹ × ℤ/2 → S¹` is a morphism of the groupoid `Bun_{ℤ/2}(S¹)`, an automorphism of the trivial
bundle that is not the identity. -/
theorem exists_aut_trivialBundle_circle_ne_id :
    ∃ α : (⟨PrepWitness.trivialBundle (PrepWitness.Cyclic 2) Circle⟩ :
        Bun (PrepWitness.Cyclic 2) Circle) ⟶
          ⟨PrepWitness.trivialBundle (PrepWitness.Cyclic 2) Circle⟩,
      α.iso.hom = gaugeCircle_prepWitness ∧ α ≠ 𝟙 _ :=
  ⟨⟨@asIso _ _ _ _ gaugeCircle_prepWitness
      (isIso_hom_of_discreteTopology gaugeCircle_prepWitness)⟩, rfl,
    fun h => gaugeCircle_prepWitness_ne_id (congrArg (fun m => m.iso.hom) h)⟩

/-- Over a connected base every map of the trivial bundle to itself is the translation by one
element of the group, the same at every point of the base. -/
theorem hom_trivialBundle_eq_leftMul {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    (x₀ : X) (φ : Hom (PrepWitness.trivialBundle F X) (PrepWitness.trivialBundle F X)) :
    φ = PrepWitness.leftMul F X (Hom.toFun φ ((x₀, 1) : X × F)).2 :=
  hom_eq_of_apply_eq F φ _ ((x₀, 1) : X × F)
    (Prod.ext (Hom.proj_comp φ ((x₀, 1) : X × F)) (mul_one _).symm)

end Connected

end PrincipalBundle

namespace PrincipalBundle

section Smooth

open scoped Manifold ContDiff

variable {F : Type u} [Group F] [TopologicalSpace F] [DiscreteTopology F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Over a manifold every morphism of principal bundles is smooth, as the maps of the source
are: its map of total spaces is the map of a smooth map of bundles, for the charts that the
total spaces take from the base through the local inverses of the projections. Reading the
source's smooth maps as continuous ones loses nothing there. -/
theorem Hom.exists_smoothBundleMap_toFun_eq {P Q : PrincipalBundle.{u} F M} (f : Hom P Q) :
    ∃ φ : FiniteGauge.PrincipalBundleB.SmoothBundleMap I I (toCovering P) (toCovering Q),
      φ.toFun = Hom.toFun f :=
  ⟨FiniteGauge.PrincipalBundleB.Hom.toSmoothBundleMap I (homEquivCovering P Q f), rfl⟩

end Smooth

end PrincipalBundle

namespace PrincipalBundle

section Maps

variable {F : Type} [Group F] [TopologicalSpace F] [DiscreteTopology F] {B B' X : Type}
  [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace X]

/-- A continuous map of the total spaces of two principal bundles, over any two bases,
commutes with the right action of the group. These are the maps of bundles of the source, which
over manifolds are smooth as well. -/
def IsEquivariant (P : PrincipalBundle.{0} F B) (Q : PrincipalBundle.{0} F B')
    (φ : C(P.E, Q.E)) : Prop :=
  ∀ (g : Fᵐᵒᵖ) (p : P.E), φ (g • p) = g • φ p

/-- A map of bundles descends to the bases: a continuous map of the total spaces of two
principal bundles, over any two bases, that commutes with the action of the group lies over
exactly one map of the bases, which sends the image of a point `p` to the image of `φ p`, and
this map is continuous. Composing it with morphisms of bundles, before and after, gives a map
of bundles over the same map of the bases. -/
theorem exists_continuous_proj_comp_and_comp_hom {P : PrincipalBundle.{0} F B}
    {Q : PrincipalBundle.{0} F B'} (φ : C(P.E, Q.E)) (hφ : IsEquivariant P Q φ) :
    ∃ b : B → B', Continuous b ∧
      (∀ b' : B → B', (∀ p, Q.proj (φ p) = b' (P.proj p)) ↔ b' = b) ∧
      ∀ (P' : PrincipalBundle.{0} F B) (Q' : PrincipalBundle.{0} F B') (α : Hom P' P)
        (β : Hom Q Q'),
        IsEquivariant P' Q' ((Hom.toFun β).comp (φ.comp (Hom.toFun α))) ∧
          ∀ p, Q'.proj (Hom.toFun β (φ (Hom.toFun α p))) = b (P'.proj p) := by
  have hP := P.isPrincipalBundle_proj
  have hQ := Q.isPrincipalBundle_proj
  have hq : Topology.IsQuotientMap (⟨P.proj, hP.continuous⟩ : C(P.E, B)) :=
    hP.isOpenQuotientMap.isQuotientMap
  have hfac : Function.FactorsThrough ((⟨Q.proj, hQ.continuous⟩ : C(Q.E, B')).comp φ)
      (⟨P.proj, hP.continuous⟩ : C(P.E, B)) := fun p q h => by
    obtain ⟨g, rfl⟩ := hP.exists_smul_eq h
    change Q.proj (φ p) = Q.proj (φ (g • p))
    rw [hφ, Q.proj_smul]
  have hlift (p : P.E) : Q.proj (φ p) = hq.lift _ hfac (P.proj p) :=
    (DFunLike.congr_fun (hq.lift_comp _ hfac) p).symm
  refine ⟨hq.lift _ hfac, (hq.lift _ hfac).continuous, fun b' => ⟨fun hb' => ?_, ?_⟩,
    fun P' Q' α β => ⟨fun g p => ?_, fun p => ?_⟩⟩
  · funext x
    obtain ⟨p, rfl⟩ := hP.surjective x
    rw [← hb', hlift]
  · rintro rfl p
    exact hlift p
  · change Hom.toFun β (φ (Hom.toFun α (g • p))) = g • Hom.toFun β (φ (Hom.toFun α p))
    rw [Hom.map_smul α, hφ, Hom.map_smul β]
  · rw [Hom.proj_comp β, hlift, Hom.proj_comp α]

/-- The morphisms among the maps of bundles: over one base, a continuous map of total spaces
that commutes with the action of the group is the map of a morphism exactly when the map of
the base that it lies over is the identity. -/
theorem exists_hom_toFun_eq_iff_eq_id {P Q : PrincipalBundle.{0} F X} (φ : C(P.E, Q.E))
    (hφ : IsEquivariant P Q φ) (b : X → X) (hb : ∀ p, Q.proj (φ p) = b (P.proj p)) :
    (∃ f : Hom P Q, Hom.toFun f = φ) ↔ b = id := by
  constructor
  · rintro ⟨f, rfl⟩
    funext x
    obtain ⟨p, rfl⟩ := P.isPrincipalBundle_proj.surjective x
    rw [← hb, Hom.proj_comp]
    rfl
  · rintro rfl
    exact ⟨Hom.mk φ hb hφ, rfl⟩

open PrepWitness in
/-- The source's example `(z, g) ↦ (z², g)`, a continuous map of the total space of the
trivial `ℤ/2`-bundle over the circle to itself. -/
def circleSquaring : C((trivialBundle (Cyclic 2) Circle).E, (trivialBundle (Cyclic 2) Circle).E) :=
  ⟨fun x : Circle × Cyclic 2 => (x.1 ^ 2, x.2), (continuous_fst.pow 2).prodMk continuous_snd⟩

open PrepWitness in
/-- The source's example `(z, g) ↦ (z², g)` on the trivial `ℤ/2`-bundle over the circle
commutes with the action of the group and lies over `z ↦ z²`: it is a map of bundles. The map
`z ↦ z²` is not the identity of the circle, so it is not the map of a morphism. -/
theorem isEquivariant_circleSquaring_and_not_exists_hom :
    (∀ (z : Circle) (g : Cyclic 2), circleSquaring (z, g) = (z ^ 2, g)) ∧
      IsEquivariant (trivialBundle (Cyclic 2) Circle) (trivialBundle (Cyclic 2) Circle)
        circleSquaring ∧
      (∀ p : (trivialBundle (Cyclic 2) Circle).E,
        (trivialBundle (Cyclic 2) Circle).proj (circleSquaring p) =
          (trivialBundle (Cyclic 2) Circle).proj p ^ 2) ∧
      ¬ ∃ f : Hom (trivialBundle (Cyclic 2) Circle) (trivialBundle (Cyclic 2) Circle),
        Hom.toFun f = circleSquaring := by
  have hsmul : IsEquivariant (trivialBundle (Cyclic 2) Circle)
      (trivialBundle (Cyclic 2) Circle) circleSquaring := fun _ _ => rfl
  refine ⟨fun _ _ => rfl, hsmul, fun _ => rfl, fun h => ?_⟩
  have h1 := congrFun ((exists_hom_toFun_eq_iff_eq_id circleSquaring hsmul
    (fun z : Circle => z ^ 2) fun _ => rfl).mp h) (Circle.exp Real.pi)
  change Circle.exp Real.pi ^ 2 = Circle.exp Real.pi at h1
  rw [pow_two, mul_eq_left] at h1
  have h2 := congrArg (fun z : Circle => (z : ℂ)) h1
  simp only [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_one] at h2
  norm_num at h2

end Maps

section SmoothMaps

open scoped Manifold ContDiff

open FiniteGauge.PrincipalBundleB (SmoothBundleMap ContinuousBundleMap)

variable {F : Type u} [Group F] [TopologicalSpace F] [DiscreteTopology F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- The morphisms of two bundles over one base are the morphisms of their quotient coverings,
the bundles of `FiniteGauge.PrincipalBundleB`: the same maps of total spaces. -/
theorem exists_hom_toFun_eq_iff_exists_hom_toCovering {P Q : PrincipalBundle.{u} F M}
    (φ : P.E → Q.E) :
    (∃ f : Hom P Q, ⇑(Hom.toFun f) = φ) ↔
      ∃ f : toCovering P ⟶ toCovering Q, FiniteGauge.PrincipalBundleB.Hom.toFun f = φ :=
  ⟨fun ⟨f, hf⟩ => ⟨homEquivCovering P Q f, hf⟩,
    fun ⟨f, hf⟩ => ⟨(homEquivCovering P Q).symm f, hf⟩⟩

/-- Over one base, the morphisms are the smooth maps of bundles that induce the identity of
the base: a map of bundles between two bundles over `M` is the map of a morphism exactly when
it commutes with the projections. -/
theorem exists_hom_toFun_eq_smoothBundleMap_iff {P Q : PrincipalBundle.{u} F M}
    (φ : SmoothBundleMap I I (toCovering P) (toCovering Q)) :
    (∃ f : Hom P Q, ⇑(Hom.toFun f) = φ.toFun) ↔ ∀ p, Q.proj (φ.toFun p) = P.proj p := by
  constructor
  · rintro ⟨f, hf⟩ p
    rw [← hf]
    exact Hom.proj_comp f p
  · intro h
    exact ⟨Hom.mk ⟨φ.toFun, φ.continuous_toFun⟩ h φ.map_smul', rfl⟩

open PrepWitness in
/-- The source's example is smooth: `(z, g) ↦ (z², g)` is the map of total spaces of a map of
bundles, in the sense of `FiniteGauge.PrincipalBundleB.SmoothBundleMap`, from the trivial
`ℤ/2`-bundle over the circle to itself, and it is not the map of a morphism. -/
theorem exists_smoothBundleMap_toFun_eq_circleSquaring_and_not_exists_hom :
    ∃ ψ : SmoothBundleMap (𝓡 1) (𝓡 1) (toCovering (trivialBundle (Cyclic 2) Circle))
        (toCovering (trivialBundle (Cyclic 2) Circle)),
      ψ.toFun = ⇑circleSquaring ∧
        ¬ ∃ f : Hom (trivialBundle (Cyclic 2) Circle) (trivialBundle (Cyclic 2) Circle),
          ⇑(Hom.toFun f) = ψ.toFun := by
  let χ : ContinuousBundleMap (toCovering (trivialBundle (Cyclic 2) Circle))
      (toCovering (trivialBundle (Cyclic 2) Circle)) :=
    ⟨circleSquaring, circleSquaring.continuous, fun _ _ => rfl⟩
  have hbase : (fun z : Circle => z ^ 2) = χ.base := χ.eq_base _ fun _ => rfl
  refine ⟨χ.toSmoothBundleMap (hbase ▸ contMDiff_pow 2), rfl, ?_⟩
  rintro ⟨f, hf⟩
  exact isEquivariant_circleSquaring_and_not_exists_hom.2.2.2 ⟨f, DFunLike.coe_injective hf⟩

end SmoothMaps

end PrincipalBundle
