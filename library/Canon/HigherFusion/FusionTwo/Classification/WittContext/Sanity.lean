import Canon.HigherFusion.FusionTwo.Classification.Parity.Sanity
import Canon.HigherFusion.FusionTwo.Classification.SVectNondegenerate.Sanity
import Canon.HigherFusion.FusionTwo.Classification.WittContext
import Canon.Lemmas.HigherFusion.FusionTwo.CentralActionUnit
import Canon.Lemmas.HigherFusion.FusionTwo.NondegenerateDelooping
import Canon.Lemmas.HigherFusion.FusionTwo.SuperDelooping
import Canon.Lemmas.HigherFusion.FusionTwo.WittIndecomposable
import Canon.Lemmas.HigherFusion.FusionTwo.ZeroGrayCat
import Canon.Lemmas.HigherFusion.FusionTwo.ZeroMorphisms
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.Components
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.ContextFibre
import Canon.Lemmas.FurtherNotions.WittBimodule.Centralizers
import Canon.Lemmas.FurtherNotions.WittEquivalence.Examples
import Canon.Lemmas.ShortProofs.HigherFusion.TwoVertex.Context
import Canon.Lemmas.ShortProofs.WittVertices.Comparison
import Canon.Lemmas.ShortProofs.WittVertices.PiZero
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.FromSuper
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.SuperObject
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.Univalent
import Canon.HigherFusion.FusionTwo.Classification.WittContext.Witnesses.Ends

/-!
# Tests for Witt equivalences and the 4-groupoid `Witt(sVect)`

Witt equivalences in a linear Gray category with a central functor from `E`:

* The unit of an object is one exactly when its endomorphisms are nondegenerate over `E`; for lines
  graded by a finite abelian group and `E` the vector spaces, when the pairing of the degrees by the
  double braiding is nondegenerate.
* A zero morphism is none, although the endomorphisms of the units may be nondegenerate, nor is the
  direct sum of two objects with nothing in between; in a context of invertible bimodules over
  super vector spaces all morphisms but the zero morphisms are Witt equivalences.
* At the unit of an object the two central actions are the two embeddings of a braided category in
  its Drinfeld centre.
* Two braided fusion categories with Müger centre `sVect` are the endomorphisms of the units of two
  objects with a Witt equivalence between them exactly when they are Witt equivalent over `sVect` in
  the sense of Davydov, Nikshych and Ostrik.

The 4-groupoid:

* Braided fusion categories with Müger centre `sVect` are the endomorphisms of the units of
  simplices on one object, such as super vector spaces and their product with the toric code, and
  give constant simplices of all dimensions.
* The simplicial category restricts simplices along maps of their objects, and its morphisms are the
  functors over `sVect` that are weak equivalences of linear Gray categories; not all functors are.
  They need not be isomorphisms: two simplices on one object are joined through a third exactly when
  the braided categories at their units are equivalent over `sVect`.
* Two braided fusion categories with Müger centre `sVect` are the ends of a 1-simplex exactly when
  they are Witt equivalent over `sVect`; two 1-simplices with a common end have a composite, given
  by a 2-simplex.
* Outside characteristic two a 1-simplex joins super vector spaces and their product with the toric
  code, which are Witt equivalent and not equivalent.
* Over an algebraically closed field of characteristic zero the braided categories of a simplex have
  one class in the super Witt group.
* The zero linear Gray category with the zero functor from super vector spaces is no simplex.  Two
  labelled copies of the delooping of super vector spaces on one object are none, as the unit does
  not generate them; copies on two objects with nothing in between are none.
* **The fibre of the Müger centre.**  A linear Gray category with a central functor from `sVect` is
  a simplex exactly when it is one of the 4-groupoid of objects of the Morita 4-category of braided
  multifusion categories, whose 1-morphisms are 2-faithful and 2-dominant, and the functor
  identifies `sVect` with the Müger centre of each of its braided categories.
  The realisation of the simplicial category is the homotopy fibre at `sVect` of the Müger centre on
  the realisation of these simplices, the classifying space of the linear 3-categories that each of
  their objects generates; it is that of those with an identification of `sVect` with the Müger
  centre.
* A simplex is the same as a context of invertible bimodules without zero morphisms: the units are
  braided fusion categories with Müger centre `sVect`, and composites through another object reach
  the unit.
* In a simplex the unit of each object has a transparent fermion, so no unit has endomorphisms with
  trivial Müger centre; every endomorphism of a unit that double braids trivially with all others is
  a value of the functor from super vector spaces.
* Every unit is a condensate of `x ⊗ y` for a morphism `x` with right dual `y`, every morphism
  between two objects generates the others, so that no two have only zero morphisms between them,
  and composition through any object is dominant.
* The parity acts on the delooping of super vector spaces, and outside characteristic two on every
  simplex, by a morphism that is no identity, and restriction commutes with it.
-/

namespace HigherFusion.WittContextSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open WittContext (toCentralCat)

universe w u v₁ u₁

section WittEquivalence

open ShortProofs.HigherFusion

/-- **The identity.**  The unit of an object is an `E`-Witt equivalence exactly when its
endomorphisms are nondegenerate over `E`. -/
theorem isWittEquivalence_unit_iff {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E]
    [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] {ι : Type}
    (X : CentralCat.{w, u} k ι E) (i : ι) :
    X.IsWittEquivalence (X.toGrayCat.unit i) ↔ IsNondegenerateOver k (X.central.fn i) :=
  ⟨fun h => h.isNondegenerateOver_left,
    fun h => ⟨h, h, FurtherNotions.WittBimodule.isWittEquivalenceOver_unit X.central h⟩⟩

/-- Over vector spaces: let the lines graded by a finite abelian group be braided by an abelian
cocycle.  They are the endomorphisms of a unit, which is a Witt equivalence exactly when the pairing
of the degrees by the double braiding is nondegenerate. -/
theorem exists_isWittEquivalence_unit_iff (k : Type 1) [Field k] {G : Type} [CommGroup G] [Finite G]
    (ζ : groupCohomology.mulAbelianCocycles₃ G kˣ) :
    ∃ (X : CentralCat.{1, 1} k (Fin 1) (VecG.Trivial k))
      (F : VecG k (groupCohomology.mulAbelianCocycles₃.toCocycle ζ) ⥤ X.toGrayCat.EndUnit 0),
      Nonempty F.Braided ∧ F.IsEquivalence ∧ (X.IsWittEquivalence (X.toGrayCat.unit 0) ↔
        ∀ g : G, (∀ h : G, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1) := by
  let C := VecG k (groupCohomology.mulAbelianCocycles₃.toCocycle ζ)
  have : IsFusion k C := VecG.isFusion
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  have : HasFiniteBiproducts (VecG.Trivial k) := IsLocallyFinite.hasFiniteBiproducts k _
  let _ := (inferInstance : IsFusion k C).rigid.some.toRightRigidCategory
  let e := VecG.trivialInclusion ζ
  let F := Delooping.toWord C ⋙ Delooping.toEndUnit k C 0
  have hF : F.IsEquivalence := inferInstanceAs (Delooping.toWord C ⋙ 𝟭 _).IsEquivalence
  have he (x) : mugerCenter C (e.obj x) := mugerCenter_of_unit_sum
    ((essImage_iff_unit_sum VecG.exists_unit_sum e _).1 ⟨x, ⟨Iso.refl _⟩⟩)
  let X : CentralCat.{1, 1} k (Fin 1) (VecG.Trivial k) :=
    { toGrayCat := Delooping.grayCat k C
      central := Delooping.centralFunctor (e ⋙ Delooping.toWord C) fun x =>
        mugerCenter_map_of_essSurj (Delooping.toWord C) (he x) }
  have h₀ := X.central.linear 0
  have := h₀.1
  have := h₀.2
  have hD : IsFusion k (X.toGrayCat.EndUnit 0) := Delooping.isFusion_endUnit k C 0
  have : MonoidalPreadditive (X.toGrayCat.EndUnit 0) := IsMultitensor.monoidalPreadditiveB k
  refine ⟨X, F, ⟨(inferInstance : F.Braided)⟩, hF, ?_⟩
  rw [isWittEquivalence_unit_iff, ← VecG.isNondegenerateOver_trivialInclusion_iff ζ,
    isNondegenerateOver_iff_hasTrivialMugerCenter VecG.exists_unit_sum,
    isNondegenerateOver_iff_hasTrivialMugerCenter VecG.exists_unit_sum, and_iff_right hD,
    and_iff_right VecG.isFusion, ← essImage_eq_mugerCenter_iff VecG.exists_unit_sum e,
    ← essImage_eq_mugerCenter_iff VecG.exists_unit_sum (X.central.fn 0)]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · ext z
    refine ⟨fun ⟨x, ⟨i⟩⟩ => ObjectProperty.prop_of_iso _ i (he x), fun hz => ?_⟩
    obtain ⟨x, ⟨i⟩⟩ := (congrFun h (F.obj z)).mpr (mugerCenter_map_of_essSurj F hz)
    exact ⟨x, ⟨F.preimageIso i⟩⟩
  · ext z
    refine (congrFun (Delooping.essImage_comp_toWord h) z).to_iff.trans ?_
    exact ⟨fun hz f _ => hz f trivial, fun hz f _ => hz f trivial⟩

/-- In a context of invertible bimodules over super vector spaces the Witt equivalences are the
morphisms that are not zero. -/
theorem isWittEquivalence_iff_not_isZero {k : Type w} [Field k] {ι : Type}
    {X : CentralCat.{w, u} k ι (SuperVec k).1} (h : InvertibleContext k X) {i j : ι}
    (x : X.toGrayCat.hom i j) : X.IsWittEquivalence x ↔ ¬ IsZero (𝟙 x) :=
  ⟨fun h => h.not_isZero, fun h0 => h.isWittEquivalence h0⟩

/-- A morphism between objects with nondegenerate endomorphisms of the units need not be a Witt
equivalence: the completion of the delooping of super vector spaces has a zero morphism. -/
theorem exists_not_isWittEquivalence (k : Type 1) [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ (X : CentralCat.{1, 1} k (Fin 1) (SuperVec k).1) (x : X.toGrayCat.hom 0 0),
      IsNondegenerateOver k (X.central.fn 0) ∧ ¬ X.IsWittEquivalence x :=
  let ⟨X, x, hX, hx⟩ := exists_invertibleContext_isZero k
  ⟨X, x, hX.isNondegenerateOver 0, fun h => h.not_isZero hx⟩

/-- **A sum.**  A nonzero morphism between objects with nondegenerate endomorphisms of the units,
whose endomorphisms are multifusion, need not be a Witt equivalence either: the direct sum of two
objects with nothing in between is none. -/
theorem exists_isMultifusion_not_isWittEquivalence (k : Type 1) [Field k] [IsAlgClosed k]
    [CharZero k] : ∃ (X : CentralCat.{1, 1} k (Fin 1) (SuperVec k).1) (x : X.toGrayCat.hom 0 0),
      IsNondegenerateOver k (X.central.fn 0) ∧ IsMultifusion k (x ⟶ x) ∧ ¬ IsZero (𝟙 x) ∧
        ¬ X.IsWittEquivalence x :=
  CentralCat.exists_isMultifusion_not_isWittEquivalence k

/-- At the unit of an object the central actions are the embeddings of the endomorphisms of the unit
in their Drinfeld centre by the braiding and by the reversed braiding. -/
theorem nonempty_centralAction_unit_iso {k : Type w} [Field k] {ι : Type}
    (D : LinearGrayCat.{w, u} k ι) (i : ι) :
    Nonempty (D.centralLeft (D.unit i) ≅ DrinfeldCenter.ofBraided (D.EndUnit i)) ∧
      Nonempty (D.centralRight (D.unit i) ≅ DrinfeldCenter.ofReverseBraided (D.EndUnit i)) :=
  ⟨⟨D.centralLeftUnitIso⟩, ⟨D.centralRightUnitIso⟩⟩

end WittEquivalence

section Morphisms

open ShortProofs.HigherFusion.WittVertices

variable {k : Type u} [Field k]

/-- **Equivalences of simplices.**  Two simplices on one object are joined through a third exactly
when the endomorphisms of their units are equivalent as braided categories over `sVect`. -/
theorem exists_hom_hom_iff (X Y : WittContext.{u, u} k 0) :
    (∃ Z : WittContext.{u, u} k 0, Nonempty (Z ⟶ X) ∧ Nonempty (Z ⟶ Y)) ↔
      Nonempty (WittContext.endUnit X ⟶ WittContext.endUnit Y) := by
  refine ⟨fun ⟨Z, ⟨Φ⟩, ⟨Ψ⟩⟩ => ?_, fun ⟨f⟩ =>
    ⟨_, nonempty_hom_from_delooping X, ⟨extendHom f⟩⟩⟩
  obtain ⟨g⟩ := SVectNondegenerateSanity.nonempty_hom_symm ⟨WittContext.endUnitMap Φ⟩
  exact ⟨g ≫ WittContext.endUnitMap Ψ⟩

/-- Morphisms need not be isomorphisms: each simplex on one object has a morphism to it that is
none, from the words in the endomorphisms of its unit. -/
theorem exists_not_isIso (Y : WittContext.{u, u} k 0) :
    ∃ (X : WittContext.{u, u} k 0) (Φ : X ⟶ Y), ¬ IsIso Φ := by
  let A := WittContext.endUnit Y
  let Φ : positiveContext A ⟶ Y := positiveExtendHom (𝟙 A)
  refine ⟨positiveContext A, Φ, fun h => ?_⟩
  let F : WittContext.endUnit (positiveContext A) ⟶ A := WittContext.endUnitMap Φ
  have hF : IsIso F := inferInstanceAs (IsIso (WittContext.endUnitFunctor.map Φ))
  have h1 : toPositiveUnit A ≫ F = 𝟙 A := compPositive_positiveExtendHom _
  have h2 : F ≫ toPositiveUnit A = 𝟙 _ := (cancel_mono F).1 <| by
    rw [Category.assoc, h1, Category.comp_id, Category.id_comp]
  have h3 (w : PositiveWord A.carrier) : w.obj.letters.length = 1 :=
    (congrArg (fun f : WittContext.endUnit (positiveContext A) ⟶
        WittContext.endUnit (positiveContext A) =>
      (show PositiveWord A.carrier from f.functor.obj w).obj.letters.length) h2).symm
  exact absurd (h3 (𝟙_ _)) Nat.zero_ne_one

end Morphisms

variable (k : Type 1) [Field k]

/-- The constant `n`-simplex at the delooping of super vector spaces. -/
noncomputable def constant (n : ℕ) : WittContext.{1, 1} k n :=
  (WittContext.reindex fun _ : Fin (n + 1) => (0 : Fin 1)).obj (Delooping.superContext k)

theorem constant_hom (n : ℕ) (i j : Fin (n + 1)) :
    (toCentralCat (constant k n)).toGrayCat.hom i j =
      (toCentralCat (Delooping.superContext k)).toGrayCat.hom 0 0 := rfl

theorem reindex_constant {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) :
    (WittContext.reindex f).obj (constant k n) = constant k m := rfl

/-- The maps of the simplicial category restrict simplices along the maps of their objects. -/
theorem map_toFunctor {m n : ℕ} (φ : SimplexCategory.mk m ⟶ .mk n) :
    ((WittContext.{1, 1} k).map φ.op).toFunctor = WittContext.reindex φ.toOrderHom := rfl

theorem parityAction_ne (h2 : (2 : k) ≠ 0) :
    (WittContext.parityAction 0).app (Delooping.superContext k) ≠ 𝟙 _ := by
  intro h
  refine ParitySanity.parity_ne_id k h2 ((Delooping.superWord k).map_injective ?_)
  rw [CategoryTheory.Functor.map_id]
  refine (CentralCat.Hom.twist_app (parity k) (Delooping.superCentralCat k) 0
    (ParitySanity.line k (Multiplicative.ofAdd 1))).symm.trans ?_
  exact eq_of_heq (congr_arg_heq
    (fun f : Delooping.superContext k ⟶ Delooping.superContext k =>
      (f.1.compat.iso 0).hom.app (ParitySanity.line k (Multiplicative.ofAdd 1))) h)

theorem reindex_parityAction {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    (X : WittContext.{1, 1} k n) :
    (WittContext.reindex f).map ((WittContext.parityAction n).app X) =
      (WittContext.parityAction m).app ((WittContext.reindex f).obj X) := rfl

/-- **Weak equivalences.**  A functor over `sVect` between two simplices is a morphism exactly when
it is a weak equivalence of linear Gray categories: an equivalence on all categories of 1-morphisms
that reaches every object by sums and condensations. -/
theorem weakEquivalences_iff {k : Type w} [Field k] {n : ℕ} {X Y : WittContext.{w, u} k n}
    (Φ : toCentralCat X ⟶ toCentralCat Y) : CentralCat.weakEquivalences Φ ↔
      LinearGrayCat.Functor.IsWeakEquivalence Φ.functor :=
  ((WittContext.invertibleContext X).isWeakEquivalence_iff (WittContext.invertibleContext Y) _).symm

section Zero

variable (F : Type w) [Field F]

theorem isZero_hom {i j : Fin 1} {x y : (ZeroModel.grayCat F).hom i j} (f : x ⟶ y) : IsZero f :=
  ZeroModel.isZero_hom F f

theorem subsingleton_endUnit_hom (i : Fin 1) (p q : (ZeroModel.grayCat F).EndUnit i) :
    Subsingleton (p ⟶ q) :=
  ⟨(isZero_hom F p).eq_of_src⟩

theorem endUnit_obj_eq (i : Fin 1) (p q : (ZeroModel.grayCat F).EndUnit i) : p = q :=
  let P : (⟨⟨⟨⟩⟩⟩ : LocallyDiscrete (Discrete PUnit.{1})) ⟶ ⟨⟨⟨⟩⟩⟩ := p
  let Q : (⟨⟨⟨⟩⟩⟩ : LocallyDiscrete (Discrete PUnit.{1})) ⟶ ⟨⟨⟨⟩⟩⟩ := q
  (Discrete.ext (Subsingleton.elim P.as Q.as) : P = Q)

/-- The zero linear Gray category with the zero functor from super vector spaces. -/
noncomputable def zeroCentralCat : CentralCat.{w, 0} F (Fin 1) (SuperVec F).1 where
  toGrayCat := ZeroModel.grayCat F
  central :=
    have hs := subsingleton_endUnit_hom F
    let Z : ∀ i, (SuperVec F).1 ⥤ (ZeroModel.grayCat F).EndUnit i := fun _ =>
      { obj := fun _ => 𝟙_ _
        map := fun _ => 𝟙 _
        map_id := fun _ => rfl
        map_comp := fun _ _ => (Category.id_comp _).symm }
    { fn := Z
      braided := fun i =>
        { toMonoidal := Functor.CoreMonoidal.toMonoidal
            { εIso := Iso.refl _
              μIso := fun _ _ => eqToIso (endUnit_obj_eq F i _ _)
              μIso_hom_natural_left := fun _ _ => (hs i _ _).elim _ _
              μIso_hom_natural_right := fun _ _ => (hs i _ _).elim _ _
              associativity := fun _ _ _ => (hs i _ _).elim _ _
              left_unitality := fun _ => (hs i _ _).elim _ _
              right_unitality := fun _ => (hs i _ _).elim _ _ }
          braided := fun _ _ => (hs i _ _).elim _ _ }
      linear := fun i => ⟨⟨(hs i _ _).elim _ _⟩, ⟨fun _ _ => (hs i _ _).elim _ _⟩⟩
      halfBraiding := fun _ _ _ _ =>
        (isZero_hom F _).iso (isZero_hom F _)
      natural := fun _ _ _ _ _ _ => (isZero_hom F _).eq_of_src _ _
      tensor := fun _ _ _ _ _ _ => (isZero_hom F _).eq_of_src _ _
      natural_hom := fun _ _ _ _ => (isZero_hom F _).eq_of_src _ _
      monoidal := fun _ _ _ _ _ => (isZero_hom F _).eq_of_src _ _ }

theorem toCentralCat_ne_zero (X : WittContext.{w, 0} F 0) : toCentralCat X ≠ zeroCentralCat F := by
  intro (h : X.1 = _)
  have h' := WittContext.exists_not_isZero X 0 0
  rw [h] at h'
  obtain ⟨x, hx⟩ := h'
  exact hx (isZero_hom F _)

end Zero

variable {k}

theorem mugerCenter_fermion {n : ℕ} (X : WittContext.{1, 1} k n) (i : Fin (n + 1)) :
    mugerCenter ((toCentralCat X).toGrayCat.EndUnit i)
      (((toCentralCat X).central.fn i).obj (SuperVec.fermionLine k)) :=
  (congrFun (WittContext.mugerCenter_eq X i).2.2 _).mp ⟨_, ⟨Iso.refl _⟩⟩

theorem not_hasTrivialMugerCenter {n : ℕ} (X : WittContext.{1, 1} k n) (i : Fin (n + 1)) :
    ¬ HasTrivialMugerCenter ((toCentralCat X).toGrayCat.EndUnit i) := by
  intro h
  let F := X.1.central.fn i
  have := (X.1.central.linear i).1
  have := (WittContext.mugerCenter_eq X i).1
  have := (WittContext.mugerCenter_eq X i).2.1
  obtain ⟨m, b, ⟨hb⟩, ⟨e⟩⟩ := h _ (mugerCenter_fermion X i)
  have hz : 𝟙 b.pt = 0 := by
    rw [← IsBilimit.total hb]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h0 := SuperVec.hom_unit_map_fermionLine_eq_zero k F (b.ι j ≫ e.inv)
    rw [show b.ι j = (b.ι j ≫ e.inv) ≫ e.hom by simp, h0]
    simp
  have hL0 : 𝟙 (F.obj (SuperVec.fermionLine k)) = 0 := by
    rw [← e.hom_inv_id, ← Category.comp_id e.hom, hz]
    simp
  have hF : 𝟙 (SuperVec.fermionLine k) = 0 := F.map_injective (by
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
    exact hL0)
  have hh := congrArg (fun g => VecG.mat g PUnit.unit PUnit.unit) hF
  change VecG.mat (𝟙 (SuperVec.fermionLine k)) PUnit.unit PUnit.unit = 0 at hh
  rw [ParitySanity.id_mat_self k (SuperVec.fermionLine k) PUnit.unit] at hh
  exact one_ne_zero hh

theorem parityAction_app_ne_id {n : ℕ} (h2 : (2 : k) ≠ 0) (X : WittContext.{1, 1} k n) :
    (WittContext.parityAction n).app X ≠ 𝟙 X := by
  intro h
  have := (WittContext.mugerCenter_eq X 0).2.1
  refine ParitySanity.parity_ne_id k h2 ((X.1.central.fn 0).map_injective ?_)
  rw [CategoryTheory.Functor.map_id]
  exact (CentralCat.Hom.twist_app (parity k) X.1 0 _).symm.trans
    (eq_of_heq (congr_arg_heq (fun f : X ⟶ X =>
      (f.1.compat.iso 0).hom.app (ParitySanity.line k (Multiplicative.ofAdd 1))) h))

theorem exists_fn_obj_iso {n : ℕ} (X : WittContext.{1, 1} k n) (i : Fin (n + 1))
    (z : (toCentralCat X).toGrayCat.EndUnit i)
    (hz : ∀ y : (toCentralCat X).toGrayCat.EndUnit i, (β_ z y).hom ≫ (β_ y z).hom = 𝟙 _) :
    ∃ e, Nonempty (((toCentralCat X).central.fn i).obj e ≅ z) :=
  (congrFun (WittContext.mugerCenter_eq X i).2.2 z).mpr fun y _ => hz y

theorem toCentralCat_ne_twoLabels (F : Type 1) [Field F] (X : WittContext.{1, 1} F 0) :
    toCentralCat X ≠ Delooping.superCopies F (Fin 1) (ULift.{1} (Multiplicative (ZMod 2))) := by
  intro (h : X.1 = _)
  have h' := X.2.1 0
  rw [h] at h'
  exact Delooping.not_detectedBy_copies _ _ ⟨⟨Multiplicative.ofAdd 1⟩, rfl⟩
    (fun _ e => (by decide : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1)
      (congrArg ULift.down e))
    (ShortProofs.HigherFusion.WittInvertible.detectedBy_of_generates h')

theorem toCentralCat_ne_disconnected (F : Type 1) [Field F] (X : WittContext.{1, 1} F 1) :
    toCentralCat X ≠ Delooping.superCopies F (Fin 2) PUnit.{2} := by
  intro (h : X.1 = _)
  have h' := (X.2.2.1 0 1).1
  rw [h] at h'
  obtain ⟨x⟩ := h'
  exact absurd x.eq (by decide)

theorem exists_unit_not_transparent (F : Type 1) [Field F] (h2 : (2 : F) ≠ 0) :
    ∃ (X : WittContext.{1, 1} F 0) (z : (toCentralCat X).toGrayCat.EndUnit 0),
      ¬ mugerCenter ((toCentralCat X).toGrayCat.EndUnit 0) z := by
  let A := SVectNondegenerateSanity.toricObj F h2
  obtain ⟨x, hx⟩ := SVectNondegenerateSanity.toricObj_not_transparent F h2
  let G := Delooping.word A ⋙ Delooping.toEndUnit F A.carrier 0
  have : G.Faithful := inferInstanceAs (Delooping.word A ⋙ 𝟭 _).Faithful
  exact ⟨Delooping.context A, G.obj x, fun h => hx (mugerCenter_of_map G h)⟩

/-- Not every functor over `sVect` between simplices is a morphism: outside characteristic two super
vector spaces have one to a simplex whose unit has endomorphisms that are not transparent. -/
theorem exists_not_weakEquivalences (F : Type 1) [Field F] (h2 : (2 : F) ≠ 0) :
    ∃ (X Y : WittContext.{1, 1} F 0) (Φ : toCentralCat X ⟶ toCentralCat Y),
      ¬ CentralCat.weakEquivalences Φ := by
  obtain ⟨Y, z, hz⟩ := exists_unit_not_transparent F h2
  refine ⟨Delooping.superContext F, Y, Delooping.ofSuper Y.1, fun h => hz ?_⟩
  let G := LinearGrayCat.Functor.endMap (Delooping.ofSuper Y.1).functor 0
  have : G.IsEquivalence := h 0
  exact ObjectProperty.prop_of_iso _ (G.objObjPreimageIso z)
    (mugerCenter_map_of_essSurj G (Delooping.mugerCenter_superWord F (G.objPreimage z)))

/-- Witt equivalent categories need not be equivalent: outside characteristic two some 1-simplex has
only transparent endomorphisms of the unit at one end, not all at the other, and no braided
essentially surjective functor from the one to the other. -/
theorem exists_inequivalent_ends (F : Type 1) [Field F] (h2 : (2 : F) ≠ 0) :
    ∃ X : WittContext.{1, 1} F 1,
      (∀ z : (toCentralCat X).toGrayCat.EndUnit 1, mugerCenter _ z) ∧
      (∃ z : (toCentralCat X).toGrayCat.EndUnit 0, ¬ mugerCenter _ z) ∧
      ∀ G : (toCentralCat X).toGrayCat.EndUnit 1 ⥤ (toCentralCat X).toGrayCat.EndUnit 0,
        G.Braided → ¬ G.EssSurj :=
  ShortProofs.HigherFusion.TwoVertex.exists_wittContext_inequivalent h2

/-- The braided categories of a simplex have one class in the super Witt group. -/
theorem isSuperWittEquivalent_endUnit {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}
    (X : WittContext.{u, u} k n) (i j : Fin (n + 1)) :
    IsSuperWittEquivalent k
      (WittContext.endUnit ((WittContext.reindex fun _ : Fin 1 => i).obj X)).embedding
      (WittContext.endUnit ((WittContext.reindex fun _ : Fin 1 => j).obj X)).embedding :=
  SVectNondegenerate.superClass_eq_iff.1 (WittContext.superClass_endUnit_reindex X _ _)

/-- Every braided fusion category with Müger centre `sVect` is, with its functor from `sVect`, the
endomorphisms of the unit of a simplex on one object. -/
theorem exists_wittContext {k : Type w} [Field k] {C : Type u} [Category.{u} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C] {e : (SuperVec k).1 ⥤ C}
    [e.Braided] (h : IsNondegenerateOver k e) :
    ∃ (X : WittContext.{w, u} k 0) (F : C ⥤ (toCentralCat X).toGrayCat.EndUnit 0),
      Nonempty F.Braided ∧ F.IsEquivalence ∧ e ⋙ F = (toCentralCat X).central.fn 0 :=
  Delooping.exists_wittContext h

section Invertible

open ShortProofs.HigherFusion

/-- **Morita invertibility.** In a simplex the objects that factor through an object `j` detect the
endomorphisms of an object `i`. -/
theorem detectedBy_through {k : Type w} [Field k] {n : ℕ} (X : WittContext.{w, u} k n)
    (i j : Fin (n + 1)) :
    ((toCentralCat X).toGrayCat.hom i i).DetectedBy
      fun p : (toCentralCat X).toGrayCat.hom i j × (toCentralCat X).toGrayCat.hom j i =>
        (toCentralCat X).toGrayCat.tensor p.1 p.2 :=
  WittInvertible.detectedBy_of_generates
    (WittInvertible.generates_tensor (WittContext.invertibleContext X) i j i)

/-- The unit of `i` is a condensate of `x ⊗ y`: the object `i` is a condensate of every other
object, the witness that the bimodule through `x` is invertible. -/
theorem isCondensate_unit {k : Type w} [Field k] {n : ℕ} (X : WittContext.{w, u} k n)
    {i j : Fin (n + 1)} {x : (toCentralCat X).toGrayCat.hom i j}
    {y : (toCentralCat X).toGrayCat.hom j i} (hxy : (toCentralCat X).toGrayCat.IsDualPair x y) :
    ((toCentralCat X).toGrayCat.hom i i).IsCondensate
      (fun _ : PUnit.{1} => (toCentralCat X).toGrayCat.tensor x y)
      ((toCentralCat X).toGrayCat.unit i) :=
  WittInvertible.isCondensate_unit (WittContext.invertibleContext X) hxy
    (WittContext.not_isZero X x)

/-- Every morphism between two objects generates the others: the 2-category of morphisms is that of
the modules over its endomorphisms. -/
theorem generates_single {k : Type w} [Field k] {n : ℕ} (X : WittContext.{w, u} k n)
    {i j : Fin (n + 1)} (x : (toCentralCat X).toGrayCat.hom i j) :
    ((toCentralCat X).toGrayCat.hom i j).Generates fun _ : PUnit.{1} => x :=
  WittInvertible.generates_single (WittContext.invertibleContext X) x (WittContext.not_isZero X x)

/-- **One path.**  There is a nonzero 1-morphism between any two morphisms `x` and `y` from `i` to
`j`: no simplex holds two Witt equivalences with nothing in between, so all of them are one up to
Morita equivalence. -/
theorem exists_not_isZero {k : Type w} [Field k] {n : ℕ} (X : WittContext.{w, u} k n)
    {i j : Fin (n + 1)} (x y : (toCentralCat X).toGrayCat.hom i j) : ∃ f : x ⟶ y, ¬ IsZero f := by
  by_contra! H
  exact WittContext.not_isZero X x (WittInvertible.detectedBy_of_generates (generates_single X y)
    (𝟙 x) fun _ f => (H f).of_iso (Bicategory.leftUnitor f))

/-- Composition of the bimodules through any object is dominant. -/
theorem generates_tensor {k : Type w} [Field k] {n : ℕ} (X : WittContext.{w, u} k n)
    (i j l : Fin (n + 1)) :
    ((toCentralCat X).toGrayCat.hom i l).Generates
      fun p : (toCentralCat X).toGrayCat.hom i j × (toCentralCat X).toGrayCat.hom j l =>
        (toCentralCat X).toGrayCat.tensor p.1 p.2 :=
  WittInvertible.generates_tensor (WittContext.invertibleContext X) i j l

/-- Over super vector spaces, a linear Gray category with a central functor is a simplex of the Witt
space exactly when it is a context of invertible bimodules without zero morphisms: its units are
fusion categories with Müger centre `sVect` that detect the endomorphisms of their objects, and no
2-category of morphisms is empty. -/
theorem exists_toCentralCat_eq_iff {k : Type w} [Field k] {n : ℕ}
    (X : CentralCat.{w, u} k (Fin (n + 1)) (SuperVec k).1) :
    (∃ Y : WittContext.{w, u} k n, toCentralCat Y = X) ↔
      InvertibleContext k X ∧ ∀ (i j : Fin (n + 1)) (x : X.toGrayCat.hom i j), ¬ IsZero (𝟙 x) := by
  refine ⟨?_, fun h => ⟨h.1.toWittContext fun x => h.2 _ _ x, rfl⟩⟩
  rintro ⟨Y, rfl⟩
  exact ⟨WittContext.invertibleContext Y, fun _ _ x => WittContext.not_isZero Y x⟩

end Invertible

section Fibre

variable {k : Type w} [Field k]

/-- The simplices of the 4-groupoid of objects of the Morita 4-category of braided multifusion
categories: linear Gray categories in which the unit of each object generates its endomorphisms,
with semisimple categories, adjoints and duals as for multifusion categories, and with invertible
1-morphisms between all objects.  A 1-morphism `x` from `i` to `j` is invertible when it is
2-faithful and 2-dominant: each of the braided categories of endomorphisms of the units of `i` and
`j` is the centralizer of the other in the Drinfeld centre of the endomorphisms of `x`. -/
structure IsMoritaSimplex {ι : Type} (D : LinearGrayCat.{w, u} k ι) : Prop where
  generates_unit (i : ι) : (D.hom i i).Generates fun _ : PUnit.{1} => D.unit i
  nonempty (i j : ι) : Nonempty (D.hom i j)
  isFiniteSemisimple {i j : ι} (x y : D.hom i j) : Linear.IsFiniteSemisimple k (x ⟶ y)
  hasAdjoints {i j : ι} {x y : D.hom i j} (f : x ⟶ y) : Bicategory.HasAdjoints f
  hasDuals : D.HasDuals
  two_faithful {i j : ι} (x : D.hom i j) : (D.centralLeft x).Full ∧ (D.centralLeft x).Faithful ∧
    (D.centralLeft x).essImage = centralizer (D.centralRight x).essImage
  two_dominant {i j : ι} (x : D.hom i j) : (D.centralRight x).Full ∧ (D.centralRight x).Faithful ∧
    (D.centralRight x).essImage = centralizer (D.centralLeft x).essImage

/-- **The fibre of the Müger centre.**  A linear Gray category with a central functor from `sVect`
is a simplex of `Witt(sVect)` exactly when it is one of the 4-groupoid of objects of the Morita
4-category and the functor identifies `sVect` with the Müger centre of each braided category. -/
theorem exists_toCentralCat_eq_iff_isMoritaSimplex {n : ℕ}
    (X : CentralCat.{w, u} k (Fin (n + 1)) (SuperVec k).1) :
    (∃ Y : WittContext.{w, u} k n, toCentralCat Y = X) ↔
      IsMoritaSimplex X.toGrayCat ∧ ∀ i, IsNondegenerateOver k (X.central.fn i) := by
  constructor
  · rintro ⟨Y, rfl⟩
    have h := WittContext.invertibleContext Y
    exact ⟨⟨Y.2.1, fun i j => (Y.2.2.1 i j).1, h.isFiniteSemisimple _ _, h.hasAdjoints, h.hasDuals,
      fun x => h.essImage_centralLeft (WittContext.not_isZero Y x),
      fun x => h.essImage_centralRight (WittContext.not_isZero Y x)⟩, h.isNondegenerateOver⟩
  · rintro ⟨h, hX⟩
    exact ⟨⟨X, h.generates_unit, fun i j => ⟨h.nonempty i j, fun x y =>
      ⟨FurtherNotions.WittBimodule.isWittEquivalence_of_centralizer (hX i) (hX j)
        (isMultifusion_end (h.isFiniteSemisimple x x) fun f => h.hasAdjoints f)
        (h.two_faithful x), h.isFiniteSemisimple x y, h.hasAdjoints⟩⟩, h.hasDuals⟩, rfl⟩

/-- **The homotopy fibre of the Müger centre.**  The realisation of the simplicial category is the
homotopy fibre at `sVect` of the Müger centre on the 4-groupoid of objects of the Morita 4-category
of braided multifusion categories, whose identifications of Müger centres can be forgotten.  This
4-groupoid is weakly equivalent to the classifying space of the linear 3-categories that each of
their objects generates. -/
theorem isHomotopyPullback_mugerCentre (k : Type 1) [Field k] :
    HigherCat.IsHomotopyPullback (SSet.stdSimplex.isTerminalObj₀.from
        (CobordismProgram.Bisimplicial.diag.obj (WittContext.{1, 1} k ⋙ nerveFunctor)))
      (FurtherNotions.MugerFibre.wittToMorita k)
      (FurtherNotions.MugerFibre.objectPoint (.op (FurtherNotions.MugerFibre.superVec k)))
      (FurtherNotions.MugerFibre.mugerCentre k) ∧
    HigherCat.IsWeakEquivalence (FurtherNotions.MugerFibre.toSimplexSpace k :
      FurtherNotions.MugerFibre.moritaSpace k ⟶ CobordismProgram.Bisimplicial.diag.obj
        (FurtherNotions.MugerFibre.moritaObjects.{1, 1} k ⋙ nerveFunctor)) ∧
    ∃ (Z : SSet.{2}) (p : Z ⟶ CobordismProgram.Bisimplicial.diag.obj
        (FurtherNotions.MugerFibre.moritaObjects.{1, 1} k ⋙ nerveFunctor))
      (q : Z ⟶ nerve (FurtherNotions.MugerFibre.MoritaObject k)),
      HigherCat.IsWeakEquivalence p ∧ HigherCat.IsWeakEquivalence q :=
  ⟨WittContext.isHomotopyPullback_mugerCentre k,
    FurtherNotions.MugerFibre.isWeakEquivalence_toSimplexSpace k,
    FurtherNotions.MugerFibre.exists_isWeakEquivalence_moritaObject k⟩

/-- **Linear 3-categories.**  The realisation is the classifying space of the linear 3-categories
that each of their objects generates, with an identification of `sVect` with the Müger centre: they
are the linear Gray categories over `sVect` with these properties on nonempty sets of objects. -/
theorem exists_isWeakEquivalence_wittObject (k : Type 1) [Field k] :
    (∃ (Z : SSet.{2})
      (p : Z ⟶ CobordismProgram.Bisimplicial.diag.obj (WittContext.{1, 1} k ⋙ nerveFunctor))
      (q : Z ⟶ nerve (WittObject.{1, 1} k)),
      HigherCat.IsWeakEquivalence p ∧ HigherCat.IsWeakEquivalence q) ∧
    ∀ {ι : Type} [Nonempty ι] (X : CentralCat.{1, 1} k ι (SuperVec k).1),
      (∃ Y : WittObject.{1, 1} k, Y.index = ι ∧ Y.toCentralCat ≍ X) ↔
        IsMoritaSimplex X.toGrayCat ∧ ∀ i, IsNondegenerateOver k (X.central.fn i) := by
  refine ⟨WittContext.hasRealisation_wittObject k, fun {ι} hι X => ⟨?_, fun ⟨h, hX⟩ => ?_⟩⟩
  · rintro ⟨⟨_, _, _, h, hX⟩, rfl, ⟨⟩⟩
    exact ⟨⟨h.generates_unit, h.nonempty, h.isFiniteSemisimple, h.hasAdjoints, h.hasDuals,
      h.two_faithful, h.two_dominant⟩, hX⟩
  · exact ⟨⟨ι, hι, X, ⟨h.generates_unit, h.nonempty, h.isFiniteSemisimple, h.hasAdjoints,
      h.hasDuals, h.two_faithful, h.two_dominant⟩, hX⟩, rfl, HEq.rfl⟩

end Fibre

section Ends

variable {k : Type u} [Field k]

/-- The endomorphisms of the unit of an object, if they are nondegenerate over `sVect`. -/
abbrev endOver {ι : Type} (X : CentralCat.{u, u} k ι (SuperVec k).1) (i : ι)
    (h : IsNondegenerateOver k (X.central.fn i)) : SVectNondegenerate k where
  carrier := X.toGrayCat.EndUnit i
  isFusion := by
    obtain ⟨hB, ⟨_, _⟩, ⟨_, _⟩, -⟩ := h
    have : IsFusion k (SuperVec k).1 := VecG.isFusion
    exact isFusion_of_fullyFaithful k hB (X.central.fn i)
  embedding := X.central.fn i
  embedding_linear := ⟨h.linear.1, h.linear.2, h.fullyFaithful.1, h.fullyFaithful.2⟩
  essImage_embedding := h.essImage_eq

/-- **The two ends.**  Two braided fusion categories with Müger centre `sVect` are the endomorphisms
of the units of two objects with a Witt equivalence between them exactly when they are Witt
equivalent over `sVect` in the sense of Davydov, Nikshych and Ostrik: their products with relative
Drinfeld centres of fusion categories are equivalent. -/
theorem exists_isWittEquivalence_iff [IsAlgClosed k] [CharZero k] (A B : SVectNondegenerate k) :
    (∃ (X : CentralCat.{u, u} k (Fin 2) (SuperVec k).1) (x : X.toGrayCat.hom 0 1)
      (h : X.IsWittEquivalence x), Nonempty (A ⟶ endOver X 0 h.isNondegenerateOver_left) ∧
        Nonempty (B ⟶ endOver X 1 h.isNondegenerateOver_right)) ↔
      IsSuperWittEquivalent k A.embedding B.embedding := by
  refine ⟨fun ⟨X, x, h, ⟨f⟩, ⟨g⟩⟩ => SVectNondegenerate.superClass_eq_iff.1 ?_, fun h => ?_⟩
  · refine (SVectNondegenerate.superClass_eq_of_hom f).trans
      (Eq.trans ?_ (SVectNondegenerate.superClass_eq_of_hom g).symm)
    have h₁ := (endOver X 0 h.isNondegenerateOver_left).isFusion
    have h₂ := (endOver X 1 h.isNondegenerateOver_right).isFusion
    have := h.isNondegenerateOver_left.linear.1
    have := h.isNondegenerateOver_left.linear.2
    have := h.isNondegenerateOver_left.fullyFaithful.1
    have := h.isNondegenerateOver_left.fullyFaithful.2
    have := h.isNondegenerateOver_right.linear.1
    have := h.isNondegenerateOver_right.linear.2
    have := h.isNondegenerateOver_right.fullyFaithful.1
    have := h.isNondegenerateOver_right.fullyFaithful.2
    exact (SVectNondegenerate.superClass_eq_iff.2 (h.isWittEquivalenceOver.isSuperWittEquivalent
      h.isNondegenerateOver_right.essImage_eq h.isNondegenerateOver_left.essImage_eq)).symm
  · obtain ⟨X, ⟨f⟩, ⟨g⟩⟩ := (WittEnds.exists_ends_iff A B).2 h
    obtain ⟨x⟩ := (X.2.2.1 0 1).1
    exact ⟨X.1, x, ((X.2.2.1 0 1).2 x x).1, ⟨f⟩, ⟨g⟩⟩

end Ends

end HigherFusion.WittContextSanity
