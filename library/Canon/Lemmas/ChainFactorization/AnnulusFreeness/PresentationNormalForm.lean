/-
Normal forms from free presentations.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.NormalForm
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.Presentation
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.UnitProjection
import Canon.Lemmas.ChainFactorization.DerivedExtension.Pushforward

/-!
# Normal forms from free presentations of the hom functors

Free presentations modulo units of all the functors `a ↦ B(f a, b)` give generators of a normal
form: the nondegenerate part of a value is the image of the projection that removes the units.

* `generatorsOfPresentations`, `bijective_normalMap_ofPresentations`: the generators.
* `PairingData`, `PairingData.normalForm`: presentations that split along tensor products give a
  normal form.
-/

universe u

noncomputable section

namespace ChainFactorization.AnnulusFreeness

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory DerivedExtension
open scoped TensorProduct DirectSum Classical

variable {R : Type u} [CommRing R] {A : Type u} [Category.{u} A] [Preadditive A] [Linear R A]
  [ChainDGCategory R A] [DGSymmetricMonoidalCategory R A] {B : Type u} [Category.{u} B]
  [Preadditive B] [Linear R B] [ChainDGCategory R B] [DGSymmetricMonoidalCategory R B]
  {f : DGSymmetricMonoidalFunctor R A B} (F : ∀ b : B, FreePresentation (homFunctor f b))

/-- The idempotent of a unit of a presentation. -/
def unitIdem {b : B} (i : (F b).Index) (j : Fin ((F b).numUnits i)) :
    (F b).target i ⟶ (F b).target i :=
  (F b).merge i j ≫ (F b).unit i j

theorem closedDegZero_unitIdem {b : B} (i : (F b).Index) (j : Fin ((F b).numUnits i)) :
    closedDegZero A (unitIdem F i j) :=
  (closedDegZero A).comp_mem _ _ ((F b).merge_mem i j) ((F b).unit_mem i j)

theorem unitIdem_comp_self {b : B} (i : (F b).Index) (j : Fin ((F b).numUnits i)) :
    unitIdem F i j ≫ unitIdem F i j = unitIdem F i j := by
  rw [unitIdem, Category.assoc, ← Category.assoc ((F b).unit i j), (F b).unit_merge,
    Category.id_comp]

/-- The projection that removes the units of a generator. -/
abbrev genProjection {b : B} (i : (F b).Index) : (F b).target i ⟶ (F b).target i :=
  unitProjection (unitIdem F i) (List.finRange ((F b).numUnits i))

theorem map_genProjection_gen {b : B} (i : (F b).Index) :
    f.map (genProjection F i) ≫ (F b).gen i = (F b).gen i := by
  have key : ∀ l : List (Fin ((F b).numUnits i)),
      (homFunctor f b).act (unitProjection (unitIdem F i) l) ((F b).gen i) = (F b).gen i := by
    intro l
    induction l with
    | nil => exact (homFunctor f b).act_id _
    | cons j l ih =>
      rw [unitProjection, (homFunctor f b).act_comp, map_sub, LinearMap.sub_apply,
        (homFunctor f b).act_id, unitIdem, (homFunctor f b).act_comp, (F b).act_unit, map_zero,
        sub_zero, ih]
  exact key _

/-- The generators that free presentations give. -/
@[reducible]
def generatorsOfPresentations : Generators f where
  Index b := (F b).Index
  base {b} := (F b).target
  gen {b} i := (F b).gen i
  genDeg {b} := (F b).degree
  gen_mem {b} := (F b).gen_mem
  weight {b} := (F b).weight
  proj {_} := genProjection F
  proj_mem {_} i := closedDegZero_unitProjection (closedDegZero_unitIdem F i) _
  proj_idem {b} i := unitProjection_comp_self R (fun j _ => unitIdem_comp_self F i j)
    ((List.pairwise_lt_finRange _).imp fun {j m} h => (F b).exchange i h)
  proj_gen := map_genProjection_gen F
  d_gen {b} i := (iSup₂_le fun k hk => by
      rintro _ ⟨φ, rfl⟩
      exact Submodule.subset_span ⟨k, φ, hk, rfl⟩ :
    (⨆ (k : (F b).Index) (_ : (F b).weight k < (F b).weight i),
      LinearMap.range (((homFunctor f b).act (a := (F b).target i)
        (a' := (F b).target k)).flip ((F b).gen k))) ≤ _) ((F b).d_gen i)

variable (M : LeftModule.{u, u, u, u} R A)

theorem act_genProjection {b : B} (i : (F b).Index) :
    M.act (genProjection F i) = normalisation ((F b).unitEnd M i)
      (List.finRange ((F b).numUnits i)) :=
  map_unitProjection R M.act (LinearMap.ext M.act_id)
    (fun p q => LinearMap.ext fun x => M.act_comp p q x) _ _

/-- The generators of free presentations give every push-forward freely. -/
theorem bijective_normalMap_ofPresentations (b : B) :
    Function.Bijective ((generatorsOfPresentations F).normalMap M b) := by
  let G := generatorsOfPresentations F
  let κ := fun i : (F b).Index => ((F b).pieceMk M i) ∘ₗ (G.Part M i).subtype
  have hκ : ∀ i, Function.Bijective (κ i) := by
    intro i
    have hidem := fun (v : G.Part M i) => congrArg Subtype.val (G.toPart_coe M i v)
    refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => Subtype.ext ?_, fun z => ?_⟩
    · rw [← hidem v, G.coe_toPart]
      show M.act (genProjection F i) _ = 0
      rw [act_genProjection]
      exact normalisation_apply_of_mem (fun j _ => (F b).unitEnd_idem M i j)
        ((F b).unitEnd_pairwise M i) ((Submodule.Quotient.mk_eq_zero _).1 hv)
    · obtain ⟨y, rfl⟩ : ∃ y, (F b).pieceMk M i y = z := Submodule.mkQ_surjective _ z
      refine ⟨G.toPart M i y, ?_⟩
      show (F b).pieceMk M i (M.act (genProjection F i) y) = _
      rw [act_genProjection]
      exact ((Submodule.Quotient.eq _).2 (sub_normalisation_mem _ _ y)).symm
  have heq : G.normalMap M b =
      coendToInduced f M b ∘ₗ (F b).ofSum M ∘ₗ DirectSum.lmap κ := by
    refine DirectSum.linearMap_ext _ fun i => LinearMap.ext fun v => ?_
    show G.normalMap M b (DirectSum.lof R _ (fun j => G.Part M j) i v) =
      coendToInduced f M b ((F b).ofSum M
        (DirectSum.lmap κ (DirectSum.lof R _ (fun j => G.Part M j) i v)))
    rw [show DirectSum.lmap κ (DirectSum.lof R _ (fun j => G.Part M j) i v) = _ from
      DirectSum.lmap_lof κ i v]
    refine Eq.trans ?_ (congrArg (coendToInduced f M b) ((F b).ofSum_lof M i v)).symm
    rw [coendToInduced_class]
    simp [Generators.normalMap]
    rfl
  show Function.Bijective (G.normalMap M b)
  rw [heq]
  refine (bijective_coendToInduced M b).comp ((((F b).coendEquiv M).symm.bijective).comp ?_)
  exact ⟨(DirectSum.lmap_injective κ).2 fun i => (hκ i).1,
    (DirectSum.lmap_surjective κ).2 fun i => (hκ i).2⟩

/-- How presentations split along tensor products: generators of a tensor product are pairs, and
their units are those of the two factors. -/
structure PairingData (s : Splitting f) where
  /-- Generators of a tensor product are pairs. -/
  pair : ∀ b b' : B, (F b).Index × (F b').Index ≃ (F (tensorObj b b')).Index
  weight_pair : ∀ {b b'} (i : (F b).Index) (i' : (F b').Index),
    (F _).weight (pair b b' (i, i')) = (F b).weight i + (F b').weight i'
  degree_pair : ∀ {b b'} (i : (F b).Index) (i' : (F b').Index),
    (F _).degree (pair b b' (i, i')) = (F b).degree i + (F b').degree i'
  /-- The identification of the targets. -/
  relabel : ∀ {b b'} (i : (F b).Index) (i' : (F b').Index),
    tensorObj ((F b).target i) ((F b').target i') ≅ (F _).target (pair b b' (i, i'))
  relabel_mem : ∀ {b b'} (i : (F b).Index) (i' : (F b').Index),
    closedDegZero A (relabel i i').hom
  gen_pair : ∀ {b b'} (i : (F b).Index) (i' : (F b').Index),
    s.ν _ _ ≫ tensorHom ((F b).gen i) ((F b').gen i') =
      f.map (relabel i i').hom ≫ (F _).gen (pair b b' (i, i'))
  /-- The units of a pair. -/
  unitIndex : ∀ {b b'} (i : (F b).Index) (i' : (F b').Index),
    Fin ((F b).numUnits i) ⊕ Fin ((F b').numUnits i') → Fin ((F _).numUnits (pair b b' (i, i')))
  unitIndex_finRange : ∀ {b b'} (i : (F b).Index) (i' : (F b').Index),
    ((List.finRange ((F b).numUnits i)).map Sum.inl ++
      (List.finRange ((F b').numUnits i')).map Sum.inr).map (unitIndex i i') =
        List.finRange ((F _).numUnits (pair b b' (i, i')))
  unit_pair : ∀ {b b'} (i : (F b).Index) (i' : (F b').Index) (x),
    Sum.elim (fun j => tensorHom (unitIdem F i j) (𝟙 ((F b').target i')))
        (fun j => tensorHom (𝟙 ((F b).target i)) (unitIdem F i' j)) x ≫ (relabel i i').hom =
      (relabel i i').hom ≫ unitIdem F (pair b b' (i, i')) (unitIndex i i' x)

variable {F} {s : Splitting f}

/-- The normal form of presentations that split along tensor products. -/
def PairingData.normalForm (D : PairingData F s) : NormalForm s where
  toGenerators := generatorsOfPresentations F
  bijective_normalMap M b := bijective_normalMap_ofPresentations F M b
  pair := D.pair
  weight_pair := D.weight_pair
  genDeg_pair := D.degree_pair
  relabel := D.relabel
  relabel_mem := D.relabel_mem
  gen_pair := D.gen_pair
  proj_pair {b b'} i i' := by
    show tensorHom (genProjection F i) (genProjection F i') ≫ _ = _ ≫ genProjection F _
    rw [← unitProjection_tensor (closedDegZero_unitIdem F i) (closedDegZero_unitIdem F i'),
      unitProjection_conj (D.relabel i i').hom
        (e' := fun x => unitIdem F (D.pair b b' (i, i')) (D.unitIndex i i' x))
        fun x _ => D.unit_pair i i' x]
    congr 1
    rw [genProjection, ← D.unitIndex_finRange i i', unitProjection_map]
    rfl

end ChainFactorization.AnnulusFreeness
