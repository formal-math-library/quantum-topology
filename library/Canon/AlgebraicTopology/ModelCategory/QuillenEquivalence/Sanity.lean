import Canon.AlgebraicTopology.ModelCategory.QuillenEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.Tactic.FinCases

universe v₁ v₂ u₁ u₂ v u

open CategoryTheory Limits HomotopicalAlgebra
open Simplicial MonoidalCategory CartesianMonoidalCategory
open MorphismProperty

namespace CategoryTheory
namespace Adjunction

variable {M : Type u₁} [Category.{v₁} M]
variable [ModelCategory M]
variable {D : Type u₂} [Category.{v₂} D] [ModelCategory D]
variable {L : M ⥤ D} {R : D ⥤ M} {ad : L ⊣ R}

/-- On any model category, the identity functor is Quillen adjoint to itself. -/
theorem isQuillen_id : (Adjunction.id : 𝟭 M ⊣ 𝟭 M).IsQuillen :=
  ⟨fun _ _ _ hf => hf, fun _ _ _ hf => hf⟩

/-- Condition (i): in a Quillen adjunction, the right adjoint sends fibrations to fibrations. -/
theorem IsQuillen.fibrations_le (quil : ad.IsQuillen) :
    fibrations D ≤ (fibrations M).inverseImage R := by
  intro U V q hq
  have lifts : (trivialCofibrations D).rlp q := by
    rw [trivialCofibrations_rlp]
    exact hq
  have transposed : (trivialCofibrations M).rlp (R.map q) := by
    intro S T k hk
    exact (ad.hasLiftingProperty_iff _ _).1 (lifts _ (quil.trivialCofibrations_le k hk))
  rw [trivialCofibrations_rlp] at transposed
  exact transposed

/-- Condition (iii): in a Quillen adjunction, the right adjoint sends trivial fibrations to
trivial fibrations. -/
theorem IsQuillen.trivialFibrations_le (quil : ad.IsQuillen) :
    trivialFibrations D ≤ (trivialFibrations M).inverseImage R := by
  intro U V q hq
  have lifts : (cofibrations D).rlp q := by
    rw [cofibrations_rlp]
    exact hq
  have transposed : (cofibrations M).rlp (R.map q) := by
    intro S T k hk
    exact (ad.hasLiftingProperty_iff _ _).1 (lifts _ (quil.cofibrations_le k hk))
  rw [cofibrations_rlp] at transposed
  exact transposed

/-- On any model category, the identity adjunction is even a Quillen equivalence. -/
theorem isQuillenEquivalence_id :
    (Adjunction.id : 𝟭 M ⊣ 𝟭 M).IsQuillenEquivalence where
  toIsQuillen := isQuillen_id
  weakEquivalence_iff _ _ _ _ k := by
    rw [Adjunction.homEquiv_unit]
    change _ ↔ WeakEquivalence (𝟙 _ ≫ k)
    rw [Category.id_comp]

/-- Every object `d` has a fibrant replacement: factor `d ⟶ ⊤_` as a trivial cofibration
`r : d ⟶ Z` followed by a fibration. -/
theorem exists_fibrantReplacement (d : D) :
    ∃ (Z : D) (_ : IsFibrant Z) (r : d ⟶ Z), WeakEquivalence r := by
  let fac := factorizationData (trivialCofibrations D) (fibrations D) (terminal.from d)
  have fib : Fibration fac.p := (fibration_iff _).2 fac.hp
  refine ⟨fac.Z, ?_, fac.i, (weakEquivalence_iff _).2 fac.hi.2⟩
  rw [isFibrant_iff, Subsingleton.elim (terminal.from fac.Z) fac.p]
  exact fib

/-- Every object `m` has a cofibrant replacement: factor `⊥_ ⟶ m` as a cofibration followed by a
trivial fibration `c : W ⟶ m`. -/
theorem exists_cofibrantReplacement (m : M) :
    ∃ (W : M) (_ : IsCofibrant W) (c : W ⟶ m), WeakEquivalence c := by
  let fac := factorizationData (cofibrations M) (trivialFibrations M) (initial.to m)
  have cof : Cofibration fac.i := (cofibration_iff _).2 fac.hi
  refine ⟨fac.Z, ?_, fac.p, (weakEquivalence_iff _).2 fac.hp.2⟩
  rw [isCofibrant_iff, Subsingleton.elim (initial.to fac.Z) fac.i]
  exact cof

/-- The derived unit of a Quillen equivalence is a weak equivalence at each cofibrant `m`: some
fibrant replacement `r : L m ⟶ Z` has an adjunct `m ⟶ R Z` that is a weak equivalence. -/
theorem IsQuillenEquivalence.exists_derivedUnit (equiv : ad.IsQuillenEquivalence)
    (m : M) [IsCofibrant m] :
    ∃ (Z : D) (_ : IsFibrant Z) (r : L.obj m ⟶ Z),
      WeakEquivalence r ∧ WeakEquivalence (ad.homEquiv m Z r) := by
  obtain ⟨Z, hZ, r, hr⟩ := exists_fibrantReplacement (L.obj m)
  refine ⟨Z, hZ, r, hr, ?_⟩
  exact (equiv.weakEquivalence_iff m Z r).1 hr

/-- The derived counit of a Quillen equivalence is a weak equivalence at each fibrant `d`: some
cofibrant replacement `c : W ⟶ R d` has an adjunct `L W ⟶ d` that is a weak equivalence. -/
theorem IsQuillenEquivalence.exists_derivedCounit (equiv : ad.IsQuillenEquivalence)
    (d : D) [IsFibrant d] :
    ∃ (W : M) (_ : IsCofibrant W) (c : W ⟶ R.obj d),
      WeakEquivalence c ∧ WeakEquivalence ((ad.homEquiv W d).symm c) := by
  obtain ⟨W, hW, c, hc⟩ := exists_cofibrantReplacement (R.obj d)
  have back : ad.homEquiv W d ((ad.homEquiv W d).symm c) = c := Equiv.apply_symm_apply _ _
  refine ⟨W, hW, c, hc, (equiv.weakEquivalence_iff W d _).2 ?_⟩
  rw [back]
  exact hc

/-- If all objects count as connective, then connective Quillen equivalences are exactly the
Quillen equivalences. -/
theorem isConnectiveQuillenEquivalence_top_iff : ad.IsConnectiveQuillenEquivalence ⊤ ⊤ ↔
    ad.IsQuillenEquivalence := by
  refine ⟨fun conn => ?_, fun equiv => ?_⟩
  · exact ⟨conn.toIsQuillen,
      fun m d _ _ k => conn.weakEquivalence_iff m d trivial trivial k⟩
  · exact
      { toIsQuillen := equiv.toIsQuillen
        prop_iff _ _ _ _ := Iff.rfl
        prop_iff' _ _ _ _ := Iff.rfl
        map_prop _ _ _ := trivial
        map_prop' _ _ _ := trivial
        weakEquivalence_iff := fun m d _ _ _ _ k => equiv.weakEquivalence_iff m d k }

/-- If no object counts as connective, any Quillen adjunction is a connective Quillen equivalence:
the homotopy categories being compared are both empty. -/
theorem IsQuillen.isConnectiveQuillenEquivalence_bot (quil : ad.IsQuillen) :
    ad.IsConnectiveQuillenEquivalence ⊥ ⊥ where
  toIsQuillen := quil
  prop_iff _ _ _ _ := Iff.rfl
  prop_iff' _ _ _ _ := Iff.rfl
  map_prop _ _ absurdity := absurdity.elim
  map_prop' _ _ absurdity := absurdity.elim
  weakEquivalence_iff _ _ _ _ absurdity _ _ := absurdity.elim

variable {S : ObjectProperty M} {T : ObjectProperty D}

/-- The derived unit of a connective Quillen equivalence is a weak equivalence at each cofibrant
connective `m`, and the fibrant replacement of `L m` used to compute it stays connective. -/
theorem IsConnectiveQuillenEquivalence.exists_derivedUnit
    (conn : ad.IsConnectiveQuillenEquivalence S T) (m : M) [IsCofibrant m] (hm : S m) :
    ∃ (Z : D) (_ : IsFibrant Z) (r : L.obj m ⟶ Z),
      T Z ∧ WeakEquivalence r ∧ WeakEquivalence (ad.homEquiv m Z r) := by
  obtain ⟨Z, hZ, r, hr⟩ := exists_fibrantReplacement (L.obj m)
  have hTZ : T Z := (conn.prop_iff' r).1 (conn.map_prop m hm)
  refine ⟨Z, hZ, r, hTZ, hr, ?_⟩
  exact (conn.weakEquivalence_iff m Z hm hTZ r).1 hr

/-- The derived counit of a connective Quillen equivalence is a weak equivalence at each fibrant
connective `d`, and the cofibrant replacement of `R d` used to compute it stays connective. -/
theorem IsConnectiveQuillenEquivalence.exists_derivedCounit
    (conn : ad.IsConnectiveQuillenEquivalence S T) (d : D) [IsFibrant d] (hd : T d) :
    ∃ (W : M) (_ : IsCofibrant W) (c : W ⟶ R.obj d),
      S W ∧ WeakEquivalence c ∧ WeakEquivalence ((ad.homEquiv W d).symm c) := by
  obtain ⟨W, hW, c, hc⟩ := exists_cofibrantReplacement (R.obj d)
  have hSW : S W := (conn.prop_iff c).2 (conn.map_prop' d hd)
  have back : ad.homEquiv W d ((ad.homEquiv W d).symm c) = c := Equiv.apply_symm_apply _ _
  refine ⟨W, hW, c, hSW, hc, (conn.weakEquivalence_iff W d hSW hd _).2 ?_⟩
  rw [back]
  exact hc

end Adjunction
end CategoryTheory

namespace SSet

/-- An object `c` of a simplicial category, seen as a vertex of the simplicial nerve, that
is, as the constant simplicial functor `C[Δ⁰] → C` with value `c`. -/
noncomputable def nerveVertex
    {C : Type u} [Category.{v} C] [SimplicialCategory C] (c : C) : SimplicialNerve C _⦋0⦌ where
  obj _ := c
  map _ _ := toUnit _ ≫ eId SSet c
  map_id _ := by
    rw [← Category.assoc, toUnit_unique (eId SSet _ ≫ toUnit _) (𝟙 _), Category.id_comp]
  map_comp _ _ _ := by
    have absorb : eId SSet c ▷ (c ⟶[SSet] c) ≫ eComp SSet c c c = (λ_ _).hom := by
      have unital := e_id_comp SSet c c
      rw [Iso.inv_comp_eq, Category.comp_id] at unital
      exact unital
    have idem :
        (eId SSet c ⊗ₘ eId SSet c) ≫ eComp SSet c c c = (λ_ _).hom ≫ eId SSet c := by
      rw [tensorHom_def', Category.assoc, absorb, leftUnitor_naturality]
    rw [← tensorHom_comp_tensorHom, Category.assoc, idem, ← Category.assoc,
      ← Category.assoc]
    congr 1

/-- The simplicial set underlying a vertex of `Gpd∞` is a Kan complex. -/
theorem kanComplex_of_quasicategoryOfKanComplexes (x : quasicategoryOfKanComplexes.{u} _⦋0⦌) :
    KanComplex (x.obj ⟨⟨0⟩⟩).obj.obj := by
  exact (x.obj ⟨⟨0⟩⟩).property

/-- Conversely, each Kan complex underlies some vertex of `Gpd∞`. -/
theorem exists_vertex_quasicategoryOfKanComplexes (T : SSet.{u}) [KanComplex T] :
    ∃ x : quasicategoryOfKanComplexes.{u} _⦋0⦌, (x.obj ⟨⟨0⟩⟩).obj.obj = T :=
  ⟨nerveVertex
    (C := ObjectProperty.FullSubcategory
      (fun Z : QCat.{u} => KanComplex Z.obj : ObjectProperty QCat.KanCore.{u}))
    ⟨⟨T, inferInstance⟩, inferInstance⟩, rfl⟩

/-- The edges `(0, 1)` and `(0, 0)` of `Δ[1]` have the same initial vertex `0`. -/
theorem hornTwoZeroStdSimplexOne_w : stdSimplex.δ (1 : Fin 2) ≫ 𝟙 Δ[1] =
    stdSimplex.δ 1 ≫
      SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) := by
  rw [Category.comp_id]
  rw [CosimplicialObject.δ]
  erw [← Functor.map_comp]
  congr 1
  ext j : 3
  fin_cases j
  rfl

/-- The map `Λ[2, 0] → Δ[1]` given by `(0, 1)` on the edge `01` and by the degenerate edge
`(0, 0)` on the edge `02`. -/
noncomputable def hornTwoZeroStdSimplexOne :
    (Λ[2, 0] : SSet.{0}) ⟶ Δ[1] :=
  horn₂₀.isPushout.desc
    (𝟙 _) (SSet.stdSimplex.map <| SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)
    hornTwoZeroStdSimplexOne_w

/-- The horn `hornTwoZeroStdSimplexOne` does not extend to `Δ[2]`: an extension would come from a
monotone map `g : [2] → [1]` having `g 1 = 1` but `g 2 = 0`. -/
theorem not_exists_fill_hornTwoZeroStdSimplexOne : ¬ ∃ s : Δ[2] ⟶ Δ[1],
    hornTwoZeroStdSimplexOne = Λ[2, 0].ι ≫ s := by
  rintro ⟨s, hs⟩
  obtain ⟨g, rfl⟩ := stdSimplex.map_surjective s
  -- restrict the filler to the two edges of the horn
  have side₁ := horn₂₀.isPushout.inl_desc (𝟙 _)
    (SSet.stdSimplex.map <| SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)
    hornTwoZeroStdSimplexOne_w
  have side₂ := horn₂₀.isPushout.inr_desc (𝟙 _)
    (SSet.stdSimplex.map <| SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)
    hornTwoZeroStdSimplexOne_w
  rw [← hornTwoZeroStdSimplexOne, hs, horn.ι_ι_assoc, CosimplicialObject.δ] at side₁ side₂
  erw [← Functor.map_comp] at side₁ side₂
  rw [← stdSimplex.map_id] at side₁
  -- read off the values of `g` at `1` and `2`
  have at₁ := congrArg (fun k ↦ k.toOrderHom 1) (stdSimplex.map_injective side₁)
  have at₂ := congrArg (fun k ↦ k.toOrderHom 1) (stdSimplex.map_injective side₂)
  have incr := g.toOrderHom.monotone (show (1 : Fin 3) ≤ 2 by decide)
  simp at at₁ at₂
  rw [show (SimplexCategory.δ (2 : Fin 3)).toOrderHom 1 = 1 from rfl] at at₁
  rw [show (SimplexCategory.δ (1 : Fin 3)).toOrderHom 1 = 2 from rfl] at at₂
  rw [at₁, at₂] at incr
  exact absurd incr (by decide)

/-- Non-instance: the quasi-category `Δ[1]` is not a Kan complex, so no vertex of `Gpd∞` has it as
underlying simplicial set. -/
theorem not_stdSimplex_one_vertex_quasicategoryOfKanComplexes (x :
    quasicategoryOfKanComplexes.{0} _⦋0⦌) : (x.obj ⟨⟨0⟩⟩).obj.obj ≠ Δ[1] := by
  intro same
  have isKan := kanComplex_of_quasicategoryOfKanComplexes x
  rw [same] at isKan
  apply not_exists_fill_hornTwoZeroStdSimplexOne
  exact KanComplex.hornFilling hornTwoZeroStdSimplexOne

end SSet

namespace HomotopicalAlgebra

variable {E : Type u} [Category.{v} E] [ModelCategory E]
variable [SimplicialCategory E] [SimplicialModelCategory E]

/-- The object of `E` underlying a vertex of `N(E^cf)` is both cofibrant and fibrant. -/
theorem isCofibrant_isFibrant_of_bifibrantSimplicialNerve (x : bifibrantSimplicialNerve E _⦋0⦌) :
    IsCofibrant (x.obj ⟨⟨0⟩⟩).obj ∧ IsFibrant (x.obj ⟨⟨0⟩⟩).obj := by
  constructor
  · exact (x.obj ⟨⟨0⟩⟩).property.1
  · exact (x.obj ⟨⟨0⟩⟩).property.2

/-- Conversely, each object of `E` that is cofibrant and fibrant gives a vertex of `N(E^cf)`. -/
theorem exists_vertex_bifibrantSimplicialNerve (Z : E) [IsCofibrant Z] [IsFibrant Z] :
    ∃ x : bifibrantSimplicialNerve E _⦋0⦌, (x.obj ⟨⟨0⟩⟩).obj = Z :=
  ⟨SSet.nerveVertex (C := BifibrantObject E) (BifibrantObject.mk Z), rfl⟩

end HomotopicalAlgebra

noncomputable section

namespace HomotopicalAlgebra
namespace TruncTypes

/-- Injections of types lift on the left against surjections. -/
theorem types_hasLiftingProperty {S T V W : Type} (j : S ⟶ T) (q : V ⟶ W)
    (inj : Function.Injective j) (surj : Function.Surjective q) : HasLiftingProperty j q := by
  classical
  -- on the image of `j` use the top map, elsewhere a section of `q`
  refine ⟨fun {top bottom} sq => ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom fun y =>
      if h : (∃ x, j x = y) then top h.choose else Function.surjInv surj (bottom y)) ?_ ?_⟩⟩⟩
  · ext x
    have pre : ∃ x', j x' = j x := ⟨x, rfl⟩
    simp [inj pre.choose_spec]
  · ext y
    by_cases hy : ∃ x, j x = y
    · obtain ⟨x, rfl⟩ := hy
      have pre : ∃ x', j x' = j x := ⟨x, rfl⟩
      simpa [inj pre.choose_spec] using ConcreteCategory.congr_hom sq.w x
    · simp [dif_neg hy, Function.surjInv_eq]

/-- A map whose target is empty lifts on the left against any map. -/
theorem types_hasLiftingProperty_of_isEmpty {S T V W : Type} (j : S ⟶ T) (q : V ⟶ W)
    [IsEmpty T] : HasLiftingProperty j q := by
  refine ⟨fun _ => ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom fun y => isEmptyElim y) ?_ ?_⟩⟩⟩
  · ext x
    exact isEmptyElim (j x)
  · ext y
    exact isEmptyElim y

/-- The weak equivalences for the (−1)-truncated model structure on `Type`: a map
`S ⟶ T` is one when `S` and `T` are both inhabited or both empty. -/
abbrev truncWeakEquivalences :
    CategoryWithWeakEquivalences Type :=
  ⟨fun S T _ => (Nonempty S ↔ Nonempty T)⟩

/-- The fibrations for the (−1)-truncated model structure: maps that are surjective or
have empty source. -/
abbrev truncFibrations :
    CategoryWithFibrations Type :=
  ⟨fun S _ q => IsEmpty S ∨ Function.Surjective q⟩

/-- The cofibrations for the (−1)-truncated model structure: the monomorphisms, which are
the injective maps. -/
abbrev truncCofibrations :
    CategoryWithCofibrations Type := ⟨MorphismProperty.monomorphisms Type⟩

attribute [local instance] truncWeakEquivalences
attribute [local instance] truncFibrations truncCofibrations

/-- What it means to be a weak equivalence in the (−1)-truncated structure. -/
theorem trunc_weakEquivalences_iff {S T : Type} (k : S ⟶ T) :
    weakEquivalences Type k ↔ (Nonempty S ↔ Nonempty T) := Iff.rfl

/-- What it means to be a fibration in the (−1)-truncated structure. -/
theorem trunc_fibrations_iff {S T : Type} (k : S ⟶ T) :
    fibrations Type k ↔ IsEmpty S ∨ Function.Surjective k := Iff.rfl

/-- Being a cofibration in the (−1)-truncated structure amounts to being injective. -/
theorem trunc_cofibrations_iff {S T : Type} (k : S ⟶ T) :
    cofibrations Type k ↔ Function.Injective k := mono_iff_injective k

/-- Trivial fibrations of the (−1)-truncated structure are surjective. -/
theorem trunc_surjective_of_trivialFibration {S T : Type} (q : S ⟶ T)
    (triv : trivialFibrations Type q) : Function.Surjective q := by
  obtain ⟨fib, weq⟩ := triv
  intro t
  rcases (trunc_fibrations_iff q).1 fib with void | surj
  · obtain ⟨s⟩ := ((trunc_weakEquivalences_iff q).1 weq).2 ⟨t⟩
    exact (void.false s).elim
  · exact surj t

/-- Two-out-of-three holds for the (−1)-truncated weak equivalences. -/
instance trunc_twoOutOfThree :
    (weakEquivalences Type).HasTwoOutOfThreeProperty where
  comp_mem _ _ hj hk := (trunc_weakEquivalences_iff _).2
    (((trunc_weakEquivalences_iff _).1 hj).trans ((trunc_weakEquivalences_iff _).1 hk))
  of_postcomp _ _ hk hjk := (trunc_weakEquivalences_iff _).2
    (((trunc_weakEquivalences_iff _).1 hjk).trans ((trunc_weakEquivalences_iff _).1 hk).symm)
  of_precomp _ _ hj hjk := (trunc_weakEquivalences_iff _).2
    (((trunc_weakEquivalences_iff _).1 hj).symm.trans ((trunc_weakEquivalences_iff _).1 hjk))

/-- A retract of a (−1)-truncated weak equivalence is one too. -/
instance trunc_weakEquivalences_retracts : (weakEquivalences Type).IsStableUnderRetracts := by
  refine ⟨fun {S T S' T' j k} ret hk => ?_⟩
  obtain ⟨forth, back⟩ := (trunc_weakEquivalences_iff k).1 hk
  refine (trunc_weakEquivalences_iff j).2 ⟨?_, ?_⟩
  · rintro ⟨s⟩
    obtain ⟨z⟩ := forth ⟨ret.i.left s⟩
    exact ⟨ret.r.right z⟩
  · rintro ⟨t⟩
    obtain ⟨z⟩ := back ⟨ret.i.right t⟩
    exact ⟨ret.r.left z⟩

/-- A retract of a (−1)-truncated fibration is one too. -/
instance trunc_fibrations_retracts : (fibrations Type).IsStableUnderRetracts := by
  refine ⟨fun {S T S' T' j k} ret hk => ?_⟩
  rcases (trunc_fibrations_iff k).1 hk with void | surj
  · exact Or.inl ⟨fun s => void.false (ret.i.left s)⟩
  · refine Or.inr fun t => ?_
    obtain ⟨z, hz⟩ := surj (ret.i.right t)
    have square := ConcreteCategory.congr_hom ret.r.w z
    have back := ConcreteCategory.congr_hom ret.retract_right t
    simp only [Arrow.mk_hom, ConcreteCategory.comp_apply] at square back
    refine ⟨ret.r.left z, ?_⟩
    rw [square, hz, back]
    rfl

/-- A retract of a (−1)-truncated cofibration is one too. -/
instance trunc_cofibrations_retracts :
    (cofibrations Type).IsStableUnderRetracts := by
  change (MorphismProperty.monomorphisms Type).IsStableUnderRetracts
  infer_instance

/-- Axiom CM4a, the lifting of trivial cofibrations against fibrations. -/
theorem trunc_cm4a {S T V W : Type} (j : S ⟶ T) (q : V ⟶ W)
    [Cofibration j] [WeakEquivalence j] [Fibration q] : HasLiftingProperty j q := by
  rcases (trunc_fibrations_iff q).1 (mem_fibrations q) with void | surj
  · have inhabited := (trunc_weakEquivalences_iff j).1 (mem_weakEquivalences j)
    refine ⟨fun {top _} sq => ?_⟩
    have noTarget : IsEmpty T := ⟨fun t => by
      obtain ⟨s⟩ := inhabited.2 ⟨t⟩
      exact void.false (top s)⟩
    have lifting := types_hasLiftingProperty_of_isEmpty j q
    exact lifting.sq_hasLift sq
  · exact types_hasLiftingProperty j q ((trunc_cofibrations_iff j).1 (mem_cofibrations j)) surj

/-- Axiom CM4b, the lifting of cofibrations against trivial fibrations. -/
theorem trunc_cm4b {S T V W : Type} (j : S ⟶ T) (q : V ⟶ W)
    [Cofibration j] [Fibration q] [WeakEquivalence q] : HasLiftingProperty j q :=
  types_hasLiftingProperty j q ((trunc_cofibrations_iff j).1 (mem_cofibrations j))
    (trunc_surjective_of_trivialFibration q ⟨mem_fibrations q, mem_weakEquivalences q⟩)

/-- Axiom CM5a. A map `S ⟶ T` factors through `S ⊕ (S × T)` as a trivial cofibration and
then a fibration. -/
instance trunc_cm5a :
    (trivialCofibrations Type).HasFactorization (fibrations Type) := by
  refine ⟨fun {S T} k => ⟨⟨S ⊕ (S × T),
    TypeCat.ofHom Sum.inl, TypeCat.ofHom (Sum.elim (fun s => k s) (fun pair => pair.2)),
    ?_, ⟨?_, ?_⟩, ?_⟩⟩⟩
  · ext
    rfl
  · exact (trunc_cofibrations_iff _).2 Sum.inl_injective
  · exact (trunc_weakEquivalences_iff _).2 ⟨fun ⟨s⟩ => ⟨Sum.inl s⟩,
      fun ⟨z⟩ => z.elim (fun s => ⟨s⟩) (fun pair => ⟨pair.1⟩)⟩
  · refine (trunc_fibrations_iff _).2 ?_
    rcases isEmpty_or_nonempty S with void | inhabited
    · exact Or.inl ⟨fun z => z.elim (fun s => void.false s) (fun pair => void.false pair.1)⟩
    · exact Or.inr fun t => ⟨Sum.inr (inhabited.some, t), rfl⟩

/-- Axiom CM5b. A map `S ⟶ T` factors through `S ⊕ T` as a cofibration and then a trivial
fibration. -/
instance trunc_cm5b :
    (cofibrations Type).HasFactorization (trivialFibrations Type) := by
  refine ⟨fun {S T} k => ⟨⟨S ⊕ T,
    TypeCat.ofHom Sum.inl, TypeCat.ofHom (Sum.elim (fun s => k s) (fun t => t)),
    ?_, ?_, ⟨?_, ?_⟩⟩⟩⟩
  · ext
    rfl
  · exact (trunc_cofibrations_iff _).2 Sum.inl_injective
  · exact (trunc_fibrations_iff _).2 (Or.inr fun t => ⟨Sum.inr t, rfl⟩)
  · exact (trunc_weakEquivalences_iff _).2
      ⟨fun ⟨z⟩ => z.elim (fun s => ⟨k s⟩) (fun t => ⟨t⟩), fun ⟨t⟩ => ⟨Sum.inr t⟩⟩

/-- `Type` with its (−1)-truncated model structure. The cofibrations are the injections;
`k : S ⟶ T` is a weak equivalence when `Nonempty S ↔ Nonempty T`, and a fibration when it is
surjective or `S` is empty. -/
abbrev truncModelCategory : ModelCategory Type :=
  { cm4a := trunc_cm4a, cm4b := trunc_cm4b }

attribute [local instance]
  truncModelCategory

/-- The product `Bool ⊗ S = Bool × S` has an element exactly when `S` has one. -/
theorem nonempty_tensorLeft_iff (S : Type) : Nonempty ((tensorLeft Bool).obj S) ↔ Nonempty S := by
  constructor
  · rintro ⟨pair⟩
    exact ⟨(pair : Bool × S).2⟩
  · rintro ⟨s⟩
    exact ⟨((true, s) : Bool × S)⟩

/-- The internal hom `Bool → T` has an element exactly when `T` has one. One direction is
evaluation at `true`; the other takes the constant map, obtained by currying the projection
`Bool ⊗ T ⟶ T`. -/
theorem nonempty_ihom_iff (T : Type) : Nonempty ((ihom Bool).obj T) ↔ Nonempty T := by
  constructor
  · rintro ⟨k⟩
    exact ⟨(ihom.ev Bool).app T ((true, k) : Bool × (ihom Bool).obj T)⟩
  · rintro ⟨t⟩
    exact ⟨(ihom Bool).map (CartesianMonoidalCategory.snd Bool T) ((ihom.coev Bool).app T t)⟩

/-- `Bool × -` takes injections to injections. -/
theorem injective_tensorLeft {S T : Type} (k : S ⟶ T) (inj : Function.Injective k) :
    Function.Injective ((tensorLeft Bool).map k) :=
  fun a b same => by
    have pairs : (a.1, k a.2) = (b.1, k b.2) := same
    obtain ⟨eqBool, eqRest⟩ := Prod.mk.inj pairs
    exact Prod.ext eqBool (inj eqRest)

/-- The class `WeakEquivalence` of the (−1)-truncated structure, spelled out for a map of
types. -/
theorem trunc_weakEquivalence_iff {S T : Type} (k : S ⟶ T) :
    WeakEquivalence k ↔ (Nonempty S ↔ Nonempty T) :=
  (weakEquivalence_iff k).trans (trunc_weakEquivalences_iff k)

/-- The nonempty types, which are the (−1)-connected objects of `Type` with its
(−1)-truncated model structure. -/
def truncConnected : ObjectProperty Type := fun S => Nonempty S

end HomotopicalAlgebra.TruncTypes

namespace HomotopicalAlgebra

open TruncTypes

attribute [local instance] truncWeakEquivalences truncFibrations
attribute [local instance] truncCofibrations truncModelCategory

/-- Example of a Quillen adjunction: `Bool × - ⊣ (Bool → -)`, for the (−1)-truncated model
structure on types (Riehl–Verity, *Elements*, Example C.1.4). The left adjoint keeps injections
injective, and `Bool × S` has an element exactly when `S` does.
Catalogue: ht-def-quillen-adjunction. -/
theorem isQuillen_prodBool_prepWitness :
    (ihom.adjunction Bool).IsQuillen where
  cofibrations_le _ _ k hk := by
    have inj := injective_tensorLeft k ((trunc_cofibrations_iff k).1 hk)
    exact (trunc_cofibrations_iff _).2 inj
  trivialCofibrations_le S T k hk := by
    obtain ⟨cof, weq⟩ := hk
    have inj := injective_tensorLeft k ((trunc_cofibrations_iff k).1 cof)
    have inhabited := (trunc_weakEquivalences_iff k).1 weq
    exact ⟨(trunc_cofibrations_iff _).2 inj, (trunc_weakEquivalences_iff _).2
      (((nonempty_tensorLeft_iff S).trans inhabited).trans (nonempty_tensorLeft_iff T).symm)⟩

/-- Example of a Quillen equivalence: `Bool × - ⊣ (Bool → -)`, for the (−1)-truncated model
structure on types. For a map `Bool × S ⟶ T` and for its adjunct `S ⟶ (Bool → T)`, being a weak
equivalence means the same thing: `S` is nonempty iff `T` is.
Catalogue: ht-def-quillen-adjunction. -/
theorem isQuillenEquiv_prepWitness :
    (ihom.adjunction Bool).IsQuillenEquivalence where
  toIsQuillen :=
    isQuillen_prodBool_prepWitness
  weakEquivalence_iff S T _ _ k := by
    rw [trunc_weakEquivalence_iff, trunc_weakEquivalence_iff]
    exact iff_congr (nonempty_tensorLeft_iff S) (nonempty_ihom_iff T).symm

/-- Example of a connective Quillen equivalence: `Bool × - ⊣ (Bool → -)`, for the (−1)-truncated
model structure on types, with the nonempty (that is, (−1)-connected) types as connective objects
on each side. Weak equivalences respect this class, and both adjoints preserve it.
Catalogue: ht-def-connective-quillen-equivalence. -/
theorem connQE_prepWitness :
    (ihom.adjunction Bool).IsConnectiveQuillenEquivalence
      truncConnected truncConnected where
  toIsQuillen := isQuillenEquiv_prepWitness.toIsQuillen
  prop_iff _ _ k _ := (trunc_weakEquivalence_iff k).1 inferInstance
  prop_iff' _ _ k _ := (trunc_weakEquivalence_iff k).1 inferInstance
  map_prop S _ hS := (nonempty_tensorLeft_iff S).2 hS
  map_prop' T _ hT := (nonempty_ihom_iff T).2 hT
  weakEquivalence_iff S T _ _ _ _ k := isQuillenEquiv_prepWitness.weakEquivalence_iff S T k

/-- `connQE_prepWitness` is not a degenerate example: `PUnit` is connective there and `Empty` is
not, which rules out both `P = Q = ⊤` and `P = Q = ⊥`.
Catalogue: ht-def-connective-quillen-equivalence. -/
theorem connQE_prepWitness_nondegenerate : (ihom.adjunction Bool).IsConnectiveQuillenEquivalence
      truncConnected truncConnected ∧
    truncConnected PUnit ∧ ¬ truncConnected Empty := by
  refine ⟨connQE_prepWitness, ⟨PUnit.unit⟩, ?_⟩
  rintro ⟨absurdity⟩
  exact absurdity.elim

end HomotopicalAlgebra

end

