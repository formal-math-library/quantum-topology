import Canon.AlgebraicTopology.SimplicialCategory.CoherentDiagram
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Homology.ModelCategory.Injective

open CategoryTheory Limits Opposite
open Simplicial HomotopicalAlgebra TypeCat

namespace
  HT.Witnesses.AlgebraicTopology.SimplicialCategory.CoherentDiagram

section TruncatedSet

variable {S T U V : Type}

/-- Every square in `Type` with an injection on the left and a surjection on the right
has a diagonal filler. -/
theorem types_hasLiftingProperty (j : S ⟶ T) (q : U ⟶ V)
    (hj : Function.Injective j) (hq : Function.Surjective q) :
    HasLiftingProperty j q := by
  refine ⟨fun {u v} sq => ?_⟩
  -- extend `u` along `j`, using a section of `q` away from the image of `j`
  obtain ⟨d, upper, lower⟩ :
      ∃ d : T → U, (∀ s : S, d (j s) = u s) ∧ ∀ t : T, q (d t) = v t := by
    refine ⟨Function.extend j (fun s => u s) fun t => Function.surjInv hq (v t),
      fun s => hj.extend_apply _ _ s, fun t => ?_⟩
    by_cases ht : ∃ s, j s = t
    · obtain ⟨s, rfl⟩ := ht
      rw [hj.extend_apply]
      exact ConcreteCategory.congr_hom sq.w s
    · rw [Function.extend_apply' _ _ _ ht]
      exact Function.surjInv_eq hq _
  exact ⟨⟨{ l := TypeCat.ofHom d
            fac_left := by
              ext s
              exact upper s
            fac_right := by
              ext t
              exact lower t }⟩⟩

/-- If the target of `i` is empty, then `i` lifts against any map of types. -/
theorem types_hasLiftingProperty_of_isEmpty (j : S ⟶ T) (q : U ⟶ V) [IsEmpty T] :
    HasLiftingProperty j q :=
  ⟨fun _ => ⟨⟨{ l := TypeCat.ofHom fun t => isEmptyElim t
                fac_left := by
                  ext s
                  exact isEmptyElim (j s)
                fac_right := by
                  ext t
                  exact isEmptyElim t }⟩⟩⟩

/-- The weak equivalences for the (−1)-truncated model structure on `Type`: a map counts
as one when its source and target are both inhabited or both empty. -/
abbrev truncWeakEquivalences :
    CategoryWithWeakEquivalences Type := ⟨fun P Q _ => (Nonempty P ↔ Nonempty Q)⟩

/-- The fibrations for the (−1)-truncated model structure: a map is one when it is
surjective or its source is empty. -/
abbrev truncFibrations :
    CategoryWithFibrations Type := ⟨fun P _ h => IsEmpty P ∨ Function.Surjective h⟩

/-- The cofibrations for the (−1)-truncated model structure: the monomorphisms of `Type`,
that is, the injections. -/
abbrev truncCofibrations :
    CategoryWithCofibrations Type := ⟨.monomorphisms Type⟩

attribute [local instance] truncWeakEquivalences
attribute [local instance] truncFibrations
attribute [local instance] truncCofibrations

/-- What it means to be a (−1)-truncated weak equivalence. -/
theorem trunc_weakEquivalences_iff (h : S ⟶ T) :
    weakEquivalences Type h ↔ (Nonempty S ↔ Nonempty T) :=
  Iff.rfl

/-- What it means to be a (−1)-truncated fibration. -/
theorem trunc_fibrations_iff (h : S ⟶ T) :
    fibrations Type h ↔ IsEmpty S ∨ Function.Surjective h :=
  Iff.rfl

/-- Being a (−1)-truncated cofibration amounts to being injective. -/
theorem trunc_cofibrations_iff (h : S ⟶ T) :
    cofibrations Type h ↔ Function.Injective h :=
  mono_iff_injective h

/-- (−1)-truncated trivial fibrations are surjective. -/
theorem trunc_surjective_of_trivialFibration (h : S ⟶ T) (triv : trivialFibrations Type h) :
    Function.Surjective h := by
  intro t
  obtain ⟨fib, weq⟩ := triv
  obtain ⟨s⟩ := ((trunc_weakEquivalences_iff h).1 weq).2 ⟨t⟩
  exact ((trunc_fibrations_iff h).1 fib).elim (fun none => (none.false s).elim) fun onto => onto t

/-- Two-out-of-three for the (−1)-truncated weak equivalences. -/
instance trunc_twoOutOfThree :
    (weakEquivalences Type).HasTwoOutOfThreeProperty where
  comp_mem a b ha hb :=
    (trunc_weakEquivalences_iff _).2 ⟨fun s => hb.1 (ha.1 s), fun t => ha.2 (hb.2 t)⟩
  of_postcomp a b hb hab :=
    (trunc_weakEquivalences_iff _).2 ⟨fun s => hb.2 (hab.1 s), fun t => hab.2 (hb.1 t)⟩
  of_precomp a b ha hab :=
    (trunc_weakEquivalences_iff _).2 ⟨fun s => hab.1 (ha.2 s), fun t => ha.1 (hab.2 t)⟩

/-- A retract of a (−1)-truncated weak equivalence is again one. -/
instance trunc_weakEquivalences_retracts :
    (weakEquivalences Type).IsStableUnderRetracts :=
  ⟨fun {_ _ _ _ _ _} ρ hρ => by
    refine (trunc_weakEquivalences_iff _).2 ⟨fun ⟨s⟩ => ?_, fun ⟨t⟩ => ?_⟩
    · exact (hρ.1 ⟨ρ.i.left s⟩).elim fun w => ⟨ρ.r.right w⟩
    · exact (hρ.2 ⟨ρ.i.right t⟩).elim fun w => ⟨ρ.r.left w⟩⟩

/-- A retract of a (−1)-truncated fibration is again one. -/
instance trunc_fibrations_retracts :
    (fibrations Type).IsStableUnderRetracts :=
  ⟨fun {_ _ _ _ _ _} ρ hρ => by
    refine (trunc_fibrations_iff _).2 (((trunc_fibrations_iff _).1 hρ).imp
      (fun none => ⟨fun s => none.false (ρ.i.left s)⟩) fun onto t => ?_)
    obtain ⟨w, hw⟩ := onto (ρ.i.right t)
    have square := ConcreteCategory.congr_hom ρ.r.w w
    have moved := congrArg (fun b => ρ.r.right b) hw
    have back := ConcreteCategory.congr_hom ρ.retract_right t
    exact ⟨ρ.r.left w, square.trans (moved.trans back)⟩⟩

/-- A retract of a (−1)-truncated cofibration is again one. -/
instance trunc_cofibrations_retracts :
    (cofibrations Type).IsStableUnderRetracts := by
  change (MorphismProperty.monomorphisms Type).IsStableUnderRetracts
  infer_instance

/-- The lifting axiom CM4a, for a trivial cofibration and a fibration. -/
theorem trunc_cm4a (j : S ⟶ T) (q : U ⟶ V)
    [Cofibration j] [WeakEquivalence j] [Fibration q] :
    HasLiftingProperty j q := by
  obtain none | onto := (trunc_fibrations_iff q).1 (mem_fibrations q)
  · refine ⟨fun {u v} sq => ?_⟩
    have noTarget : IsEmpty T :=
      ⟨fun t => (((trunc_weakEquivalences_iff j).1 (mem_weakEquivalences j)).2 ⟨t⟩).elim
        fun s => none.false (u s)⟩
    exact (types_hasLiftingProperty_of_isEmpty j q).sq_hasLift sq
  · have inj := (trunc_cofibrations_iff j).1 (mem_cofibrations j)
    exact types_hasLiftingProperty j q inj onto

/-- The lifting axiom CM4b, for a cofibration and a trivial fibration. -/
theorem trunc_cm4b (j : S ⟶ T) (q : U ⟶ V)
    [Cofibration j] [Fibration q] [WeakEquivalence q] :
    HasLiftingProperty j q :=
  types_hasLiftingProperty j q ((trunc_cofibrations_iff j).1 (mem_cofibrations j))
    (trunc_surjective_of_trivialFibration q ⟨mem_fibrations q, mem_weakEquivalences q⟩)

/-- The factorization axiom CM5a. A map `X ⟶ Y` factors through `X ⊕ (X × Y)` as a trivial
cofibration and then a fibration. -/
instance trunc_cm5a : MorphismProperty.HasFactorization
    (trivialCofibrations Type) (fibrations Type) :=
  ⟨fun {P Q} h => by
    have weq : Nonempty P ↔ Nonempty (P ⊕ (P × Q)) :=
      ⟨fun ⟨a⟩ => ⟨Sum.inl a⟩, fun ⟨w⟩ => ⟨Sum.elim id Prod.fst w⟩⟩
    have fib : IsEmpty (P ⊕ (P × Q)) ∨
        Function.Surjective (Sum.elim (fun a => h a) (fun c => c.2) : P ⊕ (P × Q) → Q) := by
      by_cases hP : Nonempty P
      · obtain ⟨a⟩ := hP
        exact Or.inr fun b => ⟨Sum.inr (a, b), rfl⟩
      · exact Or.inl ⟨fun w => hP (weq.2 ⟨w⟩)⟩
    exact ⟨⟨P ⊕ (P × Q), TypeCat.ofHom Sum.inl,
      TypeCat.ofHom (Sum.elim (fun a => h a) (fun c => c.2)),
      by ext; rfl,
      ⟨(trunc_cofibrations_iff _).2 Sum.inl_injective, (trunc_weakEquivalences_iff _).2 weq⟩,
      (trunc_fibrations_iff _).2 fib⟩⟩⟩

/-- The factorization axiom CM5b. A map `X ⟶ Y` factors through `X ⊕ Y` as a cofibration
and then a trivial fibration. -/
instance trunc_cm5b : MorphismProperty.HasFactorization
    (cofibrations Type) (trivialFibrations Type) :=
  ⟨fun {P Q} h => by
    have weq : Nonempty (P ⊕ Q) ↔ Nonempty Q :=
      ⟨fun ⟨w⟩ => ⟨Sum.elim (fun a => h a) id w⟩, fun ⟨b⟩ => ⟨Sum.inr b⟩⟩
    exact ⟨⟨P ⊕ Q, TypeCat.ofHom Sum.inl,
      TypeCat.ofHom (Sum.elim (fun a => h a) id),
      by ext; rfl,
      (trunc_cofibrations_iff _).2 Sum.inl_injective,
      ⟨(trunc_fibrations_iff _).2 (Or.inr fun b => ⟨Sum.inr b, rfl⟩),
        (trunc_weakEquivalences_iff _).2 weq⟩⟩⟩⟩

/-- The (−1)-truncated model structure on `Type`. Its cofibrations are the injections, its weak
equivalences are the maps `f : X ⟶ Y` for which `X` is nonempty exactly when `Y` is, and its
fibrations are the surjections together with all maps whose source is empty. -/
abbrev truncModelCategory :
    ModelCategory Type :=
  { cm4a := trunc_cm4a, cm4b := trunc_cm4b }

attribute [local instance]
  truncModelCategory

/-- The vertex sets of `Δ^• × x`, assembled into the cosimplicial type
`⦋n⦌ ↦ Fin (n + 1) × x`. -/
def vertexCosimplicial (E : Type) :
    CosimplicialObject Type where
  obj k := Fin (k.len + 1) × E
  map φ := ↾fun w => (φ.toOrderHom w.1, w.2)
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- The second projections `Fin (n + 1) × x ⟶ x`, as a map from the cosimplicial type of
vertices to the constant one at `x`. -/
def vertexCosimplicialπ (E : Type) : vertexCosimplicial E ⟶
    (CosimplicialObject.const Type).obj E where
  app _ := ↾fun w => w.2
  naturality := fun _ _ _ => rfl

section Latching

variable (E : Type) (d : ℕ)

/-- The structure map `Fin (k + 1) × x ⟶ Lⁿ` into the latching object that belongs to a
`k`-simplex `s` of the boundary. -/
noncomputable abbrev latchingι {a : SimplexCategoryᵒᵖ}
    (c : (∂Δ[d] : SSet.{0}).obj a) :
    (vertexCosimplicial E).obj a.unop ⟶
      ((∂Δ[d] : SSet.{0}).weightedLimObjObj (vertexCosimplicial E).op).unop :=
  ((∂Δ[d] : SSet.{0}).weightedLimObjObjπ (vertexCosimplicial E).op c).unop

/-- Compatibility of the legs of the latching object with simplicial operators acting on
the boundary simplex. -/
theorem latchingι_map {a b : SimplexCategoryᵒᵖ}
    (c : (∂Δ[d] : SSet.{0}).obj a) (θ : a ⟶ b) :
    (vertexCosimplicial E).map θ.unop ≫ latchingι E d c =
      latchingι E d ((∂Δ[d] : SSet.{0}).map θ c) :=
  congrArg Quiver.Hom.unop <|
    (∂Δ[d] : SSet.{0}).weightedLimObjObj_w (F := (vertexCosimplicial E).op) c θ

/-- Composing the leg at `s` with the latching map gives the action of the operator that
`s` represents. -/
theorem latchingι_latchingMap {a : SimplexCategoryᵒᵖ}
    (c : (∂Δ[d] : SSet.{0}).obj a) :
    latchingι E d c ≫ (SimplicialObject.matchingMap d (vertexCosimplicial E).op).unop =
      (vertexCosimplicial E).map (SSet.stdSimplex.objEquiv c.1) :=
  congrArg Quiver.Hom.unop <|
    (∂Δ[d] : SSet.{0}).isLimitWeightedLimCone_fac (F := (vertexCosimplicial E).op) _ _ c

/-- The legs jointly cover the latching object `Lⁿ`. -/
theorem latching_jointly_surjective (y :
      ((∂Δ[d] : SSet.{0}).weightedLimObjObj (vertexCosimplicial E).op).unop) :
    ∃ (a : SimplexCategoryᵒᵖ) (c : (∂Δ[d] : SSet.{0}).obj a)
      (w : (vertexCosimplicial E).obj a.unop), latchingι E d c w = y := by
  -- compare the constant predicate `True` with "lies in the image of a leg"
  let InLeg : ((∂Δ[d] : SSet.{0}).weightedLimObjObj (vertexCosimplicial E).op).unop → Prop :=
    fun u => ∃ (a : SimplexCategoryᵒᵖ) (c : (∂Δ[d] : SSet.{0}).obj a)
      (w : (vertexCosimplicial E).obj a.unop), latchingι E d c w = u
  have agree : (↾fun _ => True : _ ⟶ Prop).op = (↾InLeg).op :=
    Functor.weightedLimObjObj.hom_ext fun {a} c => by
      apply Quiver.Hom.unop_inj
      ext w
      change True ↔ InLeg (latchingι E d c w)
      exact iff_of_true trivial ⟨a, c, w, rfl⟩
  have atY : True = InLeg y := congrArg (fun m => m.unop y) agree
  exact atY.mp trivial

/-- Any value of a leg is already a value, at a pair `(0, b)`, of the leg belonging to some
vertex of `∂Δⁿ`. -/
theorem latching_eq_vertex {a : SimplexCategoryᵒᵖ}
    (c : (∂Δ[d] : SSet.{0}).obj a) (w : (vertexCosimplicial E).obj a.unop) :
    latchingι E d c w =
      latchingι E d ((∂Δ[d] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ a.unop w.1).op c)
        ((0 : Fin 1), w.2) := by
  rw [← latchingι_map]
  rfl

/-- Injectivity of the latching maps of the cosimplicial type `Fin (n + 1) × x`. -/
theorem latchingMap_injective : Function.Injective
    (SimplicialObject.matchingMap d (vertexCosimplicial E).op).unop := by
  -- the latching map sends the element given by a vertex `p` and `e` to the pair `(p, e)`
  have value : ∀ (p : (∂Δ[d] : SSet.{0}).obj (Opposite.op ⦋0⦌)) (e : E),
      (SimplicialObject.matchingMap d (vertexCosimplicial E).op).unop
        (latchingι E d p ((0 : Fin 1), e)) =
          ((SSet.stdSimplex.objEquiv p.1).toOrderHom 0, e) :=
    fun p _ => ConcreteCategory.congr_hom (latchingι_latchingMap E d p) _
  -- hence it separates the elements that come from vertices
  have onVertices : ∀ (p p' : (∂Δ[d] : SSet.{0}).obj (Opposite.op ⦋0⦌)) (e e' : E),
      (SimplicialObject.matchingMap d (vertexCosimplicial E).op).unop
        (latchingι E d p ((0 : Fin 1), e)) =
      (SimplicialObject.matchingMap d (vertexCosimplicial E).op).unop
        (latchingι E d p' ((0 : Fin 1), e')) →
      latchingι E d p ((0 : Fin 1), e) = latchingι E d p' ((0 : Fin 1), e') := by
    intro p p' e e' h
    have pairs := (value p e).symm.trans (h.trans (value p' e'))
    obtain ⟨vert, he⟩ := Prod.mk.inj pairs
    have ops : SSet.stdSimplex.objEquiv p.1 = SSet.stdSimplex.objEquiv p'.1 := by
      ext k
      fin_cases k
      exact congrArg Fin.val vert
    have same : p = p' := Subtype.ext (SSet.stdSimplex.objEquiv.injective ops)
    rw [same, he]
  intro y y' h
  obtain ⟨a, c, w, rfl⟩ := latching_jointly_surjective E d y
  obtain ⟨a', c', w', rfl⟩ := latching_jointly_surjective E d y'
  rw [latching_eq_vertex E d c w, latching_eq_vertex E d c' w'] at h ⊢
  exact onVertices _ _ _ _ h

end Latching

/-- For the (−1)-truncated model structure on `Type`, the vertex sets `Fin (n + 1) × x` of
`Δ^• × x` are a cosimplicial resolution of `x`: the latching maps are injections and the
projections `Fin (n + 1) × x ⟶ x` are weak equivalences. -/
noncomputable def vertexCosimplicialResolution (E : Type) :
    CosimplicialResolution E where
  obj := vertexCosimplicial E
  π := vertexCosimplicialπ E
  weakEquivalence_π _ := ⟨⟨fun ⟨w⟩ => ⟨w.2⟩, fun ⟨e⟩ => ⟨(0, e)⟩⟩⟩
  cofibration_latchingMap k := ⟨(trunc_cofibrations_iff _).2 (latchingMap_injective E k)⟩

/-- Inhabitant: the vertex sets of `Δ^• × Bool`, that is `⦋n⦌ ↦ Fin (n + 1) × Bool`, as a
cosimplicial resolution of `Bool` for the (−1)-truncated model structure on `Type`. -/
noncomputable def boolCosimplicialResolution :
    CosimplicialResolution Bool := vertexCosimplicialResolution Bool

/-- Non-degeneracy: level `1` of the resolution has four elements, so the resolution is not the
constant one. -/
theorem boolCosimplicialResolution_card_one : Nat.card
    (boolCosimplicialResolution.obj.obj ⦋1⦌) = 4 := by
  have count : Nat.card (Fin 2 × Bool) = 4 := by simp
  exact count

end TruncatedSet

section InjectiveResolution

open scoped
  CochainComplex.Plus.modelCategoryQuillen

/-- The bounded below complex of `ℤ`-modules with `ℤ` in degree `0` and zero elsewhere. -/
noncomputable def intSingle :
    CochainComplex.Plus (ModuleCat.{0} ℤ) :=
  ⟨(CochainComplex.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ),
    ⟨0, inferInstance⟩⟩

/-- A fibrant approximation of `y`, obtained by applying CM5a to `y ⟶ ∗`: the map factors
as a trivial cofibration `y ⟶ Ŷ` and a fibration `Ŷ ⟶ ∗`. -/
noncomputable def fibrantApproximationOfFactorization
    {D : Type*} [Category D] [ModelCategory D] (c : D) :
    FibrantApproximation c :=
  let φ := MorphismProperty.factorizationData (trivialCofibrations D) (fibrations D)
    (terminal.from c)
  have : IsFibrant φ.Z := (isFibrant_iff_of_isTerminal φ.p terminalIsTerminal).2 ⟨φ.hp⟩
  { X₁ := FibrantObject.mk φ.Z, w := φ.i, hw := φ.hi.2 }

/-- Inhabitant: the fibrant approximation of `ℤ`, placed in degree `0`, for Quillen's injective
model structure on bounded below complexes (Homotopical algebra, §I.1, Example B). Concretely it is
an injective resolution `ℤ[0] ⟶ Ŷ`, that is, a quasi-isomorphism whose target is a bounded below
complex of injective `ℤ`-modules. -/
noncomputable def intFibrantApproximation :
    FibrantApproximation intSingle := fibrantApproximationOfFactorization intSingle

/-- The `ℤ`-module `ℤ` fails to be injective, since the identity has no extension along
multiplication by two `ℤ ⟶ ℤ`. -/
theorem not_injective_int :
    ¬ Injective (ModuleCat.of ℤ ℤ) := by
  intro inj
  let dbl : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom (LinearMap.lsmul ℤ ℤ 2)
  have dbl_mono : Mono dbl := by
    refine (ModuleCat.mono_iff_injective dbl).2 fun (a : ℤ) (b : ℤ) hab => ?_
    have hab' : 2 * a = 2 * b := hab
    exact Int.eq_of_mul_eq_mul_left two_ne_zero hab'
  -- an extension `r` of the identity would have to halve `1`
  let r : ℤ →ₗ[ℤ] ℤ := (Injective.factorThru (𝟙 (ModuleCat.of ℤ ℤ)) dbl).hom
  have r_two : r 2 = 1 :=
    ConcreteCategory.congr_hom (Injective.comp_factorThru (𝟙 _) dbl) (1 : ℤ)
  have r_sum : r (1 + 1) = r 1 + r 1 := map_add r 1 1
  have r_double : r 2 = r 1 + r 1 := r_sum
  omega

/-- Non-degeneracy: the complex `ℤ[0]` is not itself fibrant. Hence the identity is not a fibrant
approximation of it, and the one above really replaces the object. -/
theorem not_isFibrant_intSingle :
    ¬ IsFibrant intSingle := by
  intro hfib
  rw [CochainComplex.Plus.modelCategoryQuillen.isFibrant_iff] at hfib
  have e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ ℤ)
  exact not_injective_int (Injective.of_iso e (hfib 0))

end InjectiveResolution

end
  HT.Witnesses.AlgebraicTopology.SimplicialCategory.CoherentDiagram
