import Canon.CategoryTheory.Monoidal.Graphical.Soundness
import Mathlib.CategoryTheory.Monoidal.Types.Basic

namespace CategoryTheory

open MonoidalCategory FreeMonoidalCategory

universe u

namespace CategoricalSignature

/-- One morphism variable `false → true`. -/
def arrowBoolSig : CategoricalSignature.{0} := ⟨Bool, Unit, fun _ => false, fun _ => true⟩

/-- The quiver of `f : false → true` has an arrow `false ⟶ true` and none `true ⟶ false` or
`false ⟶ false`. -/
theorem arrowBoolSig_hom : Nonempty ((⟨false⟩ : arrowBoolSig.Wire) ⟶ ⟨true⟩) ∧
    IsEmpty ((⟨true⟩ : arrowBoolSig.Wire) ⟶ ⟨false⟩) ∧
    IsEmpty ((⟨false⟩ : arrowBoolSig.Wire) ⟶ ⟨false⟩) := by
  refine ⟨⟨⟨(), rfl, rfl⟩⟩, ⟨?_⟩, ⟨?_⟩⟩
  · rintro ⟨_, h, _⟩
    simp [arrowBoolSig] at h
  · rintro ⟨_, _, h⟩
    simp [arrowBoolSig] at h

/-- The signature with one object variable and no morphism variables. -/
def pointSig : CategoricalSignature.{0} := ⟨Unit, PEmpty, PEmpty.elim, PEmpty.elim⟩

/-- Over a signature without morphism variables, the only diagram is the bare wire. -/
theorem pointSig_path_eq_nil (p : Quiver.Path (⟨()⟩ : pointSig.Wire) ⟨()⟩) : p = .nil := by
  cases p with
  | nil => rfl
  | cons _ e => exact PEmpty.elim e.1

/-- One morphism variable `false → true`, as an `abbrev`: `Bool` carries the quiver of its order,
which an instance on `arrowBoolSigAbbrev.Obj` would meet. -/
abbrev arrowBoolSigAbbrev : CategoricalSignature.{0} := ⟨Bool, Unit, fun _ => false, fun _ => true⟩

/-- For an `abbrev` signature over `Bool`, the generator is drawn as the one-arrow path
`false ⟶ true` whose arrow is the morphism variable, not as a path in the order on `Bool`. -/
theorem arrowBoolSigAbbrev_draw_gen :
    (Term.gen (S := arrowBoolSigAbbrev) ()).draw =
      Quiver.Hom.toPath (⟨(), rfl, rfl⟩ : (⟨false⟩ : arrowBoolSigAbbrev.Wire) ⟶ ⟨true⟩) :=
  rfl

/-- The calculus of categories is sound. -/
theorem graphicalCalculus_isSound (S : CategoricalSignature.{u}) :
    S.graphicalCalculus.IsSound := by
  intro A B t u h
  change Term.Derivable t u at h
  change t.draw = u.draw
  induction h with
  | refl t => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp _ _ ih ih' => simp only [Term.draw, ih, ih']
  | id_comp t => simp [Term.draw]
  | comp_id t => simp [Term.draw]
  | assoc t u r => simp [Term.draw, Quiver.Path.comp_assoc]

/-- Two parallel morphism variables `true, false : () → ()`. -/
def parallelSig : CategoricalSignature.{0} := ⟨Unit, Bool, fun _ => (), fun _ => ()⟩

/-- Distinct parallel morphism variables have non-isomorphic diagrams. -/
theorem parallelSig_not_isotopic :
    ¬ (parallelSig.graphicalCalculus.isotopic () ()).r (Term.draw (S := parallelSig) (.gen true))
      (Term.draw (S := parallelSig) (.gen false)) := by
  intro h
  have h' := congrArg Subtype.val (eq_of_heq (Quiver.Path.hom_heq_of_cons_eq_cons h))
  simp at h'

end CategoricalSignature

namespace GraphicalCalculus

/-- All terms provably equal, diagrams isomorphic only when equal. -/
def collapse : GraphicalCalculus (fun _ _ : Unit => Bool) (fun _ _ : Unit => Bool) where
  provable _ _ := ⟨fun _ _ => True, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩⟩
  isotopic _ _ := ⟨Eq, eq_equivalence⟩
  draw := id

/-- Terms provably equal only when equal, all diagrams isomorphic. -/
def blur : GraphicalCalculus (fun _ _ : Unit => Bool) (fun _ _ : Unit => Bool) where
  provable _ _ := ⟨Eq, eq_equivalence⟩
  isotopic _ _ := ⟨fun _ _ => True, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩⟩
  draw := id

/-- Terms and diagrams both up to equality, drawn identically. -/
def discrete : GraphicalCalculus (fun _ _ : Unit => Bool) (fun _ _ : Unit => Bool) where
  provable _ _ := ⟨Eq, eq_equivalence⟩
  isotopic _ _ := ⟨Eq, eq_equivalence⟩
  draw := id

/-- Identifying all terms but no diagrams is not sound. -/
theorem collapse_not_isSound : ¬ collapse.IsSound := by
  intro h
  have h' : true = false := @h () () true false trivial
  cases h'

/-- Identifying all diagrams but no terms is sound. -/
theorem blur_isSound : blur.IsSound := by
  intro A B t u _
  trivial

/-- Identifying all terms but no diagrams is complete. -/
theorem collapse_isComplete : collapse.IsComplete := by
  intro A B t u _
  trivial

/-- Identifying all diagrams but no terms is not complete. -/
theorem blur_not_isComplete : ¬ blur.IsComplete := by
  intro h
  have h' : true = false := @h () () true false trivial
  cases h'

/-- Coherence needs both halves; the discrete calculus is coherent. -/
theorem isCoherent_iff_examples :
    discrete.IsCoherent ∧ ¬ collapse.IsCoherent ∧ ¬ blur.IsCoherent :=
  ⟨⟨fun _ _ h => congrArg id h, fun _ _ h => h⟩, fun h => collapse_not_isSound h.1,
    fun h => blur_not_isComplete h.2⟩

end GraphicalCalculus

/-- The horizontal unit segment from `(0, 0)` to `(1, 0)`. -/
def unitSegmentPath : Path ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (0 : ℝ)) where
  toFun t := ((t : ℝ), 0)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The horizontal unit segment is progressive. -/
theorem unitSegmentPath_isProgressive : unitSegmentPath.IsProgressive := by
  refine ⟨zero_lt_one, fun s t hst => hst, ?_⟩
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ h
  exact Prod.ext h rfl

/-- The pausing reparametrisation `t ↦ min (2t) 1` of the unit interval. -/
noncomputable def pauseMap : unitInterval → unitInterval := fun t =>
  ⟨min (2 * (t : ℝ)) 1, le_min (by linarith [t.2.1]) zero_le_one, min_le_right _ _⟩

/-- The pausing map is continuous. -/
theorem pauseMap_continuous : Continuous pauseMap := by unfold pauseMap; fun_prop

/-- The pausing map fixes `0`. -/
theorem pauseMap_zero : pauseMap 0 = 0 := by ext; simp [pauseMap]

/-- The pausing map fixes `1`. -/
theorem pauseMap_one : pauseMap 1 = 1 := by ext; simp [pauseMap]

/-- The pausing map is monotone. -/
theorem pauseMap_monotone : Monotone pauseMap := fun s t hst => by
  show min (2 * (s : ℝ)) 1 ≤ min (2 * (t : ℝ)) 1
  have : (s : ℝ) ≤ t := hst
  exact min_le_min_right _ (by linarith)

/-- The horizontal unit segment traversed in the first half and then paused is progressive:
progressiveness belongs to the drawn wire, not to its parametrisation. -/
theorem unitSegmentPath_reparam_pause_isProgressive :
    (unitSegmentPath.reparam pauseMap pauseMap_continuous pauseMap_zero
      pauseMap_one).IsProgressive := by
  refine ⟨zero_lt_one, fun s t hst => pauseMap_monotone hst, ?_⟩
  refine unitSegmentPath_isProgressive.2.2.mono ?_
  rintro _ ⟨t, rfl⟩
  exact ⟨pauseMap t, rfl⟩

/-- A wire ending at or to the left of its start is not progressive. -/
theorem Path.not_isProgressive_of_le {x y : ℝ × ℝ} (γ : Path x y) (h : y.1 ≤ x.1) :
    ¬ γ.IsProgressive :=
  fun hγ => absurd h (not_le.mpr hγ.1)

/-- The vertical unit segment from `(0, 0)` to `(0, 1)`. -/
def verticalSegmentPath : Path ((0 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) where
  toFun t := (0, (t : ℝ))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The vertical unit segment is not progressive. It ends directly above its start, so it fails
the endpoint condition already; that the shape of the wire matters is `lPath_not_isProgressive`. -/
theorem verticalSegmentPath_not_isProgressive : ¬ verticalSegmentPath.IsProgressive := by
  rintro ⟨-, -, h⟩
  have := h ⟨0, rfl⟩ ⟨1, rfl⟩ rfl
  simp [verticalSegmentPath] at this

/-- An L-shaped wire: up from `(0, 0)` to `(0, 1)`, then right to `(1, 1)`. -/
noncomputable def lPath : Path ((0 : ℝ), (0 : ℝ)) ((1 : ℝ), (1 : ℝ)) where
  toFun t := (max 0 (2 * (t : ℝ) - 1), min (2 * (t : ℝ)) 1)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by norm_num

/-- The L-shaped wire is not progressive, although it ends to the right of its start and its
`x`-coordinate is monotone: its vertical leg meets the line `x = 0` in more than one point. -/
theorem lPath_not_isProgressive : ¬ lPath.IsProgressive := by
  rintro ⟨-, -, h⟩
  have := h ⟨0, rfl⟩ ⟨⟨1/2, by norm_num, by norm_num⟩, rfl⟩ (by simp [lPath])
  have := congrArg _root_.Prod.snd this
  norm_num [lPath] at this

namespace MonoidalSignature

/-- Boxes `true : 0 → 1` and `false : 2 → 3` over five object variables. -/
abbrev twoBoxSig : MonoidalSignature.{0} :=
  ⟨Fin 5, Bool, fun b => cond b (.of (0 : Fin 5)) (.of (2 : Fin 5)),
    fun b => cond b (.of (1 : Fin 5)) (.of (3 : Fin 5))⟩

/-- The box `true : 0 → 1`. -/
local notation "fBox" => Term.gen (S := twoBoxSig) true
/-- The box `false : 2 → 3`. -/
local notation "gBox" => Term.gen (S := twoBoxSig) false

/-- The object variable `n` of `twoBoxSig` as an object term. -/
abbrev twoBoxWire (n : Fin 5) : FreeMonoidalCategory twoBoxSig.Obj := .of n

/-- Selinger's `(id_1 ⊗ g) ∘ (f ⊗ id_2)`. -/
def bifLhs :
    twoBoxSig.Term ((twoBoxWire 0).tensor (twoBoxWire 2)) ((twoBoxWire 1).tensor (twoBoxWire 3)) :=
  .comp (.tensor fBox (.id (twoBoxWire 2))) (.tensor (.id (twoBoxWire 1)) gBox)

/-- Selinger's `(f ⊗ id_3) ∘ (id_0 ⊗ g)`. -/
def bifRhs :
    twoBoxSig.Term ((twoBoxWire 0).tensor (twoBoxWire 2)) ((twoBoxWire 1).tensor (twoBoxWire 3)) :=
  .comp (.tensor (.id (twoBoxWire 0)) gBox) (.tensor fBox (.id (twoBoxWire 3)))

/-- Selinger's bifunctoriality: `(id ⊗ g) ∘ (f ⊗ id)` and `(f ⊗ id) ∘ (id ⊗ g)` are isotopic. -/
theorem twoBoxSig_bifunctoriality :
    ((graphicalCalculus twoBoxSig).isotopic _ _).r bifLhs.draw bifRhs.draw :=
  Relation.EqvGen.rel _ _ (Interchange.swap (S := twoBoxSig) [] [] [] true false .nil .nil)

/-- `f` then `g`, with the wire `4` running between them. -/
def wireLhs :
    twoBoxSig.Term (((twoBoxWire 0).tensor (twoBoxWire 4)).tensor (twoBoxWire 2))
      (((twoBoxWire 1).tensor (twoBoxWire 4)).tensor (twoBoxWire 3)) :=
  .comp (.tensor (.tensor fBox (.id (twoBoxWire 4))) (.id (twoBoxWire 2)))
    (.tensor (.id (.tensor (twoBoxWire 1) (twoBoxWire 4))) gBox)

/-- `g` then `f`, with the wire `4` running between them. -/
def wireRhs :
    twoBoxSig.Term (((twoBoxWire 0).tensor (twoBoxWire 4)).tensor (twoBoxWire 2))
      (((twoBoxWire 1).tensor (twoBoxWire 4)).tensor (twoBoxWire 3)) :=
  .comp (.tensor (.id (.tensor (twoBoxWire 0) (twoBoxWire 4))) gBox)
    (.tensor (.tensor fBox (.id (twoBoxWire 4))) (.id (twoBoxWire 3)))

/-- Boxes on wires `0` and `2` commute across the wire `4` between them. -/
theorem twoBoxSig_interchange_across_wire :
    ((graphicalCalculus twoBoxSig).isotopic _ _).r wireLhs.draw wireRhs.draw :=
  Relation.EqvGen.rel _ _ (Interchange.swap (S := twoBoxSig)
    [] [(4 : Fin 5)] [] true false .nil .nil)

/-- One scalar box `h : I → I` over one object variable. -/
abbrev scalarSig : MonoidalSignature.{0} := ⟨Unit, Unit, fun _ => .unit, fun _ => .unit⟩

/-- The object variable of `scalarSig` as an object term. -/
abbrev scalarWire : FreeMonoidalCategory scalarSig.Obj := .of ()

/-- The scalar box `h`. -/
local notation "hBox" => Term.gen (S := scalarSig) ()

/-- `ρ_A ∘ (id_A ⊗ h) ∘ ρ_A⁻¹`: the scalar above the wire `A`. -/
def scalarAbove : scalarSig.Term scalarWire scalarWire :=
  .comp (.ρ_inv scalarWire) (.comp (.tensor (.id scalarWire) hBox) (.ρ_hom scalarWire))

/-- `λ_A ∘ (h ⊗ id_A) ∘ λ_A⁻¹`: the scalar below the wire `A`. -/
def scalarBelow : scalarSig.Term scalarWire scalarWire :=
  .comp (.l_inv scalarWire) (.comp (.tensor hBox (.id scalarWire)) (.l_hom scalarWire))

/-- The wires below the last layer of a diagram. -/
def lastBelow {S : MonoidalSignature.{u}} {x y : S.Boundary} :
    Quiver.Path x y → Option (List S.Obj)
  | .nil => none
  | .cons _ l => some (Layer.below l)

private theorem eq_of_eqvGen_interchange {S : MonoidalSignature.{u}} {x y : S.Boundary}
    {p q : Quiver.Path x y} (h : Relation.EqvGen Interchange p q) :
    (p.length ≤ 1 → p = q) ∧ (q.length ≤ 1 → p = q) := by
  induction h with
  | rel _ _ h =>
    cases h
    constructor <;> intro hl <;>
      simp only [layer, Quiver.Path.length_comp, Quiver.Path.length_toPath] at hl <;> omega
  | refl => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | symm _ _ _ ih => exact ⟨fun h => (ih.2 h).symm, fun h => (ih.1 h).symm⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain rfl := ih₁.1 h
      exact ih₂.1 h
    · obtain rfl := ih₂.2 h
      exact ih₁.2 h

/-- A scalar above the wire `A` is not isotopic to the scalar below it: `ρ_A ∘ (id_A ⊗ h) ∘ ρ_A⁻¹`
and `λ_A ∘ (h ⊗ id_A) ∘ λ_A⁻¹` have non-isotopic diagrams (moving `h` would cross the wire). -/
theorem scalarSig_slide_not_isotopic :
    ¬ ((graphicalCalculus scalarSig).isotopic _ _).r scalarAbove.draw scalarBelow.draw := by
  intro h
  have e := (eq_of_eqvGen_interchange h).1 (Nat.le_of_eq rfl)
  have e' := congrArg lastBelow e
  have h₁ : lastBelow scalarAbove.draw = some [()] := rfl
  have h₂ : lastBelow scalarBelow.draw = some [] := rfl
  rw [h₁, h₂] at e'
  cases e'

/-- The associator followed by its inverse equals the identity by the monoidal axioms. -/
theorem Term.monoidalEq_α_hom_α_inv (S : MonoidalSignature.{u})
    (A B C : FreeMonoidalCategory S.Obj) :
    Term.MonoidalEq (.comp (.α_hom A B C) (.α_inv A B C)) (.id _) := by
  intro D _ _ i
  exact (α_ _ _ _).hom_inv_id

/-- Two endomorphism variables `true, false` of one object variable. -/
def boolEndoSig : MonoidalSignature.{0} := ⟨Unit, Bool, fun _ => .of (), fun _ => .of ()⟩

/-- `true ↦ const true`, `false ↦ id`, on `Bool` in `Type`. -/
def boolEndoInterp : boolEndoSig.Interpretation Type :=
  ⟨fun _ => Bool, fun b => TypeCat.ofHom fun x => (b : Bool) || x⟩

/-- Distinct morphism variables are not equal by the monoidal axioms. -/
theorem boolEndoSig_not_monoidalEq :
    ¬ Term.MonoidalEq (S := boolEndoSig) (.gen true) (.gen false) := by
  intro h
  have h' : (true || false) = (false || false) := types_congr_hom (h Type boolEndoInterp) false
  simp at h'

end MonoidalSignature

namespace CategoricalSignature

/-- The morphism variables `g : A → B` and `f : B → A` of Selinger's term `f ∘ (g ∘ id_A)`. -/
inductive CompBox : Type
  | g | f

/-- Selinger's §2 signature: `Σ₀ = {A, B}` (`A = false`, `B = true`),
`Σ₁ = {g : A → B, f : B → A}`. -/
abbrev compSig : CategoricalSignature.{0} :=
  ⟨Bool, CompBox, fun b => match b with | .g => false | .f => true,
    fun b => match b with | .g => true | .f => false⟩

/-- The two object variables of `compSig` are distinct. -/
theorem compSig_obj_ne : (false : compSig.Obj) ≠ true := Bool.false_ne_true

/-- The wire labelled `A` over `compSig`. -/
def compWireA : compSig.Wire := ⟨false⟩

/-- The wire labelled `B` over `compSig`. -/
def compWireB : compSig.Wire := ⟨true⟩

/-- The wires `A` and `B` are distinct. -/
theorem compWireA_ne_compWireB : compWireA ≠ compWireB := fun h =>
  Bool.false_ne_true (congrArg Wire.obj h)

/-- `g` is an arrow `A ⟶ B` of the quiver of `compSig`. -/
def compArrowG : compWireA ⟶ compWireB := ⟨CompBox.g, rfl, rfl⟩

/-- There is no morphism variable `A → A` in `compSig`. -/
theorem compSig_isEmpty_hom_AA : IsEmpty (compWireA ⟶ compWireA) := ⟨fun e => by
  obtain ⟨b, h₁, h₂⟩ := e
  cases b <;> simp [compSig, compWireA] at h₁ h₂⟩

/-- The morphism variable `g : A → B` as a term. All arguments are explicit so that the indices
`compSig.dom .g = false` and `compSig.cod .g = true` are checked on closed terms. -/
def genG : compSig.Term false true := @Term.gen compSig CompBox.g

/-- The morphism variable `f : B → A` as a term. -/
def genF : compSig.Term true false := @Term.gen compSig CompBox.f

/-- Selinger's term `f ∘ (g ∘ id_A) : A → A` (`comp t u` is `u ∘ t`). -/
def compTerm : compSig.Term false false :=
  @Term.comp compSig false true false
    (@Term.comp compSig false false true (@Term.id compSig false) genG) genF

/-- The right-hand side of the unit axiom, `f ∘ g : A → A`. -/
def compTermShort : compSig.Term false false := @Term.comp compSig false true false genG genF

/-- The diagram of `f ∘ (g ∘ id_A)` has two boxes. -/
theorem compTerm_draw_length : compTerm.draw.length = 2 := by
  rfl

/-- The calculus of categories over Selinger's §2 signature. -/
def compCalculus :
    GraphicalCalculus compSig.Term
      (fun A B : compSig.Obj => Quiver.Path (⟨A⟩ : compSig.Wire) ⟨B⟩) :=
  compSig.graphicalCalculus

/-- Theorem 2.1, soundness half, in the §2 calculus. -/
theorem compCalculus_isSound : compCalculus.IsSound := graphicalCalculus_isSound compSig

/-- The unit axiom `f ∘ (g ∘ id_A) = f ∘ g` is drawn soundly (Theorem 2.1 on Selinger's own
term): both sides are the same two-box path. -/
theorem compTerm_draw_eq : compTerm.draw = compTermShort.draw := by
  exact graphicalCalculus_isSound compSig compTerm compTermShort
    (Term.Derivable.comp (Term.Derivable.id_comp genG) (Term.Derivable.refl genF))

end CategoricalSignature

namespace MonoidalSignature

/-- The boxes `m : A ⊗ A → A` (Table 2's `f : A₁ ⊗ A₂ → B₁`) and `u : I → A`. -/
inductive MulBox : Type
  | m | u

/-- The signature of a monoid: `Σ₀ = {A, B}` (`A = false`, `B = true`), `m : A ⊗ A → A`,
`u : I → A`; `B` labels the spectator wires. -/
abbrev mulSig : MonoidalSignature.{0} :=
  ⟨Bool, MulBox, fun b => match b with | .m => (of false).tensor (of false) | .u => unit,
    fun b => match b with | .m => of false | .u => of false⟩

/-- The boundary `A, A`: the two input wires of `m`. -/
def mulBoundaryAA : mulSig.Boundary := ⟨[false, false]⟩

/-- The boundary `A, A` is the word of `dom m`. -/
theorem mulBoundaryAA_word : mulBoundaryAA.word = (mulSig.dom .m).toList := rfl

/-- The boundary `A, A` has two wires, of the same label. -/
theorem mulBoundaryAA_length : mulBoundaryAA.word.length = 2 := rfl

/-- The boundary `B, A, A, B`: the inputs of `m` flanked by a `B` wire on each side. -/
def mulBoundaryBAAB : mulSig.Boundary := ⟨[true, false, false, true]⟩

/-- The boundary `B, A, B`: the output of `m` flanked by a `B` wire on each side. -/
def mulBoundaryBAB : mulSig.Boundary := ⟨[true, false, true]⟩

/-- The layer `id_B ⊗ m ⊗ id_B : B ⊗ (A ⊗ A) ⊗ B → B ⊗ A ⊗ B`: one box flanked by identity wires. -/
def mulLayer : mulSig.Layer mulBoundaryBAAB mulBoundaryBAB :=
  ⟨[true], MulBox.m, [true], rfl, rfl⟩

/-- The box of `mulLayer` is `m`, with one wire below and one above. -/
theorem mulLayer_box : mulLayer.box = .m ∧ mulLayer.below = [true] ∧ mulLayer.above = [true] :=
  ⟨rfl, rfl, rfl⟩

/-- The one-layer diagram of `mulLayer` has one box. -/
theorem mulLayer_toPath_length :
    (Quiver.Hom.toPath (V := mulSig.Boundary) mulLayer).length = 1 := rfl

/-- The calculus of monoidal categories over the monoid signature. -/
def mulCalculus : GraphicalCalculus mulSig.Term mulSig.Diagram := graphicalCalculus mulSig

/-- The box `m` is drawn as one layer. -/
theorem mulCalculus_draw_gen_length : (mulCalculus.draw (Term.gen MulBox.m)).length = 1 := rfl

/-- The box `m` is drawn as a layer with no wires below or above it. -/
theorem mulCalculus_draw_gen_below : lastBelow (mulCalculus.draw (Term.gen MulBox.m)) = some [] :=
  rfl

end MonoidalSignature

namespace CategoricalSignature

/-- The quiver of a signature with finitely many morphism variables and decidable equality of
object variables has finite hom types (a subtype of the morphism variables). -/
instance fintypeWireHom (S : CategoricalSignature.{u}) [Fintype S.Hom] [DecidableEq S.Obj]
    (A B : S.Wire) : Fintype (A ⟶ B) :=
  Subtype.fintype _

/-- Over the one-arrow signature `f : false → true` the quiver has exactly one arrow
`⟨false⟩ ⟶ ⟨true⟩`, none `⟨true⟩ ⟶ ⟨false⟩` and none `⟨false⟩ ⟶ ⟨false⟩`: `f : A → B` exactly
when `dom f = A` and `cod f = B`. Catches a quiver that forgets the orientation of the morphism
variables (or their codomain); a signature of loops only cannot tell them apart.
Catalogue: qt-def-simple-categorical-signature. -/
theorem arrowBoolSigAbbrev_card_hom :
    Fintype.card ((⟨false⟩ : arrowBoolSigAbbrev.Wire) ⟶ ⟨true⟩) = 1 ∧
      Fintype.card ((⟨true⟩ : arrowBoolSigAbbrev.Wire) ⟶ ⟨false⟩) = 0 ∧
      Fintype.card ((⟨false⟩ : arrowBoolSigAbbrev.Wire) ⟶ ⟨false⟩) = 0 := by
  decide

end CategoricalSignature

/-- `Mon(Σ₀)` is Mathlib's `FreeMonoidalCategory Σ₀`: the free `(⊗, I)`-algebra on `Σ₀`, i.e. every
map `Σ₀ → A` into a set with a constant `e` and a binary operation `m` extends uniquely to a map
sending `I` to `e` and `⊗` to `m`. Catalogue:
qt-con-free-i-algebra-of-object-terms-on-a-set-of-object-variables. -/
theorem freeMonoidalCategory_agreement {X : Type u} {A : Type*} (x : X → A) (e : A)
    (m : A → A → A) :
    ∃! g : FreeMonoidalCategory X → A,
      (∀ a, g (of a) = x a) ∧ g unit = e ∧ ∀ P Q, g (P.tensor Q) = m (g P) (g Q) := by
  refine ⟨fun P => FreeMonoidalCategory.rec (motive := fun _ => A) x e (fun _ _ a b => m a b) P,
    ⟨fun _ => rfl, rfl, fun _ _ => rfl⟩, ?_⟩
  rintro g ⟨hof, hunit, htensor⟩
  funext P
  induction P with
  | of a => exact hof a
  | unit => exact hunit
  | tensor P Q ihP ihQ => rw [htensor, ihP, ihQ]

/-- A `MonoidalSignature` is exactly Selinger's data: sets `Σ₀`, `Σ₁` and functions
`dom, cod : Σ₁ → Mon(Σ₀)`; and simple signatures embed as the monoidal signatures whose domains
and codomains are object variables. Catalogue: qt-def-tensor-scheme. -/
theorem monoidalSignature_agreement :
    (∃ e : MonoidalSignature.{u} ≃ Σ (Obj Hom : Type u),
        (Hom → FreeMonoidalCategory Obj) × (Hom → FreeMonoidalCategory Obj),
      ∀ S, e S = ⟨S.Obj, S.Hom, S.dom, S.cod⟩) ∧
    Function.Injective fun S : CategoricalSignature.{u} =>
      (⟨S.Obj, S.Hom, of ∘ S.dom, of ∘ S.cod⟩ : MonoidalSignature.{u}) := by
  refine ⟨⟨⟨fun S => ⟨S.Obj, S.Hom, S.dom, S.cod⟩, fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩,
    fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩, ?_⟩
  rintro ⟨O, H, d, c⟩ ⟨O', H', d', c'⟩ h
  injection h with hO hH hd hc
  subst hO hH
  have hd' := eq_of_heq hd
  have hc' := eq_of_heq hc
  have e₁ : d = d' := funext fun f => by
    have h := congrFun hd' f
    injection h
  have e₂ : c = c' := funext fun f => by
    have h := congrFun hc' f
    injection h
  subst e₁ e₂
  rfl

/-- An `Interpretation` of `S` in `C` is exactly Selinger's data: an object function `i₀` and, for
each morphism variable `f`, a morphism `î₀(dom f) → î₀(cod f)`; here `î₀ = projectObj i₀` extends
`i₀`, satisfies `î₀(A ⊗ B) = î₀ A ⊗ î₀ B` and `î₀ I = I`, and is the unique such extension.
Catalogue: qt-def-interpretation-of-a-monoidal-signature-in-a-monoidal-categor. -/
theorem interpretation_agreement (S : MonoidalSignature.{u}) (C : Type*) [Category C]
    [MonoidalCategory C] :
    (∃ e : S.Interpretation C ≃ Σ i₀ : S.Obj → C,
        ∀ f : S.Hom, projectObj i₀ (S.dom f) ⟶ projectObj i₀ (S.cod f),
      ∀ i, e i = ⟨i.obj, i.hom⟩) ∧
    ∀ i : S.Interpretation C, ((∀ x, projectObj i.obj (of x) = i.obj x) ∧
      projectObj i.obj unit = 𝟙_ C ∧
      ∀ A B, projectObj i.obj (A.tensor B) = projectObj i.obj A ⊗ projectObj i.obj B) ∧
      ∀ g : FreeMonoidalCategory S.Obj → C, (∀ x, g (of x) = i.obj x) → g unit = 𝟙_ C →
        (∀ A B, g (A.tensor B) = g A ⊗ g B) → g = projectObj i.obj := by
  refine ⟨⟨⟨fun i => ⟨i.obj, i.hom⟩, fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩,
    fun _ => rfl⟩, fun i => ⟨⟨fun _ => rfl, rfl, fun _ _ => rfl⟩, ?_⟩⟩
  intro g hof hunit htensor
  funext A
  induction A with
  | of x => exact hof x
  | unit => exact hunit
  | tensor A B ihA ihB => rw [htensor, ihA, ihB]; rfl

/-- A family of morphisms `app X : F X → G X` is (the component family of) a `NatTrans F G`
exactly when every naturality square `G f ∘ app X = app Y ∘ F f` commutes.
Catalogue: qt-def-natural-transformation. -/
theorem natTrans_agreement {C D : Type*} [Category C] [Category D] (F G : C ⥤ D)
    (app : ∀ X, F.obj X ⟶ G.obj X) :
    (∃ α : NatTrans F G, α.app = app) ↔
      ∀ ⦃X Y : C⦄ (f : X ⟶ Y), F.map f ≫ app Y = app X ≫ G.map f := by
  constructor
  · rintro ⟨α, rfl⟩
    exact α.naturality
  · intro h
    exact ⟨⟨app, h⟩, rfl⟩

namespace SoundnessSanity

section Categories

open CategoricalSignature

/-- Helper, at `compSig` only: the term of an arrow of the quiver of `compSig`: its morphism
variable, at the ends of the arrow. -/
def compTermOfArrow {X Y : compSig.Wire} (e : X ⟶ Y) : compSig.Term X.obj Y.obj :=
  cast (congrArg₂ compSig.Term e.2.1 e.2.2) (Term.gen (S := compSig) e.1)

/-- Helper, at `compSig` only: the left-nested composite of the boxes of a diagram. -/
def compTermOfPath {X : compSig.Wire} :
    {Y : compSig.Wire} → Quiver.Path X Y → compSig.Term X.obj Y.obj
  | _, .nil => Term.id _
  | _, .cons p e => (compTermOfPath p).comp (compTermOfArrow e)

/-- Helper, at `compSig` only: every term is derivably equal to the left-nested composite of the
boxes of its diagram. -/
lemma compSig_derivable_compTermOfPath_draw {A B : compSig.Obj} (t : compSig.Term A B) :
    t.Derivable (compTermOfPath t.draw) := by
  have hcomp : ∀ {X Y Z : compSig.Wire} (p : Quiver.Path X Y) (q : Quiver.Path Y Z),
      (compTermOfPath (p.comp q)).Derivable ((compTermOfPath p).comp (compTermOfPath q)) := by
    intro X Y Z p q
    induction q with
    | nil => exact (Term.Derivable.comp_id _).symm
    | cons q e ih =>
      exact (Term.Derivable.comp ih (Term.Derivable.refl _)).trans (Term.Derivable.assoc _ _ _)
  induction t with
  | gen b => exact (Term.Derivable.id_comp _).symm
  | id A => exact Term.Derivable.refl _
  | comp t u iht ihu => exact (Term.Derivable.comp iht ihu).trans (hcomp _ _).symm

/-- In the free category on Selinger's §2 signature `compSig` (`g : A → B`, `f : B → A`) a term
`X → Y` with `n` boxes exists exactly when the parity of `n` fits (`n` is even iff `X = Y`), so
the two object variables stay distinct in the calculus, and two such terms are derivably equal
exactly when they have the same number of boxes, which tests `CategoricalSignature` through
`Term`, `Term.Derivable` and `Term.draw`. -/
theorem compSig_hom_classification (X Y : compSig.Obj) :
    (∀ n : ℕ, (∃ t : compSig.Term X Y, t.draw.length = n) ↔ (Even n ↔ X = Y)) ∧
      ∀ t u : compSig.Term X Y, t.Derivable u ↔ t.draw.length = u.draw.length := by
  have parity : ∀ {A B : compSig.Obj} (t : compSig.Term A B), Even t.draw.length ↔ A = B := by
    intro A B t
    induction t with
    | gen b => cases b <;> decide
    | id A => exact ⟨fun _ => rfl, fun _ => ⟨0, rfl⟩⟩
    | @comp A B C t u iht ihu =>
      have h : (t.comp u).draw.length = t.draw.length + u.draw.length :=
        Quiver.Path.length_comp _ _
      rw [h, Nat.even_add, iht, ihu]
      cases A <;> cases B <;> cases C <;> decide
  have exists_term : ∀ (n : ℕ) (A B : compSig.Obj), (Even n ↔ A = B) →
      ∃ t : compSig.Term A B, t.draw.length = n := by
    intro n
    induction n with
    | zero =>
      intro A B h
      obtain rfl : A = B := h.mp ⟨0, rfl⟩
      exact ⟨CategoricalSignature.Term.id A, rfl⟩
    | succ n ih =>
      intro A B h
      have h' : Even n ↔ A = !B := by
        rw [Nat.even_add_one] at h
        rw [← not_iff_not, h]
        cases A <;> cases B <;> decide
      obtain ⟨t, ht⟩ := ih A (!B) h'
      cases B with
      | false =>
        exact ⟨t.comp (CategoricalSignature.Term.gen (S := compSig) CompBox.f),
          congrArg Nat.succ ht⟩
      | true =>
        exact ⟨t.comp (CategoricalSignature.Term.gen (S := compSig) CompBox.g),
          congrArg Nat.succ ht⟩
  have path_eq : ∀ {V W : compSig.Wire} (p q : Quiver.Path V W), p.length = q.length → p = q := by
    intro V W p
    induction p with
    | nil =>
      intro q h
      exact (Quiver.Path.eq_nil_of_length_zero q h.symm).symm
    | @cons W₁ W p e ih =>
      intro q h
      cases q with
      | nil => exact absurd h (Nat.succ_ne_zero _)
      | @cons W₂ _ q e' =>
        obtain ⟨W₁⟩ := W₁
        obtain ⟨W₂⟩ := W₂
        obtain ⟨b, h₁, h₂⟩ := e
        obtain ⟨b', h₁', h₂'⟩ := e'
        have hb : b = b' := by
          have hc : compSig.cod b = compSig.cod b' := h₂.trans h₂'.symm
          cases b <;> cases b' <;> first | rfl | cases hc
        subst hb
        have hW : W₁ = W₂ := h₁.symm.trans h₁'
        subst hW
        rw [ih q (Nat.succ.inj h)]
  refine ⟨fun n => ⟨?_, exists_term n X Y⟩,
    fun t u => ⟨fun h => congrArg Quiver.Path.length ?_, fun h => ?_⟩⟩
  · rintro ⟨t, rfl⟩
    exact parity t
  · induction h with
    | refl t => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih ih' => exact ih.trans ih'
    | comp _ _ ih ih' => exact congrArg₂ Quiver.Path.comp ih ih'
    | id_comp t => exact Quiver.Path.nil_comp _
    | comp_id t => rfl
    | assoc t u r => exact Quiver.Path.comp_assoc _ _ _
  · have nf : ∀ r : compSig.Term X Y, r.Derivable (compTermOfPath r.draw) :=
      fun r => compSig_derivable_compTermOfPath_draw r
    have ht := nf t
    rw [path_eq t.draw u.draw h] at ht
    exact ht.trans (nf u).symm

end Categories

section ToList

/-- The right-nested object term of a word of wires. -/
def ofWord {X : Type u} : List X → FreeMonoidalCategory X
  | [] => unit
  | x :: l => (of x).tensor (ofWord l)

/-- The object term of a concatenation is the tensor of the object terms, up to rebracketing. -/
def ofWordAppendIso {X : Type u} : (l l' : List X) → (ofWord (l ++ l') ≅ ofWord l ⊗ ofWord l')
  | [], _ => (λ_ _).symm
  | x :: l, l' => whiskerLeftIso (of x) (ofWordAppendIso l l') ≪≫ (α_ _ _ _).symm

/-- Two object terms have the same word of wires exactly when they are isomorphic in Mathlib's
free monoidal category, and every word occurs, so that `FreeMonoidalCategory.toList` identifies
the isomorphism classes of object terms with the words over `X`. -/
theorem toList_eq_iff_nonempty_iso {X : Type u} :
    (∀ A B : FreeMonoidalCategory X, A.toList = B.toList ↔ Nonempty (A ≅ B)) ∧
      Function.Surjective (FreeMonoidalCategory.toList : FreeMonoidalCategory X → List X) := by
  have hword : ∀ l : List X, (ofWord l).toList = l := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => exact congrArg (x :: ·) ih
  have hiso : ∀ A : FreeMonoidalCategory X, Nonempty (A ≅ ofWord A.toList) := by
    intro A
    induction A with
    | of x => exact ⟨(ρ_ _).symm⟩
    | unit => exact ⟨Iso.refl _⟩
    | tensor A B ihA ihB =>
      obtain ⟨eA⟩ := ihA
      obtain ⟨eB⟩ := ihB
      exact ⟨(eA ⊗ᵢ eB) ≪≫ (ofWordAppendIso A.toList B.toList).symm⟩
  have hhom : ∀ {A B : FreeMonoidalCategory X}, FreeMonoidalCategory.Hom A B →
      A.toList = B.toList := by
    intro A B f
    induction f with
    | id => rfl
    | α_hom => exact List.append_assoc _ _ _
    | α_inv => exact (List.append_assoc _ _ _).symm
    | l_hom => rfl
    | l_inv => rfl
    | ρ_hom => exact List.append_nil _
    | ρ_inv => exact (List.append_nil _).symm
    | comp _ _ ih ih' => exact ih.trans ih'
    | whiskerLeft _ _ ih => exact congrArg (_ ++ ·) ih
    | whiskerRight _ _ ih => exact congrArg (· ++ _) ih
    | tensor _ _ ih ih' => exact congrArg₂ (· ++ ·) ih ih'
  refine ⟨fun A B => ⟨fun h => ?_, fun ⟨e⟩ => ?_⟩, fun l => ⟨ofWord l, hword l⟩⟩
  · obtain ⟨eA⟩ := hiso A
    obtain ⟨eB⟩ := hiso B
    exact ⟨eA ≪≫ eqToIso (congrArg ofWord h) ≪≫ eB.symm⟩
  · obtain ⟨f⟩ := e.hom
    exact hhom f

end ToList

section Monoidal

open MonoidalSignature

variable {S : MonoidalSignature.{u}}

/-- The interchange move, for any four layers that have the fields of `Interchange.swap`. -/
lemma rel_of_layers {x y b₀ b₁ b₁' b₂ : S.Boundary}
    (a : Quiver.Path x b₀) (c : Quiver.Path b₂ y)
    (l₁ : b₀ ⟶ b₁) (l₂ : b₁ ⟶ b₂) (l₂' : b₀ ⟶ b₁') (l₁' : b₁' ⟶ b₂) (p m q : List S.Obj)
    (h₁ : p = Layer.below l₁) (h₁a : m ++ (S.dom (Layer.box l₂)).toList ++ q = Layer.above l₁)
    (h₂ : p ++ (S.cod (Layer.box l₁)).toList ++ m = Layer.below l₂) (h₂a : q = Layer.above l₂)
    (h₃ : p ++ (S.dom (Layer.box l₁)).toList ++ m = Layer.below l₂')
    (h₃b : Layer.box l₂ = Layer.box l₂') (h₃a : q = Layer.above l₂')
    (h₄ : p = Layer.below l₁') (h₄b : Layer.box l₁ = Layer.box l₁')
    (h₄a : m ++ (S.cod (Layer.box l₂)).toList ++ q = Layer.above l₁') :
    Interchange (a.comp ((l₁.toPath.comp l₂.toPath).comp c))
      (a.comp ((l₂'.toPath.comp l₁'.toPath).comp c)) := by
  obtain ⟨w₀⟩ := b₀
  obtain ⟨w₁⟩ := b₁
  obtain ⟨w₁'⟩ := b₁'
  obtain ⟨w₂⟩ := b₂
  obtain ⟨p₁, f, a₁, s₁, t₁⟩ := l₁
  obtain ⟨p₂, g, a₂, s₂, t₂⟩ := l₂
  obtain ⟨p₃, g', a₃, s₃, t₃⟩ := l₂'
  obtain ⟨p₄, f', a₄, s₄, t₄⟩ := l₁'
  dsimp only at h₁ h₁a h₂ h₂a h₃ h₃b h₃a h₄ h₄b h₄a s₁ t₁ s₂ t₂ s₃ t₃ s₄ t₄
  subst h₁ h₁a h₂ h₂a h₃ h₃b h₃a h₄ h₄b h₄a
  subst s₃ s₂ t₃ t₂
  exact Interchange.swap p m q f g a c

/-- Interchange moves may be made after any diagram. -/
lemma interchange_comp_left {x y z : S.Boundary} (e : Quiver.Path x y) {p q : Quiver.Path y z}
    (h : Interchange p q) : Interchange (e.comp p) (e.comp q) := by
  cases h with
  | swap p m q f g a c =>
    simpa only [Quiver.Path.comp_assoc] using Interchange.swap p m q f g (e.comp a) c

/-- Interchange moves may be made before any diagram. -/
lemma interchange_comp_right {x y z : S.Boundary} {p q : Quiver.Path x y}
    (h : Interchange p q) (e : Quiver.Path y z) : Interchange (p.comp e) (q.comp e) := by
  cases h with
  | swap p m q f g a c =>
    simpa only [Quiver.Path.comp_assoc] using Interchange.swap p m q f g a (c.comp e)

/-- The interchange law for whiskered diagrams, up to interchange moves: a diagram on the lower
wires slides past a diagram on the upper wires, one box past one box at a time. -/
lemma exchange_of_swap {x y x' y' : S.Boundary} (a : Quiver.Path x y) (b : Quiver.Path x' y') :
    Relation.EqvGen Interchange
      (((whiskerRightLayer x'.word).mapPath a).comp ((whiskerLeftLayer y.word).mapPath b))
      (((whiskerLeftLayer x.word).mapPath b).comp ((whiskerRightLayer y'.word).mapPath a)) := by
  have hl' : ∀ {x y z : S.Boundary} (e : Quiver.Path x y) {p q : Quiver.Path y z},
      Relation.EqvGen Interchange p q → Relation.EqvGen Interchange (e.comp p) (e.comp q) := by
    intro x y z e p q h
    induction h with
    | rel _ _ h => exact .rel _ _ (interchange_comp_left e h)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  have hr' : ∀ {x y z : S.Boundary} {p q : Quiver.Path x y},
      Relation.EqvGen Interchange p q → ∀ e : Quiver.Path y z,
        Relation.EqvGen Interchange (p.comp e) (q.comp e) := by
    intro x y z p q h e
    induction h with
    | rel _ _ h => exact .rel _ _ (interchange_comp_right h e)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  have hlayer : ∀ {x y : S.Boundary} (l : x ⟶ y) {x' y' : S.Boundary} (b : Quiver.Path x' y'),
      Relation.EqvGen Interchange
        ((Quiver.Hom.toPath ((whiskerRightLayer x'.word).map l)).comp
          ((whiskerLeftLayer y.word).mapPath b))
        (((whiskerLeftLayer x.word).mapPath b).comp
          (Quiver.Hom.toPath ((whiskerRightLayer y'.word).map l))) := by
    intro x y l x' y' b
    induction b with
    | nil => exact .refl _
    | @cons z' y' b e ih =>
      have h₁ := hr' ih (Quiver.Hom.toPath ((whiskerLeftLayer y.word).map e))
      have h₂ : Interchange
          (((whiskerLeftLayer x.word).mapPath b).comp
            (((Quiver.Hom.toPath ((whiskerRightLayer z'.word).map l)).comp
              (Quiver.Hom.toPath ((whiskerLeftLayer y.word).map e))).comp .nil))
          (((whiskerLeftLayer x.word).mapPath b).comp
            (((Quiver.Hom.toPath ((whiskerLeftLayer x.word).map e)).comp
              (Quiver.Hom.toPath ((whiskerRightLayer y'.word).map l))).comp .nil)) :=
        rel_of_layers _ _ _ _ _ _ (Layer.below l) (Layer.above l ++ Layer.below e)
          (Layer.above e) rfl
          (by simp only [whiskerRightLayer, whiskerLeftLayer, Layer.src e, List.append_assoc])
          (by simp only [whiskerRightLayer, whiskerLeftLayer, Layer.tgt l, List.append_assoc])
          rfl
          (by simp only [whiskerRightLayer, whiskerLeftLayer, Layer.src l, List.append_assoc])
          rfl rfl rfl rfl
          (by simp only [whiskerRightLayer, whiskerLeftLayer, Layer.tgt e, List.append_assoc])
      exact .trans _ _ _ h₁ (.rel _ _ h₂)
  induction a with
  | nil =>
    have e : Quiver.Path.comp ((whiskerRightLayer x'.word).mapPath (Quiver.Path.nil (a := x)))
        ((whiskerLeftLayer x.word).mapPath b) = (whiskerLeftLayer x.word).mapPath b :=
      Quiver.Path.nil_comp _
    rw [e]
    exact .refl _
  | @cons z y a l ih =>
    have h₁ := hl' ((whiskerRightLayer x'.word).mapPath a) (hlayer l b)
    have h₂ := hr' ih (Quiver.Hom.toPath ((whiskerRightLayer y'.word).map l))
    have e : Quiver.Path.comp ((whiskerRightLayer x'.word).mapPath (a.cons l))
        ((whiskerLeftLayer y.word).mapPath b) =
        ((whiskerRightLayer x'.word).mapPath a).comp
          ((Quiver.Hom.toPath ((whiskerRightLayer x'.word).map l)).comp
            ((whiskerLeftLayer y.word).mapPath b)) :=
      Quiver.Path.comp_assoc _ (Quiver.Hom.toPath ((whiskerRightLayer x'.word).map l)) _
    rw [e]
    exact .trans _ _ _ h₁ h₂

/-- The interchange law for whiskered diagrams: a diagram `a` on the lower wires followed by a
diagram `b` on the upper wires is isotopic to `b` followed by `a`, which tests `whiskerLeftLayer`
and `whiskerRightLayer` against `Interchange` on diagrams of any length (Selinger's
bifunctoriality beyond single boxes). -/
theorem whisker_exchange_isotopic {S : MonoidalSignature.{u}} {x y x' y' : S.Boundary}
    (a : Quiver.Path x y) (b : Quiver.Path x' y') :
    Relation.EqvGen MonoidalSignature.Interchange
      (((MonoidalSignature.whiskerRightLayer x'.word).mapPath a).comp
        ((MonoidalSignature.whiskerLeftLayer y.word).mapPath b))
      (((MonoidalSignature.whiskerLeftLayer x.word).mapPath b).comp
        ((MonoidalSignature.whiskerRightLayer y'.word).mapPath a)) :=
  exchange_of_swap a b

/-- The one-box diagram `true : 0 → 1` of `twoBoxSig`, with no wire beside the box. -/
def twoBoxLayerF : (⟨[(0 : Fin 5)]⟩ : twoBoxSig.Boundary) ⟶ ⟨[(1 : Fin 5)]⟩ :=
  ⟨[], true, [], rfl, rfl⟩

/-- The one-box diagram `false : 2 → 3` of `twoBoxSig`, with no wire beside the box. -/
def twoBoxLayerG : (⟨[(2 : Fin 5)]⟩ : twoBoxSig.Boundary) ⟶ ⟨[(3 : Fin 5)]⟩ :=
  ⟨[], false, [], rfl, rfl⟩

/-- The interchange law for whiskered diagrams at one named pair: over `twoBoxSig`, the box
`true : 0 → 1` whiskered by the wire `2` above it, then the box `false : 2 → 3` whiskered by the
wire `1` below it, is one interchange move away from the box `false` whiskered by the wire `0`
below, then the box `true` whiskered by the wire `3` above. The proof is the constructor
`Interchange.swap` alone; it tests `whiskerLeftLayer` and `whiskerRightLayer` against
`Interchange`. -/
theorem twoBoxSig_whisker_exchange :
    Relation.EqvGen MonoidalSignature.Interchange
      (((whiskerRightLayer (S := twoBoxSig) [(2 : Fin 5)]).mapPath
          (Quiver.Hom.toPath twoBoxLayerF)).comp
        ((whiskerLeftLayer (S := twoBoxSig) [(1 : Fin 5)]).mapPath
          (Quiver.Hom.toPath twoBoxLayerG)))
      (((whiskerLeftLayer (S := twoBoxSig) [(0 : Fin 5)]).mapPath
          (Quiver.Hom.toPath twoBoxLayerG)).comp
        ((whiskerRightLayer (S := twoBoxSig) [(3 : Fin 5)]).mapPath
          (Quiver.Hom.toPath twoBoxLayerF))) :=
  Relation.EqvGen.rel _ _ (Interchange.swap (S := twoBoxSig) [] [] [] true false .nil .nil)

end Monoidal

end SoundnessSanity

end CategoryTheory
