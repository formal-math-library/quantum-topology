/-
Centralizers of maps in an ∞-category on which a monoidal one acts.
-/
import Canon.ChainFactorization.HigherCentre.EndomorphismObject
import Canon.Lemmas.ChainFactorization.ModuleEnvelopeEdges

/-!
# Centralizers of maps

Let `𝒞` be a monoidal ∞-category that acts on an ∞-category `ℳ`, both together being an ∞-category
over the ∞-operad `LM`.  A map `f : M ⟶ N` of `ℳ` may extend to maps `Z ⊗ M ⟶ N`, for objects `Z`
of `𝒞` under the unit.  The centralizer of `f` is the universal such `Z` (Lurie, *Higher algebra*,
Definition 5.3.1.2 and Remark 5.3.1.28).

## Main definitions

* `ChainFactorization.extensions r f`: the ∞-category of extensions of the map `f`.
* `ChainFactorization.IsCentralizer r f z`: the extension `z` is the centralizer of `f`.
* `ChainFactorization.tensoredOver q A`: a symmetric monoidal ∞-category on which a part of it acts.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial SSet
  InfinityCat

noncomputable section

namespace ChainFactorization

/-! ### The diagram of an extension -/

namespace ModuleFamily

/-- The morphism `𝔪 ⟶ 𝔞𝔪` that inserts the unit. -/
def insertUnit : module.{u} ⟶ actingPair :=
  ⟨(⟨((fun _ => some (1 : Fin 2) : Fin 1 → Option (Fin 2)),
      (fun j => if j = 1 then [0] else [] : Fin 2 → List (Fin 1))),
    by decide, by decide, fun (i : Fin 1) _ (j : Fin 2) h => (Option.some.inj h).symm,
    fun (j : Fin 2) (hj : j = 1) => ⟨[], (0 : Fin 1), by rw [hj]; rfl, trivial, nofun⟩⟩,
    fun _ => some (1 : Fin 2)), fun _ => rfl⟩

/-- The projection `𝔞𝔪 ⟶ 𝔪`, which forgets the algebra colour. -/
def projection : actingPair.{u} ⟶ module :=
  ⟨(⟨((fun i => if i = 0 then none else some 0 : Fin 2 → Option (Fin 1)),
      (fun _ => [1] : Fin 1 → List (Fin 2))),
    by decide, by decide, fun (i : Fin 2) _ (j : Fin 1) h => trivial,
    fun (j : Fin 1) _ => ⟨[], (1 : Fin 2), rfl, rfl, nofun⟩⟩,
    (fun i => if i = 0 then none else some 0 : Fin 2 → Option (Fin 1))), by decide⟩

/-- The action `𝔞𝔪 ⟶ 𝔪`. -/
def action : actingPair.{u} ⟶ module :=
  ⟨(⟨_, isHom_act⟩, fun _ => some (0 : Fin 1)), fun _ => rfl⟩

/-- The unit is inserted beside the module colour, so that the projection and the action bring this
back. -/
theorem insertUnit_projection : insertUnit.{u} ≫ projection = 𝟙 module :=
  hom_ext (funext fun (i : Fin 1) => by fin_cases i; rfl)
    (funext fun (i : Fin 1) => by fin_cases i; rfl) (funext fun (i : Fin 1) => by fin_cases i; rfl)

end ModuleFamily

/-- The places of the diagram `𝔪 ⟶ 𝔞𝔪 ⇉ 𝔪`. -/
inductive ExtensionPlace : Type u
  /-- The module colour at the start. -/
  | start
  /-- The pair of the algebra and the module colour. -/
  | pair
  /-- The module colour at the end of the projection. -/
  | projected
  /-- The module colour at the end of the action. -/
  | acted
  deriving DecidableEq

namespace ExtensionPlace

instance : Fintype ExtensionPlace.{u} :=
  ⟨{start, pair, projected, acted}, fun s => by cases s <;> decide⟩

instance : LE ExtensionPlace.{u} :=
  ⟨fun s t => s = t ∨ s = start ∨ (s = pair ∧ t ≠ start)⟩

instance : DecidableLE ExtensionPlace.{u} :=
  fun s t => inferInstanceAs (Decidable (s = t ∨ s = start ∨ (s = pair ∧ t ≠ start)))

instance : PartialOrder ExtensionPlace.{u} where
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

/-- The word of colours at a place. -/
def word : ExtensionPlace.{u} → ModuleFamily.{u}
  | pair => ModuleFamily.actingPair
  | start | projected | acted => ModuleFamily.module

/-- The morphism between two places. -/
def hom : ∀ s t : ExtensionPlace.{u}, s ≤ t → (word.{u} s ⟶ word t)
  | start, pair, _ => ModuleFamily.insertUnit
  | pair, projected, _ => ModuleFamily.projection
  | pair, acted, _ => ModuleFamily.action
  | pair, pair, _ => 𝟙 _
  | start, start, _ | start, projected, _ | start, acted, _ | projected, projected, _
  | acted, acted, _ => 𝟙 ModuleFamily.module
  | pair, start, h | projected, start, h | projected, pair, h | projected, acted, h
  | acted, start, h | acted, pair, h | acted, projected, h => absurd h (by decide)

/-- The diagram `𝔪 ⟶ 𝔞𝔪 ⇉ 𝔪` of words of colours: the insertion of the unit, the projection and the
action. -/
def toFamily : ExtensionPlace.{u} ⥤ ModuleFamily.{u} where
  obj := word
  map {s t} f := hom s t (leOfHom f)
  map_id s := by cases s <;> rfl
  map_comp {r s t} f g := by
    have h := leOfHom f
    have h' := leOfHom g
    cases r <;> cases s <;> cases t <;>
      first
        | exact absurd h (by decide)
        | exact absurd h' (by decide)
        | exact (Category.id_comp _).symm
        | exact (Category.comp_id _).symm
        | exact ModuleFamily.insertUnit_projection.symm

/-- The chains of places of the module colour alone. -/
def modules : (nerve ExtensionPlace.{u}).Subcomplex :=
  fullSubcomplex _ {x | nerveEquiv x ≠ pair}

/-- The end of the action lies over `1`, the other places over `0`. -/
def level : nerve ExtensionPlace.{u} ⟶ (Δ[1] : SSet.{u}) where
  app _ := ↾fun s => stdSimplex.objMk ⟨fun i => if s.obj i = acted then 1 else 0, fun i j h =>
    (by decide : ∀ s t : ExtensionPlace.{u}, s ≤ t →
      (if s = acted then 1 else 0 : Fin 2) ≤ if t = acted then 1 else 0) _ _
        (leOfHom (s.map (homOfLE h)))⟩
  naturality _ _ _ := rfl

end ExtensionPlace

/-- The diagram `𝔪 ⟶ 𝔞𝔪 ⇉ 𝔪` in the ∞-operad `LM`. -/
def extensionDiagram : nerve ExtensionPlace.{u} ⟶ (moduleOperad.{u} : SSet.{u}) :=
  Subcomplex.lift (B := moduleOperad.{u})
    ({ app := fun _ => ↾fun s => s ⋙ ExtensionPlace.toFamily
       naturality := fun _ _ _ => rfl } : nerve ExtensionPlace.{u} ⟶ nerve ModuleFamily.{u})
    (range_le_fullSubcomplex _ fun x => by
      change Function.Bijective (ExtensionPlace.word (nerveEquiv x)).index
      cases nerveEquiv x
      case pair => exact Function.bijective_id
      all_goals exact ⟨fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _,
        fun _ => ⟨(0 : Fin 1), Subsingleton.elim (α := Fin 1) _ _⟩⟩)

/-! ### Centralizers -/

section Centralizer

variable {C : SSet.{u}} (r : C ⟶ (moduleOperad.{u} : SSet.{u})) (f : C _⦋1⦌)

/-- The ∞-category `𝒞_{1/} ×_{ℳ_{M/}} ℳ_{M//N}` of *extensions* of the map `f : M ⟶ N` of the
∞-category `ℳ` on which `𝒞` acts: an object is an object `Z` of `𝒞` under the unit with a map
`Z ⊗ M ⟶ N` that extends `f`.  It is written as a diagram in `r : C ⟶ LM` over `𝔪 ⟶ 𝔞𝔪 ⇉ 𝔪`: from
`M` to the pair of `Z` and `M`, whose projection to `M` is coCartesian, and from this pair to `N`.
On the module colour alone the diagram is `f` and the identity of `M`. -/
def extensions : ((ihom (nerve ExtensionPlace.{u})).obj C).Subcomplex :=
  fibre ((ihom _).map r) (homVertexEquiv _ _ extensionDiagram) ⊓
    fullSubcomplex _ {F | IsCoCartesianEdge r (((homVertexEquiv _ C).symm F).app _
      (ComposableArrows.mk₁ (homOfLE (by decide : ExtensionPlace.pair ≤ .projected))))} ⊓
    fibre ((MonoidalClosed.pre ExtensionPlace.modules.ι).app C)
      (homVertexEquiv _ C (ExtensionPlace.modules.ι ≫ ExtensionPlace.level ≫
        SSet.yonedaEquiv.symm f))

/-- The extension `z` of `f : M ⟶ N` is *the centralizer of* `f`: it is final among all extensions
of `f` (Lurie, *Higher algebra*, 5.3.1.2, where `M` is written as `1 ⊗ M`).  There `r` is a
coCartesian fibration of ∞-operads; the definition is written for all maps `r` to `LM`. -/
def IsCentralizer (z : (extensions r f : SSet.{u}) _⦋0⦌) : Prop :=
  IsHomTerminal (extensions r f : SSet.{u}) z

end Centralizer

/-! ### Actions of a part of a symmetric monoidal ∞-category -/

section Tensored

variable {W : SSet.{u}} (q : W ⟶ NFin.{u}) (A : Set (W _⦋0⦌))

/-- The symmetric monoidal ∞-category `q : W ⟶ N(Fin_*)` as an ∞-category on which its part `A`
acts by the tensor product, over the ∞-operad `LM`: over a word of colours, the objects of `W` whose
members at the algebra colours lie in `A`. -/
def tensoredOver : (pullback q moduleOperad.proj.{u}).Subcomplex :=
  fullSubcomplex _ {x |
    let Y : ModuleFamily.{u} := nerveEquiv ((pullback.snd q moduleOperad.proj).app _ x).1
    ∀ i ∉ Y.points.2, ∀ e : W _⦋1⦌, W.δ 1 e = (pullback.fst q moduleOperad.proj).app _ x →
      q.app _ e = (NFin.rho Y.card (Y.index i)).edge → IsCoCartesianEdge q e → W.δ 0 e ∈ A}

/-- Its map to the ∞-operad `LM`. -/
abbrev tensoredOver.proj : (tensoredOver q A : SSet.{u}) ⟶ (moduleOperad.{u} : SSet.{u}) :=
  (tensoredOver q A).ι ≫ pullback.snd _ _

end Tensored

end ChainFactorization

end
