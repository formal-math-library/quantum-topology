import Canon.AlgebraicTopology.ModelCategory.KLocal
import Canon.AlgebraicTopology.ModelCategory.BousfieldLocalization.Basic
import Canon.Lemmas.FoundationalLemmas.KLocal.ChainModel
import Canon.Lemmas.FoundationalLemmas.KLocal.EveryObjectLocal
import Canon.Lemmas.FoundationalLemmas.KLocal.FoldedChainModel
import Canon.Lemmas.FoundationalLemmas.KLocal.Invariance
import Canon.Lemmas.FoundationalLemmas.KLocal.TypeModels
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Localization.Adjunction
import Mathlib.CategoryTheory.MorphismProperty.Retract

namespace HomotopicalAlgebra.IsKLocal.Tests

universe w w' w₂ w₂' v u

open CategoryTheory Limits

section General

variable {M : Type u} [Category.{v} M] [ModelCategory M] {Ho : Type w} [Category.{w'} Ho]
  (γ : M ⥤ Ho) [γ.IsLocalization (weakEquivalences M)]

/-- A `K`-local object is fibrant. -/
theorem isFibrant {K : MorphismProperty M} {Z : M} (h : IsKLocal K γ Z) : IsFibrant Z :=
  h.1

/-- For the empty class of maps, the local objects are the fibrant objects. -/
theorem bot_iff (Z : M) : IsKLocal ⊥ γ Z ↔ IsFibrant Z :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ _ _ hf => hf.elim⟩⟩

/-- A smaller class of maps has more local objects. -/
theorem mono {K K' : MorphismProperty M} (hK : K ≤ K') {Z : M} (h : IsKLocal K' γ Z) :
    IsKLocal K γ Z :=
  ⟨h.1, fun _ _ f hf => h.2 f (hK f hf)⟩

/-- An object is local for the union of two classes iff it is local for both. -/
theorem sup_iff (K K' : MorphismProperty M) (Z : M) :
    IsKLocal (K ⊔ K') γ Z ↔ IsKLocal K γ Z ∧ IsKLocal K' γ Z :=
  ⟨fun h => ⟨mono γ le_sup_left h, mono γ le_sup_right h⟩,
    fun h => ⟨h.1.1, fun _ _ f hf => hf.elim (h.1.2 f) (h.2.2 f)⟩⟩

/-- Every fibrant object is local for a class of weak equivalences: a weak equivalence becomes
an isomorphism of the homotopy category. -/
theorem of_le_weakEquivalences {K : MorphismProperty M} (hK : K ≤ weakEquivalences M) (Z : M)
    [hZ : IsFibrant Z] : IsKLocal K γ Z := by
  refine ⟨hZ, fun X Y f hf => ?_⟩
  have : IsIso (γ.map f) := Localization.inverts γ (weakEquivalences M) f (hK f hf)
  exact ⟨fun g g' hgg' => (cancel_epi (γ.map f)).1 hgg',
    fun g => ⟨inv (γ.map f) ≫ g, IsIso.hom_inv_id_assoc (γ.map f) g⟩⟩

/-- Adding the weak equivalences to `K` does not change the local objects. -/
theorem sup_weakEquivalences_iff (K : MorphismProperty M) (Z : M) :
    IsKLocal (K ⊔ weakEquivalences M) γ Z ↔ IsKLocal K γ Z := by
  rw [sup_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, have := h.1; of_le_weakEquivalences γ le_rfl Z⟩⟩

/-- One half of the independence of the presentation of the homotopy category. -/
theorem of_isLocalization {Ho' : Type w₂} [Category.{w₂'} Ho'] (γ' : M ⥤ Ho')
    [γ'.IsLocalization (weakEquivalences M)] {K : MorphismProperty M} {Z : M}
    (h : IsKLocal K γ Z) : IsKLocal K γ' Z := by
  refine ⟨h.1, fun X Y f hf => ?_⟩
  let E := Localization.uniq γ γ' (weakEquivalences M)
  let e := Localization.compUniqFunctor γ γ' (weakEquivalences M)
  let a : ∀ A : M, (γ.obj A ⟶ γ.obj Z) ≃ (γ'.obj A ⟶ γ'.obj Z) := fun A =>
    E.fullyFaithfulFunctor.homEquiv.trans ((e.app A).homCongr (e.app Z))
  have hcomm : ∀ g : γ.obj Y ⟶ γ.obj Z, a X (γ.map f ≫ g) = γ'.map f ≫ a Y g := fun g => by
    simp only [a, Equiv.trans_apply, Iso.homCongr_apply, Iso.app_inv, Iso.app_hom,
      Functor.FullyFaithful.homEquiv_apply, Functor.map_comp]
    have hnat := e.inv.naturality f
    simp only [Functor.comp_map] at hnat
    rw [← Category.assoc (γ'.map f), hnat]
    simp only [Category.assoc]
    rfl
  have heq : (fun g' : γ'.obj Y ⟶ γ'.obj Z ↦ γ'.map f ≫ g') =
      a X ∘ (fun g : γ.obj Y ⟶ γ.obj Z ↦ γ.map f ≫ g) ∘ (a Y).symm := by
    funext g'
    simp only [Function.comp_apply, hcomm, Equiv.apply_symm_apply]
  rw [heq]
  exact (a X).bijective.comp ((h.2 f hf).comp (a Y).symm.bijective)

/-- The notion does not depend on the functor chosen to present the homotopy category. -/
theorem iff_of_isLocalization {Ho' : Type w₂} [Category.{w₂'} Ho'] (γ' : M ⥤ Ho')
    [γ'.IsLocalization (weakEquivalences M)] (K : MorphismProperty M) (Z : M) :
    IsKLocal K γ Z ↔ IsKLocal K γ' Z :=
  ⟨of_isLocalization γ γ', of_isLocalization γ' γ⟩

/-- This is the `K`-local object of the library's file on Bousfield localization. -/
theorem iff_isLocalObject (K : MorphismProperty M) (Z : M) :
    IsKLocal K γ Z ↔ IsLocalObject K γ Z :=
  Iff.rfl

/-- Locality of a fibrant object is invariant under weak equivalences. -/
theorem of_weakEquivalence {K : MorphismProperty M} {Z Z' : M} [IsFibrant Z'] (g : Z ⟶ Z')
    [WeakEquivalence g] (h : IsKLocal K γ Z) : IsKLocal K γ Z' :=
  FoundationalLemmas.KLocal.of_weakEquivalence g h

/-- A map of `K` between local objects is invertible in the homotopy category. -/
theorem isIso_map {K : MorphismProperty M} {X Y : M} {f : X ⟶ Y} (hf : K f)
    (hX : IsKLocal K γ X) (hY : IsKLocal K γ Y) : IsIso (γ.map f) :=
  FoundationalLemmas.KLocal.isIso_map hf hX hY

/-- A fibrant terminal object is local for every class of maps. -/
theorem of_isTerminal (K : MorphismProperty M) {Z : M} (hZ : IsTerminal Z) [IsFibrant Z] :
    IsKLocal K γ Z :=
  FoundationalLemmas.KLocal.of_isTerminal hZ

end General

section TrivialModel

open FoundationalLemmas.KLocal

/-- In `TrivialModel` the homotopy category is the category of types itself, and the objects
local for the map `∅ ⟶ *` are the types with exactly one element: `[*, Z] → [∅, Z]` is the map
from `Z` to a point. -/
theorem TrivialModel.isKLocal_emptyToPoint_iff (Z : Type) :
    IsKLocal TrivialModel.emptyToPoint (𝟭 TrivialModel) (TrivialModel.of Z) ↔
      Nonempty (Unique Z) := by
  constructor
  · intro h
    have hb := h.2 _ (MorphismProperty.ofHoms.mk (f := fun _ : Unit =>
      TrivialModel.ofHom (PEmpty.elim : PEmpty.{1} → PUnit.{1})) ())
    obtain ⟨g, -⟩ := hb.2 (TrivialModel.ofHom (PEmpty.elim : PEmpty.{1} → Z))
    refine ⟨⟨⟨TrivialModel.toFun g PUnit.unit⟩, fun a => ?_⟩⟩
    have h2 := hb.1 (a₁ := TrivialModel.ofHom fun _ : PUnit.{1} => a)
      (a₂ := TrivialModel.ofHom fun _ : PUnit.{1} => TrivialModel.toFun g PUnit.unit)
      (TrivialModel.toFun_injective (funext fun x => x.elim))
    exact congrFun (congrArg TrivialModel.toFun h2) PUnit.unit
  · rintro ⟨hZ⟩
    refine ⟨(fibration_iff _).2 (TrivialModel.fibrations_apply _), ?_⟩
    rintro _ _ _ ⟨⟨⟩⟩
    refine ⟨fun g g' _ => TrivialModel.toFun_injective (X := PUnit.{1}) (Y := Z)
        (funext fun x => hZ.instSubsingleton.elim _ _),
      fun g' => ⟨TrivialModel.ofHom fun _ : PUnit.{1} => (default : Z),
        TrivialModel.toFun_injective (X := PEmpty.{1}) (Y := Z) (funext fun x => x.elim)⟩⟩

/-- The one-point type is local for the map `∅ ⟶ *` of `TrivialModel`. -/
theorem TrivialModel.isKLocal_emptyToPoint_punit :
    IsKLocal TrivialModel.emptyToPoint (𝟭 TrivialModel) (TrivialModel.of PUnit.{1}) :=
  (TrivialModel.isKLocal_emptyToPoint_iff PUnit.{1}).2 ⟨inferInstance⟩

/-- A type with two elements is not local for the map `∅ ⟶ *` of `TrivialModel`: the map
`[*, Z] → [∅, Z]` is not injective. -/
theorem TrivialModel.not_isKLocal_emptyToPoint_bool :
    ¬ IsKLocal TrivialModel.emptyToPoint (𝟭 TrivialModel) (TrivialModel.of Bool) := fun h =>
  have ⟨hZ⟩ := (TrivialModel.isKLocal_emptyToPoint_iff Bool).1 h
  Bool.false_ne_true (hZ.instSubsingleton.elim false true)

/-- The empty type is not local for the map `∅ ⟶ *` of `TrivialModel`: the map
`[*, Z] → [∅, Z]` is not surjective. -/
theorem TrivialModel.not_isKLocal_emptyToPoint_pempty :
    ¬ IsKLocal TrivialModel.emptyToPoint (𝟭 TrivialModel) (TrivialModel.of PEmpty.{1}) := fun h =>
  have ⟨hZ⟩ := (TrivialModel.isKLocal_emptyToPoint_iff PEmpty.{1}).1 h
  hZ.default.elim

/-- For the empty class of maps, every type is local in `TrivialModel`: every object is
fibrant. -/
theorem TrivialModel.isKLocal_bot (Z : Type) :
    IsKLocal ⊥ (𝟭 TrivialModel) (TrivialModel.of Z) :=
  ⟨(fibration_iff _).2 (TrivialModel.fibrations_apply _), fun _ _ _ hf => hf.elim⟩

/-- The class of maps of `TrivialModel` that consists of the one map from a type with two
elements to a point. -/
def TrivialModel.boolToPoint : MorphismProperty TrivialModel :=
  MorphismProperty.ofHoms fun _ : Unit => TrivialModel.ofHom fun _ : Bool => PUnit.unit

/-- The objects of `TrivialModel` local for the map `{0, 1} ⟶ *` are the types with at most one
element: `[*, Z] → [{0, 1}, Z]` is the diagonal `Z → Z × Z`. -/
theorem TrivialModel.isKLocal_boolToPoint_iff (Z : Type) :
    IsKLocal TrivialModel.boolToPoint (𝟭 TrivialModel) (TrivialModel.of Z) ↔ Subsingleton Z := by
  constructor
  · intro h
    have hb := h.2 _ (MorphismProperty.ofHoms.mk (f := fun _ : Unit =>
      TrivialModel.ofHom fun _ : Bool => PUnit.unit) ())
    refine ⟨fun a b => ?_⟩
    obtain ⟨g, hg⟩ := hb.2 (TrivialModel.ofHom fun c : Bool => if c then a else b)
    have hg' := congrArg TrivialModel.toFun hg
    exact (congrFun hg' true).symm.trans (congrFun hg' false)
  · intro hZ
    refine ⟨(fibration_iff _).2 (TrivialModel.fibrations_apply _), ?_⟩
    rintro _ _ _ ⟨⟨⟩⟩
    refine ⟨fun g g' _ => TrivialModel.toFun_injective (X := PUnit.{1}) (Y := Z)
        (funext fun x => hZ.elim _ _),
      fun g' => ⟨TrivialModel.ofHom fun _ : PUnit.{1} => TrivialModel.toFun g' false,
        TrivialModel.toFun_injective (X := Bool) (Y := Z) (funext fun x => hZ.elim _ _)⟩⟩

/-- The empty type is local for the map `{0, 1} ⟶ *` of `TrivialModel`, though not for the map
`∅ ⟶ *`: the local objects depend on the class of maps. -/
theorem TrivialModel.isKLocal_boolToPoint_pempty :
    IsKLocal TrivialModel.boolToPoint (𝟭 TrivialModel) (TrivialModel.of PEmpty.{1}) :=
  (TrivialModel.isKLocal_boolToPoint_iff PEmpty.{1}).2 inferInstance

end TrivialModel

section IndiscreteModel

open FoundationalLemmas.KLocal

/-- The fibrant objects of `IndiscreteModel` are the types with exactly one element. -/
theorem IndiscreteModel.isFibrant_iff (Z : Type) :
    IsFibrant (IndiscreteModel.of Z) ↔ Nonempty (Unique Z) := by
  rw [HomotopicalAlgebra.isFibrant_iff, fibration_iff, IndiscreteModel.fibrations_iff]
  constructor
  · intro h
    exact ⟨Types.isTerminalEquivUnique Z
      (IsTerminal.ofIso terminalIsTerminal (asIso (terminal.from (IndiscreteModel.of Z))).symm)⟩
  · rintro ⟨hZ⟩
    exact isIso_of_isTerminal ((Types.isTerminalEquivUnique Z).symm hZ) terminalIsTerminal _

/-- In `IndiscreteModel` every set `[X, Z]` is a point, so every map induces bijections and the
only condition left is that `Z` be fibrant: whatever the class `K`, the `K`-local objects are the
types with exactly one element. -/
theorem IndiscreteModel.isKLocal_iff (K : MorphismProperty IndiscreteModel) (Z : Type) :
    IsKLocal K IndiscreteModel.toPoint (IndiscreteModel.of Z) ↔ Nonempty (Unique Z) := by
  rw [← IndiscreteModel.isFibrant_iff]
  refine ⟨fun h => h.1, fun h => ⟨h, fun X Y f _ => ⟨fun _ _ _ => Subsingleton.elim _ _,
    fun g' => ⟨eqToHom (Subsingleton.elim _ _), Subsingleton.elim _ _⟩⟩⟩⟩

/-- A type with two elements is not local for any class of maps of `IndiscreteModel`, although
every map induces a bijection on maps into it in the homotopy category: it is not fibrant. -/
theorem IndiscreteModel.not_isKLocal_top_bool :
    ¬ IsKLocal ⊤ IndiscreteModel.toPoint (IndiscreteModel.of Bool) := fun h =>
  have ⟨hZ⟩ := (IndiscreteModel.isKLocal_iff ⊤ Bool).1 h
  Bool.false_ne_true (hZ.instSubsingleton.elim false true)

/-- The one-point type is local for every class of maps of `IndiscreteModel`. -/
theorem IndiscreteModel.isKLocal_top_punit :
    IsKLocal ⊤ IndiscreteModel.toPoint (IndiscreteModel.of PUnit.{1}) :=
  (IndiscreteModel.isKLocal_iff ⊤ PUnit.{1}).2 ⟨inferInstance⟩

end IndiscreteModel

section AllFibrantModel

open FoundationalLemmas.KLocal

/-- The class of maps of `AllFibrant` that consists of the one map `∅ ⟶ *`. -/
def AllFibrant.emptyToPoint : MorphismProperty AllFibrant :=
  MorphismProperty.ofHoms fun _ : Unit =>
    (TypeCat.ofHom (X := PEmpty.{1}) (Y := PUnit.{1}) PEmpty.elim :
      AllFibrant.of PEmpty.{1} ⟶ AllFibrant.of PUnit.{1})

/-- Locality is tested on homotopy classes and not on maps: where every map is a weak
equivalence, a type with two elements is local for `∅ ⟶ *`, although precomposition with that
map is not bijective on functions into it. -/
theorem AllFibrant.isKLocal_emptyToPoint_bool :
    IsKLocal AllFibrant.emptyToPoint FoundationalLemmas.KLocal.AllFibrant.toPoint
        (FoundationalLemmas.KLocal.AllFibrant.of Bool) ∧
      ¬ Function.Bijective fun g : FoundationalLemmas.KLocal.AllFibrant.of PUnit.{1} ⟶
          FoundationalLemmas.KLocal.AllFibrant.of Bool ↦
        (TypeCat.ofHom (X := PEmpty.{1}) (Y := PUnit.{1}) PEmpty.elim :
          FoundationalLemmas.KLocal.AllFibrant.of PEmpty.{1} ⟶ _) ≫ g :=
  ⟨FoundationalLemmas.KLocal.AllFibrant.isKLocal _ _,
    FoundationalLemmas.KLocal.AllFibrant.not_bijective_precomp⟩

end AllFibrantModel

section ChainModel

open FoundationalLemmas.KLocal

/-- Non-example with ends that are not bifibrant: on the chain `0 → 1 → 2 → 3`, the source of the
middle step is not cofibrant and its target is not fibrant, and the least point, though fibrant and
cofibrant, is not local for it. So locality is asked for maps between arbitrary objects. -/
theorem Chain.not_isKLocal_middle_zero :
    ¬ IsKLocal (MorphismProperty.ofHoms fun _ : Unit => FoundationalLemmas.KLocal.Chain.middle)
      FoundationalLemmas.KLocal.Chain.level (FoundationalLemmas.KLocal.Chain.pt 0) :=
  fun h => FoundationalLemmas.KLocal.Chain.not_bijective_middle
    (h.2 _ (MorphismProperty.ofHoms.mk ()))

/-- Example: the greatest point of the chain is local for the middle step. -/
theorem Chain.isKLocal_middle_three :
    IsKLocal (MorphismProperty.ofHoms fun _ : Unit => FoundationalLemmas.KLocal.Chain.middle)
      FoundationalLemmas.KLocal.Chain.level (FoundationalLemmas.KLocal.Chain.pt 3) :=
  ⟨FoundationalLemmas.KLocal.Chain.isFibrant_three,
    by rintro _ _ _ ⟨⟨⟩⟩; exact FoundationalLemmas.KLocal.Chain.bijective_middle⟩

/-- Non-example with a map of no special kind: in the second model structure on the chain the long
map `0 → 3` is neither a cofibration nor a fibration, `0` is not fibrant and `3` is not cofibrant,
and the fibrant point `1` is not local for it. -/
theorem FoldedChain.not_isKLocal_long_one :
    ¬ IsKLocal (MorphismProperty.ofHoms fun _ : Unit => FoundationalLemmas.KLocal.FoldedChain.long)
      FoundationalLemmas.KLocal.FoldedChain.level (FoundationalLemmas.KLocal.FoldedChain.pt 1) :=
  fun h => FoundationalLemmas.KLocal.FoldedChain.not_bijective_long
    (h.2 _ (MorphismProperty.ofHoms.mk ()))

end ChainModel

end HomotopicalAlgebra.IsKLocal.Tests
