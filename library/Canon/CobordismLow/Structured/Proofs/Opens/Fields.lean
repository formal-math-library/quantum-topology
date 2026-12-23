import Canon.Bridge.Proofs.HigherCat.Spaces
import Canon.CobordismLow.Structured.Proofs.Local.Subdiagram
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GammaSegalFields

/-!
# Diagrams of bordisms with fields in any dimension

The continuous bordisms with fields of a kind form a diagram on `Γ × (Δᵒᵖ)ⁿ`.  A continuous map
of values which keeps admissibility gives a map of these diagrams.  Fields may be restricted to
the values with a property that the linear maps keep, or coloured by a type of colours.

## Main definitions

* `CobordismLow.Opens.fieldBord D`: the diagram of bordisms with fields of kind `D`.
* `CobordismLow.Opens.fieldBordMap`: its map induced by a map of values.
* `CobordismLow.Opens.restrictType`, `colouredType`: restricted and coloured fields.
* `CobordismLow.Opens.valueSub D P`: the bordisms all of whose values satisfy `P`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat

namespace CobordismLow.Opens

variable {n m m' : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory} {D E : FieldType n}

/-- The continuous `n`-dimensional bordisms with fields of a kind, as a diagram. -/
noncomputable abbrev fieldBord (D : FieldType n) : Local.Diagram n :=
  Functor.uncurry.obj
    (Bridge.ofGammaSpace (StructuredFamily.gammaSpace (fieldStructure D)))

/-- The value of the field of a family at one of its points. -/
noncomputable abbrev value (σ : StructuredFamily (fieldStructure D) m k a) (p : σ.family.total) :
    D.Value :=
  (σ.str : TangentField D σ.family.total).value p

/-- The maps of the diagram of bordisms with a kind of structure reindex labels and intervals. -/
theorem gammaSpace_map_apply {S : FamilyPresheaf n} {d d' : Local.Index n} (u : d ⟶ d')
    {L : SimplexCategoryᵒᵖ} (σ : ((Functor.uncurry.obj
      (Bridge.ofGammaSpace (StructuredFamily.gammaSpace S))).obj d).obj L) :
    ((Functor.uncurry.obj (Bridge.ofGammaSpace (StructuredFamily.gammaSpace S))).map u).app L σ =
      StructuredFamily.reindex σ (Bridge.toCanonGamma.map u.1).toFun
        (fun i ↦ (u.2.unop i).toOrderHom) (𝟙 _) := by
  refine (StructuredFamily.reindex_reindex σ _ _ _ _ _ _).trans ?_
  simp only [Category.comp_id]
  congr 1
  all_goals funext i
  · cases (Bridge.toCanonGamma.map u.1).toFun i <;> rfl
  · exact OrderHom.ext _ _ rfl

/-- The maps of the diagram of bordisms with fields reindex labels and intervals. -/
theorem fieldBord_map_apply {d d' : Local.Index n} (u : d ⟶ d') {L : SimplexCategoryᵒᵖ}
    (σ : ((fieldBord D).obj d).obj L) :
    ((fieldBord D).map u).app L σ = StructuredFamily.reindex σ (Bridge.toCanonGamma.map u.1).toFun
      (fun i ↦ (u.2.unop i).toOrderHom) (𝟙 _) :=
  gammaSpace_map_apply u σ

/-- The point of a family over a point of a reindexed one. -/
noncomputable def basePoint (σ : StructuredFamily (fieldStructure D) m k b)
    (φ : Fin m → Option (Fin m')) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b)
    (p : (σ.reindex φ g f).family.total) : σ.family.total :=
  (σ.family.isOpenPullback_reindex φ g f).toBase p

section MapValue

variable (v : C(D.Value, E.Value))

/-- A family with the field composed with a map of values which keeps them admissible. -/
noncomputable def mapValue (σ : StructuredFamily (fieldStructure D) m k a)
    (h : ∀ p : σ.family.total,
      E.IsAdmissible (verticalTangent σ.family.total p.1) (v (value σ p))) :
    StructuredFamily (fieldStructure E) m k a :=
  ⟨σ.family, ({
    value := fun p ↦ v (value σ p)
    continuous_value :=
      v.continuous.comp (σ.str : TangentField D σ.family.total).continuous_value
    isAdmissible := h } : TangentField E σ.family.total)⟩

/-- The map of diagrams of bordisms with fields induced by a map of values which keeps them
admissible. -/
noncomputable def fieldBordMap (hv : ∀ W x, D.IsAdmissible W x → E.IsAdmissible W (v x)) :
    fieldBord D ⟶ fieldBord E where
  app _ :=
    { app := fun _ ↦ ↾fun σ ↦
        mapValue v (σ : StructuredFamily (fieldStructure D) _ _ _)
          fun p ↦ hv _ _ ((σ.2 : TangentField D _).isAdmissible p)
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := rfl

/-- An injective map of values induces an injective map of bordisms with fields. -/
theorem fieldBordMap_injective (hv : ∀ W x, D.IsAdmissible W x → E.IsAdmissible W (v x))
    (hinj : Function.Injective v) {d : Local.Index n} {L : SimplexCategoryᵒᵖ} :
    Function.Injective (((fieldBordMap v hv).app d).app L) := fun _ _ e ↦
  StructuredFamily.eq_of_value_eq (congrArg Sigma.fst e :)
    fun _ hp hp' ↦ hinj (StructuredFamily.value_congr e hp hp')

end MapValue

variable (D)

/-- The fields of a kind with values having a property that linear maps keep. -/
def restrictType (P : D.Value → Prop) (hP : ∀ L x, P x → P (D.map L x)) : FieldType n where
  Value := D.Value
  IsAdmissible W x := D.IsAdmissible W x ∧ P x
  map := D.map
  map_id := D.map_id
  map_congr h := D.map_congr h.1
  isAdmissible_map h hL := ⟨D.isAdmissible_map h.1 hL, hP _ _ h.2⟩
  continuous_map hL hv := D.continuous_map hL hv

/-- The fields of a kind together with a colour, subject to a condition that linear maps keep. -/
def colouredType {J : Type} [TopologicalSpace J] (P : J → D.Value → Prop)
    (hP : ∀ j L x, P j x → P j (D.map L x)) : FieldType n where
  Value := D.Value × J
  topology := inferInstanceAs (TopologicalSpace (D.Value × J))
  IsAdmissible W x := D.IsAdmissible W x.1 ∧ P x.2 x.1
  map L x := (D.map L x.1, x.2)
  map_id x := Prod.ext (D.map_id x.1) rfl
  map_congr h h' := Prod.ext (D.map_congr h.1 h') rfl
  isAdmissible_map h hL := ⟨D.isAdmissible_map h.1 hL, hP _ _ _ h.2⟩
  continuous_map hL hv := (D.continuous_map hL hv.fst).prodMk hv.snd

/-- The bordisms with fields all of whose values have a property. -/
noncomputable def valueSub (P : D.Value → Prop) : Local.Sub (fieldBord D) :=
  Local.Sub.ofMem
    (fun {_ _} σ ↦ ∀ p, P (value (σ : StructuredFamily (fieldStructure D) _ _ _) p))
    (fun _ σ h p ↦ h (basePoint (σ : StructuredFamily (fieldStructure D) _ _ _) _ _ _ p))
    fun a _ σ h ↦ by
      rw [fieldBord_map_apply]
      exact fun p ↦ h (basePoint (σ : StructuredFamily (fieldStructure D) _ _ _) _ _ _ p)

end CobordismLow.Opens
