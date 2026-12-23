import Canon.CobordismLow.Structured.Proofs.Coproduct.Axis
import Canon.CobordismLow.Structured.Proofs.Opens.Choices

/-!
# The bordisms in one open map locally to the small bordisms

Let finitely many properties of values, kept by linear maps and numbered in some order, play the
part of an open cover.  A bordism with fields is small when a locally constant choice of one of
the properties at each point holds there.  The bordisms coloured by increasing tuples of choices
resolve the small bordisms, and degree by degree they are reached by a local map from the
disjoint union of the bordisms of one tuple, which resolve the union of the bordisms with one
property.  So the inclusion of this union in the small bordisms is local.

## Main definitions

* `CobordismLow.Opens.IsColouring`: a locally constant choice of properties.
* `CobordismLow.Opens.smallSub D U`: the small bordisms.

## Main results

* `CobordismLow.Opens.iUnion_valueSub_le_smallSub`: a bordism with one property is small.
* `CobordismLow.Opens.isLocal_homOfLE_smallSub`: the union of the bordisms with
  one property is local in the small bordisms.
-/

open CategoryTheory Simplicial Opposite Canon Canon.Bordism HigherCat

namespace CobordismLow.Opens

open Local (Sub)

variable {n N : ℕ} (D : FieldType n) (U : Fin (N + 1) → D.Value → Prop)

section Small

variable {m m' : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory}

/-- A locally constant choice of a property at each point of a family, holding there. -/
def IsColouring (σ : StructuredFamily (fieldStructure D) m k a)
    (c : σ.family.total → Fin (N + 1)) : Prop :=
  IsLocallyConstant c ∧ ∀ p, U (c p) (value σ p)

variable {D U}

/-- The meet of two colourings is one. -/
theorem IsColouring.inf {σ : StructuredFamily (fieldStructure D) m k a}
    {c c' : σ.family.total → Fin (N + 1)} (h : IsColouring D U σ c) (h' : IsColouring D U σ c') :
    IsColouring D U σ (c ⊓ c') := by
  refine ⟨h.1.comp₂ h'.1 fun x y ↦ x ⊓ y, fun p ↦ ?_⟩
  rcases min_choice (c p) (c' p) with e | e
  · rw [show (c ⊓ c') p = c p from e]
    exact h.2 p
  · rw [show (c ⊓ c') p = c' p from e]
    exact h'.2 p

/-- Colourings pull back to reindexed families. -/
theorem IsColouring.reindex {σ : StructuredFamily (fieldStructure D) m k b}
    {c : σ.family.total → Fin (N + 1)} (h : IsColouring D U σ c)
    (φ : Fin m → Option (Fin m')) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    IsColouring D U (σ.reindex φ g f) (c ∘ basePoint σ φ g f) :=
  ⟨h.1.comp_continuous (σ.family.isOpenPullback_reindex φ g f).continuous_toBase,
    fun p ↦ h.2 (basePoint σ φ g f p)⟩

variable (D U) in
/-- The small bordisms: a locally constant choice of properties holds. -/
noncomputable def smallSub : Sub (fieldBord D) :=
  Sub.ofMem
    (fun {_ _} σ ↦ ∃ c, IsColouring D U (σ : StructuredFamily (fieldStructure D) _ _ _) c)
    (fun _ _ ⟨_, h⟩ ↦ ⟨_, h.reindex _ _ _⟩)
    fun a _ σ ⟨_, h⟩ ↦ by
      rw [fieldBord_map_apply]
      exact ⟨_, h.reindex _ _ _⟩

variable (D U) in
/-- The bordisms with one of the properties are small. -/
theorem iUnion_valueSub_le_smallSub :
    Sub.iUnion (fun i ↦ valueSub D (U i)) ≤ smallSub D U :=
  fun _ _ _ ⟨i, h⟩ ↦ ⟨fun _ ↦ i, IsLocallyConstant.const i, h⟩

end Small

/-- The increasing tuples of properties in a simplicial degree. -/
abbrev Tuple (N : ℕ) (q : SimplexCategoryᵒᵖ) : Type :=
  {c : Fin (q.unop.len + 1) → Fin (N + 1) // Monotone c}

/-- The number of increasing tuples. -/
noncomputable abbrev tupleCard (N : ℕ) (q : SimplexCategoryᵒᵖ) : ℕ :=
  Nat.card (Tuple N q)

/-- A numbering of the increasing tuples. -/
noncomputable def tupleEquiv (N : ℕ) (q : SimplexCategoryᵒᵖ) :
    Tuple N q ≃ Fin (tupleCard N q) :=
  Finite.equivFin _

/-- The values allowed for a numbered tuple: all its properties hold. -/
def tupleProperty (q : SimplexCategoryᵒᵖ) (j : Fin (tupleCard N q)) (x : D.Value) : Prop :=
  ∀ i, U (((tupleEquiv N q).symm j).1 i) x

/-- The number of the tuple composed with a map of simplices. -/
noncomputable def tupleMap {q q' : SimplexCategoryᵒᵖ} (α : q ⟶ q') (j : Fin (tupleCard N q)) :
    Fin (tupleCard N q') :=
  tupleEquiv N q' ⟨((tupleEquiv N q).symm j).1 ∘ α.unop.toOrderHom,
    ((tupleEquiv N q).symm j).2.comp α.unop.toOrderHom.monotone⟩

/-- Composing a tuple with the identity changes nothing. -/
theorem tupleMap_id (q : SimplexCategoryᵒᵖ) (j : Fin (tupleCard N q)) : tupleMap (𝟙 q) j = j :=
  (tupleEquiv N q).apply_symm_apply j

/-- Composing a tuple with a composite is composing twice. -/
theorem tupleMap_comp {q q' q'' : SimplexCategoryᵒᵖ} (α : q ⟶ q') (β : q' ⟶ q'')
    (j : Fin (tupleCard N q)) : tupleMap (α ≫ β) j = tupleMap β (tupleMap α j) := by
  simp only [tupleMap, Equiv.symm_apply_apply]
  rfl

variable {D U} in
/-- Values allowed for a tuple are allowed for its composites. -/
theorem tupleProperty_tupleMap {q q' : SimplexCategoryᵒᵖ} (α : q ⟶ q')
    {j : Fin (tupleCard N q)} {x : D.Value} (h : tupleProperty D U q j x) :
    tupleProperty D U q' (tupleMap α j) x := fun i ↦ by
  rw [tupleMap, Equiv.symm_apply_apply]
  exact h _

variable (hU : ∀ i L x, U i x → U i (D.map L x))

include hU in
/-- The linear maps keep what is allowed for a tuple. -/
theorem tupleProperty_map (q : SimplexCategoryᵒᵖ) :
    ∀ j L x, tupleProperty D U q j x → tupleProperty D U q j (D.map L x) :=
  fun _ _ _ h i ↦ hU _ _ _ (h i)

/-- The bordisms with values allowed for a tuple. -/
noncomputable abbrev tupleSummand (q : SimplexCategoryᵒᵖ) (j : Fin (tupleCard N q)) :
    Local.Diagram n :=
  fieldBord (restrictType D (tupleProperty D U q j) (tupleProperty_map D U hU q j))

variable {D U} in
/-- Bordisms in summands of equal tuples with the same family and values are equal. -/
theorem summand_ext {q : SimplexCategoryᵒᵖ} {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    {x y : ((Local.sigmaDiagram (tupleSummand D U hU q)).obj d).obj L} (h : x.1 = y.1)
    (hf : StructuredFamily.family x.2 = StructuredFamily.family y.2)
    (hv : ∀ p (hp : p ∈ (StructuredFamily.family x.2).total)
      (hp' : p ∈ (StructuredFamily.family y.2).total),
      ((StructuredFamily.str x.2 : TangentField _ _).value ⟨p, hp⟩ : D.Value) =
        (StructuredFamily.str y.2 : TangentField _ _).value ⟨p, hp'⟩) : x = y := by
  obtain ⟨j, x⟩ := x
  obtain ⟨j', y⟩ := y
  obtain rfl : j = j' := h
  exact congrArg (Sigma.mk j) (StructuredFamily.eq_of_value_eq hf hv)

/-- The change of a tuple of properties by a map of simplices, on values. -/
noncomputable def recolour {q q' : SimplexCategoryᵒᵖ} (α : q ⟶ q') :
    C((colouredType D (tupleProperty D U q) (tupleProperty_map D U hU q)).Value,
      (colouredType D (tupleProperty D U q') (tupleProperty_map D U hU q')).Value) :=
  ⟨fun x ↦ ((x.1, tupleMap α x.2) : D.Value × _),
    (continuous_fst.prodMk ((continuous_of_discreteTopology (f := tupleMap α)).comp
        continuous_snd) :
      Continuous fun x : D.Value × Fin (tupleCard N q) ↦ (x.1, tupleMap α x.2))⟩

/-- The bordisms coloured by increasing tuples of properties, as a simplicial diagram. -/
noncomputable def colouredTuples : SimplexCategoryᵒᵖ ⥤ Local.Diagram n where
  obj q := Coloured D (tupleProperty D U q) (tupleProperty_map D U hU q)
  map α := fieldBordMap (recolour D U hU α) fun _ _ h ↦ ⟨h.1, tupleProperty_tupleMap α h.2⟩
  map_id q := by
    ext d L σ
    exact StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ Prod.ext rfl (tupleMap_id q _)
  map_comp α β := by
    ext d L σ
    exact StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ Prod.ext rfl (tupleMap_comp α β _)

/-- The map between the summands of a tuple and of its composite with a map of simplices. -/
noncomputable def summandMap {q q' : SimplexCategoryᵒᵖ} (α : q ⟶ q') (j : Fin (tupleCard N q)) :
    tupleSummand D U hU q j ⟶ tupleSummand D U hU q' (tupleMap α j) :=
  fieldBordMap ⟨fun x ↦ (x : D.Value), continuous_id⟩
    fun _ _ h ↦ ⟨h.1, tupleProperty_tupleMap α h.2⟩

/-- The disjoint unions over the tuples of the bordisms of one tuple, as a simplicial diagram. -/
noncomputable def tupleUnion : SimplexCategoryᵒᵖ ⥤ Local.Diagram n where
  obj q := Local.sigmaDiagram (tupleSummand D U hU q)
  map α := Local.sigmaDesc fun j ↦ summandMap D U hU α j ≫ Local.sigmaι (tupleMap α j)
  map_id q := by
    ext d L σ
    exact summand_ext hU (tupleMap_id q _) rfl fun _ _ _ ↦ rfl
  map_comp α β := by
    ext d L σ
    exact summand_ext hU (tupleMap_comp α β _) rfl fun _ _ _ ↦ rfl

/-- Colouring by the tuple of the summand. -/
noncomputable def colourByTuple : tupleUnion D U hU ⟶ colouredTuples D U hU where
  app q := Local.sigmaDesc (axis D (tupleProperty D U q) (tupleProperty_map D U hU q))
  naturality _ _ _ := by
    ext d L σ
    rfl

/-- The coloured bordisms over the small bordisms. -/
noncomputable def forgetTuples :
    colouredTuples D U hU ⟶ (Functor.const _).obj (smallSub D U).toDiagram where
  app q := Sub.lift
    (fieldBordMap (D := colouredType D (tupleProperty D U q) (tupleProperty_map D U hU q))
      (E := D) ⟨fun x ↦ x.1, continuous_fst⟩ fun _ _ h ↦ And.left h) _ fun σ ↦ by
      refine ⟨fun p ↦ ((tupleEquiv N q).symm (value σ p).2).1 0, ?_, fun p ↦ ?_⟩
      · exact (isLocallyConstant_colour (colour D (tupleProperty D U q)
          (tupleProperty_map D U hU q))
          σ).comp fun j ↦ ((tupleEquiv N q).symm j).1 0
      · exact ((StructuredFamily.str σ : TangentField _ _).isAdmissible p).2 0
  naturality _ _ _ := rfl

/-- The bordisms of one tuple over those of one property. -/
noncomputable def forgetSummand :
    tupleUnion D U hU ⟶
      (Functor.const _).obj (Sub.iUnion fun i ↦ valueSub D (U i)).toDiagram where
  app q := Local.sigmaDesc fun j ↦ Sub.lift
    (fieldBordMap (D := restrictType D (tupleProperty D U q j) (tupleProperty_map D U hU q j))
      (E := D) ⟨fun x ↦ (x : D.Value), continuous_id⟩ fun _ _ h ↦ And.left h) _ fun σ ↦
      ⟨((tupleEquiv N q).symm j).1 0,
        fun p ↦ ((StructuredFamily.str σ : TangentField _ _).isAdmissible p).2 0⟩
  naturality _ _ _ := rfl

section Resolution

variable {d : Local.Index n} {L : SimplexCategoryᵒᵖ}

/-- The colourings of a small bordism. -/
abbrev Colourings (z : ((smallSub D U).toDiagram.obj d).obj L) : Type :=
  {c : (StructuredFamily.family z.1).total → Fin (N + 1) //
    IsColouring D U (z.1 : StructuredFamily (fieldStructure D) _ _ _) c}

/-- The colourings of a small bordism form a meet semilattice. -/
noncomputable instance (z : ((smallSub D U).toDiagram.obj d).obj L) :
    SemilatticeInf (Colourings D U z) :=
  Subtype.semilatticeInf fun {_ _} h h' ↦ h.inf h'

/-- A small bordism with an increasing tuple of colourings, as a coloured bordism. -/
noncomputable def addTuple {q : SimplexCategoryᵒᵖ}
    (z : ((smallSub D U).toDiagram.obj d).obj L)
    (g : Fin (q.unop.len + 1) →o Colourings D U z) :
    (((colouredTuples D U hU).obj q).obj d).obj L :=
  let t : (StructuredFamily.family z.1).total → Tuple N q :=
    fun p ↦ ⟨fun i ↦ (g i).1 p, fun _ _ h ↦ g.monotone h p⟩
  ⟨StructuredFamily.family z.1, ({
    value := fun p ↦
      ((value (z.1 : StructuredFamily (fieldStructure D) _ _ _) p, tupleEquiv N q (t p)) :
        D.Value × _)
    continuous_value :=
      ((StructuredFamily.str z.1 : TangentField D _).continuous_value.prodMk
        ((continuous_of_discreteTopology (f := tupleEquiv N q)).comp
          ((continuous_pi fun i ↦ (g i).2.1.continuous).subtype_mk _)) :
        Continuous fun p ↦
          (value (z.1 : StructuredFamily (fieldStructure D) _ _ _) p, tupleEquiv N q (t p)))
    isAdmissible := fun p ↦ ⟨(StructuredFamily.str z.1 : TangentField D _).isAdmissible p,
      fun i ↦ by
        rw [Equiv.symm_apply_apply]
        exact (g i).2.2 p⟩ } :
      TangentField (colouredType D (tupleProperty D U q) (tupleProperty_map D U hU q)) _)⟩

variable {D U} in
/-- Coloured bordisms with the same family, values and colours are equal. -/
theorem coloured_ext {q : SimplexCategoryᵒᵖ}
    {x y : (((colouredTuples D U hU).obj q).obj d).obj L}
    (hf : StructuredFamily.family x = StructuredFamily.family y)
    (hv : ∀ p (hp : p ∈ (StructuredFamily.family x).total)
      (hp' : p ∈ (StructuredFamily.family y).total),
      (((StructuredFamily.str x : TangentField _ _).value ⟨p, hp⟩).1 : D.Value) =
        ((StructuredFamily.str y : TangentField _ _).value ⟨p, hp'⟩).1 ∧
      ((StructuredFamily.str x : TangentField _ _).value ⟨p, hp⟩).2 =
        ((StructuredFamily.str y : TangentField _ _).value ⟨p, hp'⟩).2) : x = y :=
  StructuredFamily.eq_of_value_eq hf fun p hp hp' ↦ Prod.ext (hv p hp hp').1 (hv p hp hp').2

/-- The bordisms coloured by tuples are the small bordisms with tuples of colourings. -/
noncomputable def colouringsMap (d : Local.Index n) (L : SimplexCategoryᵒᵖ) :
    choices (Colourings D U (d := d) (L := L)) ⟶
      ((transpose (colouredTuples D U hU)).obj L).obj d where
  app _ := ↾fun x ↦ addTuple D U hU x.1 x.2
  naturality _ q' α := ConcreteCategory.hom_ext _ _ fun x ↦ by
    show addTuple D U hU x.1 (x.2.comp α.unop.toOrderHom) =
      (((colouredTuples D U hU).map α).app d).app L (addTuple D U hU x.1 x.2)
    exact coloured_ext (q := q') (d := d) (L := L) hU rfl fun p hp _ ↦ ⟨rfl,
      congrArg (tupleEquiv N q') (Subtype.ext (funext fun i ↦ by
        simp only [Function.comp_apply, addTuple, value, Equiv.symm_apply_apply]
        rfl))⟩

/-- Forgetting an added tuple gives the bordism back. -/
theorem forgetTuples_addTuple {q : SimplexCategoryᵒᵖ}
    (z : ((smallSub D U).toDiagram.obj d).obj L)
    (g : Fin (q.unop.len + 1) →o Colourings D U z) :
    (((forgetTuples D U hU).app q).app d).app L (addTuple D U hU z g) = z :=
  Subtype.ext (StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl)

/-- The tuples of colourings of a small bordism are contractible. -/
theorem isWeakEquivalence_forgetTuples (L : SimplexCategoryᵒᵖ) (d : Local.Index n) :
    HigherCat.IsWeakEquivalence (((degreeAugmentation (forgetTuples D U hU)).app L).app d) := by
  have : ∀ z : ((smallSub D U).toDiagram.obj d).obj L, Nonempty (Colourings D U z) :=
    fun z ↦ let ⟨c, hc⟩ := z.2; ⟨⟨c, hc⟩⟩
  have : IsIso (colouringsMap D U hU d L) :=
    have : ∀ q, IsIso ((colouringsMap D U hU d L).app q) := fun q ↦ by
      refine (isIso_iff_bijective _).2 ⟨fun x y e ↦ ?_, fun τ ↦ ?_⟩
      · have hz : x.1 = y.1 := (forgetTuples_addTuple D U hU x.1 x.2).symm.trans
          ((congrArg (fun τ ↦ (((forgetTuples D U hU).app q).app d).app L τ) e).trans
            (forgetTuples_addTuple D U hU y.1 y.2))
        obtain ⟨z, g⟩ := x
        obtain ⟨z', g'⟩ := y
        obtain rfl : z = z' := hz
        refine congrArg (Sigma.mk _) (OrderHom.ext _ _ (funext fun i ↦ Subtype.ext
          (funext fun p ↦ ?_)))
        have e' : addTuple D U hU z g = addTuple D U hU z g' := e
        exact congrArg (fun t : Tuple N q ↦ t.1 i) ((tupleEquiv N q).injective
          (congrArg Prod.snd (StructuredFamily.value_congr e' p.2 p.2) :))
      · refine ⟨⟨((forgetTuples D U hU).app q).app d |>.app L τ,
          ⟨fun i ↦ ⟨fun p ↦ ((tupleEquiv N q).symm (value τ p).2).1 i, ?_, fun p ↦ ?_⟩,
            fun i j h p ↦ ((tupleEquiv N q).symm (value τ p).2).2 h⟩⟩, ?_⟩
        · exact (isLocallyConstant_colour
            (colour D (tupleProperty D U q) (tupleProperty_map D U hU q)) τ).comp
              fun j ↦ ((tupleEquiv N q).symm j).1 i
        · exact ((StructuredFamily.str τ : TangentField _ _).isAdmissible p).2 i
        · exact coloured_ext (q := q) (d := d) (L := L) hU rfl fun p hp _ ↦
            ⟨rfl, (tupleEquiv N q).apply_symm_apply _⟩
    NatIso.isIso_of_isIso_app _
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).1
    ((Canon.IsWeakEquivalence.comp_iff_right
      (Canon.IsWeakEquivalence.of_isIso (colouringsMap D U hU d L))).1 ?_)
  have e : colouringsMap D U hU d L ≫ ((degreeAugmentation (forgetTuples D U hU)).app L).app d =
      choicesProjection (Colourings D U) := by
    ext q x
    exact forgetTuples_addTuple D U hU x.1 x.2
  rw [e]
  exact (HigherCat.Bridge.isWeakEquivalence_iff _).2 isWeakEquivalence_choicesProjection

/-- The properties that hold everywhere on a bordism with one property. -/
abbrev Properties (z : ((Sub.iUnion fun i ↦ valueSub D (U i)).toDiagram.obj d).obj L) : Type :=
  {i : Fin (N + 1) // ∀ p, U i (value (z.1 : StructuredFamily (fieldStructure D) _ _ _) p)}

/-- A bordism with one property and a tuple of properties, as a bordism of one tuple. -/
noncomputable def addProperties {q : SimplexCategoryᵒᵖ}
    (z : ((Sub.iUnion fun i ↦ valueSub D (U i)).toDiagram.obj d).obj L)
    (g : Fin (q.unop.len + 1) →o Properties D U z) :
    ((Local.sigmaDiagram (tupleSummand D U hU q)).obj d).obj L :=
  let j := tupleEquiv N q ⟨fun i ↦ (g i).1, fun _ _ h ↦ g.monotone h⟩
  let v : C(D.Value, (restrictType D (tupleProperty D U q j)
      (tupleProperty_map D U hU q j)).Value) :=
    ⟨fun x ↦ x, continuous_id⟩
  ⟨j, mapValue (D := D) v z.1 fun p ↦
    ⟨(StructuredFamily.str z.1 : TangentField D _).isAdmissible p, fun i ↦ by
      rw [Equiv.symm_apply_apply]
      exact (g i).2 p⟩⟩

/-- The bordisms of one tuple are those of one property with a tuple of properties. -/
noncomputable def propertiesMap (d : Local.Index n) (L : SimplexCategoryᵒᵖ) :
    choices (Properties D U (d := d) (L := L)) ⟶
      ((transpose (tupleUnion D U hU)).obj L).obj d where
  app _ := ↾fun x ↦ addProperties D U hU x.1 x.2
  naturality q q' α := ConcreteCategory.hom_ext _ _ fun x ↦ by
    show addProperties D U hU x.1 (x.2.comp α.unop.toOrderHom) =
      (((tupleUnion D U hU).map α).app d).app L (addProperties D U hU x.1 x.2)
    refine summand_ext hU ?_ rfl fun _ _ _ ↦ rfl
    exact congrArg (tupleEquiv N q') (Subtype.ext (funext fun i ↦
      (congrArg (fun t : Tuple N q ↦ t.1 (α.unop.toOrderHom i))
        ((tupleEquiv N q).symm_apply_apply
          ⟨fun i ↦ (x.2 i).1, fun _ _ h ↦ x.2.monotone h⟩)).symm))

/-- Forgetting an added tuple of properties gives the bordism back. -/
theorem forgetSummand_addProperties {q : SimplexCategoryᵒᵖ}
    (z : ((Sub.iUnion fun i ↦ valueSub D (U i)).toDiagram.obj d).obj L)
    (g : Fin (q.unop.len + 1) →o Properties D U z) :
    (((forgetSummand D U hU).app q).app d).app L (addProperties D U hU z g) = z :=
  Subtype.ext (StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl)

/-- The tuples of properties of a bordism with one property are contractible. -/
theorem isWeakEquivalence_forgetSummand (L : SimplexCategoryᵒᵖ) (d : Local.Index n) :
    HigherCat.IsWeakEquivalence (((degreeAugmentation (forgetSummand D U hU)).app L).app d) := by
  have : ∀ z : ((Sub.iUnion fun i ↦ valueSub D (U i)).toDiagram.obj d).obj L,
      Nonempty (Properties D U z) := fun z ↦ let ⟨i, h⟩ := z.2; ⟨⟨i, h⟩⟩
  have : IsIso (propertiesMap D U hU d L) :=
    have : ∀ q, IsIso ((propertiesMap D U hU d L).app q) := fun q ↦ by
      refine (isIso_iff_bijective _).2 ⟨fun x y e ↦ ?_, fun τ ↦ ?_⟩
      · have hz : x.1 = y.1 := (forgetSummand_addProperties D U hU x.1 x.2).symm.trans
          ((congrArg (fun τ ↦ (((forgetSummand D U hU).app q).app d).app L τ) e).trans
            (forgetSummand_addProperties D U hU y.1 y.2))
        obtain ⟨z, g⟩ := x
        obtain ⟨z', g'⟩ := y
        obtain rfl : z = z' := hz
        refine congrArg (Sigma.mk z) (OrderHom.ext _ _ (funext fun i ↦ Subtype.ext ?_))
        exact congrArg (fun t : Tuple N q ↦ t.1 i)
          ((tupleEquiv N q).injective (congrArg Sigma.fst e :))
      · refine ⟨⟨(((forgetSummand D U hU).app q).app d).app L τ,
          ⟨fun i ↦ ⟨((tupleEquiv N q).symm τ.1).1 i, fun p ↦
            ((StructuredFamily.str τ.2 : TangentField _ _).isAdmissible p).2 i⟩,
            fun _ _ h ↦ ((tupleEquiv N q).symm τ.1).2 h⟩⟩, ?_⟩
        exact summand_ext hU ((tupleEquiv N q).apply_symm_apply τ.1) rfl fun _ _ _ ↦ rfl
    NatIso.isIso_of_isIso_app _
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).1
    ((Canon.IsWeakEquivalence.comp_iff_right
      (Canon.IsWeakEquivalence.of_isIso (propertiesMap D U hU d L))).1 ?_)
  have e : propertiesMap D U hU d L ≫ ((degreeAugmentation (forgetSummand D U hU)).app L).app d =
      choicesProjection (Properties D U) := by
    ext q x
    exact forgetSummand_addProperties D U hU x.1 x.2
  rw [e]
  exact (HigherCat.Bridge.isWeakEquivalence_iff _).2 isWeakEquivalence_choicesProjection

end Resolution

include hU in
/-- **The Gamma step of excision.** The bordisms with one of the properties map locally to the
small bordisms. -/
theorem isLocal_homOfLE_smallSub :
    Local.IsLocal (Sub.homOfLE (iUnion_valueSub_le_smallSub D U)) :=
  Local.IsLocal.of_square (a := Local.diagonal.map (colourByTuple D U hU))
    (u := augmentation (forgetSummand D U hU)) (v := augmentation (forgetTuples D U hU))
    (by ext d L z; rfl)
    (isLocal_augmentation _ (isWeakEquivalence_forgetSummand D U hU))
    (isLocal_augmentation _ (isWeakEquivalence_forgetTuples D U hU))
    (Local.isLocal_diagonal_map_of_isLocal _ fun q ↦
      isLocal_sigmaDesc_axis D (tupleProperty D U q) (tupleProperty_map D U hU q))

end CobordismLow.Opens
