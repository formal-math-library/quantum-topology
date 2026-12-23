import Canon.CobordismLow.Structured.Proofs.Opens.Relabel

/-!
# Coloured bordisms and their pieces of one colour

A bordism with coloured fields is the disjoint union of its pieces of each colour.  The pieces of
one colour form a map of diagrams to the bordisms with fields restricted as that colour says,
split by the map which gives every point that colour.

## Main definitions

* `CobordismLow.Opens.Coloured D P hP`: the diagram of coloured bordisms.
* `CobordismLow.Opens.axis`: colouring a bordism with one colour.
* `CobordismLow.Opens.keep`, `select`: the pieces of one colour.
-/

open CategoryTheory Simplicial Opposite Canon Canon.Bordism HigherCat

namespace CobordismLow.Opens

variable {n m m' : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory} (D : FieldType n) {J : Type}
  [TopologicalSpace J] (P : J → D.Value → Prop)
  (hP : ∀ j L x, P j x → P j (D.map L x))

/-- The diagram of bordisms with coloured fields. -/
noncomputable abbrev Coloured : Local.Diagram n :=
  fieldBord (colouredType D P hP)

/-- The colour of a value. -/
def colour : C((colouredType D P hP).Value, J) :=
  ⟨fun x ↦ x.2, continuous_snd⟩

/-- The value without its colour, as a value restricted as a colour says. -/
def forgetColour (j : J) :
    C((colouredType D P hP).Value, (restrictType D (P j) (hP j)).Value) :=
  ⟨fun x ↦ x.1, continuous_fst⟩

/-- The value with a given colour. -/
def addColour (j : J) :
    C((restrictType D (P j) (hP j)).Value, (colouredType D P hP).Value) :=
  ⟨fun x ↦ ((x, j) : D.Value × J), (continuous_id.prodMk continuous_const :
    Continuous fun x : D.Value ↦ (x, j))⟩

/-- Colouring the bordisms allowed for a colour by that colour. -/
noncomputable def axis (j : J) :
    fieldBord (restrictType D (P j) (hP j)) ⟶ Coloured D P hP :=
  fieldBordMap (addColour D P hP j) fun _ _ h ↦ h

variable [DiscreteTopology J] [DecidableEq J]

/-- The pieces of one colour, with their colour. -/
noncomputable def keep (j : J)
    (σ : StructuredFamily (fieldStructure (colouredType D P hP)) m k a) :
    StructuredFamily (fieldStructure (colouredType D P hP)) m k a :=
  relabel (colour D P hP) σ fun β i ↦ if i = j then some β else none

/-- The kept pieces have the colour. -/
theorem colour_keep (j : J) (σ : StructuredFamily (fieldStructure (colouredType D P hP)) m k a)
    (p : (keep D P hP j σ).family.total) : (value (keep D P hP j σ) p).2 = j := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨γ, β, hβ, e⟩ := Set.mem_iUnion.1 hp
  rw [show value (keep D P hP j σ) ⟨p, hp⟩ = value σ ⟨p, σ.family.mem_total_of_mem_part hβ⟩ from
    value_relabel _ _ _ _ _]
  exact (ite_eq_iff.1 e).elim (fun h ↦ h.1) fun h ↦ nomatch h.2

/-- Keeping the pieces of one colour commutes with reindexing. -/
theorem keep_reindex (j : J) (σ : StructuredFamily (fieldStructure (colouredType D P hP)) m k b)
    (ψ : Fin m → Option (Fin m')) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    (keep D P hP j σ).reindex ψ g f = keep D P hP j (σ.reindex ψ g f) :=
  relabel_reindex (colour D P hP) ψ ψ g f fun β p hp ↦ by
    generalize colour D P hP (value σ ⟨p, σ.family.mem_total_of_mem_part hp⟩) = i
    by_cases h : i = j <;> simp [h]

/-- The pieces of one colour, as bordisms with restricted fields. -/
noncomputable def selectFamily (j : J)
    (σ : StructuredFamily (fieldStructure (colouredType D P hP)) m k a) :
    StructuredFamily (fieldStructure (restrictType D (P j) (hP j))) m k a :=
  mapValue (forgetColour D P hP j) (keep D P hP j σ) fun p ↦ by
    have h := ((keep D P hP j σ).str : TangentField _ _).isAdmissible p
    exact ⟨h.1, Eq.mp (congrArg (fun i ↦ P i (value (keep D P hP j σ) p).1)
      (colour_keep D P hP j σ p)) h.2⟩

/-- Selecting a colour commutes with reindexing. -/
theorem selectFamily_reindex (j : J)
    (σ : StructuredFamily (fieldStructure (colouredType D P hP)) m k b)
    (ψ : Fin m → Option (Fin m')) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    selectFamily D P hP j (σ.reindex ψ g f) = (selectFamily D P hP j σ).reindex ψ g f := by
  have e := keep_reindex D P hP j σ ψ g f
  exact StructuredFamily.eq_of_value_eq (congrArg Sigma.fst e).symm fun p hp hp' ↦
    congrArg (fun x : D.Value × J ↦ x.1) (StructuredFamily.value_congr e hp' hp).symm

/-- The map of diagrams selecting the pieces of one colour. -/
noncomputable def select (j : J) :
    Coloured D P hP ⟶ fieldBord (restrictType D (P j) (hP j)) where
  app _ :=
    { app := fun _ ↦ ↾fun σ ↦ selectFamily D P hP j σ
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun σ ↦
        selectFamily_reindex D P hP j σ _ _ f.unop }
  naturality d d' u := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ by
    refine (congrArg (selectFamily D P hP j) (fieldBord_map_apply u σ)).trans ?_
    refine (selectFamily_reindex D P hP j _ _ _ _).trans ?_
    exact (fieldBord_map_apply u _).symm)

/-- The kept pieces are the selected ones coloured by their colour. -/
theorem keep_eq_axis_select (j : J)
    (σ : StructuredFamily (fieldStructure (colouredType D P hP)) m k a) :
    keep D P hP j σ = mapValue (addColour D P hP j) (selectFamily D P hP j σ)
      fun p ↦ ((selectFamily D P hP j σ).str : TangentField _ _).isAdmissible p :=
  StructuredFamily.eq_of_value_eq rfl fun p hp _ ↦
    Prod.ext rfl (colour_keep D P hP j σ ⟨p, hp⟩)

/-- Selecting the colour of a bordism of one colour gives it back. -/
theorem selectFamily_mapValue_self (j : J)
    (σ : StructuredFamily (fieldStructure (restrictType D (P j) (hP j))) m k a)
    (h : ∀ p : σ.family.total, (colouredType D P hP).IsAdmissible
      (verticalTangent σ.family.total p.1) (addColour D P hP j (value σ p))) :
    selectFamily D P hP j (mapValue (addColour D P hP j) σ h) = σ := by
  have e : keep D P hP j (mapValue (addColour D P hP j) σ h) =
      mapValue (addColour D P hP j) σ h :=
    relabel_self _ _ fun _ _ _ ↦ if_pos rfl
  exact StructuredFamily.eq_of_value_eq (congrArg Sigma.fst e :) fun p hp hp' ↦
    congrArg (fun x : D.Value × J ↦ x.1) (StructuredFamily.value_congr e hp hp')

/-- An axis followed by the selection of its colour is the identity. -/
theorem axis_select_self (j : J) : axis D P hP j ≫ select D P hP j = 𝟙 _ := by
  ext d L σ
  exact selectFamily_mapValue_self D P hP j σ _

end CobordismLow.Opens
