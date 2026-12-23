import Canon.CobordismLow.Structured.Proofs.One.Circles.Setting

/-!
# Colours of bordisms with tangential structures

An equivariant continuous map of colour spaces carries tangential structures along, and so does
evaluation at the parameter of colours which are singular simplices.  With singular simplices as
discrete colours the bordisms without compact pieces form a simplicial diagram, and evaluation is a
map from its diagonal to the bordisms with structures in the space itself.

## Main definitions

* `CobordismLow.DimensionOne.mapColour`: change of colours of tangential structures.
* `CobordismLow.DimensionOne.SingColour P q`: singular simplices of `P` as a discrete colour space.
* `CobordismLow.DimensionOne.singColours P`: the simplicial diagram of open bordisms coloured by
  singular simplices.
* `CobordismLow.DimensionOne.evalColours P`: evaluation of the colours at the parameters.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat

namespace CobordismLow.DimensionOne

open Local

variable {P Q R : Type} [MulAction (Matrix.orthogonalGroup (Fin 1) ℝ) P]
  [MulAction (Matrix.orthogonalGroup (Fin 1) ℝ) Q] [MulAction (Matrix.orthogonalGroup (Fin 1) ℝ) R]

/-- An equivariant map of colours on classes of colours and vectors. -/
def mapClassColour (c : P →[Matrix.orthogonalGroup (Fin 1) ℝ] Q) :
    Quotient (structureClassSetoid (n := 1) P) → Quotient (structureClassSetoid (n := 1) Q) :=
  Quotient.map (fun x ↦ (c x.1, x.2)) fun _ _ ⟨g, h₁, h₂⟩ ↦
    ⟨g, (map_smul c g _).symm.trans (congrArg c h₁), h₂⟩

/-- Changes of colours in succession. -/
theorem mapClassColour_mapClassColour (c : P →[Matrix.orthogonalGroup (Fin 1) ℝ] Q)
    (c' : Q →[Matrix.orthogonalGroup (Fin 1) ℝ] R)
    (v : Quotient (structureClassSetoid (n := 1) P)) :
    mapClassColour c' (mapClassColour c v) = mapClassColour (c'.comp c) v :=
  Quotient.inductionOn v fun _ ↦ rfl

/-- The identity changes no class. -/
theorem mapClassColour_id (c : P →[Matrix.orthogonalGroup (Fin 1) ℝ] P) (hc : ∀ u, c u = u)
    (v : Quotient (structureClassSetoid (n := 1) P)) : mapClassColour c v = v :=
  Quotient.inductionOn v fun x ↦ congrArg (Quotient.mk _) (Prod.ext (hc x.1) rfl)

variable [TopologicalSpace P] [ContinuousConstSMul (Matrix.orthogonalGroup (Fin 1) ℝ) P]
  [TopologicalSpace Q] [ContinuousConstSMul (Matrix.orthogonalGroup (Fin 1) ℝ) Q]
  [TopologicalSpace R] [ContinuousConstSMul (Matrix.orthogonalGroup (Fin 1) ℝ) R]

omit [ContinuousConstSMul (Matrix.orthogonalGroup (Fin 1) ℝ) Q] in
/-- A continuous family of equivariant maps of colours moves classes continuously. -/
theorem continuous_mapClassColour {X : Type} [TopologicalSpace X]
    (c : X → P →[Matrix.orthogonalGroup (Fin 1) ℝ] Q)
    (hc : Continuous fun q : X × P ↦ c q.1 q.2) :
    Continuous fun q : X × Quotient (structureClassSetoid (n := 1) P) ↦
      mapClassColour (c q.1) q.2 := by
  refine (IsOpenQuotientMap.id.prodMap isOpenQuotientMap_class).continuous_comp_iff.1 ?_
  exact continuous_quotient_mk'.comp
    ((hc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd))

/-- A change of colours keeps the vectors admissible. -/
theorem isAdmissible_mapClassColour (c : P →[Matrix.orthogonalGroup (Fin 1) ℝ] Q)
    {W : Submodule ℝ (Canon.Bordism.Ambient 1)}
    {v : Quotient (structureClassSetoid (n := 1) P)}
    (h : (structureClassType 1 P).IsAdmissible W v) :
    (structureClassType 1 Q).IsAdmissible W (mapClassColour c v) := by
  induction v using Quotient.inductionOn with | _ x =>
  obtain ⟨u, w⟩ := x
  intro u' w' e
  obtain ⟨g, -, rfl⟩ := Quotient.exact e
  exact h (g • u) _ (Quotient.sound (s := structureClassSetoid P) ⟨g, rfl, rfl⟩)

section Field

variable {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory}
  (c : Canon.TopologicalSimplex a.len → P →[Matrix.orthogonalGroup (Fin 1) ℝ] Q)
  (hc : Continuous fun q : _ × P ↦ c q.1 q.2)

/-- A family of changes of colours over the parameters, applied to a tangential structure. -/
noncomputable def recolourField
    (σ : StructuredFamily (fieldStructure (structureClassType 1 P)) m k a) :
    StructuredFamily (fieldStructure (structureClassType 1 Q)) m k a :=
  let φ : TangentField (structureClassType 1 P) σ.family.total := σ.str
  let ψ : TangentField (structureClassType 1 Q) σ.family.total :=
    { value := fun p ↦ mapClassColour (c p.1.2) (φ.value p)
      continuous_value := (continuous_mapClassColour c hc).comp
        ((continuous_snd.comp continuous_subtype_val).prodMk φ.continuous_value)
      isAdmissible := fun p ↦ isAdmissible_mapClassColour _ (φ.isAdmissible p) }
  ⟨σ.family, ψ⟩

end Field

/-- A change of colours of tangential structures, as a map of diagrams. -/
noncomputable def mapColour (c : P →[Matrix.orthogonalGroup (Fin 1) ℝ] Q) (hc : Continuous c) :
    fieldBord (structureClassType 1 P) ⟶ fieldBord (structureClassType 1 Q) where
  app _ :=
    { app := fun _ ↦ ↾fun σ ↦ recolourField (fun _ ↦ c) (hc.comp continuous_snd) σ
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := rfl

/-- A change of colours of the bordisms without compact pieces. -/
noncomputable def mapOpenColour (c : P →[Matrix.orthogonalGroup (Fin 1) ℝ] Q) (hc : Continuous c) :
    openFieldBord (structureClassType 1 P) ⟶ openFieldBord (structureClassType 1 Q) :=
  Local.Sub.lift (openFieldι _ ≫ mapColour c hc) _ fun z ↦ z.2

/-- The singular simplices of a space, as a discrete space of colours. -/
def SingColour (P : Type) [TopologicalSpace P] (q : SimplexCategory) : Type :=
  C(Canon.TopologicalSimplex q.len, P)

namespace SingColour

variable {q q' : SimplexCategory}

instance : FunLike (SingColour P q) (Canon.TopologicalSimplex q.len) P :=
  inferInstanceAs (FunLike C(Canon.TopologicalSimplex q.len, P) _ _)

instance : TopologicalSpace (SingColour P q) := ⊥

instance : DiscreteTopology (SingColour P q) := ⟨rfl⟩

noncomputable instance : MulAction (Matrix.orthogonalGroup (Fin 1) ℝ) (SingColour P q) :=
  inferInstanceAs
    (MulAction (Matrix.orthogonalGroup (Fin 1) ℝ) C(Canon.TopologicalSimplex q.len, P))

instance : ContinuousConstSMul (Matrix.orthogonalGroup (Fin 1) ℝ) (SingColour P q) :=
  ⟨fun _ ↦ continuous_of_discreteTopology⟩

/-- A singular simplex seen at a face or degeneracy. -/
noncomputable def restrict (f : q ⟶ q') :
    SingColour P q' →[Matrix.orthogonalGroup (Fin 1) ℝ] SingColour P q where
  toFun u := ContinuousMap.comp u (Canon.TopologicalSimplex.map f)
  map_smul' _ _ := rfl

/-- The value of a singular simplex at a parameter. -/
def eval (s : Canon.TopologicalSimplex q.len) :
    SingColour P q →[Matrix.orthogonalGroup (Fin 1) ℝ] P where
  toFun u := u s
  map_smul' _ _ := rfl

/-- Evaluation is continuous in the parameter and the simplex. -/
theorem continuous_eval :
    Continuous fun x : Canon.TopologicalSimplex q.len × SingColour P q ↦ eval x.1 x.2 :=
  continuous_prod_of_discrete_right.2 fun u ↦ map_continuous (F := C(_, P)) u

end SingColour

variable (P) in
/-- The bordisms without compact pieces coloured by singular simplices, as a simplicial
diagram. -/
noncomputable def singColours : SimplexCategoryᵒᵖ ⥤ Diagram where
  obj q := openFieldBord (structureClassType 1 (SingColour P q.unop))
  map f := mapOpenColour (SingColour.restrict f.unop) continuous_of_discreteTopology
  map_id q := by
    ext d L z
    refine Subtype.ext (StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦
      mapClassColour_id _ (fun u ↦ ?_) _)
    refine ContinuousMap.ext fun s ↦ congrArg (u : _ → P) ?_
    rw [show (𝟙 q : q ⟶ q).unop = 𝟙 q.unop from rfl, Canon.TopologicalSimplex.map_id]
    rfl
  map_comp {q q' q''} f g := by
    ext d L z
    refine Subtype.ext (StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ ?_)
    refine Eq.trans ?_ (mapClassColour_mapClassColour _ _ _).symm
    refine congrArg (fun c ↦ mapClassColour c _) (MulActionHom.ext fun u ↦ ?_)
    refine ContinuousMap.ext fun s ↦ congrArg (u : _ → P) ?_
    rw [show (f ≫ g).unop = g.unop ≫ f.unop from rfl, Canon.TopologicalSimplex.map_comp]
    rfl

/-- The family beneath an image depends on the family beneath alone. -/
private theorem family_map {D E : FieldType 1} {d d' : Index} (u : d ⟶ d') {L : SimplexCategoryᵒᵖ}
    (σ : ((fieldBord D).obj d).obj L) (τ : ((fieldBord E).obj d).obj L)
    (h : StructuredFamily.family σ = StructuredFamily.family τ) :
    StructuredFamily.family (((fieldBord D).map u).app L σ) =
      StructuredFamily.family (((fieldBord E).map u).app L τ) := by
  obtain ⟨σ, φ⟩ := σ
  obtain ⟨τ, ψ⟩ := τ
  obtain rfl : σ = τ := h
  rfl

variable (P) in
/-- Evaluation of the colours at the parameters: from the diagonal of the bordisms coloured by
singular simplices to the bordisms with structures in the space. -/
noncomputable def evalColours :
    diagonal.obj (singColours P) ⟶ openFieldBord (structureClassType 1 P) where
  app d :=
    { app := fun L ↦ ↾fun z ↦
        ⟨recolourField SingColour.eval SingColour.continuous_eval z.1, z.2⟩
      naturality := fun L L' f ↦ by
        ext z
        refine Subtype.ext (StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ ?_)
        change mapClassColour (SingColour.eval _) (mapClassColour (SingColour.restrict f.unop) _) =
          mapClassColour (SingColour.eval _) _
        refine (mapClassColour_mapClassColour _ _ _).trans ?_
        rfl }
  naturality d d' u := by
    ext L z
    refine Subtype.ext (StructuredFamily.eq_of_value_eq ?_ fun p hp hp' ↦ ?_)
    · exact family_map u _ (recolourField SingColour.eval SingColour.continuous_eval z.1) rfl
    refine congrArg (fun s ↦ mapClassColour (SingColour.eval s) _) ?_
    change p.2 = Canon.TopologicalSimplex.map (𝟙 _) (Canon.TopologicalSimplex.map (𝟙 _) p.2)
    simp only [Canon.TopologicalSimplex.map_id]
    rfl

end CobordismLow.DimensionOne
