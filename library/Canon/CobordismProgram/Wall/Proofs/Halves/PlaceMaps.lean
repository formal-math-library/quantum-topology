import Canon.CobordismLow.Structured.Proofs.Opens.Deform

/-!
# Maps of bordisms given on places with values

A condition on the families of bordisms that only sees their points, together with a condition on
each point's place in the ambient space and its value, cuts out bordisms with fields.  A continuous
map of such pairs to values of another kind, admissible on tangent spaces of the right dimension,
moves these bordisms without moving any point, and a continuous family of such maps gives
homotopies.  So maps of values which may read the place, for instance the distance to the wall,
model bordisms with one condition by bordisms with another.

## Main definitions

* `CobordismProgram.Walls.IsShapeProperty S`: conditions on families of bordisms kept by
  reindexing.
* `CobordismProgram.Walls.placeSub D hS P`: the bordisms with such a condition and a condition
  on places and values.
* `CobordismProgram.Walls.placeMap`: the map of diagrams of a map of places and values.

## Main results

* `CobordismProgram.Walls.isWeakEquivalence_placeMap_app`: maps with deformations both ways.
* `CobordismProgram.Walls.isWeakEquivalence_homOfLE_placeSub`: deformation retracts.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat MonoidalCategory
open CobordismLow (Local.Sub Local.Index)
open CobordismLow.Opens (fieldBord fieldBord_map_apply basePoint value)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Walls

variable {n : ℕ}

/-- A condition on families of bordisms that reindexing keeps. -/
structure IsShapeProperty
    (S : ∀ ⦃m : ℕ⦄ ⦃k : Fin n → ℕ⦄ ⦃l : ℕ⦄, BordismFamily n m k l → Prop) : Prop where
  /-- Reindexed families keep the condition. -/
  reindex : ∀ {m m' : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory}
    {ρ : BordismFamily n m k b.len}, S ρ → ∀ (φ : Fin m → Option (Fin m'))
      (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b), S (ρ.reindex φ g f)

variable {D E : FieldType n} {S : ∀ ⦃m : ℕ⦄ ⦃k : Fin n → ℕ⦄ ⦃l : ℕ⦄, BordismFamily n m k l → Prop}
  (hS : IsShapeProperty S)

section Place

variable {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}

/-- The place and the value of a family at one of its points. -/
def atPlace (τ : StructuredFamily (fieldStructure D) m k a) (p : τ.family.total) :
    Ambient n × D.Value :=
  (p.1.1, value τ p)

/-- The place and the value depend continuously on the point. -/
theorem continuous_atPlace (τ : StructuredFamily (fieldStructure D) m k a) :
    Continuous (atPlace τ) :=
  (continuous_fst.comp continuous_subtype_val).prodMk
    (τ.str : TangentField D τ.family.total).continuous_value

end Place

/-- A point of a reindexed family has the place and the value of the point under it. -/
theorem atPlace_basePoint {m m' : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory}
    (ρ : StructuredFamily (fieldStructure D) m k b) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b)
    (p : (ρ.reindex φ g f).family.total) :
    atPlace (ρ.reindex φ g f) p = atPlace ρ (basePoint ρ φ g f p) :=
  rfl

variable (D) in
/-- **The bordisms with a condition on their families and one on places and values.** -/
def placeSub (P : Ambient n × D.Value → Prop) : Local.Sub (fieldBord D) :=
  Local.Sub.ofMem
    (fun {_ _} ρ ↦
      S (ρ : StructuredFamily (fieldStructure D) _ _ _).family ∧
        ∀ p, P (atPlace (ρ : StructuredFamily (fieldStructure D) _ _ _) p))
    (fun f ρ h ↦ ⟨hS.reindex h.1 some (fun _ ↦ OrderHom.id) f.unop, fun p ↦
      h.2 (basePoint (ρ : StructuredFamily (fieldStructure D) _ _ _) _ _ _ p)⟩)
    fun a _ ρ h ↦ by
      rw [fieldBord_map_apply]
      exact ⟨hS.reindex h.1 _ _ _, fun p ↦
        h.2 (basePoint (ρ : StructuredFamily (fieldStructure D) _ _ _) _ _ _ p)⟩

variable {P : Ambient n × D.Value → Prop} {Q : Ambient n × E.Value → Prop}

/-- A stronger condition on places and values gives a smaller subdiagram. -/
theorem placeSub_mono {P' : Ambient n × D.Value → Prop} (h : ∀ x, P x → P' x) :
    placeSub D hS P ≤ placeSub D hS P' :=
  fun _ _ _ hz ↦ ⟨hz.1, fun p ↦ h _ (hz.2 p)⟩

/-- A map of places and values is admissible when it keeps admissibility on subspaces of the
dimension of the bordisms. -/
def IsPlaceMap (v : C({x : Ambient n × D.Value // P x}, E.Value)) : Prop :=
  ∀ (W : Submodule ℝ (Ambient n)) (x : {x : Ambient n × D.Value // P x}),
    FiniteDimensional ℝ W → Module.finrank ℝ W = n → D.IsAdmissible W x.1.2 →
      E.IsAdmissible W (v x)

/-- The map of places and values at a time of a family of them. -/
def placeAt (v : C(I × {x : Ambient n × D.Value // P x}, E.Value)) (t : I) :
    C({x : Ambient n × D.Value // P x}, E.Value) :=
  v.comp ⟨fun x ↦ (t, x), continuous_const.prodMk continuous_id⟩

section Family

variable {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}

/-- A family with the field moved, at each parameter, by a map of places and values at a time. -/
def placeMove (v : C(I × {x : Ambient n × D.Value // P x}, E.Value))
    (hv : ∀ t, IsPlaceMap (placeAt v t)) (u : C(TopologicalSimplex a.len, I))
    (τ : StructuredFamily (fieldStructure D) m k a) (h : ∀ p, P (atPlace τ p)) :
    StructuredFamily (fieldStructure E) m k a :=
  ⟨τ.family, ({
    value := fun p ↦ v (u p.1.2, ⟨atPlace τ p, h p⟩)
    continuous_value := v.continuous.comp
      ((u.continuous.comp (continuous_snd.comp continuous_subtype_val)).prodMk
        ((continuous_atPlace τ).subtype_mk _))
    isAdmissible := fun p ↦
      let r := τ.family.finrank_verticalTangent_total p.2
      hv _ _ _ r.2 r.1 ((τ.str : TangentField D τ.family.total).isAdmissible p) } :
    TangentField E τ.family.total)⟩

/-- A family with the field composed with a map of places and values. -/
def applyPlace (v : C({x : Ambient n × D.Value // P x}, E.Value)) (hv : IsPlaceMap v)
    (τ : StructuredFamily (fieldStructure D) m k a) (h : ∀ p, P (atPlace τ p)) :
    StructuredFamily (fieldStructure E) m k a :=
  ⟨τ.family, ({
    value := fun p ↦ v ⟨atPlace τ p, h p⟩
    continuous_value := v.continuous.comp ((continuous_atPlace τ).subtype_mk _)
    isAdmissible := fun p ↦
      let r := τ.family.finrank_verticalTangent_total p.2
      hv _ _ r.2 r.1 ((τ.str : TangentField D τ.family.total).isAdmissible p) } :
    TangentField E τ.family.total)⟩

end Family

/-- A map of places and values keeps the place: the new pair. -/
def withPlace (v : C({x : Ambient n × D.Value // P x}, E.Value))
    (x : {x : Ambient n × D.Value // P x}) : Ambient n × E.Value :=
  (x.1.1, v x)

/-- **The map of bordisms of a map of places and values**: it moves no point. -/
def placeMap (v : C({x : Ambient n × D.Value // P x}, E.Value)) (hv : IsPlaceMap v)
    (hQ : ∀ x, Q (withPlace v x)) : (placeSub D hS P).toDiagram ⟶ (placeSub E hS Q).toDiagram where
  app _ :=
    { app := fun _ ↦ ↾fun z ↦
        ⟨applyPlace v hv (z.1 : StructuredFamily (fieldStructure D) _ _ _) z.2.2,
          z.2.1, fun p ↦ hQ ⟨_, z.2.2 p⟩⟩
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := rfl

/-- The homotopy of a family of maps of places and values, at an index. -/
def placeDeform (v : C(I × {x : Ambient n × D.Value // P x}, E.Value))
    (hv : ∀ t, IsPlaceMap (placeAt v t)) (hQ : ∀ t x, Q (withPlace (placeAt v t) x))
    (d : Local.Index n) :
    (placeSub D hS P).toDiagram.obj d ⊗ Δ[1] ⟶ (placeSub E hS Q).toDiagram.obj d where
  app _ := ↾fun z ↦
    ⟨placeMove v hv (edgeParam z.2) (z.1.1 : StructuredFamily (fieldStructure D) _ _ _) z.1.2.2,
      z.1.2.1, fun p ↦ hQ _ ⟨_, z.1.2.2 p⟩⟩
  naturality L L' f := ConcreteCategory.hom_ext _ _ fun z ↦ by
    refine Subtype.ext (StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ ?_)
    exact congrArg (fun t : I ↦ v (t, _)) (DFunLike.congr_fun (edgeParam_map f z.2) p.2)

/-- **A family of maps of places and values joins the maps at its ends**, on admissible
values. -/
theorem homotopyClass_placeMap_eq (v : C(I × {x : Ambient n × D.Value // P x}, E.Value))
    {v₀ v₁ : C({x : Ambient n × D.Value // P x}, E.Value)}
    {hv₀ : IsPlaceMap v₀} {hv₁ : IsPlaceMap v₁} {hQ₀ : ∀ x, Q (withPlace v₀ x)}
    {hQ₁ : ∀ x, Q (withPlace v₁ x)}
    (h₀ : ∀ (W : Submodule ℝ (Ambient n)) x, D.IsAdmissible W x.1.2 → v (0, x) = v₀ x)
    (h₁ : ∀ (W : Submodule ℝ (Ambient n)) x, D.IsAdmissible W x.1.2 → v (1, x) = v₁ x)
    (hv : ∀ t, IsPlaceMap (placeAt v t)) (hQ : ∀ t x, Q (withPlace (placeAt v t) x))
    (d : Local.Index n) :
    HomotopyClass.mk ((placeMap hS v₀ hv₀ hQ₀).app d) =
      HomotopyClass.mk ((placeMap hS v₁ hv₁ hQ₁).app d) := by
  refine HomotopyClass.mk_eq_of_homotopy
    { h := placeDeform hS v hv hQ d
      h₀ := ?_
      h₁ := ?_
      rel := ?_ }
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    refine Subtype.ext (StructuredFamily.eq_of_value_eq ?_ fun p hp hp' ↦ ?_)
    · rfl
    have e : edgeParam ((SSet.ι₀ : (placeSub D hS P).toDiagram.obj d ⟶ _).app L z).2 p.2 =
        (0 : I) :=
      Subtype.ext (edgeParam_ι₀ z p.2)
    exact (congrArg (fun t : I ↦ v (t, _)) e).trans
      (h₀ _ _ ((z.1.2 : TangentField D _).isAdmissible ⟨p, hp'⟩))
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    refine Subtype.ext (StructuredFamily.eq_of_value_eq ?_ fun p hp hp' ↦ ?_)
    · rfl
    have e : edgeParam ((SSet.ι₁ : (placeSub D hS P).toDiagram.obj d ⟶ _).app L z).2 p.2 =
        (1 : I) :=
      Subtype.ext (edgeParam_ι₁ z p.2)
    exact (congrArg (fun t : I ↦ v (t, _)) e).trans
      (h₁ _ _ ((z.1.2 : TangentField D _).isAdmissible ⟨p, hp'⟩))
  · ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- The identity of the places and values with a condition, as a map to values. -/
def keepValue : C({x : Ambient n × D.Value // P x}, D.Value) :=
  ⟨fun x ↦ x.1.2, continuous_snd.comp continuous_subtype_val⟩

/-- **Maps with deformations both ways.** A map of places and values `i` with a map `r` back such
that `r` after `i` and `i` after `r` are joined to the identities by families of such maps, on
admissible values, gives a weak equivalence at every index. -/
theorem isWeakEquivalence_placeMap_app
    (i : C({x : Ambient n × D.Value // P x}, E.Value)) (hi : IsPlaceMap i)
    (hiQ : ∀ x, Q (withPlace i x))
    (r : C({x : Ambient n × E.Value // Q x}, D.Value)) (hr : IsPlaceMap r)
    (hrP : ∀ x, P (withPlace r x))
    (G : C(I × {x : Ambient n × D.Value // P x}, D.Value))
    (hG : ∀ t, IsPlaceMap (placeAt G t)) (hGP : ∀ t x, P (withPlace (placeAt G t) x))
    (hG₀ : ∀ (W : Submodule ℝ (Ambient n)) x, D.IsAdmissible W x.1.2 → G (0, x) = x.1.2)
    (hG₁ : ∀ (W : Submodule ℝ (Ambient n)) x, D.IsAdmissible W x.1.2 →
      G (1, x) = r ⟨withPlace i x, hiQ x⟩)
    (H : C(I × {x : Ambient n × E.Value // Q x}, E.Value))
    (hH : ∀ t, IsPlaceMap (placeAt H t)) (hHQ : ∀ t x, Q (withPlace (placeAt H t) x))
    (hH₀ : ∀ (W : Submodule ℝ (Ambient n)) x, E.IsAdmissible W x.1.2 → H (0, x) = x.1.2)
    (hH₁ : ∀ (W : Submodule ℝ (Ambient n)) x, E.IsAdmissible W x.1.2 →
      H (1, x) = i ⟨withPlace r x, hrP x⟩)
    (d : Local.Index n) :
    HigherCat.IsWeakEquivalence ((placeMap hS i hi hiQ).app d) := by
  have hcD : Continuous fun x : {x : Ambient n × D.Value // P x} ↦ withPlace i x :=
    (continuous_fst.comp continuous_subtype_val).prodMk i.continuous
  have hcE : Continuous fun x : {x : Ambient n × E.Value // Q x} ↦ withPlace r x :=
    (continuous_fst.comp continuous_subtype_val).prodMk r.continuous
  refine isWeakEquivalence_of_homotopyInverse _ ((placeMap hS r hr hrP).app d) ?_ ?_
  · refine Eq.trans ?_ ((homotopyClass_placeMap_eq hS G (v₀ := keepValue)
      (v₁ := r.comp ⟨fun x ↦ ⟨withPlace i x, hiQ x⟩, hcD.subtype_mk _⟩)
      (hv₀ := fun _ _ _ _ h ↦ h)
      (hv₁ := fun W x h₁ h₂ h ↦ hr W ⟨withPlace i x, hiQ x⟩ h₁ h₂ (hi W x h₁ h₂ h))
      (hQ₀ := fun x ↦ x.2) (hQ₁ := fun x ↦ hrP ⟨withPlace i x, hiQ x⟩)
      hG₀ hG₁ hG hGP d).symm.trans ?_)
    · rfl
    · rfl
  · refine Eq.trans ?_ ((homotopyClass_placeMap_eq hS H (v₀ := keepValue)
      (v₁ := i.comp ⟨fun x ↦ ⟨withPlace r x, hrP x⟩, hcE.subtype_mk _⟩)
      (hv₀ := fun _ _ _ _ h ↦ h)
      (hv₁ := fun W x h₁ h₂ h ↦ hi W ⟨withPlace r x, hrP x⟩ h₁ h₂ (hr W x h₁ h₂ h))
      (hQ₀ := fun x ↦ x.2) (hQ₁ := fun x ↦ hiQ ⟨withPlace r x, hrP x⟩)
      hH₀ hH₁ hH hHQ d).symm.trans ?_)
    · rfl
    · rfl

/-- **Deformation retracts.** When the places and values with a condition deform through
admissible values with it, keeping a stronger one, into those with the stronger one, the bordisms
with the stronger include by a weak equivalence into those with the weaker. -/
theorem isWeakEquivalence_homOfLE_placeSub {P' : Ambient n × D.Value → Prop}
    (hP : ∀ x, P x → P' x)
    (H : C(I × {x : Ambient n × D.Value // P' x}, D.Value))
    (hH : ∀ t, IsPlaceMap (placeAt H t)) (hH' : ∀ t x, P' (withPlace (placeAt H t) x))
    (hkeep : ∀ t (x : {x : Ambient n × D.Value // P' x}), P x.1 →
      P (withPlace (placeAt H t) x))
    (h₀ : ∀ (W : Submodule ℝ (Ambient n)) x, D.IsAdmissible W x.1.2 → H (0, x) = x.1.2)
    (h₁ : ∀ x, P (withPlace (placeAt H 1) x)) (d : Local.Index n) :
    HigherCat.IsWeakEquivalence ((Local.Sub.homOfLE (placeSub_mono hS hP)).app d) := by
  have e : Local.Sub.homOfLE (placeSub_mono hS hP) =
      placeMap hS (keepValue (P := P)) (fun _ _ _ _ h ↦ h) fun x ↦ hP _ x.2 := rfl
  rw [e]
  refine isWeakEquivalence_placeMap_app hS keepValue (fun _ _ _ _ h ↦ h) (fun x ↦ hP _ x.2)
    (placeAt H 1) (hH 1) h₁
    (H.comp ⟨fun z ↦ (z.1, ⟨z.2.1, hP _ z.2.2⟩),
      continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)⟩)
    (fun t W x ↦ hH t W ⟨x.1, hP _ x.2⟩) (fun t x ↦ hkeep t ⟨x.1, hP _ x.2⟩ x.2)
    (fun W x h ↦ h₀ W _ h) (fun _ _ _ ↦ rfl) H hH hH' h₀ (fun _ _ _ ↦ rfl) d

end CobordismProgram.Walls
