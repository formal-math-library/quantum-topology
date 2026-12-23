/-
The inert morphisms of the ∞-operad AssocRL.
-/
import Canon.FactorizationHomology.IntervalAlgebra.AssocRL
import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# Inert morphisms of `AssocRL`

A morphism of the category of operators of `AssocRL` over an inert map of pointed finite sets is
coCartesian exactly when it keeps the colours.

## Main definition and result

* `ComparisonTheorems.IntervalAlgebra.AssocRL.Operators.IsInert`
* `ComparisonTheorems.IntervalAlgebra.isInertEdgeOver_assocRL_iff`
-/

universe w

open CategoryTheory InfinityCat

namespace ComparisonTheorems.IntervalAlgebra

open AssocRL

namespace AssocRL.Operators

variable {X Y Z : Operators.{w}}

/-- A morphism of operators is *inert* if every point of the target other than the base point has
exactly one preimage and this one has the same colour. -/
def IsInert (f : X ⟶ Y) : Prop :=
  (∀ j, ∃! i, Hom.map f i = some j) ∧ ∀ i j, Hom.map f i = some j → X.colour i = Y.colour j

/-- The fibre of an inert morphism has one element. -/
theorem fibre_eq_singleton {f : X ⟶ Y} (hf : ∀ j, ∃! i, Hom.map f i = some j) {i : Fin X.card}
    {j : Fin Y.card} (h : Hom.map f i = some j) : Hom.fibre f j = [i] :=
  List.perm_singleton.1 ((List.perm_ext_iff_of_nodup (Hom.nodup_fibre f j)
    (List.nodup_singleton i)).2 fun _ => (Hom.mem_fibre f).trans
      ⟨fun h' => List.mem_singleton.2 ((hf j).unique h' h), fun h' => List.mem_singleton.1 h' ▸ h⟩)

/-- The elements of fibres of an inert morphism, in the order of their images. -/
theorem filterMap_flatMap_fibre {f : X ⟶ Y} (hf : ∀ j, ∃! i, Hom.map f i = some j)
    (l : List (Fin Y.card)) : (l.flatMap (Hom.fibre f)).filterMap (Hom.map f) = l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    obtain ⟨i, hi, -⟩ := hf j
    rw [List.flatMap_cons, fibre_eq_singleton hf hi, List.singleton_append,
      List.filterMap_cons_some hi, ih]

/-- The images of elements with an image, replaced by their fibres. -/
theorem flatMap_filterMap_fibre {f : X ⟶ Y} (hf : ∀ j, ∃! i, Hom.map f i = some j)
    {l : List (Fin X.card)} (hl : ∀ i ∈ l, ∃ j, Hom.map f i = some j) :
    (l.filterMap (Hom.map f)).flatMap (Hom.fibre f) = l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨j, hj⟩ := hl i List.mem_cons_self
    rw [List.filterMap_cons_some hj, List.flatMap_cons, fibre_eq_singleton hf hj,
      List.singleton_append, ih fun i hi => hl i (List.mem_cons_of_mem _ hi)]

/-- An inert morphism is coCartesian over pointed finite sets in the sense of ordinary category
theory. -/
theorem IsInert.existsUnique {f : X ⟶ Y} (hf : IsInert f) (g : X ⟶ Z)
    (v : forget.obj Y ⟶ forget.obj Z) (hv : forget.map f ≫ v = forget.map g) :
    ∃! h : Y ⟶ Z, forget.map h = v ∧ f ≫ h = g := by
  have hv' : ∀ i, (Hom.map f i).bind v = Hom.map g i := fun i => congrFun hv i
  have hg : ∀ {k i}, i ∈ Hom.fibre g k → ∃ j, Hom.map f i = some j ∧ v j = some k :=
    fun {k i} hi => Option.bind_eq_some_iff.1 ((hv' i).trans ((Hom.mem_fibre g).1 hi))
  have hmem : ∀ {k j}, j ∈ (Hom.fibre g k).filterMap (Hom.map f) ↔ v j = some k := fun {k j} => by
    refine List.mem_filterMap.trans ⟨fun ⟨i, hi, hij⟩ => ?_, fun h => ?_⟩
    · obtain ⟨j', hj', h⟩ := hg hi
      rwa [Option.some_injective _ (hij.symm.trans hj')]
    · obtain ⟨i, hi, -⟩ := hf.1 j
      exact ⟨i, (Hom.mem_fibre g).2 ((hv' i).symm.trans (by rw [hi]; exact h)), hi⟩
  have hmul : ∀ k, IsMultimorphism Y.colour ((Hom.fibre g k).filterMap (Hom.map f))
      (Z.colour k) := fun k j hj => by
    obtain ⟨i, hi, hij⟩ := List.mem_filterMap.1 hj
    obtain ⟨h₁, h₂, h₃⟩ := Hom.isMultimorphism g k i hi
    rw [hf.2 i j hij] at h₁ h₂ h₃
    refine ⟨h₁, fun h => ?_, fun h => ?_⟩
    · obtain ⟨l, hl⟩ := List.head?_eq_some_iff.1 (h₂ h)
      rw [hl, List.filterMap_cons_some hij, List.head?_cons]
    · obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.1 (h₃ h)
      rw [hl, List.filterMap_append, List.filterMap_cons_some hij, List.filterMap_nil,
        List.getLast?_concat]
  let h : Hom Y Z := ⟨(v, fun k => (Hom.fibre g k).filterMap (Hom.map f)), fun k =>
    ⟨(Hom.nodup_fibre g k).filterMap fun i i' j hi hi' => (hf.1 j).unique hi hi', fun _ => hmem,
      hmul k⟩⟩
  refine ⟨h, ⟨rfl, Hom.ext (funext hv') (funext fun k => flatMap_filterMap_fibre hf.1
    fun i hi => (hg hi).imp fun _ => And.left)⟩, fun h' ⟨h₁, h₂⟩ => Hom.ext h₁ (funext fun k => ?_)⟩
  refine (filterMap_flatMap_fibre hf.1 (Hom.fibre h' k)).symm.trans ?_
  exact congrArg (fun g' : Hom X Z => (Hom.fibre g' k).filterMap (Hom.map f)) h₂

/-- A coCartesian morphism over an inert map keeps the colours. -/
theorem isInert_of_existsUnique {f : X ⟶ Y} (hf : ∀ j, ∃! i, Hom.map f i = some j)
    (H : ∀ ⦃Z : Operators.{w}⦄ (g : X ⟶ Z) (v : forget.obj Y ⟶ forget.obj Z),
      forget.map f ≫ v = forget.map g → ∃! h : Y ⟶ Z, forget.map h = v ∧ f ≫ h = g) :
    IsInert f := by
  refine ⟨hf, fun i j hij => ?_⟩
  choose s hs _ using id hf
  let g : Hom X (of fun j => X.colour (s j)) := ⟨f.1, fun j => ⟨Hom.nodup_fibre f j,
    fun _ => Hom.mem_fibre f, (congrArg (IsMultimorphism X.colour · (X.colour (s j)))
      (fibre_eq_singleton hf (hs j))).mpr (.singleton X.colour (s j))⟩⟩
  obtain ⟨h, ⟨hh, -⟩, -⟩ := H g (𝟙 (forget.obj Y)) (Category.comp_id _)
  obtain rfl : i = s j := (hf j).unique hij (hs j)
  have h₁ := (Hom.isMultimorphism f j (s j) ((Hom.mem_fibre f).2 hij)).1
  have h₂ := (Hom.isMultimorphism h j j ((Hom.mem_fibre h).2 (congrFun hh j))).1
  rcases h₁ with h₁ | h₁
  · exact h₁.trans (h₂.elim Eq.symm fun h => (h.trans h₁).symm)
  · exact h₁

end AssocRL.Operators

open AssocRL.Operators

variable {X Y : Operators.{w}}

/-- **The inert edges of `AssocRL`** are those of inert morphisms. -/
theorem isInertEdgeOver_assocRL_iff (f : X ⟶ Y) :
    IsInertEdgeOver assocRL.2 (ComposableArrows.mk₁ f) ↔ IsInert f :=
  ⟨fun ⟨h, h'⟩ => isInert_of_existsUnique h ((isCoCartesianEdge_nerveMap_mk₁_iff forget f).1 h'),
    fun h => ⟨h.1, (isCoCartesianEdge_nerveMap_mk₁_iff forget f).2 fun _ => h.existsUnique⟩⟩

end ComparisonTheorems.IntervalAlgebra
