import Canon.CobordismProgram.CobordismCategory

/-!
# Change of the bundle of structures in the cobordism category

A continuous map between the total spaces of two bundles that is a linear isomorphism of each
fibre onto a fibre carries structures of one bundle to structures of the other, hence objects and
bordisms of one cobordism category to those of the other, and it gives a map of the classifying
spaces.

## Main results

* `CobordismProgram.exists_classifyingSpace_map`: a fibrewise isomorphism of bundles gives a map
  of the classifying spaces that sends each object to the object with the composed structure.
-/

open CategoryTheory Bundle HigherBord

noncomputable section

namespace CobordismProgram

variable {X X' : Type} {F F' : Type} {E : X → Type} {E' : X' → Type}
  {r k l m d : ℕ}

/-- A triple with the value of its structure composed with a map of total spaces. -/
def changeValue (Φ : TotalSpace F E → TotalSpace F' E') (z : GraphInf F E k l) :
    GraphInf F' E' k l :=
  (z.1, Φ z.2)

theorem changeValue_translate (Φ : TotalSpace F E → TotalSpace F' E') (c : ℝ)
    (z : GraphInf F E 1 l) :
    changeValue Φ (graphTranslate c z) = graphTranslate c (changeValue Φ z) :=
  rfl

theorem map_preimage_changeValue (Φ : TotalSpace F E → TotalSpace F' E')
    (f : Fin (m + 1) → Fin (l + 1)) (G : Set (GraphInf F E k l)) :
    GraphInf.map f ⁻¹' (changeValue Φ '' G) =
      changeValue Φ '' (GraphInf.map f ⁻¹' G) := by
  ext z
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    refine ⟨(z.1, y.2), ?_, Prod.ext rfl h₂⟩
    have : GraphInf.map f (z.1, y.2) = y := Prod.ext h₁.symm rfl
    exact this.symm ▸ hy
  · rintro ⟨y, hy, rfl⟩
    exact ⟨GraphInf.map f y, hy, rfl⟩

variable [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, AddCommGroup (E' x)] [∀ x, Module ℝ (E' x)] [TopologicalSpace (TotalSpace F' E')]
  {Φ : TotalSpace F E → TotalSpace F' E'} (hΦ : Continuous Φ)
  (hΦL : ∀ x : X, ∃ (b : X') (L : E x ≃ₗ[ℝ] E' b),
    ∀ v : E x, Φ (TotalSpace.mk' F x v) = TotalSpace.mk' F' b (L v))

include hΦ hΦL

/-- A structured family stays one when its structure is composed with a fibrewise isomorphism. -/
theorem IsStructuredFamily.changeValue {Ω : Set ((Fin k → ℝ) × ExtSimplex l)}
    {G : Set (GraphInf F E k l)} (h : IsStructuredFamily F E d Ω G) :
    IsStructuredFamily F' E' d Ω (CobordismProgram.changeValue Φ '' G) := by
  refine h.of_forall_local fun U _ r M f hM ⟨hc, hL⟩ hG => ⟨r, M, Φ ∘ f, hM,
    ⟨hΦ.comp hc, fun x => ?_⟩, ?_⟩
  · obtain ⟨b, L, hb⟩ := hL x
    obtain ⟨b', L', hb'⟩ := hΦL b
    exact ⟨b', L.trans L', fun v => (congrArg Φ (hb v)).trans (hb' (L v))⟩
  · refine (Set.range_comp (CobordismProgram.changeValue Φ) fun q : verticalBundle M =>
      ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), f q)).trans ?_
    rw [show Set.range (fun q : verticalBundle M =>
      ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), f q)) = _ from hG]
    exact Set.image_inter_preimage (CobordismProgram.changeValue Φ) G {z | z.1.1.2.2 ∈ U}

/-- An object with its structure composed with a fibrewise isomorphism. -/
def CobObj.changeBundle (A : CobObj F E d l) : CobObj F' E' d l where
  time := A.time
  isSmooth_time := A.isSmooth_time
  cylinder := changeValue Φ '' A.cylinder
  translate_mem c := Set.forall_mem_image.2 fun z hz =>
    ⟨graphTranslate c z, A.translate_mem c z hz, changeValue_translate Φ c z⟩
  isFamily := A.isFamily.changeValue hΦ hΦL

/-- A bordism with its structure composed with a fibrewise isomorphism. -/
def Bordism.changeBundle {A B : CobObj F E d l} (W : Bordism A B) :
    Bordism (A.changeBundle hΦ hΦL) (B.changeBundle hΦ hΦL) where
  graph := changeValue Φ '' W.graph
  time_lt := W.time_lt
  time_le_graphTime := Set.forall_mem_image.2 W.time_le_graphTime
  graphTime_le_time := Set.forall_mem_image.2 W.graphTime_le_time
  collar_left := by
    obtain ⟨ε, hε, hpos, h⟩ := W.collar_left
    refine ⟨ε, hε, hpos, fun z h₁ h₂ => ⟨?_, ?_⟩⟩ <;> rintro ⟨y, hy, rfl⟩
    · exact ⟨y, (h y h₁ h₂).1 hy, rfl⟩
    · exact ⟨y, (h y h₁ h₂).2 hy, rfl⟩
  collar_right := by
    obtain ⟨ε, hε, hpos, h⟩ := W.collar_right
    refine ⟨ε, hε, hpos, fun z h₁ h₂ => ⟨?_, ?_⟩⟩ <;> rintro ⟨y, hy, rfl⟩
    · exact ⟨y, (h y h₁ h₂).1 hy, rfl⟩
    · exact ⟨y, (h y h₁ h₂).2 hy, rfl⟩
  isFamily :=
    (Set.image_inter_preimage (changeValue Φ) W.graph
      {z | z.1.1.2 ∈ timeSlab A.time B.time}).symm ▸ W.isFamily.changeValue hΦ hΦL

/-- Composition of the structures with a fibrewise isomorphism is a functor. -/
def changeBundleFunctor : CobObj F E d l ⥤ CobObj F' E' d l where
  obj A := A.changeBundle hΦ hΦL
  map g := match g with
    | .id _ => .id _
    | .bordism W => .bordism (W.changeBundle hΦ hΦL)
  map_id _ := rfl
  map_comp g h := by
    cases g with
    | id => rfl
    | bordism U =>
      cases h with
      | id => rfl
      | bordism V =>
        exact congrArg CobHom.bordism (Bordism.ext (Set.image_union _ _ _))

/-- A fibrewise isomorphism of bundles gives a natural transformation of cobordism categories. -/
def cobordismCategoryMap : cobordismCategory F E d ⟶ cobordismCategory F' E' d where
  app L := (changeBundleFunctor hΦ hΦL).toCatHom
  naturality L L' f := by
    have hobj : ∀ A : CobObj F E d L.unop.len,
        (A.pullback f.unop.toOrderHom).changeBundle hΦ hΦL =
          (A.changeBundle hΦ hΦL).pullback f.unop.toOrderHom := fun A =>
      CobObj.ext rfl (map_preimage_changeValue Φ _ A.cylinder).symm
    refine Cat.Hom.ext (CategoryTheory.Functor.ext hobj fun A B g => CobHom.ext_graph ?_)
    refine Eq.trans ?_ (CobHom.graph?_eqToHom (hobj A) (hobj B).symm _).symm
    cases g with
    | id => rfl
    | bordism W => exact congrArg some (map_preimage_changeValue Φ _ W.graph).symm

/-- A fibrewise isomorphism of bundles gives a map of the classifying spaces that sends each
object to the object with the composed structure. -/
theorem exists_classifyingSpace_map :
    ∃ φ : cobordismClassifyingSpace F E d ⟶ cobordismClassifyingSpace F' E' d,
      ∀ A : CobObj F E d 0,
        φ.app (Opposite.op (SimplexCategory.mk 0)) (ComposableArrows.mk₀ A) =
          ComposableArrows.mk₀ (A.changeBundle hΦ hΦL) :=
  ⟨(realisation 1).map (Functor.whiskerLeft _ ((flipFunctor _ _ _).map
      (Functor.whiskerRight (cobordismCategoryMap hΦ hΦL) nerveFunctor))),
    fun _ => ComposableArrows.ext₀ rfl⟩

end CobordismProgram
