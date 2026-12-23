import Canon.Lemmas.CategoryTheory.Monoidal.LinearConvolution

/-!
# Maps from the unit to pushforwards

Let `D` have the convolution product of the objects over a commutative monoid object `U`, and let an
object over `E` have a pushforward in `D`.  A point of `E` of degree one gives maps from the unit to
the pushforward, one for each element of the fibre at the point.  An arrow to a tensor product of
pullbacks gives a map to the convolution product of two pushforwards, and the arrow on fibres gives
this map on maps from the unit.

## Main definitions

* `CategoryTheory.HasPush.coeff`: the map from the unit of an element of the fibre.
* `CategoryTheory.HasPush.toProd`: maps to convolution products.

## Main results

* `CategoryTheory.HasPush.coeff_comp_pushMap`, `CategoryTheory.HasPush.coeff_comp_toProd`: maps of
  pushforwards on maps from the unit.
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory

open MonoidalCategory CartesianMonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
  Functor.Monoidal GradedSystem ObjectProperty

theorem leftUnitor_inv_comp_map {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] (G : C ⥤ D) [G.Monoidal] {a b : C} (x : 𝟙_ C ⟶ a) (y : 𝟙_ C ⟶ b)
    {a' b' : D} (f : G.obj a ⟶ a') (g : G.obj b ⟶ b') :
    (λ_ (𝟙_ D)).inv ≫ ((ε G ≫ G.map x ≫ f) ⊗ₘ (ε G ≫ G.map y ≫ g)) =
      ε G ≫ G.map ((λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ y)) ≫ δ G a b ≫ (f ⊗ₘ g) := by
  have h : (λ_ (𝟙_ D)).inv ≫ (ε G ⊗ₘ ε G) = ε G ≫ G.map (λ_ (𝟙_ C)).inv ≫ δ G _ _ := by
    rw [← left_unitality_inv, Category.assoc, Category.assoc, μ_δ, Category.comp_id,
      leftUnitor_inv_naturality_assoc, tensorHom_def']
  rw [Functor.map_comp, Category.assoc, ← δ_natural_assoc, ← tensorHom_comp_tensorHom,
    ← tensorHom_comp_tensorHom, reassoc_of% h]

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  {U E E₁ : S} {d : E ⟶ U} {c : 𝒜 E} {d₁ : E₁ ⟶ U} {c₁ : 𝒜 E₁} [CartesianMonoidalCategory S]

attribute [local instance] Hom.monoid Hom.commMonoid

namespace GradedSystem

variable {X Y : GradedSystem.{v₁} F U}

theorem ofUnit_natural {j : Y.index (𝟙_ S)} (φ : 𝟙_ (𝒜 (𝟙_ S)) ⟶ Y.obj j) {A B : S} (f : A ⟶ B)
    (h : Y.restrict f (Y.restrict (toUnit B) j) = Y.restrict (toUnit A) j) :
    (F.map f).map (ε (F.map (toUnit B)) ≫ (F.map (toUnit B)).map φ ≫ (Y.iso (toUnit B) rfl).hom) ≫
        (Y.iso f h).hom =
      η (F.map f) ≫ ε (F.map (toUnit A)) ≫ (F.map (toUnit A)).map φ ≫
        (Y.iso (toUnit A) rfl).hom := by
  have w : f ≫ toUnit B = toUnit A := toUnit_unique _ _
  have h₁ := NatTrans.IsMonoidal.unit (τ := (F.comp w).hom)
  rw [comp_ε, Category.assoc] at h₁
  rw [Functor.map_comp, Category.assoc, map_iso_naturality φ f w h, ← h₁]
  simp

variable [MonObj U]

/-- A morphism from the unit is given by an index and an arrow. -/
def ofUnit (j : Y.index (𝟙_ S)) (hj : Y.degree j = 1) (φ : 𝟙_ (𝒜 (𝟙_ S)) ⟶ Y.obj j) :
    unit.{v₁} F U ⟶ Y where
  index {A} _ := Y.restrict (toUnit A) j
  restrict_index {_ B} f _ := (Y.restrict_comp f (toUnit B) j).symm.trans
    (congrArg (Y.restrict · j) (toUnit_unique _ _))
  degree_index {A} _ := (Y.degree_restrict (toUnit A) j).trans
    ((congrArg (toUnit A ≫ ·) hj).trans (MonObj.comp_one _))
  app {A} _ := ε (F.map (toUnit A)) ≫ (F.map (toUnit A)).map φ ≫ (Y.iso (toUnit A) rfl).hom
  naturality f _ _ _ h := ofUnit_natural φ f h

theorem valueAt_ofUnit {j : Y.index (𝟙_ S)} (hj : Y.degree j = 1) (φ : 𝟙_ (𝒜 (𝟙_ S)) ⟶ Y.obj j)
    {A : S} {i : Y.index A} (h : Y.restrict (toUnit A) j = i) :
    valueAt (ofUnit j hj φ) (i := PUnit.unit) h =
      ε (F.map (toUnit A)) ≫ (F.map (toUnit A)).map φ ≫ (Y.iso (toUnit A) h).hom := by
  subst h
  exact Category.comp_id _

theorem ofUnit_comp_ofIndex {p : 𝟙_ S ⟶ E} (w : p ≫ d = 1) (u : 𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map p).obj c)
    {j : Y.index E} (hj : Y.degree j = d) (φ : c ⟶ Y.obj j) {i : Y.index (𝟙_ S)}
    (h : Y.restrict p j = i) (hi : Y.degree i = 1) :
    ofUnit (Y := placed F d c) p w u ≫ ofIndex j hj φ =
      ofUnit i hi (u ≫ (F.map p).map φ ≫ (Y.iso p h).hom) := by
  let t := toUnit (𝟙_ S)
  have h₁ : Y.restrict (t ≫ p) j = Y.restrict t i := (Y.restrict_comp t p j).trans (by rw [h])
  refine hom_ext_valueAt isUniversal_unit (j := Y.restrict t i) h₁ rfl ?_
  refine (valueAt_comp _ _ (j := t ≫ p) rfl h₁ _).trans ?_
  refine (congrArg₂ (· ≫ ·) (valueAt_ofUnit (Y := placed F d c) w u rfl)
    (valueAt_ofIndex hj φ h₁)).trans (Eq.trans ?_ (valueAt_ofUnit hi _ rfl).symm)
  have h₂ := (F.comp (f := t) (g := p) rfl).hom.naturality φ
  dsimp at h₂
  change (ε (F.map t) ≫ (F.map t).map u ≫ (F.comp rfl).hom.app c) ≫ (F.map (t ≫ p)).map φ ≫ _ = _
  simp only [Functor.map_comp, Category.assoc]
  rw [Y.iso_comp rfl h rfl h₁, reassoc_of% h₂]

theorem leftUnitor_inv_comp_ofUnit {i : X.index (𝟙_ S)} {j : Y.index (𝟙_ S)} (hi : X.degree i = 1)
    (hj : Y.degree j = 1) (φ : 𝟙_ (𝒜 (𝟙_ S)) ⟶ X.obj i) (ψ : 𝟙_ (𝒜 (𝟙_ S)) ⟶ Y.obj j)
    (h : (X ⊗ Y).degree (A := 𝟙_ S) (i, j) = 1) :
    (λ_ (unit.{v₁} F U)).inv ≫ (ofUnit i hi φ ⊗ₘ ofUnit j hj ψ) =
      ofUnit (Y := X ⊗ Y) (i, j) h ((λ_ _).inv ≫ (φ ⊗ₘ ψ)) := by
  refine hom_ext (fun _ => rfl) fun {A} _ => heq_of_eq ?_
  refine (congrArg (· ≫ _) (Category.id_comp _)).trans ?_
  exact leftUnitor_inv_comp_map (F.map (toUnit A)) φ ψ _ _

end GradedSystem

variable [MonObj U] {D : Type*} [Category* D] {E' : D ⥤ 𝒜 U} [BraidedCategory S] [IsCommMonObj U]
  [E'.IsEquivalence] [HasConvolution F U]

section Unit

variable {X Y : (tensorReflected (E' ⋙ overBase F U)).FullSubcategory}

/-- Maps from the reflection of the unit as arrows. -/
def unitValue {N : D} (f : (tensorReflection (E' ⋙ overBase F U)).obj (𝟙_ _) ⟶ N) :
    𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map 1).obj (E'.obj N) :=
  value ((tensorReflectionAdjunction _).homEquiv _ N f).hom.hom (A := 𝟙_ S) PUnit.unit

theorem unitValue_injective {N : D} : Function.Injective
    (unitValue : ((tensorReflection (E' ⋙ overBase F U)).obj (𝟙_ _) ⟶ N) → _) := fun _ _ h =>
  ((tensorReflectionAdjunction _).homEquiv _ N).injective (ObjectProperty.hom_ext _
    (ObjectProperty.hom_ext _ ((bijective_value isUniversal_unit _).1 h)))

theorem unitValue_eq {N : D} (f : (tensorReflection (E' ⋙ overBase F U)).obj (𝟙_ _) ⟶ N) :
    unitValue f = unitValue (𝟙 _) ≫ (F.map 1).map (E'.map f) :=
  (congrArg unitValue (Category.id_comp f).symm).trans
    ((congrArg (fun f => value f.hom.hom (A := 𝟙_ S) PUnit.unit)
      ((tensorReflectionAdjunction _).homEquiv_naturality_right (𝟙 _) f)).trans
        (value_comp_overBase F _ _ _))

variable {j : Y.obj.obj.index (𝟙_ S)} (hj : Y.obj.obj.degree j = 1)

variable (Y) in
/-- A map from the unit to a graded system with a reflection. -/
abbrev mapOfUnit (φ : 𝟙_ (𝒜 (𝟙_ S)) ⟶ Y.obj.obj.obj j) : 𝟙_ _ ⟶ Y :=
  homMk (homMk (ofUnit j hj φ))

theorem exists_unitValue_map : ∃ z, ∀ φ : 𝟙_ (𝒜 (𝟙_ S)) ⟶ Y.obj.obj.obj j,
    unitValue ((tensorReflection (E' ⋙ overBase F U)).map (mapOfUnit Y hj φ)) =
      ε (F.map (toUnit _)) ≫ (F.map (toUnit _)).map φ ≫ z := by
  let A := tensorReflectionAdjunction (E' ⋙ overBase F U)
  let η := (A.unit.app Y).hom.hom
  have h : Y.obj.obj.degree (Y.obj.obj.restrict (toUnit (𝟙_ S)) j) = 1 :=
    (Y.obj.obj.degree_restrict _ _).trans (by rw [hj, MonObj.comp_one])
  refine ⟨(Y.obj.obj.iso (toUnit _) rfl).hom ≫ η.app _ ≫
    eqToHom (congrArg (fun s => (F.map s).obj _) ((index_eq η _).trans h)), fun φ => ?_⟩
  refine (congrArg (fun f => value f.hom.hom (A := 𝟙_ S) PUnit.unit) ((A.homEquiv_unit
    (f := (tensorReflection (E' ⋙ overBase F U)).map (mapOfUnit Y hj φ))).trans
      (A.unit.naturality _).symm)).trans ?_
  change ((ε (F.map (toUnit (𝟙_ S))) ≫ (F.map (toUnit (𝟙_ S))).map φ ≫
    (Y.obj.obj.iso (toUnit (𝟙_ S)) rfl).hom) ≫ η.app _) ≫ eqToHom _ = _
  simp only [Category.assoc]
  rfl

variable (Y) in
/-- A map from the unit to the reflection of a graded system. -/
def unitTo (φ : 𝟙_ (𝒜 (𝟙_ S)) ⟶ Y.obj.obj.obj j) :
    letI := convolution F E'
    𝟙_ D ⟶ (tensorReflection (E' ⋙ overBase F U)).obj Y :=
  letI := convolution F E'
  (convolutionUnitIso F E').hom ≫ (tensorReflection _).map (mapOfUnit Y hj φ)

section Linear

variable [∀ A, Preadditive (𝒜 A)] [Preadditive D] (φ ψ : 𝟙_ (𝒜 (𝟙_ S)) ⟶ Y.obj.obj.obj j)

theorem unitTo_add [∀ {A B : S} (f : A ⟶ B), (F.map f).Additive] [E'.Additive] :
    unitTo Y hj (φ + ψ) = unitTo Y hj φ + unitTo Y hj ψ := by
  obtain ⟨z, hz⟩ := exists_unitValue_map hj
  have e : (tensorReflection (E' ⋙ overBase F U)).map (mapOfUnit Y hj (φ + ψ)) =
      (tensorReflection _).map (mapOfUnit Y hj φ) +
        (tensorReflection _).map (mapOfUnit Y hj ψ) := by
    refine unitValue_injective ?_
    rw [hz, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add, ← hz, ← hz,
      unitValue_eq (_ + _), E'.map_add, Functor.map_add, Preadditive.comp_add, ← unitValue_eq,
      ← unitValue_eq]
  rw [unitTo, e, Preadditive.comp_add, unitTo, unitTo]

theorem unitTo_smul {R : Type*} [Semiring R] [∀ A, Linear R (𝒜 A)] [Linear R D]
    [∀ {A B : S} (f : A ⟶ B), (F.map f).Linear R] [E'.Linear R] (t : R) :
    unitTo Y hj (t • φ) = t • unitTo Y hj φ := by
  obtain ⟨z, hz⟩ := exists_unitValue_map hj
  have e : (tensorReflection (E' ⋙ overBase F U)).map (mapOfUnit Y hj (t • φ)) =
      t • (tensorReflection _).map (mapOfUnit Y hj φ) := by
    refine unitValue_injective ?_
    rw [hz, Functor.map_smul, Linear.smul_comp, Linear.comp_smul, ← hz, unitValue_eq (t • _),
      E'.map_smul, Functor.map_smul, Linear.comp_smul, ← unitValue_eq]
  rw [unitTo, e, Linear.comp_smul, unitTo]

end Linear

end Unit

namespace HasPush

section Coefficients

variable (h : HasPush F d c E') {p : 𝟙_ S ⟶ E} (w : p ≫ d = 1)
  (u v : 𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map p).obj c)

/-- **The map from the unit** of an element of the fibre at a point of degree one. -/
def coeff :
    letI := convolution F E'
    𝟙_ D ⟶ h.push :=
  unitTo h.obj (j := p) w u

theorem coeff_add [∀ A, Preadditive (𝒜 A)] [Preadditive D]
    [∀ {A B : S} (f : A ⟶ B), (F.map f).Additive] [E'.Additive] :
    h.coeff w (u + v) = h.coeff w u + h.coeff w v :=
  unitTo_add (Y := h.obj) (j := p) w u v

theorem coeff_smul [∀ A, Preadditive (𝒜 A)] [Preadditive D] {R : Type*} [Semiring R]
    [∀ A, Linear R (𝒜 A)] [Linear R D] [∀ {A B : S} (f : A ⟶ B), (F.map f).Linear R] [E'.Linear R]
    (t : R) : h.coeff w (t • u) = t • h.coeff w u :=
  unitTo_smul (Y := h.obj) (j := p) w u t

/-- Morphisms of pushforwards on maps from the unit. -/
theorem coeff_comp_pushMap (h₁ : HasPush F d₁ c₁ E') {r : E ⟶ E₁} (w' : r ≫ d₁ = d)
    (φ : c ⟶ (F.map r).obj c₁) {q : 𝟙_ S ⟶ E₁} (hq : p ≫ r = q) (w₁ : q ≫ d₁ = 1) :
    letI := convolution F E'
    h.coeff w u ≫ h.pushMap h₁ r w' φ =
      h₁.coeff w₁ (u ≫ (F.map p).map φ ≫ (F.comp hq).hom.app c₁) := by
  let := convolution F E'
  have e : mapOfUnit h.obj (j := p) w u ≫ h.map h₁ r w' φ =
      mapOfUnit h₁.obj (j := q) w₁ (u ≫ (F.map p).map φ ≫ (F.comp hq).hom.app c₁) :=
    ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (ofUnit_comp_ofIndex w u
      (Y := placed F d₁ c₁) (j := r) (i := q) w' φ hq w₁))
  refine Eq.trans ?_ (congrArg (fun f => (convolutionUnitIso F E').hom ≫
    (tensorReflection (E' ⋙ overBase F U)).map f) e)
  rw [Functor.map_comp]
  exact Category.assoc _ _ _

end Coefficients

variable {E₂ : S} {d₂ : E₂ ⟶ U} {c₂ : 𝒜 E₂} (h₂ : HasPush F d₂ c₂ E') (h : HasPush F d c E')
  (h₁ : HasPush F d₁ c₁ E') {r : E₂ ⟶ E} {r₁ : E₂ ⟶ E₁} (w₂ : (r ≫ d) * (r₁ ≫ d₁) = d₂)
  (φ : c₂ ⟶ (F.map r).obj c ⊗ (F.map r₁).obj c₁)

/-- The morphism of graded systems of an arrow to a tensor product of pullbacks. -/
def prodMap : h₂.obj ⟶ h.obj ⊗ h₁.obj :=
  homMk (homMk (ofIndex (Y := placed F d c ⊗ placed F d₁ c₁) (r, r₁) w₂ φ))

/-- **A map from a pushforward to a convolution product.** -/
def toProd :
    letI := convolution F E'
    h₂.push ⟶ h.push ⊗ h₁.push :=
  letI := convolution F E'
  (tensorReflection _).map (h₂.prodMap h h₁ w₂ φ) ≫ (convolutionProdIso h.obj h₁.obj).hom

variable {p : 𝟙_ S ⟶ E₂} (w : p ≫ d₂ = 1) (u : 𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map p).obj c₂) {q : 𝟙_ S ⟶ E}
  {q₁ : 𝟙_ S ⟶ E₁}

theorem coeff_comp_toProd_eq (hq : p ≫ r = q) (hq₁ : p ≫ r₁ = q₁)
    (hj : (placed F d c ⊗ placed F d₁ c₁).degree (A := 𝟙_ S) (q, q₁) = 1) :
    letI := convolution F E'
    h₂.coeff w u ≫ h₂.toProd h h₁ w₂ φ = unitTo (h.obj ⊗ h₁.obj) (j := (q, q₁)) hj
      (u ≫ (F.map p).map φ ≫ δ (F.map p) _ _ ≫
        ((F.comp hq).hom.app c ⊗ₘ (F.comp hq₁).hom.app c₁)) ≫
          (convolutionProdIso h.obj h₁.obj).hom := by
  let := convolution F E'
  have e : mapOfUnit h₂.obj (j := p) w u ≫ h₂.prodMap h h₁ w₂ φ =
      mapOfUnit (h.obj ⊗ h₁.obj) (j := (q, q₁)) hj (u ≫ (F.map p).map φ ≫ δ (F.map p) _ _ ≫
        ((F.comp hq).hom.app c ⊗ₘ (F.comp hq₁).hom.app c₁)) :=
    ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (ofUnit_comp_ofIndex w u
      (Y := placed F d c ⊗ placed F d₁ c₁) (j := (r, r₁)) (i := (q, q₁)) w₂ φ (Prod.ext hq hq₁) hj))
  refine Eq.trans ?_ (congrArg (fun f => ((convolutionUnitIso F E').hom ≫
    (tensorReflection _).map f) ≫ (convolutionProdIso h.obj h₁.obj).hom) e)
  rw [Functor.map_comp, Category.assoc, Category.assoc]
  exact Category.assoc _ _ _

theorem leftUnitor_inv_comp_coeff (hq : q ≫ d = 1) (hq₁ : q₁ ≫ d₁ = 1)
    (v : 𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map q).obj c) (v₁ : 𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map q₁).obj c₁)
    (hj : (placed F d c ⊗ placed F d₁ c₁).degree (A := 𝟙_ S) (q, q₁) = 1) :
    letI := convolution F E'
    (λ_ (𝟙_ D)).inv ≫ (h.coeff hq v ⊗ₘ h₁.coeff hq₁ v₁) =
      unitTo (h.obj ⊗ h₁.obj) (j := (q, q₁)) hj ((λ_ _).inv ≫ (v ⊗ₘ v₁)) ≫
        (convolutionProdIso h.obj h₁.obj).hom := by
  let := convolution F E'
  have h₀ := leftUnitor_inv_comp_map (Reflected.reflection (E' ⋙ overBase F U))
    (mapOfUnit h.obj (j := q) hq v) (mapOfUnit h₁.obj (j := q₁) hq₁ v₁) (𝟙 _) (𝟙 _)
  simp only [Category.comp_id, id_tensorHom_id] at h₀
  have e : (λ_ (𝟙_ _)).inv ≫ (mapOfUnit h.obj (j := q) hq v ⊗ₘ mapOfUnit h₁.obj (j := q₁) hq₁ v₁) =
      mapOfUnit (h.obj ⊗ h₁.obj) (j := (q, q₁)) hj ((λ_ _).inv ≫ (v ⊗ₘ v₁)) :=
    ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (leftUnitor_inv_comp_ofUnit
      (X := placed F d c) (Y := placed F d₁ c₁) hq hq₁ v v₁ hj))
  rw [e] at h₀
  exact h₀.trans (Category.assoc _ _ _).symm

/-- **Maps to convolution products on maps from the unit** are given by the arrow on the fibre. -/
theorem coeff_comp_toProd [∀ A, Preadditive (𝒜 A)] [Preadditive D]
    [∀ {A B : S} (f : A ⟶ B), (F.map f).Additive] [E'.Additive] (hq : p ≫ r = q) (hq₁ : p ≫ r₁ = q₁)
    (hd : q ≫ d = 1) (hd₁ : q₁ ≫ d₁ = 1) {ι : Type*} (s : Finset ι)
    (v : ι → (𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map q).obj c)) (v₁ : ι → (𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map q₁).obj c₁))
    (e : u ≫ (F.map p).map φ ≫ δ (F.map p) _ _ ≫
      ((F.comp hq).hom.app c ⊗ₘ (F.comp hq₁).hom.app c₁) = ∑ i ∈ s, (λ_ _).inv ≫ (v i ⊗ₘ v₁ i)) :
    letI := convolution F E'
    h₂.coeff w u ≫ h₂.toProd h h₁ w₂ φ =
      ∑ i ∈ s, (λ_ (𝟙_ D)).inv ≫ (h.coeff hd (v i) ⊗ₘ h₁.coeff hd₁ (v₁ i)) := by
  let := convolution F E'
  have hj : (placed F d c ⊗ placed F d₁ c₁).degree (A := 𝟙_ S) (q, q₁) = 1 := by
    change (q ≫ d) * (q₁ ≫ d₁) = 1
    rw [hd, hd₁, one_mul]
  let T := convolutionProdIso h.obj h₁.obj
  refine (h₂.coeff_comp_toProd_eq h h₁ w₂ φ w u hq hq₁ hj).trans ((congrArg
    (fun x => unitTo (h.obj ⊗ h₁.obj) (j := (q, q₁)) hj x ≫ T.hom) e).trans ?_)
  refine (congrArg (· ≫ T.hom) (map_sum (AddMonoidHom.mk' _ fun a b =>
    unitTo_add (Y := h.obj ⊗ h₁.obj) (j := (q, q₁)) hj a b) _ s)).trans
      ((Preadditive.sum_comp _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_))
  exact (h.leftUnitor_inv_comp_coeff h₁ hd hd₁ _ _ hj).symm

end HasPush

end CategoryTheory

end
