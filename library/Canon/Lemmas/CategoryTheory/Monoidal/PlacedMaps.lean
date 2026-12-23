import Canon.Lemmas.CategoryTheory.Monoidal.PlacedSystems

/-!
# Maps between objects with degrees

Let symmetric monoidal categories with pullback functors be given over the objects of a category
`S`.  An object over `E` with a degree `E ⟶ U` gives a graded system, and an arrow to the pullback
of another such object along a map that keeps the degrees gives a morphism of graded systems.  If
`U` is a monoid object, then the tensor product of two such systems is that of the exterior product,
and this is natural.

## Main definitions and results

* `CategoryTheory.TensorPullback.idIso`: pullbacks along the identity.
* `CategoryTheory.GradedSystem.ofIndex`, `CategoryTheory.GradedSystem.placedMap`: the morphism of
  graded systems of an arrow.
* `CategoryTheory.GradedSystem.hom_ext_universal`: morphisms are determined at a universal index.
* `CategoryTheory.GradedSystem.exteriorIso`: exterior products, with
  `CategoryTheory.GradedSystem.exteriorIso_naturality`.
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory

open MonoidalCategory CartesianMonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
  Functor.Monoidal

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  {U E E₁ : S} {d : E ⟶ U} {c : 𝒜 E} {d₁ : E₁ ⟶ U} {c₁ : 𝒜 E₁}

namespace TensorPullback

/-- The pullback of an arrow along a commutative square. -/
def squareArrow {B B' : S} {p : B ⟶ E} {q : B ⟶ B'} {p' : B' ⟶ E₁} {r : E ⟶ E₁} (e : q ≫ p' = p ≫ r)
    (φ : c ⟶ (F.map r).obj c₁) : (F.map p).obj c ⟶ (F.map q).obj ((F.map p').obj c₁) :=
  (F.map p).map φ ≫ (F.comp rfl).hom.app c₁ ≫ (F.comp e).inv.app c₁

theorem map_squareArrow {A B B' : S} {p : B ⟶ E} {q : B ⟶ B'} {p' : B' ⟶ E₁} {r : E ⟶ E₁}
    (e : q ≫ p' = p ≫ r) (φ : c ⟶ (F.map r).obj c₁) {s : A ⟶ B} {s₁ : A ⟶ E} {u : A ⟶ B'}
    {t : A ⟶ E₁} (h : s ≫ p = s₁) (hu : s ≫ q = u) (ht : u ≫ p' = t) (ht' : s₁ ≫ r = t) :
    (F.map s).map (squareArrow e φ) ≫ (F.comp hu).hom.app ((F.map p').obj c₁) ≫
        (F.comp ht).hom.app c₁ =
      (F.comp h).hom.app c ≫ (F.map s₁).map φ ≫ (F.comp ht').hom.app c₁ := by
  have w : s ≫ p ≫ r = t := by rw [← Category.assoc, h, ht']
  have h₁ : squareArrow e φ ≫ (F.comp e).hom.app c₁ =
      (F.map p).map φ ≫ (F.comp rfl).hom.app c₁ := by
    simp [squareArrow]
  rw [← F.map_arrow φ h rfl ht' w, ← F.comp_assoc hu e w ht, ← Functor.map_comp_assoc, h₁]

/-- The pullback of a tensor product of arrows to pullbacks. -/
theorem map_tensorHom_μ {A B B' : S} {s : A ⟶ B} {q : B ⟶ B'} {u : A ⟶ B'} (w : s ≫ q = u)
    {X Y : 𝒜 B} {X' Y' : 𝒜 B'} (x : X ⟶ (F.map q).obj X') (y : Y ⟶ (F.map q).obj Y') :
    (F.map s).map ((x ⊗ₘ y) ≫ μ (F.map q) X' Y') ≫ (F.comp w).hom.app (X' ⊗ Y') ≫
        δ (F.map u) X' Y' =
      δ (F.map s) X Y ≫ (((F.map s).map x ≫ (F.comp w).hom.app X') ⊗ₘ
        ((F.map s).map y ≫ (F.comp w).hom.app Y')) := by
  have h := NatTrans.IsMonoidal.tensor (τ := (F.comp w).hom) X' Y'
  rw [comp_μ, Category.assoc] at h
  rw [← cancel_epi (μ (F.map s) X Y), μ_δ_assoc, Functor.map_comp, Category.assoc,
    ← μ_natural_assoc, reassoc_of% h, μ_δ, Category.comp_id, tensorHom_comp_tensorHom]

/-- Objects are their own pullbacks along the identity. -/
def idIso (F : TensorPullback 𝒜) {A : S} (c : 𝒜 A) : c ≅ (F.map (𝟙 A)).obj c :=
  (F.map (𝟙 A)).preimageIso ((F.comp (Category.id_comp (𝟙 A))).app c).symm

theorem map_idIso_id {A : S} (c : 𝒜 A) :
    (F.map (𝟙 A)).map (F.idIso c).hom = (F.comp (Category.id_comp (𝟙 A))).inv.app c :=
  (F.map (𝟙 A)).map_preimage _

theorem map_idIso {A B : S} (s : A ⟶ B) (w : s ≫ 𝟙 B = s) (c : 𝒜 B) :
    (F.map s).map (F.idIso c).hom ≫ (F.comp w).hom.app c = 𝟙 _ := by
  have h₁ : (F.map s).map ((F.comp (Category.id_comp (𝟙 B))).hom.app c) =
      (F.comp w).hom.app ((F.map (𝟙 B)).obj c) := by
    rw [← cancel_mono ((F.comp w).hom.app c)]
    exact F.comp_assoc w _ w w c
  have h₂ := (F.comp w).hom.naturality (F.idIso c).hom
  rw [← h₁, Functor.comp_map, map_idIso_id, ← Functor.map_comp, Iso.inv_hom_id_app] at h₂
  rw [← cancel_epi ((F.comp w).hom.app c), ← Category.assoc, ← h₂]
  simp

theorem idIso_comp {A B : S} (s : A ⟶ B) (w : 𝟙 A ≫ s = s) (c : 𝒜 B) :
    (F.idIso ((F.map s).obj c)).hom ≫ (F.comp w).hom.app c = 𝟙 _ := by
  have h : (F.map (𝟙 A)).map ((F.comp w).hom.app c) =
      (F.comp (Category.id_comp (𝟙 A))).hom.app ((F.map s).obj c) := by
    rw [← cancel_mono ((F.comp w).hom.app c)]
    exact F.comp_assoc _ w w w c
  refine (F.map (𝟙 A)).map_injective ?_
  rw [Functor.map_comp, map_idIso_id, h, Iso.inv_hom_id_app, Functor.map_id]

theorem idIso_naturality {A : S} {c c' : 𝒜 A} (f : c ⟶ c') :
    (F.idIso c).hom ≫ (F.map (𝟙 A)).map f = f ≫ (F.idIso c').hom := by
  refine (F.map (𝟙 A)).map_injective ?_
  rw [Functor.map_comp, Functor.map_comp, map_idIso_id, map_idIso_id]
  exact ((F.comp (Category.id_comp (𝟙 A))).inv.naturality f).symm

end TensorPullback

namespace GradedSystem

theorem map_iso_naturality {Y : GradedSystem.{v₁} F U} {j : Y.index E} (φ : c ⟶ Y.obj j) {A B : S}
    (f : A ⟶ B) {s : B ⟶ E} {t : A ⟶ E} (h : f ≫ s = t)
    (h' : Y.restrict f (Y.restrict s j) = Y.restrict t j) :
    (F.map f).map ((F.map s).map φ ≫ (Y.iso s rfl).hom) ≫ (Y.iso f h').hom =
      (F.comp h).hom.app c ≫ (F.map t).map φ ≫ (Y.iso t rfl).hom := by
  have h₁ := (F.comp h).hom.naturality φ
  dsimp at h₁
  rw [Functor.map_comp, Category.assoc, Y.iso_comp h rfl h' rfl, reassoc_of% h₁]

/-- A morphism from the system of an object is given by an index and an arrow. -/
def ofIndex {Y : GradedSystem.{v₁} F U} (j : Y.index E) (hj : Y.degree j = d) (φ : c ⟶ Y.obj j) :
    placed F d c ⟶ Y where
  index s := Y.restrict s j
  restrict_index f s := (Y.restrict_comp f s j).symm
  degree_index s := (Y.degree_restrict s j).trans (congrArg (s ≫ ·) hj)
  app s := (F.map s).map φ ≫ (Y.iso s rfl).hom
  naturality f _ _ h h' := map_iso_naturality φ f h h'

/-- The morphism of graded systems of an arrow to the pullback of an object. -/
abbrev placedMap (r : E ⟶ E₁) (w : r ≫ d₁ = d) (φ : c ⟶ (F.map r).obj c₁) :
    placed F d c ⟶ placed F d₁ c₁ :=
  ofIndex (Y := placed F d₁ c₁) r w φ

/-- A morphism of graded systems is determined by its value at a universal index. -/
theorem hom_ext_universal {X Y : GradedSystem.{v₁} F U} {i : X.index E} (hi : X.IsUniversal i)
    {φ ψ : X ⟶ Y} (h : φ.index i = ψ.index i) (h' : φ.app i ≍ ψ.app i) : φ = ψ := by
  have key {A : S} (f : A ⟶ E) {j : X.index A} (hf : X.restrict f i = j) (χ : X ⟶ Y)
      (hχ : Y.restrict f (χ.index i) = χ.index j) :
      χ.app j = (X.iso f hf).inv ≫ (F.map f).map (χ.app i) ≫ (Y.iso f hχ).hom := by
    rw [Iso.eq_inv_comp]
    exact (χ.naturality f hf hχ).symm
  have hi' {A : S} (f : A ⟶ E) {j : X.index A} (hf : X.restrict f i = j) (χ : X ⟶ Y) :
      Y.restrict f (χ.index i) = χ.index j := (χ.restrict_index f i).trans (congrArg _ hf)
  have ind {A : S} (j : X.index A) : φ.index j = ψ.index j := by
    obtain ⟨f, hf, -⟩ := hi j
    rw [← hi' f hf φ, ← hi' f hf ψ, h]
  refine hom_ext ind fun {A} j => ?_
  obtain ⟨f, hf, -⟩ := hi j
  have aux : ∀ (y y' : Y.index E) (a : X.obj i ⟶ Y.obj y) (a' : X.obj i ⟶ Y.obj y')
      (z z' : Y.index A) (hz : Y.restrict f y = z) (hz' : Y.restrict f y' = z'), y = y' → a ≍ a' →
        (X.iso f hf).inv ≫ (F.map f).map a ≫ (Y.iso f hz).hom ≍
          (X.iso f hf).inv ≫ (F.map f).map a' ≫ (Y.iso f hz').hom := by
    rintro y _ a _ _ _ rfl rfl rfl ⟨⟩
    rfl
  rw [key f hf φ (hi' f hf φ), key f hf ψ (hi' f hf ψ)]
  exact aux _ _ _ _ _ _ _ _ h h'

section At

variable {X Y Z : GradedSystem.{v₁} F U} {A : S}

/-- The value of a morphism of graded systems between objects at two indices. -/
def valueAt (φ : X ⟶ Y) {i : X.index A} {j : Y.index A} (h : φ.index i = j) : X.obj i ⟶ Y.obj j :=
  φ.app i ≫ eqToHom (congrArg Y.obj h)

theorem hom_ext_valueAt {i : X.index E} (hi : X.IsUniversal i) {φ ψ : X ⟶ Y} {j : Y.index E}
    (h : φ.index i = j) (h' : ψ.index i = j) (e : valueAt φ h = valueAt ψ h') : φ = ψ := by
  refine hom_ext_universal hi (h.trans h'.symm) ?_
  have hφ : valueAt φ h ≍ φ.app i := comp_eqToHom_heq _ _
  have hψ : valueAt ψ h' ≍ ψ.app i := comp_eqToHom_heq _ _
  exact hφ.symm.trans ((heq_of_eq e).trans hψ)

theorem valueAt_comp (φ : X ⟶ Y) (ψ : Y ⟶ Z) {i : X.index A} {j : Y.index A} {l : Z.index A}
    (h : φ.index i = j) (h' : ψ.index j = l) (h'' : (φ ≫ ψ).index i = l) :
    valueAt (φ ≫ ψ) h'' = valueAt φ h ≫ valueAt ψ h' := by
  subst h h'
  exact (Category.comp_id _).trans (congrArg₂ (· ≫ ·) (Category.comp_id _).symm
    (Category.comp_id _).symm)

theorem valueAt_ofIndex {j : Y.index E} (hj : Y.degree j = d) (φ : c ⟶ Y.obj j) {s : A ⟶ E}
    {i : Y.index A} (h : Y.restrict s j = i) :
    valueAt (ofIndex j hj φ) (i := s) h = (F.map s).map φ ≫ (Y.iso s h).hom := by
  subst h
  exact Category.comp_id _

theorem valueAt_placedMap {r : E ⟶ E₁} (w : r ≫ d₁ = d) (φ : c ⟶ (F.map r).obj c₁) {s : A ⟶ E}
    {t : A ⟶ E₁} (h : s ≫ r = t) :
    valueAt (placedMap r w φ) (i := s) h = (F.map s).map φ ≫ (F.comp h).hom.app c₁ :=
  valueAt_ofIndex (Y := placed F d₁ c₁) w φ h

end At

variable (F) in
/-- The values of a composite with a morphism of objects over `U`. -/
theorem value_comp_overBase {X : GradedSystem.{v₁} F U} {c c' : 𝒜 U}
    (φ : X ⟶ placed F (𝟙 U) c) (g : c ⟶ c') {A : S} (i : X.index A) :
    value (φ ≫ ((overBase F U).map g).hom) i = value φ i ≫ (F.map (X.degree i)).map g := by
  have h {s s' : A ⟶ U} (e : s = s') {b : 𝒜 A} (a : b ⟶ (F.map s).obj c) :
      (a ≫ (F.map s).map g) ≫ eqToHom (congrArg (fun s => (F.map s).obj c') e) =
        (a ≫ eqToHom (congrArg (fun s => (F.map s).obj c) e)) ≫ (F.map s').map g := by
    subst e
    simp
  exact h (index_eq φ i) (φ.app i)

/-- A morphism from an object with a degree to an object over `U` is an arrow to the pullback. -/
theorem bijective_ofArrow (c' : 𝒜 U) :
    Function.Bijective fun a : c ⟶ (F.map d).obj c' => ofArrow a := by
  refine ((bijective_value (isUniversal_placed d c) c').of_comp_iff' _).1 ?_
  have h : ((fun φ => value φ (𝟙 E)) ∘ fun a : c ⟶ (F.map d).obj c' => ofArrow a) =
      ((F.comp (f := 𝟙 E) (g := d) rfl).app c').homToEquiv ∘
        (Functor.FullyFaithful.ofFullyFaithful (F.map (𝟙 E))).homEquiv :=
    funext fun a => Category.comp_id _
  exact h ▸ ((F.comp (f := 𝟙 E) (g := d) rfl).app c').homToEquiv.bijective.comp
    (Functor.FullyFaithful.ofFullyFaithful (F.map (𝟙 E))).homEquiv.bijective

theorem ofArrow_comp {c' c'' : 𝒜 U} (a : c ⟶ (F.map d).obj c') (g : c' ⟶ c'') :
    ofArrow (a ≫ (F.map d).map g) = ofArrow a ≫ ((overBase F U).map g).hom := by
  refine hom_ext (fun _ => rfl) fun s => heq_of_eq ?_
  have h := (F.comp (f := s) (g := d) rfl).hom.naturality g
  refine (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans ((Category.assoc _ _ _).trans ?_)
  exact (congrArg ((F.map s).map a ≫ ·) h).trans (Category.assoc _ _ _).symm

theorem comp_hom_app_eq {A B C : S} {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C} (w : f ≫ g = h)
    (e : 𝒜 C) : (F.comp w).hom.app e = (F.comp rfl).hom.app e ≫
      eqToHom (congrArg (fun s => (F.map s).obj e) w) := by
  subst w
  exact (Category.comp_id _).symm

theorem ofArrow_idIso (e : 𝒜 U) : ofArrow (F.idIso e).hom = 𝟙 (placed F (𝟙 U) e) := by
  refine hom_ext_value fun {A} (s : A ⟶ U) => ?_
  have w : s ≫ 𝟙 U = s := Category.comp_id s
  have h := F.map_idIso s w e
  rw [comp_hom_app_eq w, ← Category.assoc] at h
  refine (cancel_mono (eqToHom (congrArg (fun s => (F.map s).obj e) w))).1 ?_
  have h' : (𝟙 ((F.map s).obj e) ≫ eqToHom (congrArg (fun s => (F.map s).obj e) w.symm)) ≫
      eqToHom (congrArg (fun s => (F.map s).obj e) w) = 𝟙 _ := by
    simp
  exact (congrArg (· ≫ _) (Category.comp_id _)).trans (h.trans h'.symm)

theorem comp_ofArrow {r : E ⟶ E₁} (w : r ≫ d₁ = d) (φ : c ⟶ (F.map r).obj c₁) {c' : 𝒜 U}
    (a : c₁ ⟶ (F.map d₁).obj c') :
    ofArrow (φ ≫ (F.map r).map a ≫ (F.comp w).hom.app c') = placedMap r w φ ≫ ofArrow a := by
  refine hom_ext_value fun {A} (s : A ⟶ E) => ?_
  have w₂ : (s ≫ r) ≫ d₁ = s ≫ d := (Category.assoc s r d₁).trans (congrArg (s ≫ ·) w)
  refine (Category.comp_id _).trans ?_
  refine (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg ((F.map s).map φ ≫ ·) (F.map_arrow a rfl w w₂ rfl)).trans ?_
  rw [comp_hom_app_eq w₂]
  change _ = (((F.map s).map φ ≫ (F.comp rfl).hom.app c₁) ≫ (F.map (s ≫ r)).map a ≫
    (F.comp rfl).hom.app c') ≫ eqToHom _
  simp only [Category.assoc]

section Exterior

attribute [local instance] Hom.monoid

variable [CartesianMonoidalCategory S] [MonObj U]

theorem isUniversal_unit : (unit.{v₁} F U).IsUniversal (E := 𝟙_ S) PUnit.unit :=
  fun _ _ => ⟨toUnit _, rfl, fun _ _ => toUnit_unique _ _⟩

variable (d c d₁ c₁) in
/-- The exterior product of two objects with degrees. -/
def exteriorIso : placed F ((fst E E₁ ≫ d) * (snd E E₁ ≫ d₁)) ((F.map (fst E E₁)).obj c ⊗
    (F.map (snd E E₁)).obj c₁) ≅ placed F d c ⊗ placed F d₁ c₁ := by
  have h := (isUniversal_placed (F := F) d c).tensor (isUniversal_placed (F := F) d₁ c₁)
  have e : (placed F d c).restrict (fst E E₁) (𝟙 E) = fst E E₁ := Category.comp_id (fst E E₁)
  have e' : (placed F d₁ c₁).restrict (snd E E₁) (𝟙 E₁) = snd E E₁ := Category.comp_id (snd E E₁)
  rw [e, e'] at h
  exact ofIsUniversal h

theorem valueAt_tensorHom {X Y X' Y' : GradedSystem.{v₁} F U} (φ : X ⟶ Y) (ψ : X' ⟶ Y') {A : S}
    {i : X.index A} {j : Y.index A} {i' : X'.index A} {j' : Y'.index A} (h : φ.index i = j)
    (h' : ψ.index i' = j') : valueAt (φ ⊗ₘ ψ) (i := (i, i')) (j := (j, j')) (Prod.ext h h') =
      valueAt φ h ⊗ₘ valueAt ψ h' := by
  subst h h'
  exact (Category.comp_id _).trans (congrArg₂ (· ⊗ₘ ·) (Category.comp_id _).symm
    (Category.comp_id _).symm)

theorem valueAt_exteriorIso {A : S} {s : A ⟶ E ⊗ E₁} {s₁ : A ⟶ E} {s₂ : A ⟶ E₁}
    (h : s ≫ fst E E₁ = s₁) (h' : s ≫ snd E E₁ = s₂) :
    valueAt (exteriorIso d c d₁ c₁).hom (i := s) (j := (s₁, s₂)) (Prod.ext h h') =
      δ (F.map s) _ _ ≫ ((F.comp h).hom.app c ⊗ₘ (F.comp h').hom.app c₁) := by
  subst h h'
  exact Category.comp_id _

variable {B B₁ : S} {b : B ⟶ U} {a : 𝒜 B} {b₁ : B₁ ⟶ U} {a₁ : 𝒜 B₁}

/-- The exterior product of two arrows to pullbacks. -/
def exteriorArrow {r : B ⟶ E} (φ : a ⟶ (F.map r).obj c) {r₁ : B₁ ⟶ E₁}
    (φ₁ : a₁ ⟶ (F.map r₁).obj c₁) : (F.map (fst B B₁)).obj a ⊗ (F.map (snd B B₁)).obj a₁ ⟶
      (F.map (r ⊗ₘ r₁)).obj ((F.map (fst E E₁)).obj c ⊗ (F.map (snd E E₁)).obj c₁) :=
  (TensorPullback.squareArrow (tensorHom_fst r r₁) φ ⊗ₘ
    TensorPullback.squareArrow (tensorHom_snd r r₁) φ₁) ≫
      μ (F.map (r ⊗ₘ r₁)) _ _

theorem map_exteriorArrow {r : B ⟶ E} (φ : a ⟶ (F.map r).obj c) {r₁ : B₁ ⟶ E₁}
    (φ₁ : a₁ ⟶ (F.map r₁).obj c₁) {A : S} {s : A ⟶ B ⊗ B₁} {s₁ : A ⟶ B} {s₂ : A ⟶ B₁}
    {u : A ⟶ E ⊗ E₁} (h : s ≫ fst B B₁ = s₁) (h' : s ≫ snd B B₁ = s₂) (hu : s ≫ (r ⊗ₘ r₁) = u)
    {t : A ⟶ E} {t' : A ⟶ E₁} (ht : u ≫ fst E E₁ = t) (ht' : u ≫ snd E E₁ = t') (k : s₁ ≫ r = t)
    (k' : s₂ ≫ r₁ = t') :
    ((F.map s).map (exteriorArrow φ φ₁) ≫ (F.comp hu).hom.app _) ≫ δ (F.map u) _ _ ≫
        ((F.comp ht).hom.app c ⊗ₘ (F.comp ht').hom.app c₁) =
      (δ (F.map s) _ _ ≫ ((F.comp h).hom.app a ⊗ₘ (F.comp h').hom.app a₁)) ≫
        (((F.map s₁).map φ ≫ (F.comp k).hom.app c) ⊗ₘ
          ((F.map s₂).map φ₁ ≫ (F.comp k').hom.app c₁)) := by
  have e := TensorPullback.map_tensorHom_μ hu (TensorPullback.squareArrow (tensorHom_fst r r₁) φ)
    (TensorPullback.squareArrow (tensorHom_snd r r₁) φ₁)
  rw [exteriorArrow, Category.assoc, reassoc_of% e, tensorHom_comp_tensorHom, Category.assoc,
    Category.assoc, TensorPullback.map_squareArrow (tensorHom_fst r r₁) φ h hu ht k,
    TensorPullback.map_squareArrow (tensorHom_snd r r₁) φ₁ h' hu ht' k', Category.assoc,
    tensorHom_comp_tensorHom]

theorem degree_exterior {r : B ⟶ E} (w : r ≫ d = b) {r₁ : B₁ ⟶ E₁} (w₁ : r₁ ≫ d₁ = b₁) :
    (r ⊗ₘ r₁) ≫ ((fst E E₁ ≫ d) * (snd E E₁ ≫ d₁)) = (fst B B₁ ≫ b) * (snd B B₁ ≫ b₁) := by
  rw [MonObj.comp_mul, tensorHom_fst_assoc, tensorHom_snd_assoc, w, w₁]

/-- **Exterior products are natural.** -/
theorem exteriorIso_naturality {r : B ⟶ E} (w : r ≫ d = b) (φ : a ⟶ (F.map r).obj c)
    {r₁ : B₁ ⟶ E₁} (w₁ : r₁ ≫ d₁ = b₁) (φ₁ : a₁ ⟶ (F.map r₁).obj c₁) :
    placedMap (r ⊗ₘ r₁) (degree_exterior w w₁) (exteriorArrow φ φ₁) ≫ (exteriorIso d c d₁ c₁).hom =
      (exteriorIso b a b₁ a₁).hom ≫ (placedMap r w φ ⊗ₘ placedMap r₁ w₁ φ₁) := by
  have h : 𝟙 (B ⊗ B₁) ≫ fst B B₁ = fst B B₁ := Category.id_comp _
  have h' : 𝟙 (B ⊗ B₁) ≫ snd B B₁ = snd B B₁ := Category.id_comp _
  have hu : 𝟙 (B ⊗ B₁) ≫ (r ⊗ₘ r₁) = r ⊗ₘ r₁ := Category.id_comp _
  have k : (𝟙 (B ⊗ B₁) ≫ (r ⊗ₘ r₁)) ≫ fst E E₁ = fst B B₁ ≫ r := by rw [hu, tensorHom_fst]
  have k' : (𝟙 (B ⊗ B₁) ≫ (r ⊗ₘ r₁)) ≫ snd E E₁ = snd B B₁ ≫ r₁ := by rw [hu, tensorHom_snd]
  have l : (𝟙 (B ⊗ B₁) ≫ fst B B₁) ≫ r = fst B B₁ ≫ r := by rw [h]
  have l' : (𝟙 (B ⊗ B₁) ≫ snd B B₁) ≫ r₁ = snd B B₁ ≫ r₁ := by rw [h']
  let t : (placed F d c ⊗ placed F d₁ c₁).index (B ⊗ B₁) := (fst B B₁ ≫ r, snd B B₁ ≫ r₁)
  let t' : (placed F b a ⊗ placed F b₁ a₁).index (B ⊗ B₁) := (fst B B₁, snd B B₁)
  refine hom_ext_valueAt (isUniversal_placed _ _) (j := t) (Prod.ext k k') (Prod.ext l l') ?_
  refine (valueAt_comp (placedMap (r ⊗ₘ r₁) (degree_exterior w w₁) (exteriorArrow φ φ₁))
    (exteriorIso d c d₁ c₁).hom (i := 𝟙 (B ⊗ B₁)) (j := r ⊗ₘ r₁) (l := t) hu
      (Prod.ext (tensorHom_fst r r₁) (tensorHom_snd r r₁)) _).trans (Eq.trans ?_
        (valueAt_comp (exteriorIso b a b₁ a₁).hom (placedMap r w φ ⊗ₘ placedMap r₁ w₁ φ₁)
          (i := 𝟙 (B ⊗ B₁)) (j := t') (l := t) (Prod.ext h h') rfl _).symm)
  refine (congrArg₂ (· ≫ ·) (valueAt_placedMap _ _ hu) (valueAt_exteriorIso (tensorHom_fst r r₁)
    (tensorHom_snd r r₁))).trans (Eq.trans ?_ (congrArg₂ (· ≫ ·) (valueAt_exteriorIso h h')
      ((valueAt_tensorHom (placedMap r w φ) (placedMap r₁ w₁ φ₁) rfl rfl).trans
        (congrArg₂ (· ⊗ₘ ·) (valueAt_placedMap w φ rfl) (valueAt_placedMap w₁ φ₁ rfl)))).symm)
  exact map_exteriorArrow φ φ₁ h h' hu (tensorHom_fst r r₁) (tensorHom_snd r r₁) rfl rfl

end Exterior

end GradedSystem

end CategoryTheory

end
