import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import Mathlib.CategoryTheory.FiberedCategory.Fiber

/-!
# Actions from opfibrations with Segal's condition

Let `r : 𝒳 ⥤ 𝒜` be a functor over `q : 𝒜 ⥤ 𝒟` such that `r ⋙ q` has strongly cocartesian lifts
and let `o` be an object of `𝒟`, so that for certain arrows `t : d ⟶ o` an object of `𝒳` over
`d` is the same as an object of `𝒜` over `d` and an object over `o`, its image along `t`.
Then an object of `𝒜` over `d`, with arrows `s` and `t` to `o`, acts on the fibre over `o`:
form the pair and push it along `s`.

For `q` the homotopy category of a monoidal infinity-category over the opposite of the simplex
category and `r` that of a category tensored over it, with `o = [0]` and `s`, `t` the first and
last vertex, this is the action of a family of objects on the underlying category.

## Main definitions

* `CategoryTheory.SegalAction.IsTensored q r o T`: the hypotheses.
* `CategoryTheory.SegalAction.Word q o T`: the objects that act.
* `CategoryTheory.SegalAction.act`, `CategoryTheory.SegalAction.actMap`: the action.
* `CategoryTheory.SegalAction.Cut`, `CategoryTheory.SegalAction.splitIso`: the action of a word
  is the composite of the actions of its two parts.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.SegalAction

open CategoryTheory.Functor Category IsHomLift

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] {𝒜 : Type u₂} [Category.{v₂} 𝒜]
  {𝒳 : Type u₃} [Category.{v₃} 𝒳] {q : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {o : 𝒟}

/-- An arrow over an arrow of the intermediate category lies over its image in the base. -/
theorem isHomLift_of_map {R S : 𝒟} (f : R ⟶ S) {x y : 𝒳} (φ : x ⟶ y)
    [h : q.IsHomLift f (r.map φ)] : (r ⋙ q).IsHomLift f φ := by
  obtain ⟨⟩ := h
  exact IsHomLift.map (r ⋙ q) φ

/-- The image in the intermediate category of an arrow over the base lies over the base. -/
theorem isHomLift_map {R S : 𝒟} (f : R ⟶ S) {x y : 𝒳} (φ : x ⟶ y)
    [(r ⋙ q).IsHomLift f φ] : q.IsHomLift f (r.map φ) := by
  subst_hom_lift (r ⋙ q) f φ
  exact IsHomLift.map q (r.map φ)

variable (q r o) in
/-- The hypotheses on `r : 𝒳 ⥤ 𝒜` over `q`: strongly cocartesian lifts exist and go to such
arrows of `𝒜`, and for each arrow `t : d ⟶ o` in `T` an object over `d` is a pair of an object
of `𝒜` over `d` and an object over `o`. -/
structure IsTensored (T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop) : Prop where
  /-- Arrows of the base lift to strongly cocartesian arrows. -/
  exists_cocartesian : ∀ (x : 𝒳) {S : 𝒟} (f : (r ⋙ q).obj x ⟶ S),
    ∃ (y : 𝒳) (φ : x ⟶ y), (r ⋙ q).IsStronglyCocartesian f φ
  /-- The functor `r` preserves strongly cocartesian arrows. -/
  map_cocartesian : ∀ {R S : 𝒟} (f : R ⟶ S) {x y : 𝒳} (φ : x ⟶ y),
    (r ⋙ q).IsStronglyCocartesian f φ → q.IsStronglyCocartesian f (r.map φ)
  /-- Every pair comes from an object. -/
  exists_pair : ∀ {d : 𝒟} (t : d ⟶ o), T t → ∀ (a : 𝒜), q.obj a = d →
    ∀ (m : (r ⋙ q).Fiber o), ∃ (Y : 𝒳) (η : Y ⟶ (Fiber.fiberInclusion.obj m)) (α : r.obj Y ≅ a),
      (r ⋙ q).IsStronglyCocartesian t η ∧ q.IsHomLift (𝟙 d) α.hom
  /-- An arrow into an object over `d` is a pair of arrows. -/
  existsUnique_lift : ∀ {d : 𝒟} (t : d ⟶ o), T t → ∀ {X Y m : 𝒳} (η : Y ⟶ m),
    (r ⋙ q).IsStronglyCocartesian t η → ∀ {R : 𝒟} (f : R ⟶ d) (gA : r.obj X ⟶ r.obj Y)
      (gm : X ⟶ m), q.IsHomLift f gA → (r ⋙ q).IsHomLift (f ≫ t) gm →
        ∃! g : X ⟶ Y, r.map g = gA ∧ g ≫ η = gm

variable (q o) in
/-- An object of `𝒜` with two arrows to `o`, the second of them in `T`. -/
structure Word (T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop) where
  /-- The object. -/
  obj : 𝒜
  /-- The arrow along which the result is formed. -/
  s : q.obj obj ⟶ o
  /-- The arrow that gives the object acted on. -/
  t : q.obj obj ⟶ o
  /-- Segal's condition is known along `t`. -/
  mem : T t

variable {T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop}

/-- A morphism of words: an arrow of `𝒜` that preserves the two arrows to `o`. -/
@[ext]
structure WordHom (V W : Word q o T) where
  /-- The arrow. -/
  hom : V.obj ⟶ W.obj
  /-- The first arrow to `o` is preserved. -/
  comp_s : q.map hom ≫ W.s = V.s
  /-- The second arrow to `o` is preserved. -/
  comp_t : q.map hom ≫ W.t = V.t

instance : Category (Word q o T) where
  Hom := WordHom
  id W := ⟨𝟙 _, by simp, by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, by simp [f.comp_s, g.comp_s], by simp [f.comp_t, g.comp_t]⟩
  id_comp f := WordHom.ext (Category.id_comp _)
  comp_id f := WordHom.ext (Category.comp_id _)
  assoc f g h := WordHom.ext (Category.assoc _ _ _)

namespace IsTensored

variable (hr : IsTensored q r o T)
include hr

/-- Strongly cocartesian lifts at an object with a named image. -/
theorem exists_cocartesian' (x : 𝒳) {R S : 𝒟} (hx : (r ⋙ q).obj x = R) (f : R ⟶ S) :
    ∃ (y : 𝒳) (φ : x ⟶ y), (r ⋙ q).IsStronglyCocartesian f φ := by
  subst hx
  exact hr.exists_cocartesian x f

variable (W : Word q o T) (m : (r ⋙ q).Fiber o)

/-- The object that stands for the pair of a word and an object over `o`. -/
noncomputable def pair : 𝒳 := (hr.exists_pair W.t W.mem W.obj rfl m).choose

/-- The projection of a pair to the object over `o`. -/
noncomputable def proj : hr.pair W m ⟶ (Fiber.fiberInclusion.obj m) :=
  (hr.exists_pair W.t W.mem W.obj rfl m).choose_spec.choose

/-- The word of a pair. -/
noncomputable def wordIso : r.obj (hr.pair W m) ≅ W.obj :=
  (hr.exists_pair W.t W.mem W.obj rfl m).choose_spec.choose_spec.choose

instance : (r ⋙ q).IsStronglyCocartesian W.t (hr.proj W m) :=
  (hr.exists_pair W.t W.mem W.obj rfl m).choose_spec.choose_spec.choose_spec.1

instance : q.IsHomLift (𝟙 (q.obj W.obj)) (hr.wordIso W m).hom :=
  (hr.exists_pair W.t W.mem W.obj rfl m).choose_spec.choose_spec.choose_spec.2

theorem obj_pair : (r ⋙ q).obj (hr.pair W m) = q.obj W.obj :=
  domain_eq (r ⋙ q) W.t (hr.proj W m)

theorem exists_value : ∃ (y : (r ⋙ q).Fiber o) (φ : hr.pair W m ⟶ Fiber.fiberInclusion.obj y),
    (r ⋙ q).IsStronglyCocartesian W.s φ := by
  obtain ⟨y, φ, hφ⟩ := hr.exists_cocartesian' _ (hr.obj_pair W m) W.s
  exact ⟨Fiber.mk (codomain_eq (r ⋙ q) W.s φ), φ, hφ⟩

/-- The value of the action: the pushforward of the pair along `s`, in the fibre over `o`. -/
noncomputable def valueFiber : (r ⋙ q).Fiber o := (hr.exists_value W m).choose

/-- The cocartesian arrow from a pair to the value of the action. -/
noncomputable def toValue : hr.pair W m ⟶ Fiber.fiberInclusion.obj (hr.valueFiber W m) :=
  (hr.exists_value W m).choose_spec.choose

instance : (r ⋙ q).IsStronglyCocartesian W.s (hr.toValue W m) :=
  (hr.exists_value W m).choose_spec.choose_spec

/-- Two arrows into a pair with the same image in `𝒜` and the same composite with the
projection are equal. -/
theorem pair_hom_ext {X : 𝒳} {f g : X ⟶ hr.pair W m} (hA : r.map f = r.map g)
    (hm : f ≫ hr.proj W m = g ≫ hr.proj W m) : f = g := by
  have hf : (r ⋙ q).IsHomLift ((r ⋙ q).map f ≫ eqToHom (hr.obj_pair W m)) f := inferInstance
  exact (hr.existsUnique_lift W.t W.mem (hr.proj W m) inferInstance
    ((r ⋙ q).map f ≫ eqToHom (hr.obj_pair W m)) (r.map f) (f ≫ hr.proj W m)
    (isHomLift_map _ f) inferInstance).unique ⟨rfl, rfl⟩ ⟨hA.symm, hm.symm⟩

/-- The arrow into a pair given by its two components. -/
theorem existsUnique_toPair {X : 𝒳} {R : 𝒟} (f : R ⟶ q.obj W.obj) (gA : r.obj X ⟶ W.obj)
    (gm : X ⟶ (Fiber.fiberInclusion.obj m)) [q.IsHomLift f gA] [(r ⋙ q).IsHomLift (f ≫ W.t) gm] :
    ∃ g : X ⟶ hr.pair W m, (r ⋙ q).IsHomLift f g ∧
      r.map g ≫ (hr.wordIso W m).hom = gA ∧ g ≫ hr.proj W m = gm := by
  obtain ⟨g, ⟨hA, hm⟩, -⟩ := hr.existsUnique_lift W.t W.mem (hr.proj W m) inferInstance f
    (gA ≫ (hr.wordIso W m).inv) gm inferInstance inferInstance
  have : q.IsHomLift f (r.map g) := by rw [hA]; infer_instance
  exact ⟨g, isHomLift_of_map f g, by rw [hA, assoc, Iso.inv_hom_id, comp_id], hm⟩

/-- The arrow into a pair given by its two components. -/
noncomputable def toPair {X : 𝒳} {R : 𝒟} (f : R ⟶ q.obj W.obj) (gA : r.obj X ⟶ W.obj)
    (gm : X ⟶ (Fiber.fiberInclusion.obj m)) [q.IsHomLift f gA] [(r ⋙ q).IsHomLift (f ≫ W.t) gm] : X ⟶ hr.pair W m :=
  (hr.existsUnique_toPair W m f gA gm).choose

section ToPair

variable {X : 𝒳} {R : 𝒟} (f : R ⟶ q.obj W.obj) (gA : r.obj X ⟶ W.obj) (gm : X ⟶ (Fiber.fiberInclusion.obj m))
  [q.IsHomLift f gA] [(r ⋙ q).IsHomLift (f ≫ W.t) gm]

instance : (r ⋙ q).IsHomLift f (hr.toPair W m f gA gm) :=
  (hr.existsUnique_toPair W m f gA gm).choose_spec.1

@[reassoc (attr := simp)]
theorem map_toPair : r.map (hr.toPair W m f gA gm) ≫ (hr.wordIso W m).hom = gA :=
  (hr.existsUnique_toPair W m f gA gm).choose_spec.2.1

@[reassoc (attr := simp)]
theorem toPair_proj : hr.toPair W m f gA gm ≫ hr.proj W m = gm :=
  (hr.existsUnique_toPair W m f gA gm).choose_spec.2.2

end ToPair

/-- An arrow into a pair is cocartesian if both of its components are. -/
theorem isStronglyCocartesian_toPair {X : 𝒳} {R : 𝒟} (f : R ⟶ q.obj W.obj)
    (g : X ⟶ hr.pair W m) [(r ⋙ q).IsHomLift f g] (hA : q.IsStronglyCocartesian f (r.map g))
    (hm : (r ⋙ q).IsStronglyCocartesian (f ≫ W.t) (g ≫ hr.proj W m)) :
    (r ⋙ q).IsStronglyCocartesian f g := by
  obtain ⟨Z, φ, hφ⟩ := hr.exists_cocartesian' X (domain_eq (r ⋙ q) f g) f
  let χ : Z ⟶ hr.pair W m :=
    IsStronglyCocartesian.map (r ⋙ q) f φ (g := 𝟙 (q.obj W.obj)) (comp_id f).symm g
  have hφA := hr.map_cocartesian f φ hφ
  have hχ₀ : (r ⋙ q).IsHomLift (𝟙 (q.obj W.obj)) χ :=
    IsStronglyCocartesian.map_isHomLift (r ⋙ q) f φ (comp_id f).symm g
  have : q.IsHomLift (𝟙 (q.obj W.obj)) (r.map χ) := isHomLift_map _ _
  have hχA : IsIso (r.map χ) := by
    have h : r.map φ ≫ r.map χ = r.map g := by
      rw [← r.map_comp, IsStronglyCocartesian.fac]
    have : q.IsStronglyCocartesian (f ≫ 𝟙 _) (r.map φ ≫ r.map χ) := by
      rw [comp_id, h]; exact hA
    have := IsStronglyCocartesian.of_comp (p := q) (f := f) (g := 𝟙 (q.obj W.obj)) (φ := r.map φ)
      (ψ := r.map χ)
    exact IsStronglyCocartesian.isIso_of_base_isIso q (𝟙 (q.obj W.obj)) (r.map χ)
  have hχm : (r ⋙ q).IsStronglyCocartesian (𝟙 _ ≫ W.t) (χ ≫ hr.proj W m) := by
    have : (r ⋙ q).IsStronglyCocartesian (f ≫ 𝟙 _ ≫ W.t) (φ ≫ χ ≫ hr.proj W m) := by
      rw [id_comp, IsStronglyCocartesian.fac_assoc]; exact hm
    exact IsStronglyCocartesian.of_comp (p := r ⋙ q) (f := f) (φ := φ)
  obtain ⟨κ, hκ, hκχ, hκm⟩ : ∃ κ : hr.pair W m ⟶ Z, (r ⋙ q).IsHomLift (𝟙 (q.obj W.obj)) κ ∧
      r.map κ = inv (r.map χ) ∧ κ ≫ χ ≫ hr.proj W m = hr.proj W m := by
    have hZ : (r ⋙ q).IsStronglyCocartesian W.t (χ ≫ hr.proj W m) := by simpa using hχm
    obtain ⟨κ, ⟨hA', hm'⟩, -⟩ := hr.existsUnique_lift W.t W.mem (χ ≫ hr.proj W m) hZ
      (𝟙 (q.obj W.obj)) (inv (r.map χ)) (hr.proj W m) inferInstance
      (by rw [id_comp]; infer_instance)
    have : q.IsHomLift (𝟙 (q.obj W.obj)) (r.map κ) := by rw [hA']; infer_instance
    exact ⟨κ, isHomLift_of_map _ _, hA', hm'⟩
  have h₁ : κ ≫ χ = 𝟙 _ := hr.pair_hom_ext W m (by rw [r.map_comp, hκχ, r.map_id]; simp)
    (by rw [assoc, hκm, id_comp])
  have hZ : (r ⋙ q).IsStronglyCocartesian W.t (χ ≫ hr.proj W m) := by simpa using hχm
  have h₂ : χ ≫ κ = 𝟙 _ := by
    have hl : (r ⋙ q).IsHomLift (𝟙 (q.obj W.obj) ≫ W.t) (χ ≫ hr.proj W m) := by
      rw [id_comp]; infer_instance
    exact (hr.existsUnique_lift W.t W.mem (χ ≫ hr.proj W m) hZ (𝟙 (q.obj W.obj)) (𝟙 (r.obj Z))
      (χ ≫ hr.proj W m) (IsHomLift.id (codomain_eq (r ⋙ q) f φ)) hl).unique
      ⟨by rw [r.map_comp, hκχ]; simp, by rw [assoc, hκm]⟩ ⟨r.map_id _, id_comp _⟩
  have : IsIso χ := ⟨κ, h₂, h₁⟩
  have h : φ ≫ χ = g := IsStronglyCocartesian.fac _ _ _ _ _
  have hχ : (r ⋙ q).IsStronglyCocartesian (𝟙 (q.obj W.obj)) χ :=
    IsStronglyCocartesian.of_isIso _ _ _
  rw [← h, ← comp_id f]
  infer_instance

/-- A morphism out of the value of the action from an arrow out of the pair over `s`. -/
noncomputable def valueDesc {Z : (r ⋙ q).Fiber o} (g : hr.pair W m ⟶ Fiber.fiberInclusion.obj Z)
    [(r ⋙ q).IsHomLift W.s g] : hr.valueFiber W m ⟶ Z :=
  let k : Fiber.fiberInclusion.obj (hr.valueFiber W m) ⟶ Fiber.fiberInclusion.obj Z :=
    IsStronglyCocartesian.map (r ⋙ q) W.s (hr.toValue W m) (g := 𝟙 o) (comp_id W.s).symm g
  ⟨k, IsStronglyCocartesian.map_isHomLift (r ⋙ q) W.s (hr.toValue W m) (comp_id W.s).symm g⟩

@[reassoc (attr := simp)]
theorem toValue_valueDesc {Z : (r ⋙ q).Fiber o} (g : hr.pair W m ⟶ Fiber.fiberInclusion.obj Z)
    [(r ⋙ q).IsHomLift W.s g] :
    hr.toValue W m ≫ Fiber.fiberInclusion.map (hr.valueDesc W m g) = g := by
  change hr.toValue W m ≫ IsStronglyCocartesian.map (r ⋙ q) W.s (hr.toValue W m)
    (comp_id W.s).symm g = g
  exact IsStronglyCocartesian.fac (r ⋙ q) W.s (hr.toValue W m) (comp_id W.s).symm g

/-- Morphisms out of the value of the action are determined on the pair. -/
theorem value_hom_ext {Z : (r ⋙ q).Fiber o} {f g : hr.valueFiber W m ⟶ Z}
    (h : hr.toValue W m ≫ (Fiber.fiberInclusion.map f) = hr.toValue W m ≫ (Fiber.fiberInclusion.map g)) : f = g := by
  exact Fiber.hom_ext (IsStronglyCocartesian.ext (r ⋙ q) W.s (hr.toValue W m) (𝟙 o) h)

/-- The morphism of values given by an arrow of pairs that respects `s`. -/
theorem isIso_valueDesc {Z : (r ⋙ q).Fiber o} (g : hr.pair W m ⟶ (Fiber.fiberInclusion.obj Z))
    [(r ⋙ q).IsStronglyCocartesian W.s g] : IsIso (hr.valueDesc W m g) := by
  let k : (Fiber.fiberInclusion.obj Z) ⟶ Fiber.fiberInclusion.obj (hr.valueFiber W m) :=
    IsStronglyCocartesian.map (r ⋙ q) W.s g (g := 𝟙 o) (comp_id W.s).symm (hr.toValue W m)
  have hk : g ≫ k = hr.toValue W m := IsStronglyCocartesian.fac _ _ _ _ _
  have hk' : (r ⋙ q).IsHomLift (𝟙 o) k :=
    IsStronglyCocartesian.map_isHomLift (r ⋙ q) W.s g (comp_id W.s).symm (hr.toValue W m)
  have : (r ⋙ q).IsHomLift (𝟙 o) (𝟙 (Fiber.fiberInclusion.obj Z)) := IsHomLift.id Z.2
  refine ⟨⟨k, hk'⟩, hr.value_hom_ext W m ?_, Fiber.hom_ext ?_⟩
  · rw [Fiber.fiberInclusion.map_comp, toValue_valueDesc_assoc]
    exact hk.trans (comp_id _).symm
  · rw [Fiber.fiberInclusion.map_comp, Fiber.fiberInclusion.map_id]
    refine IsStronglyCocartesian.ext (r ⋙ q) W.s g (𝟙 o) ?_
    change g ≫ k ≫ _ = _
    rw [← assoc, hk, toValue_valueDesc, comp_id]

end IsTensored

variable (hr : IsTensored q r o T)

/-- The arrow of pairs given by a morphism of words and a morphism over `o`. -/
noncomputable def pairMap {V W : Word q o T} (h : V ⟶ W) {m n : (r ⋙ q).Fiber o} (g : m ⟶ n) :
    hr.pair V m ⟶ hr.pair W n :=
  haveI : q.IsHomLift (q.map h.hom) ((hr.wordIso V m).hom ≫ h.hom) := inferInstance
  haveI : (r ⋙ q).IsHomLift (q.map h.hom ≫ W.t) (hr.proj V m ≫ (Fiber.fiberInclusion.map g)) := by
    have := g.2
    rw [h.comp_t]; infer_instance
  hr.toPair W n (q.map h.hom) ((hr.wordIso V m).hom ≫ h.hom) (hr.proj V m ≫ (Fiber.fiberInclusion.map g))

instance {V W : Word q o T} (h : V ⟶ W) {m n : (r ⋙ q).Fiber o} (g : m ⟶ n) :
    (r ⋙ q).IsHomLift (q.map h.hom) (pairMap hr h g) := by
  unfold pairMap; infer_instance

@[reassoc (attr := simp)]
theorem map_pairMap {V W : Word q o T} (h : V ⟶ W) {m n : (r ⋙ q).Fiber o} (g : m ⟶ n) :
    r.map (pairMap hr h g) ≫ (hr.wordIso W n).hom = (hr.wordIso V m).hom ≫ h.hom := by
  simp [pairMap]

@[reassoc (attr := simp)]
theorem pairMap_proj {V W : Word q o T} (h : V ⟶ W) {m n : (r ⋙ q).Fiber o} (g : m ⟶ n) :
    pairMap hr h g ≫ hr.proj W n = hr.proj V m ≫ (Fiber.fiberInclusion.map g) := by
  simp [pairMap]

instance {V W : Word q o T} (h : V ⟶ W) {m n : (r ⋙ q).Fiber o} (g : m ⟶ n) :
    (r ⋙ q).IsHomLift V.s (pairMap hr h g ≫ hr.toValue W n) := by
  rw [← h.comp_s]; infer_instance

/-- The action on a morphism of words and a morphism over `o`. -/
noncomputable def valueMap {V W : Word q o T} (h : V ⟶ W) {m n : (r ⋙ q).Fiber o} (g : m ⟶ n) :
    hr.valueFiber V m ⟶ hr.valueFiber W n :=
  hr.valueDesc V m (Z := hr.valueFiber W n) (pairMap hr h g ≫ hr.toValue W n)

@[reassoc (attr := simp)]
theorem toValue_valueMap {V W : Word q o T} (h : V ⟶ W) {m n : (r ⋙ q).Fiber o} (g : m ⟶ n) :
    hr.toValue V m ≫ Fiber.fiberInclusion.map (valueMap hr h g) = pairMap hr h g ≫ hr.toValue W n :=
  hr.toValue_valueDesc V m _

theorem valueMap_id (W : Word q o T) (m : (r ⋙ q).Fiber o) :
    valueMap hr (𝟙 W) (𝟙 m) = 𝟙 _ := by
  refine hr.value_hom_ext W m ?_
  have h : pairMap hr (𝟙 W) (𝟙 m) = 𝟙 _ := hr.pair_hom_ext W m
    (by
      rw [← cancel_mono (hr.wordIso W m).hom, map_pairMap, r.map_id, id_comp]
      exact comp_id _)
    (by rw [pairMap_proj, id_comp]; exact comp_id _)
  rw [toValue_valueMap, h, id_comp]
  exact (comp_id _).symm

theorem valueMap_comp {U V W : Word q o T} (h : U ⟶ V) (k : V ⟶ W) {l m n : (r ⋙ q).Fiber o}
    (f : l ⟶ m) (g : m ⟶ n) :
    valueMap hr h f ≫ valueMap hr k g = valueMap hr (h ≫ k) (f ≫ g) := by
  refine hr.value_hom_ext U l ?_
  change hr.toValue U l ≫ Fiber.fiberInclusion.map (valueMap hr h f) ≫ Fiber.fiberInclusion.map (valueMap hr k g) = _
  have e : pairMap hr h f ≫ pairMap hr k g = pairMap hr (h ≫ k) (f ≫ g) :=
    hr.pair_hom_ext W n
      (by
        rw [← cancel_mono (hr.wordIso W n).hom, map_pairMap, r.map_comp, assoc, map_pairMap,
          map_pairMap_assoc]
        rfl)
      (by rw [assoc, pairMap_proj, pairMap_proj_assoc, pairMap_proj]; rfl)
  rw [toValue_valueMap_assoc, toValue_valueMap, toValue_valueMap, ← assoc, e]

/-- The action of a word on the fibre over `o`. -/
noncomputable def act (W : Word q o T) : (r ⋙ q).Fiber o ⥤ (r ⋙ q).Fiber o where
  obj m := hr.valueFiber W m
  map g := valueMap hr (𝟙 W) g
  map_id m := valueMap_id hr W m
  map_comp f g := by rw [valueMap_comp, id_comp]

/-- The action of a morphism of words. -/
noncomputable def actMap {V W : Word q o T} (h : V ⟶ W) : act hr V ⟶ act hr W where
  app m := valueMap hr h (𝟙 m)
  naturality m n g := by
    change valueMap hr (𝟙 V) g ≫ valueMap hr h (𝟙 n) = valueMap hr h (𝟙 m) ≫ valueMap hr (𝟙 W) g
    simp [valueMap_comp]

theorem actMap_comp {U V W : Word q o T} (h : U ⟶ V) (k : V ⟶ W) :
    actMap hr h ≫ actMap hr k = actMap hr (h ≫ k) := by
  ext m : 2
  change valueMap hr h (𝟙 m) ≫ valueMap hr k (𝟙 m) = valueMap hr (h ≫ k) (𝟙 m)
  rw [valueMap_comp, comp_id]

theorem actMap_id (W : Word q o T) : actMap hr (𝟙 W) = 𝟙 _ := by
  ext m : 2
  exact valueMap_id hr W m

theorem valueMap_map_comp (W : Word q o T) {l m n : (r ⋙ q).Fiber o} (f : l ⟶ m) (g : m ⟶ n) :
    valueMap hr (𝟙 W) (f ≫ g) = valueMap hr (𝟙 W) f ≫ valueMap hr (𝟙 W) g := by
  rw [valueMap_comp, id_comp]

/-- A cocartesian morphism of words acts by an isomorphism. -/
theorem isIso_valueMap {V W : Word q o T} (h : V ⟶ W)
    (hh : q.IsStronglyCocartesian (q.map h.hom) h.hom) (m : (r ⋙ q).Fiber o) :
    IsIso (valueMap hr h (𝟙 m)) := by
  have hA : q.IsStronglyCocartesian (q.map h.hom) (r.map (pairMap hr h (𝟙 m))) := by
    have e : r.map (pairMap hr h (𝟙 m)) =
        ((hr.wordIso V m).hom ≫ h.hom) ≫ (hr.wordIso W m).inv := by
      rw [← map_pairMap hr h (𝟙 m), assoc, Iso.hom_inv_id, comp_id]
    have := hh
    have : q.IsStronglyCocartesian (𝟙 (q.obj V.obj)) (hr.wordIso V m).hom := inferInstance
    have : q.IsStronglyCocartesian (𝟙 (q.obj W.obj)) (hr.wordIso W m).inv :=
      IsStronglyCocartesian.of_isIso _ _ _
    rw [e, show q.map h.hom = (𝟙 _ ≫ q.map h.hom) ≫ 𝟙 _ by simp]
    infer_instance
  have : (r ⋙ q).IsStronglyCocartesian (q.map h.hom) (pairMap hr h (𝟙 m)) :=
    hr.isStronglyCocartesian_toPair W m _ _ hA (by
      rw [h.comp_t, pairMap_proj]
      change (r ⋙ q).IsStronglyCocartesian V.t (hr.proj V m ≫ 𝟙 (Fiber.fiberInclusion.obj m))
      rw [comp_id]; infer_instance)
  have : (r ⋙ q).IsStronglyCocartesian V.s (pairMap hr h (𝟙 m) ≫ hr.toValue W m) := by
    rw [← h.comp_s]; infer_instance
  exact hr.isIso_valueDesc V m (pairMap hr h (𝟙 m) ≫ hr.toValue W m)

end CategoryTheory.SegalAction
