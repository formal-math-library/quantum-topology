import Canon.Lemmas.ComplementaryLemmas.CoherentMonoidal.Cylinder

/-!
# The category of families of objects

A family of objects of an infinity-category `X` over a simplicial set `K` is a map `K ⟶ X`.  The
families form a category, in which the morphisms are the natural transformations up to homotopy.
Functors `X ⟶ Y` and functors of two variables act on families, and natural transformations between
functors are natural in the families.

## Main definitions and results

* `ComplementaryLemmas.ObjectFamily K X`: the category of families.
* `ComplementaryLemmas.ObjectFamily.homMk`: the morphism of a natural transformation.
* `ComplementaryLemmas.ObjectFamily.image`: the functor on families of a functor `X ⟶ Y`.
* `ComplementaryLemmas.ObjectFamily.map₂`: a functor of two variables on morphisms of families.
* `ComplementaryLemmas.ObjectFamily.homMk_naturality`: natural transformations are natural in the families.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace ComplementaryLemmas

/-- A family of objects of `X` over `K`. -/
structure ObjectFamily (K X : SSet.{u}) where
  /-- The map that gives the objects. -/
  toMap : K ⟶ X

namespace ObjectFamily

variable {K L X Y Z : SSet.{u}}

/-- The families form a category: the homotopy category of the simplicial set of maps. -/
instance : Category (ObjectFamily K X) where
  Hom f g := Truncated.HomotopyCategory.mk (V := (truncation 2).obj (SimplicialCategory.sHom K X))
    (MapEdge.mapVertex f.toMap) ⟶ Truncated.HomotopyCategory.mk (MapEdge.mapVertex g.toMap)
  id _ := 𝟙 _
  comp a b := a ≫ b

/-- The morphism of families that a natural transformation gives. -/
def homMk {f g : ObjectFamily K X} (h : K ⊗ Δ[1] ⟶ X) (h₀ : ι₀ ≫ h = f.toMap)
    (h₁ : ι₁ ≫ h = g.toMap) : f ⟶ g :=
  MapEdge.cls h h₀ h₁

/-- The constant transformation is the identity. -/
theorem homMk_fst (f : ObjectFamily K X) : homMk (fst K Δ[1] ≫ f.toMap) (by simp) (by simp) = 𝟙 f :=
  MapEdge.cls_fst f.toMap _ _

variable [Quasicategory X]

/-- Every morphism of families is given by a natural transformation. -/
theorem exists_homMk_eq {f g : ObjectFamily K X} (m : f ⟶ g) : ∃ h h₀ h₁, homMk h h₀ h₁ = m :=
  MapEdge.exists_cls_eq m

/-- Composites of morphisms are composites of natural transformations. -/
theorem homMk_comp_iff {f g k : ObjectFamily K X} {a b c : K ⊗ Δ[1] ⟶ X} (a₀ : ι₀ ≫ a = f.toMap)
    (a₁ : ι₁ ≫ a = g.toMap) (b₀ : ι₀ ≫ b = g.toMap) (b₁ : ι₁ ≫ b = k.toMap)
    (c₀ : ι₀ ≫ c = f.toMap) (c₁ : ι₁ ≫ c = k.toMap) :
    homMk a a₀ a₁ ≫ homMk b b₀ b₁ = homMk c c₀ c₁ ↔ IsCompositeTransformation a b c :=
  MapEdge.cls_comp_cls_iff a b c a₀ a₁ b₀ b₁ c₀ c₁

/-- The composite of two morphisms that natural transformations give. -/
theorem homMk_comp_homMk {f g k : ObjectFamily K X} {a b c : K ⊗ Δ[1] ⟶ X} (a₀ : ι₀ ≫ a = f.toMap)
    (a₁ : ι₁ ≫ a = g.toMap) (b₀ : ι₀ ≫ b = g.toMap) (b₁ : ι₁ ≫ b = k.toMap)
    (h : IsCompositeTransformation a b c) : homMk a a₀ a₁ ≫ homMk b b₀ b₁ =
      homMk c ((CoherentMonoidal.isComposite_ends h).2.1.trans a₀)
        ((CoherentMonoidal.isComposite_ends h).2.2.trans b₁) :=
  (homMk_comp_iff _ _ _ _ _ _).2 h

/-- A square of natural transformations commutes if they have a common composite. -/
theorem homMk_comp_eq_comp_iff {f g g' k : ObjectFamily K X} {a b a' b' : K ⊗ Δ[1] ⟶ X}
    (a₀ : ι₀ ≫ a = f.toMap) (a₁ : ι₁ ≫ a = g.toMap) (b₀ : ι₀ ≫ b = g.toMap)
    (b₁ : ι₁ ≫ b = k.toMap) (a₀' : ι₀ ≫ a' = f.toMap) (a₁' : ι₁ ≫ a' = g'.toMap)
    (b₀' : ι₀ ≫ b' = g'.toMap) (b₁' : ι₁ ≫ b' = k.toMap) :
    homMk a a₀ a₁ ≫ homMk b b₀ b₁ = homMk a' a₀' a₁' ≫ homMk b' b₀' b₁' ↔
      ∃ r, IsCompositeTransformation a b r ∧ IsCompositeTransformation a' b' r := by
  refine ⟨fun h => ?_, fun ⟨r, h, h'⟩ => ?_⟩
  · obtain ⟨r, r₀, r₁, hr⟩ := exists_homMk_eq (homMk a a₀ a₁ ≫ homMk b b₀ b₁)
    exact ⟨r, (homMk_comp_iff _ _ _ _ _ _).1 hr.symm, (homMk_comp_iff _ _ _ _ _ _).1 (h ▸ hr.symm)⟩
  · rw [homMk_comp_homMk _ _ _ _ h, homMk_comp_homMk _ _ _ _ h']

/-- Two chains of three natural transformations have the same composite if they do step by step. -/
theorem homMk_comp₃_eq_comp₃_iff {f g g' k k' l : ObjectFamily K X} {a b c a' b' c' : K ⊗ Δ[1] ⟶ X}
    (a₀ : ι₀ ≫ a = f.toMap) (a₁ : ι₁ ≫ a = g.toMap) (b₀ : ι₀ ≫ b = g.toMap)
    (b₁ : ι₁ ≫ b = k.toMap) (c₀ : ι₀ ≫ c = k.toMap) (c₁ : ι₁ ≫ c = l.toMap)
    (a₀' : ι₀ ≫ a' = f.toMap) (a₁' : ι₁ ≫ a' = g'.toMap) (b₀' : ι₀ ≫ b' = g'.toMap)
    (b₁' : ι₁ ≫ b' = k'.toMap) (c₀' : ι₀ ≫ c' = k'.toMap) (c₁' : ι₁ ≫ c' = l.toMap) :
    homMk a a₀ a₁ ≫ homMk b b₀ b₁ ≫ homMk c c₀ c₁ =
        homMk a' a₀' a₁' ≫ homMk b' b₀' b₁' ≫ homMk c' c₀' c₁' ↔
      ∃ p q r, IsCompositeTransformation a b p ∧ IsCompositeTransformation p c r ∧
        IsCompositeTransformation a' b' q ∧ IsCompositeTransformation q c' r := by
  rw [← Category.assoc, ← Category.assoc]
  obtain ⟨p, p₀, p₁, hp⟩ := exists_homMk_eq (homMk a a₀ a₁ ≫ homMk b b₀ b₁)
  obtain ⟨q, q₀, q₁, hq⟩ := exists_homMk_eq (homMk a' a₀' a₁' ≫ homMk b' b₀' b₁')
  refine ⟨fun h => ?_, fun ⟨p, q, r, h₁, h₂, h₃, h₄⟩ => ?_⟩
  · rw [← hp, ← hq, homMk_comp_eq_comp_iff] at h
    obtain ⟨r, hr, hr'⟩ := h
    exact ⟨p, q, r, (homMk_comp_iff _ _ _ _ _ _).1 hp.symm, hr,
      (homMk_comp_iff _ _ _ _ _ _).1 hq.symm, hr'⟩
  · rw [homMk_comp_homMk _ _ _ _ h₁, homMk_comp_homMk _ _ _ _ h₃, homMk_comp_homMk _ _ _ _ h₂,
      homMk_comp_homMk _ _ _ _ h₄]

/-- Two transformations give the same morphism if one is homotopic to the other. -/
theorem homMk_eq_iff {f g : ObjectFamily K X} {a b : K ⊗ Δ[1] ⟶ X} (a₀ : ι₀ ≫ a = f.toMap)
    (a₁ : ι₁ ≫ a = g.toMap) (b₀ : ι₀ ≫ b = f.toMap) (b₁ : ι₁ ≫ b = g.toMap) :
    homMk a a₀ a₁ = homMk b b₀ b₁ ↔ IsCompositeTransformation (fst K Δ[1] ≫ f.toMap) a b := by
  rw [← homMk_comp_iff (f := f) (g := f) (by simp) (by simp) a₀ a₁ b₀ b₁, homMk_fst,
    Category.id_comp]

/-- A natural transformation with invertible components is an isomorphism of families. -/
theorem isIso_homMk {f g : ObjectFamily K X} {a : K ⊗ Δ[1] ⟶ X} (a₀ : ι₀ ≫ a = f.toMap)
    (a₁ : ι₁ ≫ a = g.toMap) (h : IsInvertibleTransformation a) : IsIso (homMk a a₀ a₁) := by
  obtain ⟨⟨i, h₁, h₂⟩⟩ := MapEdge.isIso_cls a a₀ a₁ h
  exact ⟨i, h₁, h₂⟩

/-- A transformation that gives an isomorphism of families has invertible components. -/
theorem isInvertibleTransformation_of_isIso {f g : ObjectFamily K X} {a : K ⊗ Δ[1] ⟶ X}
    (a₀ : ι₀ ≫ a = f.toMap) (a₁ : ι₁ ≫ a = g.toMap) [IsIso (homMk a a₀ a₁)] :
    IsInvertibleTransformation a := by
  obtain ⟨b, b₀, b₁, hb⟩ := exists_homMk_eq (inv (homMk a a₀ a₁))
  have h {f g : ObjectFamily K X} {a b : K ⊗ Δ[1] ⟶ X} (a₀ : ι₀ ≫ a = f.toMap)
      (a₁ : ι₁ ≫ a = g.toMap) (b₀ : ι₀ ≫ b = g.toMap) (b₁ : ι₁ ≫ b = f.toMap)
      (h : homMk a a₀ a₁ ≫ homMk b b₀ b₁ = 𝟙 f) (k : K _⦋0⦌) :
      Truncated.HomotopyCategory.homMk (MapEdge.component a a₀ a₁ k).toTruncated ≫
        Truncated.HomotopyCategory.homMk (MapEdge.component b b₀ b₁ k).toTruncated = 𝟙 _ := by
    obtain ⟨σ, h₂, h₀, h₁⟩ := (homMk_comp_iff _ _ _ _ _ _).1 (h.trans (homMk_fst f).symm)
    obtain ⟨s⟩ := MapEdge.nonempty_compStruct_component (a₀ := a₀) (a₁ := a₁) (b₀ := b₀)
      (b₁ := b₁) (c₀ := ι₀_fst_assoc _ _) (c₁ := ι₁_fst_assoc _ _) h₂ h₀ h₁ k
    have e := Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated
    rw [MapEdge.component_fst] at e
    exact e.trans (Truncated.HomotopyCategory.homMk_id _)
  exact (MapEdge.isInvertibleTransformation_iff a a₀ a₁).2 fun k =>
    ⟨_, h a₀ a₁ b₀ b₁ (by rw [hb, IsIso.hom_inv_id]) k,
      h b₀ b₁ a₀ a₁ (by rw [hb, IsIso.inv_hom_id]) k⟩

/-- A transformation between functors with invertible components is an isomorphism on families. -/
theorem isIso_homMk_whiskerRight {H : Y ⊗ Δ[1] ⟶ X} (hH : IsInvertibleTransformation H) (k : K ⟶ Y)
    {f g : ObjectFamily K X} (h₀ : ι₀ ≫ (k ▷ Δ[1]) ≫ H = f.toMap)
    (h₁ : ι₁ ≫ (k ▷ Δ[1]) ≫ H = g.toMap) :
    IsIso (homMk ((k ▷ Δ[1]) ≫ H) h₀ h₁) :=
  isIso_homMk _ _ fun x => by
    rw [lift_whiskerRight_assoc, SSet.const_comp]
    exact hH _

/-- A natural transformation that gives a morphism. -/
noncomputable def cylinder {f g : ObjectFamily K X} (m : f ⟶ g) : K ⊗ Δ[1] ⟶ X :=
  (exists_homMk_eq m).choose

theorem ι₀_cylinder {f g : ObjectFamily K X} (m : f ⟶ g) : ι₀ ≫ cylinder m = f.toMap :=
  (exists_homMk_eq m).choose_spec.choose

theorem ι₁_cylinder {f g : ObjectFamily K X} (m : f ⟶ g) : ι₁ ≫ cylinder m = g.toMap :=
  (exists_homMk_eq m).choose_spec.choose_spec.choose

theorem homMk_cylinder {f g : ObjectFamily K X} (m : f ⟶ g) :
    homMk (cylinder m) (ι₀_cylinder m) (ι₁_cylinder m) = m :=
  (exists_homMk_eq m).choose_spec.choose_spec.choose_spec

/-- The natural transformation between functors that a morphism gives. -/
noncomputable def homotopy {f g : ObjectFamily K X} (m : f ⟶ g) {F G : K ⟶ X} (hf : f.toMap = F)
    (hg : g.toMap = G) : SSet.Homotopy F G :=
  CoherentMonoidal.toHomotopy (cylinder m) ((ι₀_cylinder m).trans hf) ((ι₁_cylinder m).trans hg)

/-- The natural transformation of an isomorphism has invertible components. -/
theorem componentwiseInvertible_homotopy {f g : ObjectFamily K X} (m : f ⟶ g) [hm : IsIso m]
    {F G : K ⟶ X} (hf : f.toMap = F) (hg : g.toMap = G) :
    (homotopy m hf hg).ComponentwiseInvertible := by
  rw [← homMk_cylinder m] at hm
  have h := isInvertibleTransformation_of_isIso (ι₀_cylinder m) (ι₁_cylinder m)
  exact (CoherentMonoidal.componentwiseInvertible_iff _).2 h

/-- The restriction of a morphism of families along a map `s : L ⟶ K`. -/
noncomputable def restrict (s : L ⟶ K) {f g : ObjectFamily K X} (m : f ⟶ g)
    {f' g' : ObjectFamily L X} (hf : s ≫ f.toMap = f'.toMap) (hg : s ≫ g.toMap = g'.toMap) :
    f' ⟶ g' :=
  homMk ((s ▷ Δ[1]) ≫ cylinder m) (by rw [ι₀_comp_assoc, ι₀_cylinder, hf])
    (by rw [ι₁_comp_assoc, ι₁_cylinder, hg])

/-- The restriction of the morphism of a natural transformation. -/
theorem restrict_homMk (s : L ⟶ K) {f g : ObjectFamily K X} {a : K ⊗ Δ[1] ⟶ X}
    (a₀ : ι₀ ≫ a = f.toMap) (a₁ : ι₁ ≫ a = g.toMap) {f' g' : ObjectFamily L X}
    (hf : s ≫ f.toMap = f'.toMap) (hg : s ≫ g.toMap = g'.toMap) :
    restrict s (homMk a a₀ a₁) hf hg =
      homMk ((s ▷ Δ[1]) ≫ a) (by rw [ι₀_comp_assoc, a₀, hf]) (by rw [ι₁_comp_assoc, a₁, hg]) := by
  refine (homMk_eq_iff _ _ _ _).2 ?_
  have h := CoherentMonoidal.isComposite_restrict s
    ((homMk_eq_iff _ _ a₀ a₁).1 (homMk_cylinder (homMk a a₀ a₁)))
  rwa [whiskerRight_fst_assoc, hf] at h

/-- The restriction of an identity. -/
theorem restrict_id (s : L ⟶ K) (f : ObjectFamily K X) {f' : ObjectFamily L X}
    (hf : s ≫ f.toMap = f'.toMap) :
    restrict s (𝟙 f) hf hf = 𝟙 f' := by
  rw [← homMk_fst f, restrict_homMk, ← homMk_fst f']
  congr 1
  rw [whiskerRight_fst_assoc, hf]

/-- The restriction of a composite. -/
theorem restrict_comp (s : L ⟶ K) {f g k : ObjectFamily K X} (m : f ⟶ g) (n : g ⟶ k)
    {f' g' k' : ObjectFamily L X} (hf : s ≫ f.toMap = f'.toMap) (hg : s ≫ g.toMap = g'.toMap)
    (hk : s ≫ k.toMap = k'.toMap) :
    restrict s (m ≫ n) hf hk = restrict s m hf hg ≫ restrict s n hg hk :=
  ((homMk_comp_iff _ _ _ _ _ _).2 (CoherentMonoidal.isComposite_restrict s
    ((homMk_comp_iff _ _ _ _ _ _).1 (by rw [homMk_cylinder, homMk_cylinder, homMk_cylinder])))).symm

variable [Quasicategory Y] [Quasicategory Z]

/-- A functor of two variables on morphisms of families. -/
noncomputable def map₂ (T : X ⊗ Y ⟶ Z) {f f' : ObjectFamily K X} {g g' : ObjectFamily K Y}
    (m : f ⟶ f') (n : g ⟶ g') :
    (⟨lift f.toMap g.toMap ≫ T⟩ : ObjectFamily K Z) ⟶ ⟨lift f'.toMap g'.toMap ≫ T⟩ :=
  homMk (lift (cylinder m) (cylinder n) ≫ T)
    (by rw [comp_lift_assoc, ι₀_cylinder, ι₀_cylinder])
    (by rw [comp_lift_assoc, ι₁_cylinder, ι₁_cylinder])

/-- The value of a functor of two variables on natural transformations. -/
theorem map₂_homMk (T : X ⊗ Y ⟶ Z) {f f' : ObjectFamily K X} {g g' : ObjectFamily K Y}
    {a : K ⊗ Δ[1] ⟶ X} {b : K ⊗ Δ[1] ⟶ Y} (a₀ : ι₀ ≫ a = f.toMap) (a₁ : ι₁ ≫ a = f'.toMap)
    (b₀ : ι₀ ≫ b = g.toMap) (b₁ : ι₁ ≫ b = g'.toMap) :
    map₂ T (homMk a a₀ a₁) (homMk b b₀ b₁) =
      homMk (lift a b ≫ T) (by rw [comp_lift_assoc, a₀, b₀]) (by rw [comp_lift_assoc, a₁, b₁]) := by
  refine (homMk_eq_iff _ _ _ _).2 ?_
  have h := CoherentMonoidal.isComposite_comp T (CoherentMonoidal.isComposite_lift
    ((homMk_eq_iff _ _ a₀ a₁).1 (homMk_cylinder (homMk a a₀ a₁)))
    ((homMk_eq_iff _ _ b₀ b₁).1 (homMk_cylinder (homMk b b₀ b₁))))
  rwa [← comp_lift, Category.assoc] at h

/-- A functor of two variables preserves identities. -/
@[simp]
theorem map₂_id (T : X ⊗ Y ⟶ Z) (f : ObjectFamily K X) (g : ObjectFamily K Y) :
    map₂ T (𝟙 f) (𝟙 g) = 𝟙 _ := by
  rw [← homMk_fst f, ← homMk_fst g, map₂_homMk, ← homMk_fst]
  congr 1

/-- A functor of two variables preserves composites. -/
@[reassoc]
theorem map₂_comp (T : X ⊗ Y ⟶ Z) {f f' f'' : ObjectFamily K X} {g g' g'' : ObjectFamily K Y}
    (m : f ⟶ f') (m' : f' ⟶ f'') (n : g ⟶ g') (n' : g' ⟶ g'') :
    map₂ T (m ≫ m') (n ≫ n') = map₂ T m n ≫ map₂ T m' n' := by
  obtain ⟨a, a₀, a₁, rfl⟩ := exists_homMk_eq m
  obtain ⟨a', a₀', a₁', rfl⟩ := exists_homMk_eq m'
  obtain ⟨b, b₀, b₁, rfl⟩ := exists_homMk_eq n
  obtain ⟨b', b₀', b₁', rfl⟩ := exists_homMk_eq n'
  obtain ⟨c, c₀, c₁, hc⟩ := exists_homMk_eq (homMk a a₀ a₁ ≫ homMk a' a₀' a₁')
  obtain ⟨d, d₀, d₁, hd⟩ := exists_homMk_eq (homMk b b₀ b₁ ≫ homMk b' b₀' b₁')
  rw [← hc, ← hd, map₂_homMk, map₂_homMk, map₂_homMk]
  exact ((homMk_comp_iff _ _ _ _ _ _).2 (CoherentMonoidal.isComposite_comp T
    (CoherentMonoidal.isComposite_lift ((homMk_comp_iff _ _ _ _ _ _).1 hc.symm)
      ((homMk_comp_iff _ _ _ _ _ _).1 hd.symm)))).symm

/-- A functor of two variables preserves composites in the first. -/
@[reassoc]
theorem map₂_comp_left (T : X ⊗ Y ⟶ Z) {f f' f'' : ObjectFamily K X} (m : f ⟶ f') (m' : f' ⟶ f'')
    (g : ObjectFamily K Y) :
    map₂ T (m ≫ m') (𝟙 g) = map₂ T m (𝟙 g) ≫ map₂ T m' (𝟙 g) := by
  rw [← map₂_comp, Category.comp_id]

/-- A functor of two variables preserves composites in the second. -/
@[reassoc]
theorem map₂_comp_right (T : X ⊗ Y ⟶ Z) (f : ObjectFamily K X) {g g' g'' : ObjectFamily K Y}
    (n : g ⟶ g') (n' : g' ⟶ g'') :
    map₂ T (𝟙 f) (n ≫ n') = map₂ T (𝟙 f) n ≫ map₂ T (𝟙 f) n' := by
  rw [← map₂_comp, Category.comp_id]

/-- A functor of two variables preserves isomorphisms. -/
instance isIso_map₂ (T : X ⊗ Y ⟶ Z) {f f' : ObjectFamily K X} {g g' : ObjectFamily K Y} (m : f ⟶ f')
    (n : g ⟶ g') [IsIso m] [IsIso n] : IsIso (map₂ T m n) :=
  ⟨map₂ T (inv m) (inv n), by rw [← map₂_comp, IsIso.hom_inv_id, IsIso.hom_inv_id, map₂_id],
    by rw [← map₂_comp, IsIso.inv_hom_id, IsIso.inv_hom_id, map₂_id]⟩

/-- The restriction of the value of a functor of two variables. -/
theorem restrict_map₂ (s : L ⟶ K) (T : X ⊗ Y ⟶ Z) {f f' : ObjectFamily K X}
    {g g' : ObjectFamily K Y} (m : f ⟶ f') (n : g ⟶ g') {a a' : ObjectFamily L X}
    {b b' : ObjectFamily L Y} (ha : s ≫ f.toMap = a.toMap) (ha' : s ≫ f'.toMap = a'.toMap)
    (hb : s ≫ g.toMap = b.toMap) (hb' : s ≫ g'.toMap = b'.toMap) :
    restrict s (map₂ T m n) (f' := ⟨lift a.toMap b.toMap ≫ T⟩)
        (g' := ⟨lift a'.toMap b'.toMap ≫ T⟩) (by rw [comp_lift_assoc, ha, hb])
        (by rw [comp_lift_assoc, ha', hb']) =
      map₂ T (restrict s m ha ha') (restrict s n hb hb') := by
  obtain ⟨u, u₀, u₁, rfl⟩ := exists_homMk_eq m
  obtain ⟨v, v₀, v₁, rfl⟩ := exists_homMk_eq n
  rw [map₂_homMk, restrict_homMk, restrict_homMk, restrict_homMk, map₂_homMk]
  congr 1

/-- The functor on families that a functor `X ⟶ Y` gives. -/
noncomputable def image (F : X ⟶ Y) : ObjectFamily K X ⥤ ObjectFamily K Y where
  obj f := ⟨f.toMap ≫ F⟩
  map m := homMk (cylinder m ≫ F) (by rw [← Category.assoc, ι₀_cylinder])
    (by rw [← Category.assoc, ι₁_cylinder])
  map_id f := by
    rw [← homMk_fst ⟨f.toMap ≫ F⟩]
    refine (homMk_eq_iff _ _ _ _).2 ?_
    have h := CoherentMonoidal.isComposite_comp F ((homMk_eq_iff _ _ _ _).1
      ((homMk_cylinder (𝟙 f)).trans (homMk_fst f).symm))
    simpa only [Category.assoc] using h
  map_comp m n := ((homMk_comp_iff _ _ _ _ _ _).2 (CoherentMonoidal.isComposite_comp F
    ((homMk_comp_iff _ _ _ _ _ _).1 (by rw [homMk_cylinder, homMk_cylinder, homMk_cylinder])))).symm

/-- The value of the functor on a natural transformation. -/
theorem image_map_homMk (F : X ⟶ Y) {f g : ObjectFamily K X} {a : K ⊗ Δ[1] ⟶ X}
    (a₀ : ι₀ ≫ a = f.toMap) (a₁ : ι₁ ≫ a = g.toMap) :
    (image F).map (homMk a a₀ a₁) = homMk (f := ⟨f.toMap ≫ F⟩) (g := ⟨g.toMap ≫ F⟩) (a ≫ F)
      (by rw [← Category.assoc, a₀]) (by rw [← Category.assoc, a₁]) := by
  refine (homMk_eq_iff _ _ _ _).2 ?_
  have h := CoherentMonoidal.isComposite_comp F
    ((homMk_eq_iff _ _ a₀ a₁).1 (homMk_cylinder (homMk a a₀ a₁)))
  simpa only [Category.assoc] using h

omit [Quasicategory X] in
/-- Natural transformations between functors are natural in the families. -/
theorem homMk_naturality (H : X ⊗ Δ[1] ⟶ Y) {f g : K ⟶ X} {a : K ⊗ Δ[1] ⟶ X} (a₀ : ι₀ ≫ a = f)
    (a₁ : ι₁ ≫ a = g) {u v : K ⊗ Δ[1] ⟶ Y} (hu : a ≫ ι₀ ≫ H = u) (hv : a ≫ ι₁ ≫ H = v)
    {f₀ f₁ g₀ g₁ : ObjectFamily K Y} (hf₀ : ι₀ ≫ (f ▷ Δ[1]) ≫ H = f₀.toMap)
    (hf₁ : ι₁ ≫ (f ▷ Δ[1]) ≫ H = f₁.toMap) (hg₀ : ι₀ ≫ (g ▷ Δ[1]) ≫ H = g₀.toMap)
    (hg₁ : ι₁ ≫ (g ▷ Δ[1]) ≫ H = g₁.toMap) (u₀ : ι₀ ≫ u = f₀.toMap) (u₁ : ι₁ ≫ u = g₀.toMap)
    (v₀ : ι₀ ≫ v = f₁.toMap) (v₁ : ι₁ ≫ v = g₁.toMap) :
    homMk u u₀ u₁ ≫ homMk ((g ▷ Δ[1]) ≫ H) hg₀ hg₁ =
      homMk ((f ▷ Δ[1]) ≫ H) hf₀ hf₁ ≫ homMk v v₀ v₁ := by
  subst hu hv
  refine MapEdge.cls_square ((a ▷ Δ[1]) ≫ H) _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
  · simp
  · rw [← a₁, comp_whiskerRight, Category.assoc]
  · rw [← a₀, comp_whiskerRight, Category.assoc]
  · simp

end ObjectFamily

end ComplementaryLemmas
