/-
Transitions between the members of a descent datum on a cube of fibre products.
-/
import Canon.CategoryTheory.FiberedCategory.Stack

/-!
# Transitions of a descent datum

Let `p : 𝒳 ⥤ 𝒮` be a functor and `X` a descent datum on the cube of fibre products of a family
`f i : U i ⟶ D`.  Arrows `a : x ⟶ X.obj₁ i` and `b : x ⟶ X.obj₁ j` out of one object *match* when
they are the two components of an arrow to `X.obj₂ i j`.  So an arrow to one member of the datum has
a unique matching arrow to every other member through which its base point factors, and matching is
an equivalence relation.

## Main definitions

* `ComplementaryLemmas.StackDescent.Matches X a b`: the arrows `a` and `b` match.
* `ComplementaryLemmas.StackDescent.homMk`: a morphism of descent data from its components over the `U i`.

## Main results

* `ComplementaryLemmas.StackDescent.existsUnique_matches`: the matching arrow to another member.
* `ComplementaryLemmas.StackDescent.Matches.refl`, `…symm`, `…trans`: matching is an equivalence relation.
* `ComplementaryLemmas.StackDescent.hom_ext`: a morphism of descent data is given by its components over
  the `U i`.
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory Limits Functor

namespace ComplementaryLemmas.StackDescent

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳] {p : 𝒳 ⥤ 𝒮}

/-- An arrow lies over one arrow only. -/
theorem base_unique {R S : 𝒮} {a b : 𝒳} {f g : R ⟶ S} (φ : a ⟶ b) (hf : p.IsHomLift f φ)
    (hg : p.IsHomLift g φ) : f = g := by
  rw [IsHomLift.fac p f φ, IsHomLift.fac p g φ]

/-- An arrow between objects over `R` and `S` lies over some arrow from `R` to `S`. -/
theorem exists_base {R S : 𝒮} {a b : 𝒳} (ha : p.obj a = R) (hb : p.obj b = S) (φ : a ⟶ b) :
    ∃ f : R ⟶ S, p.IsHomLift f φ := by
  subst ha hb
  exact ⟨p.map φ, inferInstance⟩

variable {ι : Type w} {D : 𝒮} {U : ι → 𝒮} {f : ∀ i, U i ⟶ D}
  {sq : ∀ i j, ChosenPullback (f i) (f j)}
  {sq₃ : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k)}

/-- The object over `U i ×_D U j` lies over it. -/
theorem obj_obj₂ (X : DescentData p sq sq₃) (i j : ι) :
    p.obj (X.obj₂ i j) = (sq i j).pullback :=
  have := X.isCartesian_fst i j
  IsHomLift.domain_eq p (sq i j).p₁ (X.fst i j)

/-- The object over `U i` lies over it. -/
theorem obj_obj₁ (X : DescentData p sq sq₃) (i : ι) : p.obj (X.obj₁ i) = U i :=
  have := X.isCartesian_fst i i
  IsHomLift.codomain_eq p (sq i i).p₁ (X.fst i i)

/-- Two arrows from one object to members of a descent datum match when they are the components of
an arrow to the object over the fibre product. -/
def Matches (X : DescentData p sq sq₃) {i j : ι} {x : 𝒳} (a : x ⟶ X.obj₁ i) (b : x ⟶ X.obj₁ j) :
    Prop :=
  ∃ d : x ⟶ X.obj₂ i j, d ≫ X.fst i j = a ∧ d ≫ X.snd i j = b

variable {X : DescentData p sq sq₃} {i j k : ι} {x : 𝒳}

/-- The arrow to the fibre product over a given arrow is determined by either component. -/
theorem eq_of_comp_fst_eq {Y : 𝒮} {l : Y ⟶ (sq i j).pullback} {d e : x ⟶ X.obj₂ i j}
    (hd : p.IsHomLift l d) (he : p.IsHomLift l e) (h : d ≫ X.fst i j = e ≫ X.fst i j) : d = e :=
  have := X.isCartesian_fst i j
  IsStronglyCartesian.ext p (sq i j).p₁ (X.fst i j) l h

/-- The arrow to the fibre product over a given arrow is determined by either component. -/
theorem eq_of_comp_snd_eq {Y : 𝒮} {l : Y ⟶ (sq i j).pullback} {d e : x ⟶ X.obj₂ i j}
    (hd : p.IsHomLift l d) (he : p.IsHomLift l e) (h : d ≫ X.snd i j = e ≫ X.snd i j) : d = e :=
  have := X.isCartesian_snd i j
  IsStronglyCartesian.ext p (sq i j).p₂ (X.snd i j) l h

/-- An arrow to the fibre product lies over the arrow with the two given components. -/
theorem isHomLift_of_components {Y : 𝒮} {g : Y ⟶ U i} {g' : Y ⟶ U j} {a : x ⟶ X.obj₁ i}
    {b : x ⟶ X.obj₁ j} (ha : p.IsHomLift g a) (hb : p.IsHomLift g' b) {l : Y ⟶ (sq i j).pullback}
    (h₁ : l ≫ (sq i j).p₁ = g) (h₂ : l ≫ (sq i j).p₂ = g') {d : x ⟶ X.obj₂ i j}
    (hd₁ : d ≫ X.fst i j = a) (hd₂ : d ≫ X.snd i j = b) : p.IsHomLift l d := by
  have := X.isCartesian_fst i j
  have := X.isCartesian_snd i j
  obtain ⟨l', hl'⟩ := exists_base (IsHomLift.domain_eq p g a) (obj_obj₂ X i j) d
  have e₁ : l' ≫ (sq i j).p₁ = g := base_unique (d ≫ X.fst i j) inferInstance (hd₁ ▸ ha)
  have e₂ : l' ≫ (sq i j).p₂ = g' := base_unique (d ≫ X.snd i j) inferInstance (hd₂ ▸ hb)
  obtain rfl : l' = l := (sq i j).hom_ext (e₁.trans h₁.symm) (e₂.trans h₂.symm)
  exact hl'

/-- **Transition.**  An arrow to one member of a descent datum has a unique matching arrow to every
other member through which its base point factors. -/
theorem existsUnique_matches (X : DescentData p sq sq₃) {Y : 𝒮} {g : Y ⟶ U i} {g' : Y ⟶ U j}
    (w : g ≫ f i = g' ≫ f j) {a : x ⟶ X.obj₁ i} (ha : p.IsHomLift g a) :
    ∃! b : x ⟶ X.obj₁ j, p.IsHomLift g' b ∧ Matches X a b := by
  have := X.isCartesian_fst i j
  have := X.isCartesian_snd i j
  obtain ⟨l, h₁, h₂⟩ := (sq i j).isPullback.exists_lift g g' w
  obtain ⟨d, ⟨hd, hd'⟩, -⟩ := IsStronglyCartesian.universal_property p (sq i j).p₁ (X.fst i j) l g
    h₁.symm a
  refine ⟨d ≫ X.snd i j, ⟨h₂ ▸ inferInstance, d, hd', rfl⟩, ?_⟩
  rintro b ⟨hb, e, he, rfl⟩
  rw [eq_of_comp_fst_eq hd (isHomLift_of_components ha hb h₁ h₂ he rfl) (hd'.trans he.symm)]

/-- Matching arrows have base points with one composite to `D`. -/
theorem Matches.base {Y : 𝒮} {g : Y ⟶ U i} {g' : Y ⟶ U j} {a : x ⟶ X.obj₁ i} {b : x ⟶ X.obj₁ j}
    (h : Matches X a b) (ha : p.IsHomLift g a) (hb : p.IsHomLift g' b) : g ≫ f i = g' ≫ f j := by
  have := X.isCartesian_fst i j
  have := X.isCartesian_snd i j
  obtain ⟨d, rfl, rfl⟩ := h
  obtain ⟨l, hl⟩ := exists_base (IsHomLift.domain_eq p g (d ≫ X.fst i j)) (obj_obj₂ X i j) d
  rw [base_unique (d ≫ X.fst i j) ha (f := g) (g := l ≫ (sq i j).p₁) inferInstance,
    base_unique (d ≫ X.snd i j) hb (f := g') (g := l ≫ (sq i j).p₂) inferInstance,
    Category.assoc, Category.assoc, (sq i j).condition]

/-- Matching is kept by precomposition. -/
theorem Matches.precomp {a : x ⟶ X.obj₁ i} {b : x ⟶ X.obj₁ j} (h : Matches X a b) {y : 𝒳}
    (e : y ⟶ x) : Matches X (e ≫ a) (e ≫ b) := by
  obtain ⟨d, rfl, rfl⟩ := h
  exact ⟨e ≫ d, Category.assoc _ _ _, Category.assoc _ _ _⟩

/-- **Matching is transitive**, by the object over the triple fibre product. -/
theorem Matches.trans {a : x ⟶ X.obj₁ i} {b : x ⟶ X.obj₁ j} {c : x ⟶ X.obj₁ k}
    (h : Matches X a b) (h' : Matches X b c) : Matches X a c := by
  have := X.isCartesian_p₁₂ i j k
  have := X.isCartesian_p₂₃ i j k
  have := X.isCartesian_fst i j
  have := X.isCartesian_snd i j
  have := X.isCartesian_fst j k
  have := X.isCartesian_snd j k
  obtain ⟨d, rfl, hd⟩ := h
  obtain ⟨e, he, rfl⟩ := h'
  obtain ⟨l, hl⟩ := exists_base rfl (obj_obj₂ X i j) d
  obtain ⟨m, hm⟩ := exists_base rfl (obj_obj₂ X j k) e
  have hlm : l ≫ (sq i j).p₂ = m ≫ (sq j k).p₁ :=
    base_unique (p := p) b (by rw [← hd]; infer_instance) (by rw [← he]; infer_instance)
  obtain ⟨n, h₁, h₂⟩ := (sq₃ i j k).isPullback₂.exists_lift l m hlm
  obtain ⟨t, ⟨ht, ht'⟩, -⟩ := IsStronglyCartesian.universal_property p (sq₃ i j k).p₁₂
    (X.p₁₂ i j k) n l h₁.symm d
  have hte : t ≫ X.p₂₃ i j k = e := by
    refine eq_of_comp_fst_eq (l := m) (h₂ ▸ inferInstance) hm ?_
    rw [Category.assoc, ← X.comm₂, ← Category.assoc, ht', hd, he]
  refine ⟨t ≫ X.p₁₃ i j k, ?_, ?_⟩
  · rw [Category.assoc, ← X.comm₁, ← Category.assoc, ht']
  · rw [Category.assoc, X.comm₃, ← Category.assoc, hte]

/-- **Every arrow matches itself.** -/
theorem Matches.refl (a : x ⟶ X.obj₁ i) : Matches X a a := by
  obtain ⟨g, hg⟩ := exists_base rfl (obj_obj₁ X i) a
  obtain ⟨b, ⟨hb, hab⟩, hb'⟩ := existsUnique_matches X (rfl : g ≫ f i = g ≫ f i) hg
  obtain ⟨c, ⟨hc, hbc⟩, -⟩ := existsUnique_matches X (rfl : g ≫ f i = g ≫ f i) hb
  obtain rfl : c = b := hb' c ⟨hc, hab.trans hbc⟩
  obtain ⟨d, hd, hd'⟩ := hab
  obtain ⟨e, he, he'⟩ := hbc
  obtain ⟨l, h₁, h₂⟩ := (sq i i).isPullback.exists_lift g g rfl
  have := eq_of_comp_snd_eq (isHomLift_of_components hg hb h₁ h₂ hd hd')
    (isHomLift_of_components hb hb h₁ h₂ he he') (hd'.trans he'.symm)
  exact ⟨e, this ▸ hd, by rw [he', ← hd, this, he]⟩

/-- Matching is symmetric. -/
theorem Matches.symm {a : x ⟶ X.obj₁ i} {b : x ⟶ X.obj₁ j} (h : Matches X a b) :
    Matches X b a := by
  obtain ⟨g, hg⟩ := exists_base rfl (obj_obj₁ X i) a
  obtain ⟨g', hg'⟩ := exists_base rfl (obj_obj₁ X j) b
  obtain ⟨c, ⟨hc, hbc⟩, -⟩ := existsUnique_matches X (h.base hg hg').symm hg'
  obtain ⟨d, -, hd⟩ := existsUnique_matches X (rfl : g ≫ f i = g ≫ f i) hg
  rwa [(hd a ⟨hg, .refl a⟩).trans (hd c ⟨hc, h.trans hbc⟩).symm]

/-- Two arrows over one base point which match a third are equal. -/
theorem Matches.unique {Y : 𝒮} {g' : Y ⟶ U j} {a : x ⟶ X.obj₁ i} {b c : x ⟶ X.obj₁ j}
    (hb : Matches X a b) (hc : Matches X a c) (hb' : p.IsHomLift g' b) (hc' : p.IsHomLift g' c) :
    b = c := by
  obtain ⟨d, -, hd⟩ := existsUnique_matches X (rfl : g' ≫ f j = g' ≫ f j) hb'
  exact (hd b ⟨hb', .refl b⟩).trans (hd c ⟨hc', hb.symm.trans hc⟩).symm

/-- An arrow which matches a cartesian arrow is cartesian. -/
theorem Matches.isStronglyCartesian {Y : 𝒮} {g : Y ⟶ U i} {g' : Y ⟶ U j} {a : x ⟶ X.obj₁ i}
    {b : x ⟶ X.obj₁ j} (h : Matches X a b) (ha : p.IsStronglyCartesian g a)
    (hb : p.IsHomLift g' b) : p.IsStronglyCartesian g' b := by
  have := X.isCartesian_fst i j
  have := X.isCartesian_snd i j
  obtain ⟨l, h₁, h₂⟩ := (sq i j).isPullback.exists_lift g g' (h.base inferInstance hb)
  obtain ⟨d, hd, hd'⟩ := h
  have hl := isHomLift_of_components inferInstance hb h₁ h₂ hd hd'
  have hc : p.IsStronglyCartesian (l ≫ (sq i j).p₁) (d ≫ X.fst i j) := by rwa [h₁, hd]
  have := IsStronglyCartesian.of_comp p (f := l) (g := (sq i j).p₁) (φ := d) (ψ := X.fst i j)
  rw [← h₂, ← hd']
  infer_instance

section Hom

variable {Y Z : DescentData p sq sq₃}

/-- **A morphism of descent data from its components over the `U i`**, if these carry the two
projections to matching arrows. -/
noncomputable def homMk (u : ∀ i, Y.obj₁ i ⟶ Z.obj₁ i) (hu : ∀ i, p.IsHomLift (𝟙 (U i)) (u i))
    (h : ∀ i j, Matches Z (Y.fst i j ≫ u i) (Y.snd i j ≫ u j)) : Y ⟶ Z :=
  have h₂ (i j : ι) : p.IsHomLift (𝟙 (sq i j).pullback) (h i j).choose := by
    have := Y.isCartesian_fst i j
    have := Y.isCartesian_snd i j
    exact isHomLift_of_components (g := (sq i j).p₁) (g' := (sq i j).p₂) inferInstance inferInstance
      (Category.id_comp _) (Category.id_comp _) (h i j).choose_spec.1 (h i j).choose_spec.2
  have h₃ (i j k : ι) : ∃ t : Y.obj₃ i j k ⟶ Z.obj₃ i j k,
      t ≫ Z.p₁₂ i j k = Y.p₁₂ i j k ≫ (h i j).choose ∧
        t ≫ Z.p₁₃ i j k = Y.p₁₃ i j k ≫ (h i k).choose ∧
          t ≫ Z.p₂₃ i j k = Y.p₂₃ i j k ≫ (h j k).choose := by
    have := Y.isCartesian_p₁₂ i j k
    have := Y.isCartesian_p₁₃ i j k
    have := Y.isCartesian_p₂₃ i j k
    have := Z.isCartesian_p₁₂ i j k
    have := Z.isCartesian_p₁₃ i j k
    have := Z.isCartesian_p₂₃ i j k
    have := h₂ i j
    have := h₂ i k
    have := h₂ j k
    obtain ⟨t, ⟨ht, ht'⟩, -⟩ := IsStronglyCartesian.universal_property p (sq₃ i j k).p₁₂
      (Z.p₁₂ i j k) (𝟙 _) (sq₃ i j k).p₁₂ (Category.id_comp _).symm (Y.p₁₂ i j k ≫ (h i j).choose)
    refine ⟨t, ht', eq_of_comp_fst_eq (l := (sq₃ i j k).p₁₃) inferInstance inferInstance ?_,
      eq_of_comp_fst_eq (l := (sq₃ i j k).p₂₃) inferInstance inferInstance ?_⟩
    · rw [Category.assoc, ← Z.comm₁, ← Category.assoc, ht', Category.assoc, Category.assoc,
        (h i j).choose_spec.1, (h i k).choose_spec.1, ← Category.assoc, Y.comm₁, Category.assoc]
    · rw [Category.assoc, ← Z.comm₂, ← Category.assoc, ht', Category.assoc, Category.assoc,
        (h i j).choose_spec.2, (h j k).choose_spec.1, ← Category.assoc, Y.comm₂, Category.assoc]
  { hom₁ := u
    hom₂ i j := (h i j).choose
    hom₃ i j k := (h₃ i j k).choose
    isHomLift₁ := hu
    fst i j := (h i j).choose_spec.1
    snd i j := (h i j).choose_spec.2
    p₁₂ i j k := (h₃ i j k).choose_spec.1
    p₁₃ i j k := (h₃ i j k).choose_spec.2.1
    p₂₃ i j k := (h₃ i j k).choose_spec.2.2 }

/-- The component over the fibre product of a morphism of descent data lies over the identity. -/
theorem isHomLift_hom₂ (α : Y ⟶ Z) (i j : ι) :
    p.IsHomLift (𝟙 (sq i j).pullback) (DescentData.Hom.hom₂ α i j) := by
  have := Y.isCartesian_fst i j
  have := Y.isCartesian_snd i j
  have := DescentData.Hom.isHomLift₁ α
  exact isHomLift_of_components (g := (sq i j).p₁) (g' := (sq i j).p₂) inferInstance inferInstance
    (Category.id_comp _) (Category.id_comp _) (DescentData.Hom.fst α i j)
    (DescentData.Hom.snd α i j)

/-- **A morphism of descent data is determined by its components over the `U i`.** -/
theorem hom_ext {α β : Y ⟶ Z}
    (h : ∀ i, DescentData.Hom.hom₁ α i = DescentData.Hom.hom₁ β i) : α = β := by
  have h₂ (i j : ι) : DescentData.Hom.hom₂ α i j = DescentData.Hom.hom₂ β i j :=
    eq_of_comp_fst_eq (isHomLift_hom₂ α i j) (isHomLift_hom₂ β i j)
      ((DescentData.Hom.fst α i j).trans (h i ▸ (DescentData.Hom.fst β i j).symm))
  refine DescentData.Hom.ext (funext h) (funext₂ h₂) (funext fun i => funext₂ fun j k => ?_)
  have := Y.isCartesian_p₁₂ i j k
  have := Z.isCartesian_p₁₂ i j k
  have := Z.isCartesian_p₂₃ i j k
  have := Y.isCartesian_p₂₃ i j k
  have hb (γ : Y ⟶ Z) : p.IsHomLift (𝟙 (sq₃ i j k).pullback) (DescentData.Hom.hom₃ γ i j k) := by
    have := isHomLift_hom₂ γ i j
    have := isHomLift_hom₂ γ j k
    obtain ⟨l, hl⟩ := exists_base (IsHomLift.domain_eq p (sq₃ i j k).p₁₂ (Y.p₁₂ i j k))
      (IsHomLift.domain_eq p (sq₃ i j k).p₁₂ (Z.p₁₂ i j k)) (DescentData.Hom.hom₃ γ i j k)
    obtain rfl : l = 𝟙 _ := by
      refine (sq₃ i j k).isPullback₂.hom_ext ?_ ?_
      · rw [Category.id_comp]
        exact base_unique (p := p) (DescentData.Hom.hom₃ γ i j k ≫ Z.p₁₂ i j k) inferInstance
          (by rw [DescentData.Hom.p₁₂ γ]; infer_instance)
      · rw [Category.id_comp]
        exact base_unique (p := p) (DescentData.Hom.hom₃ γ i j k ≫ Z.p₂₃ i j k) inferInstance
          (by rw [DescentData.Hom.p₂₃ γ]; infer_instance)
    exact hl
  have := hb α
  have := hb β
  refine IsStronglyCartesian.ext p (sq₃ i j k).p₁₂ (Z.p₁₂ i j k) (𝟙 _) ?_
  rw [DescentData.Hom.p₁₂ α, DescentData.Hom.p₁₂ β, h₂]

/-- Morphisms of descent data keep matching arrows. -/
theorem Matches.comp_hom₁ {a : x ⟶ Y.obj₁ i} {b : x ⟶ Y.obj₁ j} (h : Matches Y a b) (α : Y ⟶ Z) :
    Matches Z (a ≫ DescentData.Hom.hom₁ α i) (b ≫ DescentData.Hom.hom₁ α j) := by
  obtain ⟨d, rfl, rfl⟩ := h
  exact ⟨d ≫ DescentData.Hom.hom₂ α i j,
    by rw [Category.assoc, DescentData.Hom.fst α, Category.assoc],
    by rw [Category.assoc, DescentData.Hom.snd α, Category.assoc]⟩

/-- The two projections of a descent datum match. -/
theorem matches_fst_snd (Z : DescentData p sq sq₃) (i j : ι) : Matches Z (Z.fst i j) (Z.snd i j) :=
  ⟨𝟙 _, Category.id_comp _, Category.id_comp _⟩

/-- **A morphism of descent data is invertible when its components over the `U i` are.** -/
theorem isIso_of_forall_hom₁ (α : Y ⟶ Z) (h : ∀ i, IsIso (DescentData.Hom.hom₁ α i)) :
    IsIso α := by
  have hα := DescentData.Hom.isHomLift₁ α
  have hinv (i : ι) : p.IsHomLift (𝟙 (U i)) (inv (DescentData.Hom.hom₁ α i)) :=
    IsHomLift.lift_id_inv_isIso p (U i) (DescentData.Hom.hom₁ α i)
  let β : Z ⟶ Y := homMk (fun i => inv (DescentData.Hom.hom₁ α i)) hinv fun i j => by
    have := Z.isCartesian_fst i j
    have := Z.isCartesian_snd i j
    obtain ⟨b, ⟨hb, hb'⟩, -⟩ := existsUnique_matches Y (g := (sq i j).p₁) (g' := (sq i j).p₂)
      (sq i j).condition (a := Z.fst i j ≫ inv (DescentData.Hom.hom₁ α i)) inferInstance
    have h₁ := hb'.comp_hom₁ α
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id] at h₁
    have h₂ := h₁.unique (g' := (sq i j).p₂) (matches_fst_snd Z i j) inferInstance inferInstance
    rwa [← h₂, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  refine ⟨β, hom_ext fun i => ?_, hom_ext fun i => ?_⟩
  · exact IsIso.hom_inv_id (DescentData.Hom.hom₁ α i)
  · exact IsIso.inv_hom_id (DescentData.Hom.hom₁ α i)

end Hom

end ComplementaryLemmas.StackDescent
