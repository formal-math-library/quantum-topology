/-
Presented 2-categories with a zero object and zero 1-morphisms.
-/
import Canon.Bicategory.Presented.Graded

/-!
# Presented 2-categories with a zero object

Let letters act on a set `X` in which one element `z` absorbs every letter and has a zero identity,
as the labels of a web do once one of them has left the admissible range. Then each word that leads
to `z` is zero. In a 2-category with a zero object there are zero 1-morphisms between any two
objects, the composites through the zero object; `FoamCat.ZeroWords` is the 2-category in which the
words that lead to `z` are these.

* `FoamCat.IsZeroRegion`: an absorbing element with a zero identity.
* `FoamCat.ZeroWords`: the objects, with an element of `X` each; `FoamCat.ZeroWords.Hom`: the words
  that lead from one object to another or to `z`.
* `FoamCat.ZeroWords.bicategory`, `FoamCat.ZeroWords.homPreadditive`,
  `FoamCat.ZeroWords.homLinear`, `FoamCat.ZeroWords.grading`: the structure.
* `FoamCat.ZeroWords.nonempty_equiv`: an object with the element `z` is a zero object.
-/

universe u₀ u₁ u₂ u₃ u₄

open CategoryTheory PresentedBicategory

noncomputable section

namespace FoamCat

variable {B : Type u₀} {X : Type u₁} {L : Type u₂} {G : Type u₃} {k : Type u₄} [CommRing k]

/-- The element `z` absorbs every letter, and its empty diagram is a relation, so that its identity
vanishes. -/
def IsZeroRegion (act : L → X → X) (R : X → List L → List L → Set (PreCell k L G)) (z : X) : Prop :=
  (∀ l, act l z = z) ∧ 1 ∈ R z [] []

variable {act : L → X → X} {R : X → List L → List L → Set (PreCell k L G)} {z : X}

/-- No word leads away from an absorbing element. -/
theorem IsZeroRegion.wordAct_eq (h : IsZeroRegion act R z) (w : List L) : wordAct act w z = z := by
  induction w with
  | nil => rfl
  | cons l w ih => rw [wordAct_cons, ih, h.1]

/-- The objects of the 2-category of words with zero 1-morphisms: those of `B`, to each of which `F`
gives an element of `X`. -/
@[nolint unusedArguments]
def ZeroWords (_reg : G → X) (_dom _cod : G → List L) (_hz : IsZeroRegion act R z) (_F : B → X) :
    Type u₀ :=
  B

namespace ZeroWords

variable {reg : G → X} {dom cod : G → List L} {hz : IsZeroRegion act R z} {F : B → X}

/-- A 1-morphism from `a` to `b`: a word that leads from `a` to `b`, or one that leads to `z`. -/
def Hom (a b : ZeroWords reg dom cod hz F) : Type u₂ :=
  {w : List L // wordAct act w (F a) = F b ∨ wordAct act w (F a) = z}

namespace Hom

variable {a b : ZeroWords reg dom cod hz F}

/-- The 1-morphism of a word. -/
def mk (w : List L) (h : wordAct act w (F a) = F b ∨ wordAct act w (F a) = z) : Hom a b := ⟨w, h⟩

/-- The word of a 1-morphism. -/
def word (f : Hom a b) : List L := f.1

/-- The word leads to `b` or to `z`. -/
theorem leads (f : Hom a b) : wordAct act f.word (F a) = F b ∨ wordAct act f.word (F a) = z := f.2

@[ext]
theorem ext {f g : Hom a b} (h : f.word = g.word) : f = g := Subtype.ext h

end Hom

instance categoryStruct : CategoryStruct (ZeroWords reg dom cod hz F) where
  Hom := Hom
  id _ := .mk [] (.inl rfl)
  comp f g := .mk (g.word ++ f.word) <| by
    rw [wordAct_append]
    rcases f.leads with h | h <;> rw [h]
    · exact g.leads
    · exact .inr (hz.wordAct_eq _)

variable {a b c d e : ZeroWords reg dom cod hz F}

@[simp]
theorem id_word (a : ZeroWords reg dom cod hz F) : (𝟙 a : a ⟶ a).word = [] := rfl

@[simp]
theorem comp_word (f : a ⟶ b) (g : b ⟶ c) : (f ≫ g).word = g.word ++ f.word := rfl

/-- The 2-morphisms are the classes of diagrams between the words, composed vertically. -/
instance homCategory (a b : ZeroWords reg dom cod hz F) : Category (a ⟶ b) where
  Hom f g := Hom₂ k act reg dom cod R (F a) f.word g.word
  id f := Hom₂.one R (F a) f.word
  comp η θ := Hom₂.comp η θ
  id_comp := Hom₂.one_comp
  comp_id := Hom₂.comp_one
  assoc := Hom₂.comp_assoc

/-- The additive structure of the 2-morphisms. -/
instance homPreadditive (a b : ZeroWords reg dom cod hz F) : Preadditive (a ⟶ b) where
  homGroup _ _ := Hom₂.addCommGroup ..
  add_comp _ _ _ f f' g := Hom₂.add_comp f f' g
  comp_add _ _ _ f g g' := Hom₂.comp_add f g g'

/-- The `k`-linear structure of the 2-morphisms. -/
instance homLinear (a b : ZeroWords reg dom cod hz F) : Linear k (a ⟶ b) where
  homModule _ _ := Hom₂.module ..
  smul_comp _ _ _ c f g := Hom₂.smul_comp c f g
  comp_smul _ _ _ f c g := Hom₂.comp_smul c f g

/-- A word that leads to `z` is zero. -/
theorem isZero_of_leads {f : a ⟶ b} (hf : wordAct act f.word (F a) = z) : Limits.IsZero f := by
  refine (Limits.IsZero.iff_id_eq_zero f).2 (Hom₂.mk_eq_zero_iff.2 ?_)
  simpa using whisk_mem_ideal (k := k) (act := act) (reg := reg) (dom := dom) (cod := cod)
    (R := R) (a := F a) [] f.word (x := []) (y := [])
    (mem_ideal_of_mem (by rw [hf]; exact hz.2) (one_mem_cells _ _))

open scoped Classical in
/-- Whiskering on the left: the word of `f` is written after every layer; the result is zero if
`f` does not lead to `b`. -/
def whiskerLeft (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) : f ≫ g ⟶ f ≫ h :=
  if hf : wordAct act f.word (F a) = F b then Hom₂.whisker [] f.word hf rfl rfl η else 0

/-- Whiskering on the right: the word of `h` is written before every layer. -/
def whiskerRight {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) : f ≫ h ⟶ g ≫ h :=
  Hom₂.whisker h.word [] rfl (List.append_nil _) (List.append_nil _) η

/-- Whiskering on the left by a word that leads to `b`. -/
theorem whiskerLeft_of_leads {f : a ⟶ b} (hf : wordAct act f.word (F a) = F b)
    {g h : b ⟶ c} (η : g ⟶ h) : whiskerLeft f η = Hom₂.whisker [] f.word hf rfl rfl η :=
  dif_pos hf

/-- If a composite does not lead to `z`, its first factor leads to its target. -/
theorem leads_of_comp {f : a ⟶ b} {g : b ⟶ c} (h : wordAct act (f ≫ g).word (F a) ≠ z) :
    wordAct act f.word (F a) = F b :=
  f.leads.resolve_right fun hf => h (by rw [comp_word, wordAct_append, hf, hz.wordAct_eq])

/-- The empty word is a left unit. -/
theorem id_comp' (f : a ⟶ b) : 𝟙 a ≫ f = f := Hom.ext (List.append_nil f.word)

/-- The empty word is a right unit. -/
theorem comp_id' (f : a ⟶ b) : f ≫ 𝟙 b = f := Hom.ext (List.nil_append f.word)

/-- Composition of words is associative. -/
theorem comp_assoc' (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) : (f ≫ g) ≫ h = f ≫ g ≫ h :=
  Hom.ext (List.append_assoc h.word g.word f.word).symm

/-- A 2-morphism coming from an equality is the class of the empty diagram. -/
theorem eqToHom_eq_mk {f g : a ⟶ b} (h : f = g) :
    eqToHom h = Hom₂.mk R 1 (one_mem_cells_of_eq (F a) (congrArg Hom.word h)) := by
  subst h
  rfl

section Laws

theorem whiskerLeft_id' (f : a ⟶ b) (g : b ⟶ c) : whiskerLeft f (𝟙 g) = 𝟙 (f ≫ g) := by
  by_cases h : wordAct act (f ≫ g).word (F a) = z
  · exact (isZero_of_leads h).eq_of_src _ _
  · exact (whiskerLeft_of_leads (leads_of_comp h) _).trans (Hom₂.mk_congr (map_one _))

theorem whiskerLeft_comp' (f : a ⟶ b) {g h i : b ⟶ c} (η : g ⟶ h) (θ : h ⟶ i) :
    whiskerLeft f (η ≫ θ) = whiskerLeft f η ≫ whiskerLeft f θ := by
  by_cases hd : wordAct act (f ≫ g).word (F a) = z
  · exact (isZero_of_leads hd).eq_of_src _ _
  · have hf := leads_of_comp hd
    simp only [whiskerLeft_of_leads hf]
    exact Hom₂.whisker_comp [] f.word hf rfl rfl rfl η θ

theorem id_whiskerLeft' {f g : a ⟶ b} (η : f ⟶ g) :
    whiskerLeft (𝟙 a) η = eqToHom (id_comp' f) ≫ η ≫ eqToHom (id_comp' g).symm := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk η
  rw [eqToHom_eq_mk, eqToHom_eq_mk, whiskerLeft_of_leads (f := 𝟙 a) rfl]
  exact Hom₂.mk_congr (by simp)

theorem comp_whiskerLeft' (f : a ⟶ b) (g : b ⟶ c) {h h' : c ⟶ d} (η : h ⟶ h') :
    whiskerLeft (f ≫ g) η =
      eqToHom (comp_assoc' f g h) ≫ whiskerLeft f (whiskerLeft g η) ≫
        eqToHom (comp_assoc' f g h').symm := by
  by_cases hd : wordAct act ((f ≫ g) ≫ h).word (F a) = z
  · exact (isZero_of_leads hd).eq_of_src _ _
  · have h₁ := leads_of_comp hd
    have h₂ : wordAct act f.word (F a) = F b :=
      leads_of_comp (g := g ≫ h) (by rwa [← comp_assoc'])
    have h₃ : wordAct act g.word (F b) = F c := by
      rwa [comp_word, wordAct_append, h₂] at h₁
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk η
    rw [eqToHom_eq_mk, eqToHom_eq_mk, whiskerLeft_of_leads h₁, whiskerLeft_of_leads h₂,
      whiskerLeft_of_leads h₃]
    exact Hom₂.mk_congr (by simp [whisk_whisk])

theorem id_whiskerRight' (f : a ⟶ b) (g : b ⟶ c) : whiskerRight (𝟙 f) g = 𝟙 (f ≫ g) :=
  Hom₂.mk_congr (map_one _)

theorem comp_whiskerRight' {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) (i : b ⟶ c) :
    whiskerRight (η ≫ θ) i = whiskerRight η i ≫ whiskerRight θ i :=
  Hom₂.whisker_comp i.word [] rfl _ _ _ η θ

theorem whiskerRight_id' {f g : a ⟶ b} (η : f ⟶ g) :
    whiskerRight η (𝟙 b) = eqToHom (comp_id' f) ≫ η ≫ eqToHom (comp_id' g).symm := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk η
  rw [eqToHom_eq_mk, eqToHom_eq_mk]
  exact Hom₂.mk_congr (by simp)

theorem whiskerRight_comp' {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) (h : c ⟶ d) :
    whiskerRight η (g ≫ h) =
      eqToHom (comp_assoc' f g h).symm ≫ whiskerRight (whiskerRight η g) h ≫
        eqToHom (comp_assoc' f' g h) := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk η
  rw [eqToHom_eq_mk, eqToHom_eq_mk]
  exact Hom₂.mk_congr (by simp [whisk_whisk])

theorem whisker_assoc' (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') (h : c ⟶ d) :
    whiskerRight (whiskerLeft f η) h =
      eqToHom (comp_assoc' f g h) ≫ whiskerLeft f (whiskerRight η h) ≫
        eqToHom (comp_assoc' f g' h).symm := by
  by_cases hd : wordAct act ((f ≫ g) ≫ h).word (F a) = z
  · exact (isZero_of_leads hd).eq_of_src _ _
  · have hf : wordAct act f.word (F a) = F b :=
      leads_of_comp (g := g ≫ h) (by rwa [← comp_assoc'])
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk η
    rw [eqToHom_eq_mk, eqToHom_eq_mk, whiskerLeft_of_leads hf, whiskerLeft_of_leads hf]
    exact Hom₂.mk_congr (by simp [whisk_whisk])

theorem whisker_exchange' {f g : a ⟶ b} {h i : b ⟶ c} (η : f ⟶ g) (θ : h ⟶ i) :
    whiskerLeft f θ ≫ whiskerRight η i = whiskerRight η h ≫ whiskerLeft g θ := by
  by_cases h₁ : wordAct act (f ≫ h).word (F a) = z
  · exact (isZero_of_leads h₁).eq_of_src _ _
  by_cases h₂ : wordAct act (g ≫ i).word (F a) = z
  · exact (isZero_of_leads h₂).eq_of_tgt _ _
  · have hf := leads_of_comp h₁
    have hg := leads_of_comp h₂
    rw [whiskerLeft_of_leads hf, whiskerLeft_of_leads hg]
    exact Hom₂.whisker_exchange hf hg η θ

theorem pentagon' (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) (i : d ⟶ e) :
    whiskerRight (eqToHom (comp_assoc' f g h)) i ≫ eqToHom (comp_assoc' f (g ≫ h) i) ≫
        whiskerLeft f (eqToHom (comp_assoc' g h i)) =
      eqToHom (comp_assoc' (f ≫ g) h i) ≫ eqToHom (comp_assoc' f g (h ≫ i)) := by
  by_cases hd : wordAct act (((f ≫ g) ≫ h) ≫ i).word (F a) = z
  · exact (isZero_of_leads hd).eq_of_src _ _
  · have hf : wordAct act f.word (F a) = F b :=
      leads_of_comp (g := g ≫ h ≫ i) (by rwa [← comp_assoc', ← comp_assoc'])
    rw [eqToHom_eq_mk, eqToHom_eq_mk, eqToHom_eq_mk, eqToHom_eq_mk, eqToHom_eq_mk,
      whiskerLeft_of_leads hf]
    exact Hom₂.mk_congr (by simp)

theorem triangle' (f : a ⟶ b) (g : b ⟶ c) :
    eqToHom (comp_assoc' f (𝟙 b) g) ≫ whiskerLeft f (eqToHom (id_comp' g)) =
      whiskerRight (eqToHom (comp_id' f)) g := by
  by_cases hd : wordAct act ((f ≫ 𝟙 b) ≫ g).word (F a) = z
  · exact (isZero_of_leads hd).eq_of_src _ _
  · have hf : wordAct act f.word (F a) = F b :=
      leads_of_comp (g := 𝟙 b ≫ g) (by rwa [← comp_assoc'])
    rw [eqToHom_eq_mk, eqToHom_eq_mk, eqToHom_eq_mk, whiskerLeft_of_leads hf]
    exact Hom₂.mk_congr (by simp)

end Laws

/-- The 2-category of words with zero 1-morphisms; the associator and the unitors are identities. -/
instance bicategory : Bicategory (ZeroWords reg dom cod hz F) where
  homCategory := homCategory
  whiskerLeft := whiskerLeft
  whiskerRight := whiskerRight
  associator f g h := eqToIso (comp_assoc' f g h)
  leftUnitor f := eqToIso (id_comp' f)
  rightUnitor f := eqToIso (comp_id' f)
  whiskerLeft_id := whiskerLeft_id'
  whiskerLeft_comp := whiskerLeft_comp'
  id_whiskerLeft := id_whiskerLeft'
  comp_whiskerLeft := comp_whiskerLeft'
  id_whiskerRight := id_whiskerRight'
  comp_whiskerRight := comp_whiskerRight'
  whiskerRight_id := whiskerRight_id'
  whiskerRight_comp := whiskerRight_comp'
  whisker_assoc := whisker_assoc'
  whisker_exchange := whisker_exchange'
  pentagon := pentagon'
  triangle := triangle'

instance strict : Bicategory.Strict (ZeroWords reg dom cod hz F) where
  id_comp := id_comp'
  comp_id := comp_id'
  assoc := comp_assoc'
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

open Bicategory

/-- Horizontal composition is linear in its second variable. -/
theorem whiskerLeft_smul_add (f : a ⟶ b) {g g' : b ⟶ c} (r : k) (η θ : g ⟶ g') :
    f ◁ (r • η + θ) = r • f ◁ η + f ◁ θ := by
  by_cases hd : wordAct act (f ≫ g).word (F a) = z
  · exact (isZero_of_leads hd).eq_of_src _ _
  · have hf := leads_of_comp hd
    show ZeroWords.whiskerLeft f _ = r • ZeroWords.whiskerLeft f _ + ZeroWords.whiskerLeft f _
    simp only [whiskerLeft_of_leads hf]
    exact (Hom₂.whisker_add [] f.word hf rfl rfl (r • η) θ).trans
      (congrArg (· + _) (Hom₂.whisker_smul [] f.word hf rfl rfl r η))

/-- Horizontal composition is linear in its first variable. -/
theorem smul_add_whiskerRight {f f' : a ⟶ b} (r : k) (η θ : f ⟶ f') (g : b ⟶ c) :
    (r • η + θ) ▷ g = r • η ▷ g + θ ▷ g :=
  (Hom₂.whisker_add g.word [] rfl (List.append_nil _) (List.append_nil _) (r • η) θ).trans
    (congrArg (· + θ ▷ g)
      (Hom₂.whisker_smul g.word [] rfl (List.append_nil _) (List.append_nil _) r η))

/-- The grading in which a 2-morphism has degree `n` when it is the class of a combination of
diagrams whose generators have degrees adding up to `n`, for homogeneous relations. -/
@[instance_reducible]
def grading (gdeg : G → ℤ)
    (hR : ∀ a x y ρ, ρ ∈ R a x y → ρ ∈ cells k act reg dom cod a x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart k gdeg n) : Grading (ZeroWords reg dom cod hz F) where
  whiskerLeft_add f _ _ η θ := by simpa using whiskerLeft_smul_add f (1 : k) η θ
  add_whiskerRight η θ g := by simpa using smul_add_whiskerRight (1 : k) η θ g
  deg {a _} f g n := (Hom₂.degree gdeg R (F a) f.word g.word n).toAddSubgroup
  isInternal {a _} f g := Hom₂.isInternal_toAddSubgroup_degree hR (F a) f.word g.word
  id_mem {a _} f := Hom₂.one_mem_degree (F a) f.word
  comp_mem hη hθ := Hom₂.comp_mem_degree hη hθ
  whiskerLeft_mem {a b _} f _ _ _ _ hη := by
    change ZeroWords.whiskerLeft f _ ∈ _
    unfold ZeroWords.whiskerLeft
    split_ifs with hf
    · exact Hom₂.whisker_mem_degree [] f.word hf rfl rfl hη
    · exact zero_mem _
  whiskerRight_mem h hη :=
    Hom₂.whisker_mem_degree h.word [] rfl (List.append_nil _) (List.append_nil _) hη
  associator_hom_mem f g h := by
    change eqToHom (comp_assoc' f g h) ∈ _
    rw [eqToHom_eq_mk]
    exact Hom₂.mk_mem_degree _ one_mem_homogeneousPart
  leftUnitor_hom_mem f := by
    change eqToHom (id_comp' f) ∈ _
    rw [eqToHom_eq_mk]
    exact Hom₂.mk_mem_degree _ one_mem_homogeneousPart
  rightUnitor_hom_mem f := by
    change eqToHom (comp_id' f) ∈ _
    rw [eqToHom_eq_mk]
    exact Hom₂.mk_mem_degree _ one_mem_homogeneousPart

/-- An object at `z` is a zero object: there is one 1-morphism from it to each object up to a unique
isomorphism, and one to it from each object from which a word leads to `z`. -/
theorem nonempty_equiv {o : ZeroWords reg dom cod hz F} (ho : F o = z)
    (a : ZeroWords reg dom cod hz F) (w : List L) (hw : wordAct act w (F a) = z) :
    Nonempty ((a ⟶ o) ≌ Discrete PUnit.{1}) ∧ Nonempty ((o ⟶ a) ≌ Discrete PUnit.{1}) := by
  refine ⟨(equiv_punit_iff_unique _).2 ⟨⟨.mk w (.inr hw)⟩, fun f g => ?_⟩,
    (equiv_punit_iff_unique _).2 ⟨⟨.mk [] (.inr ho)⟩, fun f g => ?_⟩⟩
  · exact (isZero_of_leads (f.leads.elim (·.trans ho) id)).unique_to g
  · exact (isZero_of_leads (by rw [ho, hz.wordAct_eq])).unique_to g

end ZeroWords

end FoamCat
