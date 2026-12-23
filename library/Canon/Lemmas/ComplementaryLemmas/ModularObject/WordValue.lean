/-
Values of the interchangers of a presentation in a quasistrict symmetric monoidal 2-category.
-/
import Canon.Lemmas.ComplementaryLemmas.ModularObject.StrictTensor
import Canon.Lemmas.ComplementaryLemmas.ModularObject.WordPermutation

/-!
# Values of interchangers

Let `obj`, `map₁` and `map₂` be the values of words, of 1-morphisms and of composites of generating
2-morphisms of a quasistrict computad in a quasistrict symmetric monoidal 2-category, such that
tensor products, composites, braidings and interchangers are kept. The theorems here take these laws
as hypotheses; they are fields of every structure for a presentation.

* `ComplementaryLemmas.Quasistrict.value_interchangerSrc`, `value_interchangerTgt`: source and target of an
  interchanger have the values that the law for interchangers asks for.
* `ComplementaryLemmas.Quasistrict.value_interchanger_inverse`: the interchanger of `f` and `g` is inverse
  to that of `g` and `f` between two braidings.
* `ComplementaryLemmas.Quasistrict.value_gen_eq_id`: a generating 2-morphism whose value is an identity
  still has an identity as its value when it is tensored with a word.
-/

universe w v u u'

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace ComplementaryLemmas.Quasistrict

section Words

open QuasistrictComputad₁

variable {G : QuasistrictComputad₁.{u'}}

/-- The decomposition that consists of a single generator. -/
abbrev single {s t : List G.gen₀} (f : G.gen₁ s t) : G.Path s t :=
  .cons (u := []) (.id s) f (.nil (.id t))

/-- A generator tensored with a word is that generator beside the word. -/
theorem tensorLeft_generator (w : List G.gen₀) {s t : List G.gen₀} (f : G.gen₁ s t) :
    Path.tensorLeft w (single f) =
      .cons (u := w) (.id (w ++ s)) f (.nil (.id (w ++ t))) := by
  have key : ∀ (v : List G.gen₀) (h : v = w) (h₁ : w ++ s = v ++ s) (h₂ : v ++ t = w ++ t),
      Path.cons (u := v) ((WordPerm.id (w ++ s)).comp (.ofEq h₁)) f
        (.nil ((WordPerm.ofEq h₂).comp (.id (w ++ t)))) =
        .cons (u := w) (.id (w ++ s)) f (.nil (.id (w ++ t))) := by
    rintro v rfl h₁ h₂
    rfl
  have h₁ := (List.append_assoc w [] s).symm
  have h₂ := List.append_assoc w [] t
  exact (congrArg₂ (fun α β => Path.cons (u := w ++ []) (α.comp (.ofEq h₁)) f
    (.nil ((WordPerm.ofEq h₂).comp β))) (id_tensor_id w s) (id_tensor_id w t)).trans
      (key _ (List.append_nil w) h₁ h₂)

/-- A decomposition is its first permutation, its first generator and the rest. -/
theorem cons_eq_comp {a b u s t : List G.gen₀} (α : WordPerm a (u ++ s)) (f : G.gen₁ s t)
    (p : G.Path (u ++ t) b) : (Quot.mk _ (.cons α f p) : G.Hom₁ a b) =
      (Hom₁.comp (Quot.mk _ (.nil α)) (Quot.mk _ (.cons (.id (u ++ s)) f (.nil (.id _))))).comp
        (Quot.mk _ p) := by
  cases p <;> rfl

end Words

section Values

open QuasistrictComputad₁

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {G : QuasistrictComputad₁.{u'}}
  {obj : List G.gen₀ → M} {map₁ : ∀ {a b : List G.gen₀}, G.Hom₁ a b → (obj a ⟶ obj b)}
  (hobj : ∀ a b, obj (a ++ b) = S.tensorObj (obj a) (obj b))
  (hid : ∀ a, map₁ (Quot.mk _ (.nil (WordPerm.id a))) = 𝟙 (obj a))
  (hcomp : ∀ {a b c} (f : G.Hom₁ a b) (g : G.Hom₁ b c), map₁ (f.comp g) = map₁ f ≫ map₁ g)
  (htensor : ∀ (w) {a b} (p : G.Path a b),
    map₁ (Quot.mk _ (p.tensorLeft w)) ≍ S.tensorHom (𝟙 (obj w)) (map₁ (Quot.mk _ p)))

include hid in
/-- The identity along an equality of words goes to an identity. -/
theorem value_ofEq {a b : List G.gen₀} (h : a = b) :
    map₁ (Quot.mk _ (.nil (.ofEq h))) ≍ 𝟙 (obj a) := by
  subst h
  exact heq_of_eq (hid a)

include htensor in
/-- The value of a generator beside a word. -/
theorem value_generator (w : List G.gen₀) {s t : List G.gen₀} (f : G.gen₁ s t) :
    map₁ (Quot.mk _ (.cons (.id (w ++ s)) f (.nil (.id (w ++ t))))) ≍
      S.tensorHom (𝟙 (obj w)) (map₁ (Quot.mk _ (single f))) := by
  rw [← tensorLeft_generator]
  exact htensor w _

include hobj in
/-- The value of a word with three parts. -/
theorem obj_append₃ (a b c : List G.gen₀) :
    obj (a ++ b ++ c) = S.tensorObj (obj a) (S.tensorObj (obj b) (obj c)) := by
  rw [List.append_assoc, hobj, hobj]

variable [Bicategory.Strict M]
  {π : Pentagonator S} {hπ : π.Associahedron} {U : TensorUnit S} {ν : TwoUnitors U}
  {Sm : SymmetricMonoidalBicategory S π hπ U ν}
  (hbraid : ∀ a b,
    map₁ (Quot.mk _ (.nil (WordPerm.braid a b))) ≍ Sm.braiding.bApp (obj a) (obj b))

include hobj hid hcomp htensor hbraid in
/-- The value of a braiding beside a word. -/
theorem value_reassocBraid (w x y : List G.gen₀) :
    map₁ (Quot.mk _ (.nil (.reassocBraid w x y))) ≍
      S.tensorHom (𝟙 (obj w)) (Sm.braiding.bApp (obj x) (obj y)) := by
  have h₁ := htensor w (.nil (.braid x y))
  have h₂ := tensorHom_heq S rfl rfl (hobj x y) (hobj y x) (HEq.refl (𝟙 (obj w))) (hbraid x y)
  have h₃ := hcomp (Quot.mk _ (.nil ((WordPerm.id w).tensor (.braid x y))))
    (Quot.mk _ (.nil (.ofEq (List.append_assoc w y x).symm)))
  have h₄ := hcomp (Quot.mk _ (.nil (.ofEq (List.append_assoc w x y)))) (Quot.mk _
    (.nil (((WordPerm.id w).tensor (.braid x y)).comp (.ofEq (List.append_assoc w y x).symm))))
  refine (heq_of_eq h₄).trans ((id_comp_heq (congrArg obj (List.append_assoc w x y))
    (value_ofEq hid _) _).trans ?_)
  exact (heq_of_eq h₃).trans ((comp_id_heq _ (congrArg obj (List.append_assoc w y x).symm)
    (value_ofEq hid _)).trans (h₁.trans h₂))

include hcomp in
/-- The value of a decomposition is the composite of the values of its parts. -/
theorem value_cons {a b w s t : List G.gen₀} (α : WordPerm a (w ++ s)) (f : G.gen₁ s t)
    (p : G.Path (w ++ t) b) : map₁ (Quot.mk _ (.cons α f p)) = map₁ (Quot.mk _ (.nil α)) ≫
      map₁ (Quot.mk _ (.cons (.id (w ++ s)) f (.nil (.id (w ++ t))))) ≫ map₁ (Quot.mk _ p) :=
  (congrArg map₁ (cons_eq_comp α f p)).trans ((hcomp _ _).trans ((congrArg (· ≫ map₁ (Quot.mk _ p))
    (hcomp (Quot.mk _ (.nil α)) (Quot.mk _ (.cons (.id (w ++ s)) f (.nil (.id _)))))).trans
      (Strict.assoc _ _ _)))

include hobj htensor in
/-- The value of a generator beside two words. -/
theorem value_generator₂ (h : IsGrayMonoid S π ν) (w x : List G.gen₀) {s t : List G.gen₀}
    (f : G.gen₁ s t) :
    map₁ (Quot.mk _ (.cons (.id (w ++ x ++ s)) f (.nil (.id (w ++ x ++ t))))) ≍
      S.tensorHom (𝟙 (obj w)) (S.tensorHom (𝟙 (obj x)) (map₁ (Quot.mk _ (single f)))) := by
  refine (value_generator htensor (w ++ x) f).trans ?_
  refine (tensorHom_heq S (hobj w x) (hobj w x) rfl rfl ?_ (HEq.refl _)).trans
    (tensorHom_assoc h (𝟙 (obj w)) (𝟙 (obj x)) _)
  rw [tensorHom_id_id h.isCubical, hobj]

include hobj hid hcomp htensor hbraid in
/-- The source of an interchanger has the value that the functor laws ask for. -/
theorem value_interchangerSrc (h : IsQuasistrict Sm) (w : List G.gen₀) {a a' b b' : List G.gen₀}
    (f : G.gen₁ a a') (g : G.gen₁ b b') :
    map₁ (Quot.mk _ (interchangerSrc w f g)) ≍ S.tensorHom (𝟙 (obj w))
      (S.tensorHom (map₁ (Quot.mk _ (single g))) (𝟙 (obj a)) ≫
        S.tensorHom (𝟙 (obj b')) (map₁ (Quot.mk _ (single f)))) := by
  have hc := h.isGrayMonoid.isCubical
  generalize hF : map₁ (Quot.mk _ (single f)) = F
  generalize hG : map₁ (Quot.mk _ (single g)) = K
  have e : S.tensorHom K (𝟙 (obj a)) ≫ S.tensorHom (𝟙 (obj b')) F =
      Sm.braiding.bApp (obj b) (obj a) ≫ S.tensorHom (𝟙 (obj a)) K ≫
        Sm.braiding.bApp (obj a) (obj b') ≫ S.tensorHom (𝟙 (obj b')) F := by
    rw [← Strict.assoc, ← Strict.assoc, ← tensorHom_id_bApp h K, Strict.assoc, Strict.assoc,
      ← Strict.assoc (Sm.braiding.bApp _ _), bApp_comp_bApp h, Strict.id_comp]
  rw [e, tensorHom_id_comp hc, tensorHom_id_comp hc, tensorHom_id_comp hc]
  have h₁ := value_reassocBraid hobj hid hcomp htensor hbraid w b a
  have h₂ := value_reassocBraid hobj hid hcomp htensor hbraid w a b'
  have h₃ := value_generator₂ hobj htensor h.isGrayMonoid w a g
  have h₄ := value_generator₂ hobj htensor h.isGrayMonoid w b' f
  rw [hF] at h₄
  rw [hG] at h₃
  have o := obj_append₃ hobj
  have o' : ∀ a b c, obj (a ++ (b ++ c)) = S.tensorObj (obj a) (S.tensorObj (obj b) (obj c)) :=
    fun a b c => by rw [hobj, hobj]
  refine (heq_of_eq (value_cons hcomp _ g _)).trans (comp_heq (o' w b a) (o w a b) (o' w b' a') ?_
    (comp_heq (o w a b) (o w a b') (o' w b' a') h₃ ?_))
  · exact (heq_of_eq (hcomp (Quot.mk _ (.nil (.ofEq (List.append_assoc w b a).symm)))
      (Quot.mk _ (.nil (.reassocBraid w b a))))).trans
        ((id_comp_heq (congrArg obj (List.append_assoc w b a).symm) (value_ofEq hid _) _).trans h₁)
  · refine (heq_of_eq (value_cons hcomp _ f _)).trans
      (comp_heq (o w a b') (o w b' a) (o' w b' a') h₂ ?_)
    exact (comp_id_heq _ (congrArg obj (List.append_assoc w b' a')) (value_ofEq hid _)).trans h₄

include hobj hid hcomp htensor hbraid in
/-- The target of an interchanger has the value that the functor laws ask for. -/
theorem value_interchangerTgt (h : IsQuasistrict Sm) (w : List G.gen₀) {a a' b b' : List G.gen₀}
    (f : G.gen₁ a a') (g : G.gen₁ b b') :
    map₁ (Quot.mk _ (interchangerTgt w f g)) ≍ S.tensorHom (𝟙 (obj w))
      (S.tensorHom (𝟙 (obj b)) (map₁ (Quot.mk _ (single f))) ≫
        S.tensorHom (map₁ (Quot.mk _ (single g))) (𝟙 (obj a'))) := by
  have hc := h.isGrayMonoid.isCubical
  generalize hF : map₁ (Quot.mk _ (single f)) = F
  generalize hG : map₁ (Quot.mk _ (single g)) = K
  have e : S.tensorHom (𝟙 (obj b)) F ≫ S.tensorHom K (𝟙 (obj a')) =
      S.tensorHom (𝟙 (obj b)) F ≫ Sm.braiding.bApp (obj b) (obj a') ≫
        S.tensorHom (𝟙 (obj a')) K ≫ Sm.braiding.bApp (obj a') (obj b') := by
    rw [← Strict.assoc (Sm.braiding.bApp _ _), ← tensorHom_id_bApp h K, Strict.assoc,
      bApp_comp_bApp h, Strict.comp_id]
  rw [e, tensorHom_id_comp hc, tensorHom_id_comp hc, tensorHom_id_comp hc]
  have h₁ := value_reassocBraid hobj hid hcomp htensor hbraid w b a'
  have h₂ := value_reassocBraid hobj hid hcomp htensor hbraid w a' b'
  have h₃ := value_generator₂ hobj htensor h.isGrayMonoid w a' g
  have h₄ := value_generator₂ hobj htensor h.isGrayMonoid w b f
  rw [hF] at h₄
  rw [hG] at h₃
  have o := obj_append₃ hobj
  have o' : ∀ a b c, obj (a ++ (b ++ c)) = S.tensorObj (obj a) (S.tensorObj (obj b) (obj c)) :=
    fun a b c => by rw [hobj, hobj]
  refine (heq_of_eq (value_cons hcomp _ f _)).trans ((id_comp_heq
    (congrArg obj (List.append_assoc w b a).symm) (value_ofEq hid _) _).trans
      (comp_heq (o w b a) (o w b a') (o' w b' a') h₄ ?_))
  refine (heq_of_eq (value_cons hcomp _ g _)).trans (comp_heq (o w b a') (o w a' b) (o' w b' a') h₁
    (comp_heq (o w a' b) (o w a' b') (o' w b' a') h₃ ?_))
  exact (heq_of_eq (hcomp (Quot.mk _ (.nil (.reassocBraid w a' b')))
    (Quot.mk _ (.nil (.ofEq (List.append_assoc w b' a')))))).trans
      ((comp_id_heq _ (congrArg obj (List.append_assoc w b' a')) (value_ofEq hid _)).trans h₂)

end Values

section Cells

open QuasistrictComputad₁

variable {M : Type u} [Bicategory.{w, v} M] [Bicategory.Strict M] {S : TensorAssociator M}
  {π : Pentagonator S} {hπ : π.Associahedron} {U : TensorUnit S} {ν : TwoUnitors U}
  {Sm : SymmetricMonoidalBicategory S π hπ U ν} {P : QuasistrictComputad₂.{u'}}
  {obj : List P.gen₀ → M}
  {map₁ : ∀ {a b : List P.gen₀}, P.Hom₁ a b → (obj a ⟶ obj b)}
  {map₂ : ∀ {a b : List P.gen₀} {f g : P.Hom₁ a b}, P.Cell₂ f g → (map₁ f ⟶ map₁ g)}
  (hobj : ∀ a b, obj (a ++ b) = S.tensorObj (obj a) (obj b))
  (hid : ∀ a, map₁ (Quot.mk _ (.nil (WordPerm.id a))) = 𝟙 (obj a))
  (hcomp : ∀ {a b c} (f : P.Hom₁ a b) (g : P.Hom₁ b c), map₁ (f.comp g) = map₁ f ≫ map₁ g)
  (htensor : ∀ (w) {a b} (p : P.Path a b),
    map₁ (Quot.mk _ (p.tensorLeft w)) ≍ S.tensorHom (𝟙 (obj w)) (map₁ (Quot.mk _ p)))
  (hbraid : ∀ a b,
    map₁ (Quot.mk _ (.nil (WordPerm.braid a b))) ≍ Sm.braiding.bApp (obj a) (obj b))
  (hleft : ∀ {a b c} (f : P.Hom₁ a b) {g k : P.Hom₁ b c} (η : P.Cell₂ g k),
    map₂ (.whiskerLeft f η) ≍ map₁ f ◁ map₂ η)
  (hright : ∀ {a b c} {f g : P.Hom₁ a b} (η : P.Cell₂ f g) (k : P.Hom₁ b c),
    map₂ (.whiskerRight η k) ≍ map₂ η ▷ map₁ k)
  (hinterchanger : ∀ (w) {a a' b b'} (f : P.gen₁ a a') (g : P.gen₁ b b'),
    map₂ (.interchanger w f g) ≍ tensorLeft₂ S (obj w)
      (inv (interchangor S (map₁ (Quot.mk _ (single g))) (map₁ (Quot.mk _ (single f))))))

include hobj hid hcomp htensor hbraid hleft hright hinterchanger in
/-- The interchanger of `g` and `f` between two braidings goes to the interchanger of the values of
`g` and `f`. -/
theorem value_interchanger_between (h : IsQuasistrict Sm) (w : List P.gen₀)
    {a a' b b' : List P.gen₀} (f : P.gen₁ a a') (g : P.gen₁ b b') :
    map₂ (.whiskerRight (.whiskerLeft (Quot.mk _ (.nil ((WordPerm.id w).tensor (.braid b a))))
      (.interchanger w g f)) (Quot.mk _ (.nil ((WordPerm.id w).tensor (.braid a' b'))))) ≍
    tensorLeft₂ S (obj w)
      (interchangor S (map₁ (Quot.mk _ (single g))) (map₁ (Quot.mk _ (single f)))) := by
  have hc := h.isGrayMonoid.isCubical
  have hs := value_interchangerSrc hobj hid hcomp htensor hbraid h w g f
  have ht := value_interchangerTgt hobj hid hcomp htensor hbraid h w g f
  have hi := hinterchanger w g f
  generalize map₁ (Quot.mk _ (single f)) = F at *
  generalize map₁ (Quot.mk _ (single g)) = K at *
  have o : ∀ a b c, obj (a ++ (b ++ c)) = S.tensorObj (obj a) (S.tensorObj (obj b) (obj c)) :=
    fun a b c => by rw [hobj, hobj]
  have hβ : ∀ x y : List P.gen₀, map₁ (Quot.mk _ (.nil ((WordPerm.id w).tensor (.braid x y)))) ≍
      S.tensorHom (𝟙 (obj w)) (Sm.braiding.bApp (obj x) (obj y)) := fun x y =>
    (htensor w (.nil (.braid x y))).trans
      (tensorHom_heq S rfl rfl (hobj x y) (hobj y x) (HEq.refl _) (hbraid x y))
  have h₁ := (hleft (Quot.mk _ (.nil ((WordPerm.id w).tensor (.braid b a))))
    (.interchanger w g f)).trans
      (whiskerLeft_heq_heq (o w b a) (o w a b) (o w a' b') (hβ b a) hs ht hi)
  have h₂ := h₁.trans (tensorLeft₂_whiskerLeft hc (obj w) _ _).symm
  refine (hright _ _).trans ((whiskerRight_heq_heq (o w b a) (o w a' b') (o w b' a') (hβ a' b')
    ?_ ?_ h₂).trans ((tensorLeft₂_whiskerRight hc (obj w) _ _).symm.trans
      (tensorLeft₂_heq S rfl rfl rfl ?_ ?_ (interchangor_heq_whisker h K F).symm)))
  · exact (heq_of_eq (hcomp _ _)).trans ((comp_heq (o w b a) (o w a b) (o w a' b') (hβ b a)
      hs).trans (heq_of_eq (tensorHom_id_comp hc _ _ _).symm))
  · exact (heq_of_eq (hcomp _ _)).trans ((comp_heq (o w b a) (o w a b) (o w a' b') (hβ b a)
      ht).trans (heq_of_eq (tensorHom_id_comp hc _ _ _).symm))
  · exact heq_of_eq (bApp_between h F K)
  · exact heq_of_eq (bApp_between' h F K)

include hobj hid hcomp htensor hbraid hleft hright hinterchanger in
/-- The interchanger of `f` and `g` is inverse to the interchanger of `g` and `f` between two
braidings, in every value. -/
theorem value_interchanger_inverse (h : IsQuasistrict Sm) (w : List P.gen₀)
    {a a' b b' : List P.gen₀} (f : P.gen₁ a a') (g : P.gen₁ b b')
    (x : P.Cell₂ (Quot.mk _ (interchangerTgt w f g)) (Quot.mk _ (interchangerSrc w f g)))
    (hx : (⟨_, _, x⟩ : Σ p q, P.Cell₂ p q) = ⟨_, _, .whiskerRight (.whiskerLeft
      (Quot.mk _ (.nil ((WordPerm.id w).tensor (.braid b a)))) (.interchanger w g f))
        (Quot.mk _ (.nil ((WordPerm.id w).tensor (.braid a' b'))))⟩) :
    map₂ (.interchanger w f g) ≫ map₂ x = 𝟙 _ ∧ map₂ x ≫ map₂ (.interchanger w f g) = 𝟙 _ := by
  have key : ∀ {c d : List P.gen₀} {p q p' q' : P.Hom₁ c d} (x : P.Cell₂ p q) (y : P.Cell₂ p' q'),
      (⟨_, _, x⟩ : Σ p q, P.Cell₂ p q) = ⟨_, _, y⟩ → map₂ x ≍ map₂ y := by
    intro c d p q p' q' x y e
    cases e
    rfl
  have o : ∀ a b c, obj (a ++ (b ++ c)) = S.tensorObj (obj a) (S.tensorObj (obj b) (obj c)) :=
    fun a b c => by rw [hobj, hobj]
  have h₁ := (key _ _ hx).trans
    (value_interchanger_between hobj hid hcomp htensor hbraid hleft hright hinterchanger h w f g)
  have hs := value_interchangerSrc hobj hid hcomp htensor hbraid h w f g
  have ht := value_interchangerTgt hobj hid hcomp htensor hbraid h w f g
  constructor
  · refine comp_eq_id_of_heq (o w b a) (o w b' a') hs ht (hinterchanger w f g) h₁ ?_
    rw [tensorLeft₂_comp, IsIso.inv_hom_id, tensorLeft₂_id]
  · refine comp_eq_id_of_heq (o w b a) (o w b' a') ht hs h₁ (hinterchanger w f g) ?_
    rw [tensorLeft₂_comp, IsIso.hom_inv_id, tensorLeft₂_id]

variable
  {gen₂ : ∀ {a b : List P.gen₀} {p q : P.Path a b},
    P.gen₂ p q → (map₁ (Quot.mk _ p) ⟶ map₁ (Quot.mk _ q))}
  (hnil : obj [] = U.unit)
  (hgen : ∀ (w) {a b} {p q : P.Path a b} (σ : P.gen₂ p q),
    map₂ (.gen w σ) ≍ tensorLeft₂ S (obj w) (gen₂ σ))

include hnil hgen in
/-- The value of a generating 2-morphism beside the empty word. -/
theorem value_gen_nil (h : IsGrayMonoid S π ν) {a b : List P.gen₀} {p q : P.Path a b}
    (σ : P.gen₂ p q) : map₂ (.gen [] σ) ≍ gen₂ σ :=
  (hgen [] σ).trans ((tensorLeft₂_heq S hnil rfl rfl HEq.rfl HEq.rfl HEq.rfl).trans
    (tensorLeft₂_unit h _))

include hobj htensor hnil hgen in
/-- A generating 2-morphism that goes to an identity also does so beside a word. -/
theorem value_gen_eq_id (h : IsGrayMonoid S π ν) (w : List P.gen₀) {a b : List P.gen₀}
    {p : P.Path a b} (σ : P.gen₂ p p) (hσ : map₂ (.gen [] σ) = 𝟙 _) : map₂ (.gen w σ) = 𝟙 _ := by
  have h₁ : map₁ (Quot.mk _ (p.tensorLeft [])) = map₁ (Quot.mk _ p) := eq_of_heq <|
    (htensor [] p).trans ((tensorHom_heq S hnil hnil rfl rfl (by rw [hnil]) HEq.rfl).trans
      (tensorHom_unit h _))
  have h₂ : gen₂ σ = 𝟙 _ := eq_of_heq <| (value_gen_nil hnil hgen h σ).symm.trans <|
    (heq_of_eq hσ).trans (by rw [h₁])
  have id_heq : ∀ {a b a' b' : M} {f : a ⟶ b} {f' : a' ⟶ b'}, a = a' → b = b' → f ≍ f' →
      𝟙 f ≍ 𝟙 f' := by
    rintro _ _ _ _ _ _ rfl rfl ⟨⟩
    rfl
  refine eq_of_heq ((hgen w σ).trans ?_)
  rw [h₂, tensorLeft₂_id]
  exact (id_heq (hobj w a) (hobj w b) (htensor w p)).symm

end Cells

end ComplementaryLemmas.Quasistrict
