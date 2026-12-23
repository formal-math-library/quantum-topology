/-
Monoidal functors out of a linear monoidal category given by generators and relations.
-/
import Canon.Lemmas.Bicategory.PresentedEnd
import Canon.Lemmas.Bicategory.PresentedEval
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Monoidal functors out of a presented monoidal category

The endomorphisms of an object of a 2-category given by generators and relations over `k` form a
`k`-linear monoidal category. An object of a `k`-linear monoidal category `D` for every letter and
an arrow for every generator that satisfy the given relations give a `k`-linear monoidal functor to
`D`.

The letters of a word are written from the right to the left in the tensor product of their objects,
as words are read like composites of functions.

## Main definitions

* `PresentedBicategory.monoidalModel`: the values as functors and natural transformations of `D`.
* `PresentedBicategory.SatisfiesRelations`: the values satisfy the given relations.
* `PresentedBicategory.evalFunctor`: the functor.
* `PresentedBicategory.evalFunctorCoreMonoidal`: it is monoidal.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace PresentedBicategory

universe u₁ u₂ u₃ u₄ v w

variable {L : Type u₂} {G : Type u₃} {D : Type v} [Category.{w} D] [MonoidalCategory D]

/-- The object of a word in a monoidal category, applied to an object `M`: the letters of the
word are written after `M`, the last letter first. -/
abbrev rightWord (V : L → D) (w : List L) (M : D) : D :=
  wordObj (fun l => tensorRight (V l)) w M

variable (V : L → D)

/-- A word written after `M` is the tensor product of `M` with the word. -/
def wordIso (M : D) : ∀ w : List L, M ⊗ rightWord V w (𝟙_ D) ≅ rightWord V w M
  | [] => ρ_ M
  | l :: w => (α_ M (rightWord V w (𝟙_ D)) (V l)).symm ≪≫ whiskerRightIso (wordIso M w) (V l)

/-- Multiplying with `M` before or after writing a word. -/
def wordStrength (M N : D) : ∀ w : List L, M ⊗ rightWord V w N ≅ rightWord V w (M ⊗ N)
  | [] => Iso.refl _
  | l :: w => (α_ M (rightWord V w N) (V l)).symm ≪≫ whiskerRightIso (wordStrength M N w) (V l)

/-- The two ways of writing a word after a product agree. -/
theorem wordIso_wordStrength (M N : D) (w : List L) :
    M ◁ (wordIso V N w).hom ≫ (wordStrength V M N w).hom =
      (α_ M N (rightWord V w (𝟙_ D))).inv ≫ (wordIso V (M ⊗ N) w).hom := by
  induction w with
  | nil =>
    change M ◁ (ρ_ N).hom ≫ 𝟙 (M ⊗ N) = (α_ M N (𝟙_ D)).inv ≫ (ρ_ (M ⊗ N)).hom
    simp
  | cons l w ih =>
    have h := congrArg (· ▷ V l) ih
    simp only [comp_whiskerRight] at h
    change M ◁ ((α_ N (rightWord V w (𝟙_ D)) (V l)).inv ≫ (wordIso V N w).hom ▷ V l) ≫
        (α_ M (rightWord V w N) (V l)).inv ≫ (wordStrength V M N w).hom ▷ V l =
      (α_ M N (rightWord V w (𝟙_ D) ⊗ V l)).inv ≫
        (α_ (M ⊗ N) (rightWord V w (𝟙_ D)) (V l)).inv ≫ (wordIso V (M ⊗ N) w).hom ▷ V l
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc,
      h]
    simp

/-- Tensoring respects equality up to casts. -/
theorem whiskerRight_heq {A B A' B' : D} {f : A ⟶ B} {f' : A' ⟶ B'} (hA : A = A') (hB : B = B')
    (h : f ≍ f') (Z : D) : f ▷ Z ≍ f' ▷ Z := by
  subst hA hB
  rw [eq_of_heq h]

/-- Tensoring respects equality up to casts. -/
theorem whiskerLeft_heq {A B A' B' : D} {f : A ⟶ B} {f' : A' ⟶ B'} (hA : A = A') (hB : B = B')
    (h : f ≍ f') (Z : D) : Z ◁ f ≍ Z ◁ f' := by
  subst hA hB
  rw [eq_of_heq h]

/-- A concatenation of words acts as the composite. -/
theorem rightWord_append (u w : List L) (M : D) :
    rightWord V (u ++ w) M = rightWord V u (rightWord V w M) := by
  induction u with
  | nil => rfl
  | cons l u ih => exact congrArg (· ⊗ V l) ih

/-- The unit before a word. -/
theorem wordIso_unit (w : List L) :
    (wordIso V (𝟙_ D) w).hom = (λ_ (rightWord V w (𝟙_ D))).hom := by
  induction w with
  | nil => exact unitors_equal.symm
  | cons l w ih =>
    change (α_ (𝟙_ D) (rightWord V w (𝟙_ D)) (V l)).inv ≫ (wordIso V (𝟙_ D) w).hom ▷ V l =
      (λ_ (rightWord V w (𝟙_ D) ⊗ V l)).hom
    rw [ih, leftUnitor_tensor_hom]

/-- Writing a word after equal objects. -/
theorem wordIso_eqToHom {A B : D} (e : A = B) (w : List L) :
    eqToHom e ▷ rightWord V w (𝟙_ D) ≫ (wordIso V B w).hom =
      (wordIso V A w).hom ≫ eqToHom (congrArg (rightWord V w) e) := by
  subst e
  simp

variable {k : Type u₄} [CommRing k] [Preadditive D] [Linear k D] [MonoidalPreadditive D]
  [MonoidalLinear k D] {dom cod : G → List L}

variable (γ : ∀ g, rightWord V (dom g) (𝟙_ D) ⟶ rightWord V (cod g) (𝟙_ D))

variable (k) in
/-- Objects for the letters and arrows for the generators, as functors and natural
transformations on the monoidal category. -/
abbrev monoidalModel : FunctorModel k dom cod D where
  map l := tensorRight (V l)
  app g M := (wordIso V M (dom g)).inv ≫ M ◁ γ g ≫ (wordIso V M (cod g)).hom

/-- Writing a word is natural. -/
theorem wordIso_natural {M N : D} (f : M ⟶ N) (w : List L) :
    f ▷ rightWord V w (𝟙_ D) ≫ (wordIso V N w).hom =
      (wordIso V M w).hom ≫ (monoidalModel V k γ).wordMap w f := by
  induction w with
  | nil => exact rightUnitor_naturality f
  | cons l w ih =>
    have h := congrArg (· ▷ V l) ih
    simp only [comp_whiskerRight] at h
    change f ▷ (rightWord V w (𝟙_ D) ⊗ V l) ≫
        (α_ N (rightWord V w (𝟙_ D)) (V l)).inv ≫ (wordIso V N w).hom ▷ V l =
      ((α_ M (rightWord V w (𝟙_ D)) (V l)).inv ≫ (wordIso V M w).hom ▷ V l) ≫
        (monoidalModel V k γ).wordMap w f ▷ V l
    rw [associator_inv_naturality_left_assoc, h, Category.assoc]

/-- Multiplying before a word is natural. -/
theorem wordStrength_natural (M : D) {N P : D} (f : N ⟶ P) (w : List L) :
    M ◁ (monoidalModel V k γ).wordMap w f ≫ (wordStrength V M P w).hom =
      (wordStrength V M N w).hom ≫ (monoidalModel V k γ).wordMap w (M ◁ f) := by
  induction w with
  | nil =>
    change M ◁ f ≫ 𝟙 _ = 𝟙 _ ≫ M ◁ f
    simp
  | cons l w ih =>
    have h := congrArg (· ▷ V l) ih
    simp only [comp_whiskerRight] at h
    change M ◁ ((monoidalModel V k γ).wordMap w f ▷ V l) ≫
        (α_ M (rightWord V w P) (V l)).inv ≫ (wordStrength V M P w).hom ▷ V l =
      ((α_ M (rightWord V w N) (V l)).inv ≫ (wordStrength V M N w).hom ▷ V l) ≫
        (monoidalModel V k γ).wordMap w (M ◁ f) ▷ V l
    rw [associator_inv_naturality_middle_assoc, h, Category.assoc]

/-- A concatenation of words is written in two steps. -/
theorem wordIso_append (M : D) (u w : List L) :
    (wordIso V M (u ++ w)).hom ≍ (wordStrength V M (rightWord V w (𝟙_ D)) u).hom ≫
      (monoidalModel V k γ).wordMap u (wordIso V M w).hom := by
  induction u with
  | nil =>
    change (wordIso V M w).hom ≍ 𝟙 _ ≫ (wordIso V M w).hom
    rw [Category.id_comp]
  | cons l u ih =>
    have h := whiskerRight_heq (congrArg (M ⊗ ·) (rightWord_append V u w (𝟙_ D)))
      (rightWord_append V u w M) ih (V l)
    rw [comp_whiskerRight] at h
    change (α_ M (rightWord V (u ++ w) (𝟙_ D)) (V l)).inv ≫ (wordIso V M (u ++ w)).hom ▷ V l ≍
      ((α_ M (rightWord V u (rightWord V w (𝟙_ D))) (V l)).inv ≫
        (wordStrength V M (rightWord V w (𝟙_ D)) u).hom ▷ V l) ≫
          (monoidalModel V k γ).wordMap u (wordIso V M w).hom ▷ V l
    rw [Category.assoc]
    refine FunctorModel.heq_comp (by rw [rightWord_append]) (by rw [rightWord_append])
      (by rw [rightWord_append]) (by rw [rightWord_append]) h

/-- Multiplying before a concatenation of words is done in two steps. -/
theorem wordStrength_append (M N : D) (u w : List L) :
    (wordStrength V M N (u ++ w)).hom ≍ (wordStrength V M (rightWord V w N) u).hom ≫
      (monoidalModel V k γ).wordMap u (wordStrength V M N w).hom := by
  induction u with
  | nil =>
    change (wordStrength V M N w).hom ≍ 𝟙 _ ≫ (wordStrength V M N w).hom
    rw [Category.id_comp]
  | cons l u ih =>
    have h := whiskerRight_heq (congrArg (M ⊗ ·) (rightWord_append V u w N))
      (rightWord_append V u w (M ⊗ N)) ih (V l)
    rw [comp_whiskerRight] at h
    change (α_ M (rightWord V (u ++ w) N) (V l)).inv ≫ (wordStrength V M N (u ++ w)).hom ▷ V l ≍
      ((α_ M (rightWord V u (rightWord V w N)) (V l)).inv ≫
        (wordStrength V M (rightWord V w N) u).hom ▷ V l) ≫
          (monoidalModel V k γ).wordMap u (wordStrength V M N w).hom ▷ V l
    rw [Category.assoc]
    refine FunctorModel.heq_comp (by rw [rightWord_append]) (by rw [rightWord_append])
      (by rw [rightWord_append]) (by rw [rightWord_append]) h

/-- The morphism of a generator commutes with multiplication by an object. -/
theorem wordStrength_app (M N : D) (g : G) :
    (wordStrength V M N (dom g)).hom ≫ (monoidalModel V k γ).app g (M ⊗ N) =
      M ◁ (monoidalModel V k γ).app g N ≫ (wordStrength V M N (cod g)).hom := by
  have h₁ := wordIso_wordStrength V M N (dom g)
  have h₂ := wordIso_wordStrength V M N (cod g)
  rw [← Iso.eq_comp_inv] at h₁
  have h₃ : (wordStrength V M N (dom g)).hom ≫ (wordIso V (M ⊗ N) (dom g)).inv =
      M ◁ (wordIso V N (dom g)).inv ≫ (α_ M N (rightWord V (dom g) (𝟙_ D))).inv := by
    rw [← cancel_epi (M ◁ (wordIso V N (dom g)).hom)]
    rw [← Category.assoc, wordIso_wordStrength V M N (dom g)]
    simp
  change (wordStrength V M N (dom g)).hom ≫ (wordIso V (M ⊗ N) (dom g)).inv ≫
      (M ⊗ N) ◁ γ g ≫ (wordIso V (M ⊗ N) (cod g)).hom =
    M ◁ ((wordIso V N (dom g)).inv ≫ N ◁ γ g ≫ (wordIso V N (cod g)).hom) ≫
      (wordStrength V M N (cod g)).hom
  rw [reassoc_of% h₃, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, Category.assoc, h₂]
  simp

/-- Multiplying the unit before a word. -/
theorem wordStrength_unit (M : D) (w : List L) :
    (wordStrength V M (𝟙_ D) w).hom ≫ (monoidalModel V k γ).wordMap w (ρ_ M).hom =
      (wordIso V M w).hom := by
  induction w with
  | nil => exact Category.id_comp _
  | cons l w ih =>
    have h := congrArg (· ▷ V l) ih
    simp only [comp_whiskerRight] at h
    change ((α_ M (rightWord V w (𝟙_ D)) (V l)).inv ≫
        (wordStrength V M (𝟙_ D) w).hom ▷ V l) ≫
          (monoidalModel V k γ).wordMap w (ρ_ M).hom ▷ V l =
      (α_ M (rightWord V w (𝟙_ D)) (V l)).inv ≫ (wordIso V M w).hom ▷ V l
    rw [Category.assoc, h]

/-- The morphisms of generators are natural. -/
theorem monoidalModel_natural (g : G) {M N : D} (f : M ⟶ N) :
    (monoidalModel V k γ).wordMap (dom g) f ≫ (monoidalModel V k γ).app g N =
      (monoidalModel V k γ).app g M ≫ (monoidalModel V k γ).wordMap (cod g) f := by
  have h₁ := wordIso_natural V γ f (dom g) (k := k)
  have h₂ := wordIso_natural V γ f (cod g) (k := k)
  have h₃ : (monoidalModel V k γ).wordMap (dom g) f ≫ (wordIso V N (dom g)).inv =
      (wordIso V M (dom g)).inv ≫ f ▷ rightWord V (dom g) (𝟙_ D) := by
    rw [← cancel_epi (wordIso V M (dom g)).hom, ← Category.assoc, ← h₁]
    simp
  change (monoidalModel V k γ).wordMap (dom g) f ≫ (wordIso V N (dom g)).inv ≫ N ◁ γ g ≫
      (wordIso V N (cod g)).hom =
    ((wordIso V M (dom g)).inv ≫ M ◁ γ g ≫ (wordIso V M (cod g)).hom) ≫
      (monoidalModel V k γ).wordMap (cod g) f
  rw [reassoc_of% h₃, Category.assoc, Category.assoc, ← h₂, whisker_exchange_assoc]

/-- Multiplying before three words is done in three steps. -/
theorem wordStrength_append₃ (M N : D) (u d w : List L) :
    (wordStrength V M N (u ++ d ++ w)).hom ≍
      (wordStrength V M (rightWord V d (rightWord V w N)) u).hom ≫
        (monoidalModel V k γ).wordMap u ((wordStrength V M (rightWord V w N) d).hom ≫
          (monoidalModel V k γ).wordMap d (wordStrength V M N w).hom) := by
  rw [FunctorModel.wordMap_comp, ← Category.assoc]
  exact (wordStrength_append V γ M N (u ++ d) w).trans (FunctorModel.heq_comp
    (by rw [rightWord_append]) (by rw [rightWord_append]) (rightWord_append V u d _)
    (wordStrength_append V γ M _ u d) ((monoidalModel V k γ).wordMap_append u d _))

/-- The morphism of a layer commutes with multiplication by an object. -/
theorem wordStrength_layerApp (M N : D) (l : Layer L G) :
    (wordStrength V M N (l.1 ++ dom l.2.1 ++ l.2.2)).hom ≫
        (monoidalModel V k γ).layerApp (M ⊗ N) l =
      M ◁ (monoidalModel V k γ).layerApp N l ≫
        (wordStrength V M N (l.1 ++ cod l.2.1 ++ l.2.2)).hom := by
  obtain ⟨u, g, w⟩ := l
  have key : ((wordStrength V M (rightWord V (dom g) (rightWord V w N)) u).hom ≫
        (monoidalModel V k γ).wordMap u ((wordStrength V M (rightWord V w N) (dom g)).hom ≫
          (monoidalModel V k γ).wordMap (dom g) (wordStrength V M N w).hom)) ≫
        (monoidalModel V k γ).wordMap u
          ((monoidalModel V k γ).app g (rightWord V w (M ⊗ N))) =
      M ◁ (monoidalModel V k γ).wordMap u ((monoidalModel V k γ).app g (rightWord V w N)) ≫
        (wordStrength V M (rightWord V (cod g) (rightWord V w N)) u).hom ≫
        (monoidalModel V k γ).wordMap u ((wordStrength V M (rightWord V w N) (cod g)).hom ≫
          (monoidalModel V k γ).wordMap (cod g) (wordStrength V M N w).hom) := by
    rw [Category.assoc, ← FunctorModel.wordMap_comp, Category.assoc, monoidalModel_natural,
      ← Category.assoc (wordStrength V M (rightWord V w N) (dom g)).hom, wordStrength_app,
      Category.assoc, FunctorModel.wordMap_comp, ← Category.assoc, ← wordStrength_natural,
      Category.assoc]
  refine eq_of_heq (HEq.trans ?_ ((heq_of_eq key).trans ?_))
  · exact FunctorModel.heq_comp (by simp only [rightWord_append]) (by simp only [rightWord_append])
      (by simp only [rightWord_append]) (wordStrength_append₃ V γ M N u (dom g) w)
      ((monoidalModel V k γ).layerApp_heq (M ⊗ N) u g w)
  · exact (FunctorModel.heq_comp (by simp only [rightWord_append]) (by simp only [rightWord_append])
      (by simp only [rightWord_append])
      (whiskerLeft_heq (by simp only [rightWord_append]) (by simp only [rightWord_append])
        ((monoidalModel V k γ).layerApp_heq N u g w) M)
      (wordStrength_append₃ V γ M N u (cod g) w)).symm

variable {X : Type u₁} {act : L → X → X} {reg : G → X} {a : X}

/-- The morphism of a combination of diagrams commutes with multiplication by an object. -/
theorem wordStrength_eval (M N : D) {x y : List L} {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a x y) :
    (wordStrength V M N x).hom ≫ (monoidalModel V k γ).eval (M ⊗ N) x y m =
      M ◁ (monoidalModel V k γ).eval N x y m ≫ (wordStrength V M N y).hom := by
  induction hm using Submodule.span_induction with
  | zero => simp
  | add m m' _ _ h h' => simp only [map_add, Preadditive.comp_add, h, h',
      MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp]
  | smul c m _ h => simp only [map_smul, Linear.comp_smul, h, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp]
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    rw [FunctorModel.eval_prod, FunctorModel.eval_prod]
    induction d generalizing x with
    | nil =>
      cases hd
      rw [FunctorModel.evalList_nil, FunctorModel.evalList_nil]
      simp
    | cons l d ih =>
      obtain ⟨u, g, v⟩ := l
      obtain ⟨-, -, rfl, hd⟩ := hd
      rw [FunctorModel.evalList_cons, FunctorModel.evalList_cons, ← Category.assoc,
        wordStrength_layerApp V γ M N (u, g, v), Category.assoc, ih hd, ← Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp]

/-- The generators are natural at all objects. -/
theorem monoidalModel_isWeighted :
    (monoidalModel V k γ).IsWeighted act reg (fun _ _ => True) where
  map_weight _ _ _ _ := trivial
  natural g _ _ _ _ f := monoidalModel_natural V γ g f

/-- The morphism of a combination of diagrams at an object is determined by the one at the unit. -/
theorem wordIso_eval (M : D) {x y : List L} {m : PreCell k L G}
    (hm : m ∈ cells k act reg dom cod a x y) :
    (wordIso V M x).hom ≫ (monoidalModel V k γ).eval M x y m =
      M ◁ (monoidalModel V k γ).eval (𝟙_ D) x y m ≫ (wordIso V M y).hom := by
  rw [← wordStrength_unit V γ M x (k := k), ← wordStrength_unit V γ M y (k := k), Category.assoc,
    (monoidalModel_isWeighted V γ (act := act) (reg := reg)).eval_natural trivial trivial _ hm,
    ← Category.assoc, wordStrength_eval V γ M _ hm, Category.assoc]

omit [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- Changing the words of a combination of diagrams along equalities. -/
theorem FunctorModel.eval_of_eq (E : FunctorModel k dom cod D) (M : D) {x y x' y' : List L}
    (hx : x = x') (hy : y = y') (m : PreCell k L G) :
    E.eval M x' y' m = eqToHom (congrArg (wordObj E.map · M) hx.symm) ≫ E.eval M x y m ≫
      eqToHom (congrArg (wordObj E.map · M) hy) := by
  subst hx hy
  simp

variable {R : X → List L → List L → Set (PreCell k L G)}

/-- The given relations hold between the values at the unit object. -/
abbrev SatisfiesRelations (act : L → X → X) (reg : G → X)
    (R : X → List L → List L → Set (PreCell k L G)) : Prop :=
  ∀ b x y ρ, ρ ∈ R b x y → ρ ∈ cells k act reg dom cod b x y →
    (monoidalModel V k γ).eval (𝟙_ D) x y ρ = 0

variable {V γ} (hγ : SatisfiesRelations V γ act reg R)
include hγ

/-- If the given relations hold at the unit, all relations hold. -/
theorem eval_eq_zero_of_satisfiesRelations {x y : List L} {m : PreCell k L G}
    (hm : m ∈ ideal k act reg dom cod R a x y) : (monoidalModel V k γ).eval (𝟙_ D) x y m = 0 := by
  refine (monoidalModel_isWeighted V γ (act := act) (reg := reg)).eval_eq_zero_of_mem_ideal
    (fun {b x y ρ N} hρ hc _ => ?_) trivial hm
  rw [← cancel_epi (wordIso V N x).hom, wordIso_eval V γ N hc, hγ b x y ρ hρ hc]
  simp

/-- The value of a 2-morphism. -/
def evalHom (x y : List L) : Hom₂ k act reg dom cod R a x y →ₗ[k]
    (rightWord V x (𝟙_ D) ⟶ rightWord V y (𝟙_ D)) :=
  Submodule.liftQ _ (((monoidalModel V k γ).eval (𝟙_ D) x y).comp (Submodule.subtype _))
    fun _ hm => eval_eq_zero_of_satisfiesRelations hγ hm

/-- The functor given by the values of letters and generators. -/
def evalFunctor (a : PresentedBicategory k act reg dom cod R) : EndMonoidal a ⥤ D where
  obj f := rightWord V f.1 (𝟙_ D)
  map {f g} η := evalHom hγ f.1 g.1 η
  map_id f := (monoidalModel V k γ).eval_one (𝟙_ D) f.1
  map_comp {f g h} η θ := by
    obtain ⟨m, hm, rfl⟩ := exists_cell η
    obtain ⟨n, hn, rfl⟩ := exists_cell θ
    exact (monoidalModel V k γ).eval_mul (𝟙_ D) hm hn

/-- The functor is monoidal. -/
def evalFunctorCoreMonoidal (a : PresentedBicategory k act reg dom cod R) :
    (evalFunctor hγ a).CoreMonoidal where
  εIso := Iso.refl _
  μIso f g := wordIso V (rightWord V f.1 (𝟙_ D)) g.1 ≪≫
    eqToIso (rightWord_append V g.1 f.1 (𝟙_ D)).symm
  μIso_hom_natural_left {f f'} η g := by
    obtain ⟨m, hm, rfl⟩ := exists_cell η
    have hm' : m ∈ cells k act reg dom cod (wordAct act [] a.as) f.1 f'.1 := hm
    have h : (evalFunctor hγ a).map (cell f f' m hm ▷ g) =
        eqToHom (rightWord_append V g.1 f.1 (𝟙_ D)) ≫
          (monoidalModel V k γ).wordMap g.1 ((monoidalModel V k γ).eval (𝟙_ D) f.1 f'.1 m) ≫
            eqToHom (rightWord_append V g.1 f'.1 (𝟙_ D)).symm := by
      change (monoidalModel V k γ).eval (𝟙_ D) (g.1 ++ f.1) (g.1 ++ f'.1) (whisk k g.1 [] m) = _
      rw [(monoidalModel V k γ).eval_of_eq (𝟙_ D) (List.append_nil (g.1 ++ f.1))
        (List.append_nil (g.1 ++ f'.1)), (monoidalModel V k γ).eval_whisk (𝟙_ D) g.1 [] hm']
      simp
      rfl
    have h' := wordIso_natural V γ (k := k) ((monoidalModel V k γ).eval (𝟙_ D) f.1 f'.1 m) g.1
    rw [h]
    change (monoidalModel V k γ).eval (𝟙_ D) f.1 f'.1 m ▷ rightWord V g.1 (𝟙_ D) ≫
        (wordIso V (rightWord V f'.1 (𝟙_ D)) g.1).hom ≫
          eqToHom (rightWord_append V g.1 f'.1 (𝟙_ D)).symm =
      ((wordIso V (rightWord V f.1 (𝟙_ D)) g.1).hom ≫
        eqToHom (rightWord_append V g.1 f.1 (𝟙_ D)).symm) ≫ _
    rw [← Category.assoc, h']
    simp
  μIso_hom_natural_right {g h} f η := by
    obtain ⟨m, hm, rfl⟩ := exists_cell η
    have hm' : m ∈ cells k act reg dom cod (wordAct act f.1 a.as) g.1 h.1 := by
      rw [f.2]
      exact hm
    have e : (evalFunctor hγ a).map (f ◁ cell g h m hm) =
        eqToHom (rightWord_append V g.1 f.1 (𝟙_ D)) ≫
          (monoidalModel V k γ).eval (rightWord V f.1 (𝟙_ D)) g.1 h.1 m ≫
            eqToHom (rightWord_append V h.1 f.1 (𝟙_ D)).symm := by
      change (monoidalModel V k γ).eval (𝟙_ D) (g.1 ++ f.1) (h.1 ++ f.1) (whisk k [] f.1 m) = _
      rw [(monoidalModel V k γ).eval_of_eq (𝟙_ D) (show [] ++ g.1 ++ f.1 = g.1 ++ f.1 from rfl)
        (show [] ++ h.1 ++ f.1 = h.1 ++ f.1 from rfl),
        (monoidalModel V k γ).eval_whisk (𝟙_ D) [] f.1 hm']
      simp
      rfl
    have h' := wordIso_eval V γ (rightWord V f.1 (𝟙_ D)) hm
    rw [e]
    change rightWord V f.1 (𝟙_ D) ◁ (monoidalModel V k γ).eval (𝟙_ D) g.1 h.1 m ≫
        (wordIso V (rightWord V f.1 (𝟙_ D)) h.1).hom ≫
          eqToHom (rightWord_append V h.1 f.1 (𝟙_ D)).symm =
      ((wordIso V (rightWord V f.1 (𝟙_ D)) g.1).hom ≫
        eqToHom (rightWord_append V g.1 f.1 (𝟙_ D)).symm) ≫ _
    rw [← Category.assoc, ← h']
    simp
  associativity f g h := by
    have hα : (evalFunctor hγ a).map (α_ f g h).hom = eqToHom (congrArg (rightWord V · (𝟙_ D))
        (List.append_assoc h.1 g.1 f.1).symm) :=
      eqToHom_map (evalFunctor hγ a) (comp_assoc' f g h)
    have h₀ := (conj_eqToHom_iff_heq _ _
      (congrArg (rightWord V f.1 (𝟙_ D) ⊗ ·) (rightWord_append V h.1 g.1 (𝟙_ D)))
      (rightWord_append V h.1 g.1 (rightWord V f.1 (𝟙_ D)))).2
      (wordIso_append V γ (rightWord V f.1 (𝟙_ D)) h.1 g.1 (k := k))
    have h₁ := wordIso_wordStrength V (rightWord V f.1 (𝟙_ D)) (rightWord V g.1 (𝟙_ D)) h.1
    have h₂ := wordIso_natural V γ (k := k) (wordIso V (rightWord V f.1 (𝟙_ D)) g.1).hom h.1
    rw [hα]
    change ((wordIso V (rightWord V f.1 (𝟙_ D)) g.1).hom ≫
          eqToHom (rightWord_append V g.1 f.1 (𝟙_ D)).symm) ▷ rightWord V h.1 (𝟙_ D) ≫
        ((wordIso V (rightWord V (g.1 ++ f.1) (𝟙_ D)) h.1).hom ≫
          eqToHom (rightWord_append V h.1 (g.1 ++ f.1) (𝟙_ D)).symm) ≫ _ =
      (α_ (rightWord V f.1 (𝟙_ D)) (rightWord V g.1 (𝟙_ D)) (rightWord V h.1 (𝟙_ D))).hom ≫
        rightWord V f.1 (𝟙_ D) ◁ ((wordIso V (rightWord V g.1 (𝟙_ D)) h.1).hom ≫
          eqToHom (rightWord_append V h.1 g.1 (𝟙_ D)).symm) ≫
        (wordIso V (rightWord V f.1 (𝟙_ D)) (h.1 ++ g.1)).hom ≫
          eqToHom (rightWord_append V (h.1 ++ g.1) f.1 (𝟙_ D)).symm
    have h₃ := wordIso_eqToHom V (rightWord_append V g.1 f.1 (𝟙_ D)).symm h.1
    rw [h₀, comp_whiskerRight, Category.assoc, Category.assoc, ← Category.assoc (eqToHom _ ▷ _), h₃]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_eqToHom,
      eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc ((wordIso V (rightWord V f.1 (𝟙_ D)) g.1).hom ▷ _), h₂,
      ← Category.assoc (rightWord V f.1 (𝟙_ D) ◁ _), h₁, Category.assoc, Category.assoc,
      Iso.hom_inv_id_assoc]
  left_unitality f := by
    have hl : (evalFunctor hγ a).map (λ_ f).hom = eqToHom (congrArg (rightWord V · (𝟙_ D))
        (List.append_nil f.1)) :=
      eqToHom_map (evalFunctor hγ a) (id_comp' f)
    rw [hl]
    change (λ_ (rightWord V f.1 (𝟙_ D))).hom =
      𝟙 (𝟙_ D) ▷ rightWord V f.1 (𝟙_ D) ≫ ((wordIso V (𝟙_ D) f.1).hom ≫
        eqToHom (rightWord_append V f.1 [] (𝟙_ D)).symm) ≫ _
    rw [wordIso_unit]
    simp
  right_unitality f := by
    have hr : (evalFunctor hγ a).map (ρ_ f).hom = 𝟙 _ :=
      eqToHom_map (evalFunctor hγ a) (comp_id' f)
    rw [hr]
    change (ρ_ (rightWord V f.1 (𝟙_ D))).hom =
      rightWord V f.1 (𝟙_ D) ◁ 𝟙 (𝟙_ D) ≫ ((ρ_ (rightWord V f.1 (𝟙_ D))).hom ≫
        eqToHom rfl) ≫ _
    simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp, eqToHom_refl, Category.comp_id]
    exact (Category.comp_id _).symm

end PresentedBicategory
