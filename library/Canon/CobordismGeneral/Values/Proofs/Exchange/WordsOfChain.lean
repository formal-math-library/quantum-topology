import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Canon.CobordismGeneral.Values.Proofs.Exchange.Cuts
import Canon.CobordismGeneral.Values.Proofs.Exchange.Words

/-!
# Word systems from points over alternating chains

A point of the fibre over every chain of alternating words, natural in the chains, gives a word
system among the fibres over the edges: the cuts in two and three are the points over two and
three words, and an empty word is a degeneracy.

## Main definitions and results

* `CobordismGeneral.Exchange.WordEnd`: the category of alternating words.
* `CobordismGeneral.Exchange.WordPoints`, `WordPoints.wordSystem`
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace CobordismGeneral.Exchange

/-- The two ends of the alternating words, as the objects of a category. -/
structure WordEnd where
  /-- The end. -/
  val : Bool

/-- The alternating words, composed by concatenation. -/
instance : SmallCategory WordEnd where
  Hom a b := {n : ℕ // IsAlternating a.val b.val n}
  id a := ⟨0, IsAlternating.zero a.val⟩
  comp f g := ⟨f.1 + g.1, f.2.add g.2 rfl⟩
  id_comp _ := Subtype.ext (Nat.zero_add _)
  comp_id _ := Subtype.ext (Nat.add_zero _)
  assoc _ _ _ := Subtype.ext (Nat.add_assoc _ _ _)

/-- A word as an arrow. -/
abbrev wordArrow {a b : Bool} (n : ℕ) (h : IsAlternating a b n) :
    (⟨a⟩ : WordEnd) ⟶ ⟨b⟩ :=
  ⟨n, h⟩

/-- A chain of one word. -/
abbrev oneWord {a b : Bool} (n : ℕ) (h : IsAlternating a b n) : ComposableArrows WordEnd 1 :=
  ComposableArrows.mk₁ (wordArrow n h)

/-- A chain of two words. -/
abbrev twoWords {a b c : Bool} {m n : ℕ} (hm : IsAlternating a b m) (hn : IsAlternating b c n) :
    ComposableArrows WordEnd 2 :=
  ComposableArrows.mk₂ (wordArrow m hm) (wordArrow n hn)

/-- A chain of three words. -/
abbrev threeWords {a b c d : Bool} {m n l : ℕ} (hm : IsAlternating a b m)
    (hn : IsAlternating b c n) (hl : IsAlternating c d l) : ComposableArrows WordEnd 3 :=
  ComposableArrows.mk₃ (wordArrow m hm) (wordArrow n hn) (wordArrow l hl)

/-- Changing the names of the ends does not change the length of a word. -/
theorem length_eqToHom_comp {a a' b b' : WordEnd} (u : a = a') (f : a' ⟶ b') (v : b' = b) :
    (eqToHom u ≫ f ≫ eqToHom v).1 = f.1 := by
  subst u v
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- A chain of one word is known by its ends and length. -/
theorem eq_oneWord {p : ComposableArrows WordEnd 1} {a b : Bool} {n : ℕ}
    {h : IsAlternating a b n} (e₀ : p.obj 0 = ⟨a⟩) (e₁ : p.obj 1 = ⟨b⟩) (e : p.hom.1 = n) :
    p = oneWord n h :=
  ComposableArrows.ext₁ e₀ e₁
    (Subtype.ext (e.trans (length_eqToHom_comp e₀ (wordArrow n h) e₁.symm).symm))

/-- A chain of two words is known by its ends and lengths. -/
theorem eq_twoWords {p : ComposableArrows WordEnd 2} {a b c : Bool} {m n : ℕ}
    {hm : IsAlternating a b m} {hn : IsAlternating b c n} (e₀ : p.obj 0 = ⟨a⟩)
    (e₁ : p.obj 1 = ⟨b⟩) (e₂ : p.obj 2 = ⟨c⟩) (h₁ : (p.map' 0 1).1 = m)
    (h₂ : (p.map' 1 2).1 = n) : p = twoWords hm hn :=
  ComposableArrows.ext₂ e₀ e₁ e₂
    (Subtype.ext (h₁.trans (length_eqToHom_comp e₀ (wordArrow m hm) e₁.symm).symm))
    (Subtype.ext (h₂.trans (length_eqToHom_comp e₁ (wordArrow n hn) e₂.symm).symm))

variable {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{w}))}
  {mark : Bool → Objects W}

/-- The objects at the cuts of a chain of words. -/
abbrev wordShape (mark : Bool → Objects W) {k : ℕ} (p : ComposableArrows WordEnd k) :
    ChainShape (Objects W) :=
  ⟨k, fun v => mark (p.obj v).val⟩

/-- The map of a chain to a part of it. -/
abbrev wordRestrict (mark : Bool → Objects W) {k m : ℕ} (p : ComposableArrows WordEnd k)
    (θ : ⦋m⦌ ⟶ ⦋k⦌) : wordShape mark p ⟶ wordShape mark ((nerve WordEnd).map θ.op p) :=
  ⟨θ, fun _ => rfl⟩

/-- The image of a point along composable maps of shapes. -/
theorem mapPoint_map_comp {K : Type*} [Category K]
    {Y : K ⥤ SimplicialObject (SimplicialObject SSet.{w})} {a b c : K} (f : a ⟶ b) (g : b ⟶ c)
    (x : levelPoint (Y.obj a) 0) :
    mapPoint (Y.map (f ≫ g)) x = mapPoint (Y.map g) (mapPoint (Y.map f) x) := by
  rw [Y.map_comp]
  rfl

/-- Points of the fibres over all chains of words, natural in the chains. -/
structure WordPoints (W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{w})))
    (mark : Bool → Objects W) where
  /-- The point over a chain. -/
  point : ∀ {k : ℕ} (p : ComposableArrows WordEnd k),
    levelPoint ((chainFibre W).obj (wordShape mark p)) 0
  map_point : ∀ {k m : ℕ} (p : ComposableArrows WordEnd k) (θ : ⦋m⦌ ⟶ ⦋k⦌),
    mapPoint ((chainFibre W).map (wordRestrict mark p θ)) (point p) =
      point ((nerve WordEnd).map θ.op p)

namespace WordPoints

variable (T : WordPoints W mark) (hW : IsTripleSegal W)

/-- The image of the point over a chain, as an object. -/
def image {k : ℕ} (p : ComposableArrows WordEnd k) {c : ChainShape (Objects W)}
    (f : wordShape mark p ⟶ c) : ShapeBicat (isSegalFamily_chainFibre hW) c :=
  ⟨mapPoint ((chainFibre W).map f) (T.point p)⟩

/-- The images of the images are images. -/
theorem shapeMap_image {k : ℕ} (p : ComposableArrows WordEnd k) {c d : ChainShape (Objects W)}
    (f : wordShape mark p ⟶ c) (g : c ⟶ d) :
    (shapeMap (isSegalFamily_chainFibre hW) g).obj (T.image hW p f) = T.image hW p (f ≫ g) :=
  congrArg MarkedBicat.mk (mapPoint_map_comp f g _).symm

/-- The image of a part of a chain. -/
theorem image_eq {k m : ℕ} {p : ComposableArrows WordEnd k} {q : ComposableArrows WordEnd m}
    (θ : ⦋m⦌ ⟶ ⦋k⦌) (e : (nerve WordEnd).map θ.op p = q) {c : ChainShape (Objects W)}
    (f : wordShape mark p ⟶ c) (g : wordShape mark q ⟶ c)
    (h : ChainShape.Hom.index f = ChainShape.Hom.index g ≫ θ) :
    T.image hW p f = T.image hW q g := by
  subst e
  obtain rfl : f = wordRestrict mark p θ ≫ g := ChainShape.hom_ext h
  exact congrArg MarkedBicat.mk
    ((mapPoint_map_comp _ g _).trans (congrArg _ (T.map_point p θ)))

/-- A word read over the edge between its ends. -/
abbrev oneShape {a b : Bool} (n : ℕ) (h : IsAlternating a b n) :
    wordShape mark (oneWord n h) ⟶ edgeShape (mark a) (mark b) :=
  ⟨𝟙 _, fun v => match v with
    | (0 : Fin 2) => rfl
    | (1 : Fin 2) => rfl⟩

/-- Two words read over two edges. -/
abbrev twoShape {a b c : Bool} {m n : ℕ} (hm : IsAlternating a b m) (hn : IsAlternating b c n) :
    wordShape mark (twoWords hm hn) ⟶ (pairShape hW (mark a) (mark b) (mark c)).shape :=
  ⟨𝟙 _, fun v => match v with
    | (0 : Fin 3) => rfl
    | (1 : Fin 3) => rfl
    | (2 : Fin 3) => rfl⟩

/-- Three words read over three edges. -/
abbrev threeShape {a b c d : Bool} {m n l : ℕ} (hm : IsAlternating a b m)
    (hn : IsAlternating b c n) (hl : IsAlternating c d l) :
    wordShape mark (threeWords hm hn hl) ⟶
      (tripleShape hW (mark a) (mark b) (mark c) (mark d)).shape :=
  ⟨𝟙 _, fun v => match v with
    | (0 : Fin 4) => rfl
    | (1 : Fin 4) => rfl
    | (2 : Fin 4) => rfl
    | (3 : Fin 4) => rfl⟩

/-- The pair of two words. -/
def pairObj {a b c : Bool} {m n k : ℕ} (hm : IsAlternating a b m) (hn : IsAlternating b c n)
    (e : m + n = k) : CompObj (isSegalFamily_chainFibre hW)
      (pairShape hW (mark a) (mark b) (mark c)) (T.image hW _ (oneShape m hm))
      (T.image hW _ (oneShape n hn)) (T.image hW _ (oneShape k (hm.add hn e))) where
  pair := T.image hW _ (twoShape hW hm hn)
  fst_eq := (T.shapeMap_image hW _ _ _).trans
    (T.image_eq hW (SimplexCategory.subinterval (n := 2) 0 1 (by omega))
      (by exact eq_oneWord rfl rfl rfl) _ _
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  snd_eq := (T.shapeMap_image hW _ _ _).trans
    (T.image_eq hW (SimplexCategory.subinterval (n := 2) 1 1 le_rfl)
      (by exact eq_oneWord rfl rfl rfl) _ _
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  comp_eq := (T.shapeMap_image hW _ _ _).trans
    (T.image_eq hW (SimplexCategory.mkOfLe (n := 2) 0 2 (by decide))
      (by exact eq_oneWord rfl rfl e) _ _
      ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- The triple of three words. -/
def tripleObj {a b c d : Bool} {m n l i j k : ℕ} (hm : IsAlternating a b m)
    (hn : IsAlternating b c n) (hl : IsAlternating c d l) (e₁ : m + n = i) (e₂ : n + l = j)
    (e : i + l = k) (e' : m + j = k) :
    TripleObj (isSegalFamily_chainFibre hW) (tripleShape hW (mark a) (mark b) (mark c) (mark d))
      (T.pairObj hW hm hn e₁) (T.pairObj hW (hm.add hn e₁) hl e) (T.pairObj hW hn hl e₂)
      (T.pairObj hW hm (hn.add hl e₂) e') where
  triple := T.image hW _ (threeShape hW hm hn hl)
  left := (T.shapeMap_image hW _ _ _).trans
    (T.image_eq hW (SimplexCategory.δ (3 : Fin 4))
      (by exact eq_twoWords rfl rfl rfl rfl rfl) _ _
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  outerLeft := (T.shapeMap_image hW _ _ _).trans
    (T.image_eq hW (SimplexCategory.δ (1 : Fin 4))
      (by exact eq_twoWords rfl rfl rfl e₁ rfl) _ _
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  right := (T.shapeMap_image hW _ _ _).trans
    (T.image_eq hW (SimplexCategory.subinterval (n := 3) 1 2 le_rfl)
      (by exact eq_twoWords rfl rfl rfl rfl rfl) _ _
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  outerRight := (T.shapeMap_image hW _ _ _).trans
    (T.image_eq hW (SimplexCategory.δ (2 : Fin 4))
      (by exact eq_twoWords rfl rfl rfl rfl e₂) _ _
      ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- An empty word on the right is a degeneracy. -/
def unitRightObj {a b : Bool} {m m' : ℕ} (hm : IsAlternating a b m)
    (hm' : IsAlternating a b m') :
    CompObj.whiskRight (T.pairObj hW hm (IsAlternating.zero b) (Nat.add_zero m))
      (T.pairObj hW hm' (IsAlternating.zero b) (Nat.add_zero m')) ≅
        𝟭 (T.image hW _ (oneShape m hm) ⟶ T.image hW _ (oneShape m' hm')) := by
  have hp : ∀ (l : ℕ) (hl : IsAlternating a b l),
      (shapeMap (isSegalFamily_chainFibre hW) (rightUnitShape hW (mark a) (mark b))).obj
          (T.image hW _ (oneShape l hl)) =
        (T.pairObj hW hl (IsAlternating.zero b) (Nat.add_zero l)).pair := fun l hl =>
    (T.shapeMap_image hW _ _ _).trans
      (T.image_eq hW (SimplexCategory.σ (1 : Fin 2))
        (by exact eq_twoWords rfl rfl rfl rfl rfl) _ _
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  have hv : ∀ (l : ℕ) (hl : IsAlternating a b l),
      (shapeMap (isSegalFamily_chainFibre hW) (endShape (mark a) (mark b))).obj
          (T.image hW _ (oneShape l hl)) =
        T.image hW (ComposableArrows.mk₀ (⟨b⟩ : WordEnd))
          (⟨𝟙 _, fun v => match v with | (0 : Fin 1) => rfl⟩ :
            wordShape mark (ComposableArrows.mk₀ (⟨b⟩ : WordEnd)) ⟶ pointShape (mark b)) :=
    fun l hl => (T.shapeMap_image hW _ _ _).trans
      (T.image_eq hW (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
        (ComposableArrows.ext₀ rfl) _ _ ((Category.comp_id _).trans (Category.id_comp _).symm))
  refine CompObj.unitRightIso (isWeakEquivalence_lift_pointShape hW (mark b))
    (rightUnitShape_comp hW (mark a) (mark b)).1 (rightUnitShape_comp hW (mark a) (mark b)).2.1
    (rightUnitShape_comp hW (mark a) (mark b)).2.2 _ _ (hp m hm) (hp m' hm') (hv m hm)
    (hv m' hm') ?_
  exact (T.shapeMap_image hW _ _ _).trans
    (T.image_eq hW (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
      (by exact eq_oneWord rfl rfl rfl) _ _
      ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- An empty word on the left is a degeneracy. -/
def unitLeftObj {a b : Bool} {m m' : ℕ} (hm : IsAlternating a b m)
    (hm' : IsAlternating a b m') :
    CompObj.whiskLeft (T.pairObj hW (IsAlternating.zero a) hm (Nat.zero_add m))
      (T.pairObj hW (IsAlternating.zero a) hm' (Nat.zero_add m')) ≅
        𝟭 (T.image hW _ (oneShape m hm) ⟶ T.image hW _ (oneShape m' hm')) := by
  have hp : ∀ (l : ℕ) (hl : IsAlternating a b l),
      (shapeMap (isSegalFamily_chainFibre hW) (leftUnitShape hW (mark a) (mark b))).obj
          (T.image hW _ (oneShape l hl)) =
        (T.pairObj hW (IsAlternating.zero a) hl (Nat.zero_add l)).pair := fun l hl =>
    (T.shapeMap_image hW _ _ _).trans
      (T.image_eq hW (SimplexCategory.σ (0 : Fin 2))
        (by exact eq_twoWords rfl rfl rfl rfl rfl) _ _
      ((Category.comp_id _).trans (Category.id_comp _).symm))
  have hv : ∀ (l : ℕ) (hl : IsAlternating a b l),
      (shapeMap (isSegalFamily_chainFibre hW) (startShape (mark a) (mark b))).obj
          (T.image hW _ (oneShape l hl)) =
        T.image hW (ComposableArrows.mk₀ (⟨a⟩ : WordEnd))
          (⟨𝟙 _, fun v => match v with | (0 : Fin 1) => rfl⟩ :
            wordShape mark (ComposableArrows.mk₀ (⟨a⟩ : WordEnd)) ⟶ pointShape (mark a)) :=
    fun l hl => (T.shapeMap_image hW _ _ _).trans
      (T.image_eq hW (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
        (ComposableArrows.ext₀ rfl) _ _ ((Category.comp_id _).trans (Category.id_comp _).symm))
  refine CompObj.unitLeftIso (isWeakEquivalence_lift_pointShape hW (mark a))
    (leftUnitShape_comp hW (mark a) (mark b)).1 (leftUnitShape_comp hW (mark a) (mark b)).2.1
    (leftUnitShape_comp hW (mark a) (mark b)).2.2 _ _ (hp m hm) (hp m' hm') (hv m hm)
    (hv m' hm') ?_
  exact (T.shapeMap_image hW _ _ _).trans
    (T.image_eq hW (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
      (by exact eq_oneWord rfl rfl rfl) _ _
      ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- The word system of points over all chains of words. -/
def wordSystem : WordSystem (isSegalFamily_chainFibre hW)
    (fun a b => edgeShape (mark a) (mark b))
    (fun a b c => pairShape hW (mark a) (mark b) (mark c))
    (fun a b c d => tripleShape hW (mark a) (mark b) (mark c) (mark d)) where
  word n h := T.image hW _ (oneShape n h)
  pair := T.pairObj hW
  triple := T.tripleObj hW
  unitRight := T.unitRightObj hW
  unitLeft := T.unitLeftObj hW

end WordPoints

end CobordismGeneral.Exchange
