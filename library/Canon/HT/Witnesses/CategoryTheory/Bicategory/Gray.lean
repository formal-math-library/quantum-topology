import Canon.CategoryTheory.Bicategory.Gray
import Canon.CategoryTheory.Bicategory.Gray.Sanity
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
import Mathlib.Data.Fintype.Basic

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace HT.Witnesses.CategoryTheory.Bicategory.Gray

open _root_.CategoryTheory.Bicategory.GraySanity (Arrow2)

/-- A point `(i, j)` of the square `Fin 2 × Fin 2`. -/
structure Sq : Type where
  /-- The first (horizontal) coordinate. -/
  i : Fin 2
  /-- The second (vertical) coordinate. -/
  j : Fin 2

/-- The composite of a path `p ⟶ q` and a path `q ⟶ r` passes through the corner
`(0, 1)`, i.e. it moves first vertically and then horizontally. -/
def corner (p q r : Sq) : Bool := decide (p.j < q.j ∧ q.i < r.i)

/-- A 1-cell of the lax square, a monotone lattice path from `p` to `q`; `vh` records the
path ⸢vertical first⸣ from `(0, 0)` to `(1, 1)`. -/
@[ext]
structure SqHom (p q : Sq) : Type where
  /-- Whether the path moves vertically first (only possible from `(0, 0)` to `(1, 1)`). -/
  vh : Bool
  le_i : p.i ≤ q.i
  le_j : p.j ≤ q.j
  spec : vh = true → p.i = 0 ∧ p.j = 0 ∧ q.i = 1 ∧ q.j = 1

/-- 2-cells of the lax square, preordered by reverse comparison of the `vh` component:
`f ≤ g` iff `g.vh ≤ f.vh`. -/
instance (p q : Sq) : Preorder (SqHom p q) where
  le f g := g.vh ≤ f.vh
  le_refl _ := le_refl _
  le_trans _ _ _ h₁ h₂ := le_trans h₂ h₁

/-- The identity path. -/
def SqHom.id (p : Sq) : SqHom p p := ⟨false, le_rfl, le_rfl, by simp⟩

/-- The composite path. -/
def SqHom.comp {p q r : Sq} (f : SqHom p q) (g : SqHom q r) : SqHom p r where
  vh := f.vh || g.vh || corner p q r
  le_i := le_trans f.le_i g.le_i
  le_j := le_trans f.le_j g.le_j
  spec := by
    have h1 := f.le_i; have h2 := g.le_i; have h3 := f.le_j; have h4 := g.le_j
    have s1 := f.spec; have s2 := g.spec
    intro h
    simp only [corner, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | h
    · obtain ⟨a, b, c, d⟩ := s1 h; omega
    · obtain ⟨a, b, c, d⟩ := s2 h; omega
    · omega

lemma SqHom.id_comp {p q : Sq} (f : SqHom p q) : (SqHom.id p).comp f = f := by
  ext
  simp [SqHom.comp, SqHom.id, corner]

lemma SqHom.comp_id {p q : Sq} (f : SqHom p q) : f.comp (SqHom.id q) = f := by
  ext
  simp [SqHom.comp, SqHom.id, corner]

lemma SqHom.comp_assoc {p q r s : Sq} (f : SqHom p q) (g : SqHom q r) (h : SqHom r s) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  ext
  obtain ⟨a, h1, h2, s1⟩ := f
  obtain ⟨b, h3, h4, s2⟩ := g
  obtain ⟨c, h5, h6, s3⟩ := h
  obtain ⟨pi, pj⟩ := p
  obtain ⟨qi, qj⟩ := q
  obtain ⟨ri, rj⟩ := r
  obtain ⟨si, sj⟩ := s
  simp only [SqHom.comp, corner]
  dsimp only at h1 h2 h3 h4 h5 h6 s1 s2 s3
  cases a <;> cases b <;> cases c <;> simp at s1 s2 s3 ⊢
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

lemma SqHom.comp_mono_right {p q r : Sq} (f : SqHom p q) {g h : SqHom q r} (η : g ≤ h) :
    f.comp g ≤ f.comp h := by
  change (f.comp h).vh ≤ (f.comp g).vh
  have η' : h.vh ≤ g.vh := η
  simp only [SqHom.comp]
  revert η'
  cases f.vh <;> cases g.vh <;> cases h.vh <;> cases corner p q r <;> decide

lemma SqHom.comp_mono_left {p q r : Sq} {f f' : SqHom p q} (η : f ≤ f') (g : SqHom q r) :
    f.comp g ≤ f'.comp g := by
  change (f'.comp g).vh ≤ (f.comp g).vh
  have η' : f'.vh ≤ f.vh := η
  simp only [SqHom.comp]
  revert η'
  cases f.vh <;> cases f'.vh <;> cases g.vh <;> cases corner p q r <;> decide

/-- The lax square `[1] ⊠ [1]` as a 2-category: lattice paths, ordered by the interchanger. -/
instance : Bicategory.{0, 0} Sq where
  Hom p q := SqHom p q
  id p := SqHom.id p
  comp f g := SqHom.comp f g
  homCategory p q := Preorder.smallCategory (SqHom p q)
  whiskerLeft f _ _ η := homOfLE (SqHom.comp_mono_right f (leOfHom η))
  whiskerRight η h := homOfLE (SqHom.comp_mono_left (leOfHom η) h)
  associator f g h := eqToIso (SqHom.comp_assoc f g h)
  leftUnitor f := eqToIso (SqHom.id_comp f)
  rightUnitor f := eqToIso (SqHom.comp_id f)
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  whiskerLeft_comp _ _ _ _ _ _ := Subsingleton.elim _ _
  id_whiskerLeft _ := Subsingleton.elim _ _
  comp_whiskerLeft _ _ _ _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  comp_whiskerRight _ _ _ := Subsingleton.elim _ _
  whiskerRight_id _ := Subsingleton.elim _ _
  whiskerRight_comp _ _ _ := Subsingleton.elim _ _
  whisker_assoc _ _ _ _ _ := Subsingleton.elim _ _
  whisker_exchange _ _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- The lax square is a strict 2-category. -/
instance : Bicategory.Strict Sq where
  id_comp := SqHom.id_comp
  comp_id := SqHom.comp_id
  assoc := SqHom.comp_assoc
  leftUnitor_eqToIso _ := rfl
  rightUnitor_eqToIso _ := rfl
  associator_eqToIso _ _ _ := rfl

/-- Any two 1-cells of `[1] × [1]` with the same ends agree. -/
lemma hom_eq {x y : Arrow2 × Arrow2} (f g : x ⟶ y) : f = g :=
  Prod.ext (Discrete.ext (Subsingleton.elim _ _)) (Discrete.ext (Subsingleton.elim _ _))

/-- A 2-cell of the lax square into a path that moves horizontally first. -/
def toHV {p q : Sq} {s t : SqHom p q} (ht : t.vh = false) : s ⟶ t :=
  homOfLE (show t.vh ≤ s.vh by simp [ht])

/-- A non-identity 2-cell of the lax square goes from ⸢vertical first⸣ to "horizontal
first". -/
lemma vh_of_ne {p q : Sq} {s t : SqHom p q} (η : s ⟶ t) (h : s.vh ≠ t.vh) :
    s.vh = true ∧ t.vh = false := by
  have η' : t.vh ≤ s.vh := leOfHom η
  revert η' h
  cases s.vh <;> cases t.vh <;> decide

/-- The universal lax cubical functor `[1] × [1] ⥤ᴸ [1] ⊠ [1]`: a 1-cell `(f, g)` goes to the path
that moves horizontally first. -/
def univ : Arrow2 × Arrow2 ⥤ᴸ Sq where
  obj x := ⟨x.1.as, x.2.as⟩
  map f := (⟨false, leOfHom f.1.as, leOfHom f.2.as, by simp⟩ : SqHom _ _)
  map₂ _ := 𝟙 _
  mapId _ := toHV rfl
  mapComp _ _ := toHV rfl
  map₂_id _ := Subsingleton.elim _ _
  map₂_comp _ _ := Subsingleton.elim _ _
  mapComp_naturality_left _ _ := Subsingleton.elim _ _
  mapComp_naturality_right := by intros; exact Subsingleton.elim _ _
  map₂_associator _ _ _ := Subsingleton.elim _ _
  map₂_leftUnitor _ := Subsingleton.elim _ _
  map₂_rightUnitor _ := Subsingleton.elim _ _

@[simp]
lemma univ_obj (x : Arrow2 × Arrow2) : univ.obj x = ⟨x.1.as, x.2.as⟩ := rfl

/-- The universal functor is lax cubical. -/
theorem univ_isCubical : univ.IsCubical := by
  refine ⟨fun x => ⟨SqHom.ext rfl, Subsingleton.elim _ _⟩,
    fun {a a' b b' b''} f g₁ g₂ => ⟨SqHom.ext ?_, Subsingleton.elim _ _⟩,
    fun {a a' a'' b b'} f₁ f₂ g => ⟨SqHom.ext ?_, Subsingleton.elim _ _⟩⟩
  · change (SqHom.comp _ _).vh = false
    simp [SqHom.comp, corner, univ]
  · change (SqHom.comp _ _).vh = false
    simp [SqHom.comp, corner, univ]

section lift

variable {D : Type} [Bicategory.{0, 0} D] [Bicategory.Strict D] (F : Arrow2 × Arrow2 ⥤ᴸ D)

/-- The point `(i, j)` of `[1] × [1]`. -/
abbrev pt (p : Sq) : Arrow2 × Arrow2 := (⟨p.i⟩, ⟨p.j⟩)

/-- The unique 1-cell `pt p ⟶ pt q` of `[1] × [1]`. -/
def dg (p q : Sq) (hi : p.i ≤ q.i) (hj : p.j ≤ q.j) : pt p ⟶ pt q :=
  (homOfLE hi).toLoc ×ₘ (homOfLE hj).toLoc

/-- The image under `F` of the path from `p` to `q` moving horizontally first. -/
def hvMap (p q : Sq) (hi : p.i ≤ q.i) (hj : p.j ≤ q.j) : F.obj (pt p) ⟶ F.obj (pt q) :=
  F.map (dg p q hi hj)

/-- The image under `F` of the path from `p` to `q` moving vertically first, through the
corner `(p.i, q.j)`. -/
def vhMap (p q : Sq) (hi : p.i ≤ q.i) (hj : p.j ≤ q.j) : F.obj (pt p) ⟶ F.obj (pt q) :=
  F.map (dg p ⟨p.i, q.j⟩ le_rfl hj) ≫ F.map (dg ⟨p.i, q.j⟩ q hi le_rfl)

/-- `F`'s interchanger, from the vertical-first to the horizontal-first image. -/
def ic (p q : Sq) (hi : p.i ≤ q.i) (hj : p.j ≤ q.j) : vhMap F p q hi hj ⟶ hvMap F p q hi hj :=
  F.mapComp _ _ ≫ eqToHom (congrArg F.map (hom_eq _ _))

/-- The lift on 1-cells. -/
def liftMap {p q : Sq} (s : SqHom p q) : F.obj (pt p) ⟶ F.obj (pt q) :=
  cond s.vh (vhMap F p q s.le_i s.le_j) (hvMap F p q s.le_i s.le_j)

omit [Bicategory.Strict D] in
lemma liftMap_of_true {p q : Sq} (s : SqHom p q) (h : s.vh = true) :
    liftMap F s = vhMap F p q s.le_i s.le_j := by
  simp [liftMap, h]

omit [Bicategory.Strict D] in
lemma liftMap_of_false {p q : Sq} (s : SqHom p q) (h : s.vh = false) :
    liftMap F s = hvMap F p q s.le_i s.le_j := by
  simp [liftMap, h]

/-- The lift on 2-cells; the interchanger goes to `F`'s interchanger. -/
def liftMap₂ {p q : Sq} {s t : SqHom p q} (η : s ⟶ t) : liftMap F s ⟶ liftMap F t :=
  if h : s.vh = t.vh then eqToHom (congrArg (liftMap F) (SqHom.ext h))
  else eqToHom (liftMap_of_true F s (vh_of_ne η h).1) ≫ ic F p q s.le_i s.le_j ≫
    eqToHom (liftMap_of_false F t (vh_of_ne η h).2).symm

omit [Bicategory.Strict D] in
lemma liftMap₂_of_ne {p q : Sq} {s t : SqHom p q} (η : s ⟶ t) (h : s.vh ≠ t.vh) :
    liftMap₂ F η = eqToHom (liftMap_of_true F s (vh_of_ne η h).1) ≫ ic F p q s.le_i s.le_j ≫
      eqToHom (liftMap_of_false F t (vh_of_ne η h).2).symm := by
  simp [liftMap₂, h]

omit [Bicategory.Strict D] in
@[simp]
lemma liftMap₂_self {p q : Sq} {s : SqHom p q} (η : s ⟶ s) : liftMap₂ F η = 𝟙 _ := by
  simp [liftMap₂]

variable {F} (hF : F.IsCubical)
include hF

omit [Bicategory.Strict D] in
lemma map_eq_id (x : Arrow2 × Arrow2) (f : x ⟶ x) : F.map f = 𝟙 _ := by
  obtain ⟨e, -⟩ := hF.1 x
  rw [hom_eq f (𝟙 x)]
  exact e.symm

omit [Bicategory.Strict D] in
lemma mapComp_left {a a' b b' b'' : Arrow2} (f : (a, b) ⟶ (a', b'))
    (g : (a', b') ⟶ (a', b'')) : ∃ e, F.mapComp f g = eqToHom e := by
  have := hF.2.1 f.1 f.2 g.2
  rwa [hom_eq (𝟙 a' ×ₘ g.2) g] at this

omit [Bicategory.Strict D] in
lemma mapComp_right {a a' a'' b b' : Arrow2} (f : (a, b) ⟶ (a', b))
    (g : (a', b) ⟶ (a'', b')) : ∃ e, F.mapComp f g = eqToHom e := by
  have := hF.2.2 f.1 g.1 g.2
  rwa [hom_eq (f.1 ×ₘ 𝟙 b) f] at this

omit [Bicategory.Strict D] in
lemma hv_self (p : Sq) (hi : p.i ≤ p.i) (hj : p.j ≤ p.j) : hvMap F p p hi hj = 𝟙 _ :=
  map_eq_id hF _ _

omit [Bicategory.Strict D] in
lemma hv_comp (p q r : Sq) (hi : p.i ≤ q.i) (hj : p.j ≤ q.j) (hi' : q.i ≤ r.i)
    (hj' : q.j ≤ r.j) (hc : ¬ (p.j < q.j ∧ q.i < r.i)) :
    hvMap F p q hi hj ≫ hvMap F q r hi' hj' = hvMap F p r (hi.trans hi') (hj.trans hj') := by
  unfold hvMap
  rw [hom_eq (dg p r _ _) (dg p q hi hj ≫ dg q r hi' hj')]
  obtain ⟨pi, pj⟩ := p
  obtain ⟨qi, qj⟩ := q
  obtain ⟨ri, rj⟩ := r
  dsimp only at hi hj hi' hj' hc
  by_cases h : pj = qj
  · subst h
    obtain ⟨e, -⟩ := mapComp_right hF (dg ⟨pi, pj⟩ ⟨qi, pj⟩ hi hj) (dg _ ⟨ri, rj⟩ hi' hj')
    exact e
  · have h' : qi = ri := by omega
    subst h'
    obtain ⟨e, -⟩ := mapComp_left hF (dg ⟨pi, pj⟩ ⟨qi, qj⟩ hi hj) (dg _ ⟨qi, rj⟩ hi' hj')
    exact e

omit [Bicategory.Strict D] hF in
lemma hv_comp_corner (p q r : Sq) (hi : p.i ≤ q.i) (hj : p.j ≤ q.j) (hi' : q.i ≤ r.i)
    (hj' : q.j ≤ r.j) (hc : p.j < q.j ∧ q.i < r.i) :
    hvMap F p q hi hj ≫ hvMap F q r hi' hj' = vhMap F p r (hi.trans hi') (hj.trans hj') := by
  obtain ⟨pi, pj⟩ := p
  obtain ⟨qi, qj⟩ := q
  obtain ⟨ri, rj⟩ := r
  dsimp only at hi hj hi' hj' hc
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ :
      pi = 0 ∧ pj = 0 ∧ qi = 0 ∧ qj = 1 ∧ ri = 1 ∧ rj = 1 := by omega
  rfl

lemma liftMap_comp {p q r : Sq} (s : SqHom p q) (t : SqHom q r) :
    liftMap F (s.comp t) = liftMap F s ≫ liftMap F t := by
  obtain ⟨a, hi, hj, sa⟩ := s
  obtain ⟨b, hi', hj', sb⟩ := t
  cases a <;> cases b
  · by_cases hc : p.j < q.j ∧ q.i < r.i
    · have h : corner p q r = true := by simp [corner, hc]
      simp only [liftMap, SqHom.comp, Bool.false_or, h, cond_true, cond_false]
      exact (hv_comp_corner p q r hi hj hi' hj' hc).symm
    · have h : corner p q r = false := by simpa [corner] using hc
      simp only [liftMap, SqHom.comp, Bool.false_or, h, cond_false]
      exact (hv_comp hF p q r hi hj hi' hj' hc).symm
  · obtain ⟨h1, h2, h3, h4⟩ := sb rfl
    obtain ⟨pi, pj⟩ := p
    obtain ⟨qi, qj⟩ := q
    obtain ⟨ri, rj⟩ := r
    dsimp only at hi hj h1 h2 h3 h4
    obtain ⟨rfl, rfl⟩ : pi = qi ∧ pj = qj := by omega
    simp only [liftMap, SqHom.comp, Bool.false_or, Bool.true_or, cond_true, cond_false]
    rw [hv_self hF, Strict.id_comp]
  · obtain ⟨h1, h2, h3, h4⟩ := sa rfl
    obtain ⟨pi, pj⟩ := p
    obtain ⟨qi, qj⟩ := q
    obtain ⟨ri, rj⟩ := r
    dsimp only at hi' hj' h1 h2 h3 h4
    obtain ⟨rfl, rfl⟩ : ri = qi ∧ rj = qj := by omega
    simp only [liftMap, SqHom.comp, Bool.true_or, cond_true, cond_false]
    rw [hv_self hF, Strict.comp_id]
  · have := (sa rfl).2.2.1
    have := (sb rfl).1
    omega

omit [Bicategory.Strict D] hF in
lemma liftMap₂_comp {p q : Sq} {s t u : SqHom p q} (η : s ⟶ t) (θ : t ⟶ u) :
    liftMap₂ F (η ≫ θ) = liftMap₂ F η ≫ liftMap₂ F θ := by
  by_cases h : s.vh = t.vh
  · obtain rfl : s = t := SqHom.ext h
    rw [Subsingleton.elim η (𝟙 s)]
    simp
  · have h' : t.vh = u.vh := by
      have := (vh_of_ne η h).2
      have hθ : u.vh ≤ t.vh := leOfHom θ
      revert hθ this
      cases t.vh <;> cases u.vh <;> decide
    obtain rfl : t = u := SqHom.ext h'
    rw [Subsingleton.elim θ (𝟙 t)]
    simp

omit [Bicategory.{0, 0} D] [Bicategory.Strict D] F hF in
lemma whiskerLeft_of_eq_id {D : Type} [Bicategory.{0, 0} D] [Bicategory.Strict D] {a b : D}
    {w : a ⟶ a} (hw : w = 𝟙 a) {g g' : a ⟶ b} (X : g ⟶ g') :
    w ◁ X = eqToHom (by rw [hw, Strict.id_comp]) ≫ X ≫ eqToHom (by rw [hw, Strict.id_comp]) := by
  subst hw
  simp [id_whiskerLeft, Strict.leftUnitor_eqToIso]

omit [Bicategory.{0, 0} D] [Bicategory.Strict D] F hF in
lemma whiskerRight_of_eq_id {D : Type} [Bicategory.{0, 0} D] [Bicategory.Strict D] {a b : D}
    {w : b ⟶ b} (hw : w = 𝟙 b) {g g' : a ⟶ b} (X : g ⟶ g') :
    X ▷ w = eqToHom (by rw [hw, Strict.comp_id]) ≫ X ≫ eqToHom (by rw [hw, Strict.comp_id]) := by
  subst hw
  simp [whiskerRight_id, Strict.rightUnitor_eqToIso]

lemma liftMap₂_whiskerLeft {p q r : Sq} (s : SqHom p q) {t t' : SqHom q r} (η : t ⟶ t')
    (θ : s.comp t ⟶ s.comp t') :
    liftMap₂ F θ = eqToHom (liftMap_comp hF s t) ≫ liftMap F s ◁ liftMap₂ F η ≫
      eqToHom (liftMap_comp hF s t').symm := by
  by_cases h : t.vh = t'.vh
  · obtain rfl : t = t' := SqHom.ext h
    rw [Subsingleton.elim η (𝟙 t), Subsingleton.elim θ (𝟙 _)]
    simp
  · obtain ⟨ht, ht'⟩ := vh_of_ne η h
    obtain ⟨h1, h2, h3, h4⟩ := t.spec ht
    have hs : s.vh = false := by
      cases hs : s.vh
      · rfl
      · have := (s.spec hs).2.2.1
        omega
    have hl := s.le_i
    have hl' := s.le_j
    obtain ⟨pi, pj⟩ := p
    obtain ⟨qi, qj⟩ := q
    dsimp only at hl hl' h1 h2
    obtain ⟨rfl, rfl⟩ : pi = qi ∧ pj = qj := by omega
    have hsid : liftMap F s = 𝟙 _ := by
      rw [liftMap_of_false F s hs]
      exact hv_self hF _ _ _
    have hne : (s.comp t).vh ≠ (s.comp t').vh := by
      simp [SqHom.comp, hs, ht, ht', corner]
    rw [whiskerLeft_of_eq_id hsid, liftMap₂_of_ne F η h, liftMap₂_of_ne F θ hne]
    simp

lemma liftMap₂_whiskerRight {p q r : Sq} {s s' : SqHom p q} (η : s ⟶ s') (t : SqHom q r)
    (θ : s.comp t ⟶ s'.comp t) :
    liftMap₂ F θ = eqToHom (liftMap_comp hF s t) ≫ liftMap₂ F η ▷ liftMap F t ≫
      eqToHom (liftMap_comp hF s' t).symm := by
  by_cases h : s.vh = s'.vh
  · obtain rfl : s = s' := SqHom.ext h
    rw [Subsingleton.elim η (𝟙 s), Subsingleton.elim θ (𝟙 _)]
    simp
  · obtain ⟨hs, hs'⟩ := vh_of_ne η h
    obtain ⟨h1, h2, h3, h4⟩ := s.spec hs
    have ht : t.vh = false := by
      cases ht : t.vh
      · rfl
      · have := (t.spec ht).1
        omega
    have hl := t.le_i
    have hl' := t.le_j
    obtain ⟨qi, qj⟩ := q
    obtain ⟨ri, rj⟩ := r
    dsimp only at hl hl' h3 h4
    obtain ⟨rfl, rfl⟩ : ri = qi ∧ rj = qj := by omega
    have htid : liftMap F t = 𝟙 _ := by
      rw [liftMap_of_false F t ht]
      exact hv_self hF _ _ _
    have hne : (s.comp t).vh ≠ (s'.comp t).vh := by
      simp [SqHom.comp, hs, ht, hs', corner]
    rw [whiskerRight_of_eq_id htid, liftMap₂_of_ne F η h, liftMap₂_of_ne F θ hne]
    simp

/-- The strict 2-functor `[1] ⊠ [1] ⥤ D` induced by a lax cubical functor `F`: the path moving
vertically first goes to `F(1, g) ≫ F(f, 1)`, the interchanger to `F`'s interchanger. -/
def lift : StrictPseudofunctor Sq D :=
  StrictPseudofunctor.mk''
    { obj p := F.obj (pt p)
      map s := liftMap F s
      map₂ η := liftMap₂ F η
      map₂_id _ := liftMap₂_self F _
      map₂_comp η θ := liftMap₂_comp η θ
      map_id p := hv_self hF p _ _
      map_comp s t := liftMap_comp hF s t
      map₂_whisker_left s _ _ η := liftMap₂_whiskerLeft hF s η _
      map₂_whisker_right η t := liftMap₂_whiskerRight hF η t _ }

omit [Bicategory.Strict D] hF in
lemma liftMap₂_of_eq {p q : Sq} {s t : SqHom p q} (η : s ⟶ t) (h : s.vh = t.vh) :
    liftMap₂ F η = eqToHom (congrArg (liftMap F) (SqHom.ext h)) := by
  simp [liftMap₂, h]

end lift

/-- Extensionality for lax functors. -/
lemma laxFunctor_ext {B D : Type} [Bicategory.{0, 0} B] [Bicategory.{0, 0} D] {F G : B ⥤ᴸ D}
    (h₀ : F.obj = G.obj)
    (h₁ : ∀ {a b : B} (f : a ⟶ b), HEq (F.map f) (G.map f))
    (h₂ : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), HEq (F.map₂ η) (G.map₂ η))
    (h₃ : ∀ a : B, HEq (F.mapId a) (G.mapId a))
    (h₄ : ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c), HEq (F.mapComp f g) (G.mapComp f g)) :
    F = G := by
  rcases F with ⟨⟨⟨⟨obj, map⟩, map₂⟩, _, _⟩, mapId, mapComp, _, _, _, _, _⟩
  rcases G with ⟨⟨⟨⟨obj', map'⟩, map₂'⟩, _, _⟩, mapId', mapComp', _, _, _, _, _⟩
  dsimp only at h₀ h₁ h₂ h₃ h₄
  subst h₀
  obtain rfl : @map = @map' := by
    funext a b f
    exact eq_of_heq (h₁ f)
  obtain rfl : @map₂ = @map₂' := by
    funext a b f g η
    exact eq_of_heq (h₂ η)
  obtain rfl : mapId = mapId' := by
    funext a
    exact eq_of_heq (h₃ a)
  obtain rfl : @mapComp = @mapComp' := by
    funext a b c f g
    exact eq_of_heq (h₄ f g)
  rfl

lemma heq_of_id {D : Type} [Bicategory.{0, 0} D] {a b : D} {X Y : a ⟶ b} (h : X = Y) :
    HEq (𝟙 X) (𝟙 Y) := by
  subst h
  rfl

/-- Two `eqToHom`s with equal ends are heterogeneously equal. -/
lemma eqToHom_heq_eqToHom {C : Type*} [Category C] {X Y X' Y' : C} (p : X = Y) (q : X' = Y')
    (hX : X = X') (hY : Y = Y') : HEq (eqToHom p) (eqToHom q) := by
  subst p hX q
  rfl

section factor

variable {D : Type} [Bicategory.{0, 0} D] [Bicategory.Strict D] {F : Arrow2 × Arrow2 ⥤ᴸ D}
  (hF : F.IsCubical)

lemma comp_lift_map {x y : Arrow2 × Arrow2} (f : x ⟶ y) :
    (univ.comp (lift hF).toPseudofunctor.toLax).map f = F.map f :=
  congrArg F.map (hom_eq _ _)

lemma comp_lift_mapId (x : Arrow2 × Arrow2) :
    (univ.comp (lift hF).toPseudofunctor.toLax).mapId x =
      eqToHom (show 𝟙 (F.obj x) = liftMap F (𝟙 (univ.obj x)) from
        (hv_self hF (univ.obj x) le_rfl le_rfl).symm) ≫
        liftMap₂ F (univ.mapId x) :=
  rfl

lemma comp_lift_mapComp {x y z : Arrow2 × Arrow2} (f : x ⟶ y) (g : y ⟶ z) :
    (univ.comp (lift hF).toPseudofunctor.toLax).mapComp f g =
      eqToHom (liftMap_comp hF (univ.map f) (univ.map g)).symm ≫
        liftMap₂ F (univ.mapComp f g) :=
  rfl

/-- Gray's universal property, existence half: `univ ⋙ lift F = F`. -/
theorem univ_comp_lift : univ.comp (lift hF).toPseudofunctor.toLax = F := by
  refine laxFunctor_ext rfl (fun f => heq_of_eq (comp_lift_map hF f)) (fun {x y f g} η => ?_)
    (fun x => ?_) (fun {x y z} f g => ?_)
  · obtain rfl := hom_eq f g
    obtain rfl : η = 𝟙 f := Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    rw [(univ.comp (lift hF).toPseudofunctor.toLax).map₂_id, F.map₂_id]
    exact heq_of_id (comp_lift_map hF f)
  · obtain ⟨e, he⟩ := hF.1 x
    rw [he]
    refine HEq.trans (eqToHom_comp_heq (liftMap₂ F (univ.mapId x))
      (hv_self hF (univ.obj x) le_rfl le_rfl).symm) ?_
    refine HEq.trans (heq_of_eq (liftMap₂_of_eq (univ.mapId x) rfl)) ?_
    exact eqToHom_heq_eqToHom _ _ (hv_self hF _ _ _) (comp_lift_map hF _)
  · obtain ⟨⟨xi⟩, ⟨xj⟩⟩ := x
    obtain ⟨⟨yi⟩, ⟨yj⟩⟩ := y
    obtain ⟨⟨zi⟩, ⟨zj⟩⟩ := z
    have h1 : xi ≤ yi := leOfHom f.1.as
    have h2 : xj ≤ yj := leOfHom f.2.as
    have h3 : yi ≤ zi := leOfHom g.1.as
    have h4 : yj ≤ zj := leOfHom g.2.as
    obtain rfl := hom_eq f (dg ⟨xi, xj⟩ ⟨yi, yj⟩ h1 h2)
    obtain rfl := hom_eq g (dg ⟨yi, yj⟩ ⟨zi, zj⟩ h3 h4)
    refine HEq.trans (eqToHom_comp_heq (liftMap₂ F (univ.mapComp _ _))
      (liftMap_comp hF _ _).symm) ?_
    by_cases hc : xj < yj ∧ yi < zi
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ :
          xi = 0 ∧ xj = 0 ∧ yi = 0 ∧ yj = 1 ∧ zi = 1 ∧ zj = 1 := by omega
      rw [liftMap₂_of_ne F _ (by
        change (SqHom.comp _ _).vh ≠ _
        simp [SqHom.comp, univ, corner])]
      refine HEq.trans (eqToHom_comp_heq _ _) ?_
      refine HEq.trans (comp_eqToHom_heq _ _) ?_
      exact comp_eqToHom_heq _ _
    · have hv : (SqHom.comp (univ.map (dg ⟨xi, xj⟩ ⟨yi, yj⟩ h1 h2))
          (univ.map (dg ⟨yi, yj⟩ ⟨zi, zj⟩ h3 h4))).vh = false := by
        simp only [SqHom.comp, univ, corner, Bool.false_or]
        exact decide_eq_false hc
      rw [liftMap₂_of_eq _ hv]
      obtain ⟨e, he⟩ : ∃ e, F.mapComp (dg ⟨xi, xj⟩ ⟨yi, yj⟩ h1 h2)
          (dg ⟨yi, yj⟩ ⟨zi, zj⟩ h3 h4) = eqToHom e := by
        by_cases h : xj = yj
        · subst h
          exact mapComp_right hF _ _
        · obtain rfl : yi = zi := by omega
          exact mapComp_left hF _ _
      rw [he]
      refine eqToHom_heq_eqToHom _ _ ?_ (comp_lift_map hF _)
      exact (liftMap_comp hF _ _).trans
        (congrArg₂ (· ≫ ·) (comp_lift_map hF _) (comp_lift_map hF _))

end factor

/-- Extensionality for strict pseudofunctors. -/
lemma strictPseudofunctor_ext {B D : Type} [Bicategory.{0, 0} B] [Bicategory.{0, 0} D]
    {G H : StrictPseudofunctor B D} (h₀ : G.obj = H.obj)
    (h₁ : ∀ {a b : B} (f : a ⟶ b), HEq (G.map f) (H.map f))
    (h₂ : ∀ {a b : B} {f g : a ⟶ b} (η : f ⟶ g), HEq (G.map₂ η) (H.map₂ η)) : G = H := by
  rcases G with ⟨⟨⟨⟨⟨⟨obj, map⟩, map₂⟩, _, _⟩, mapId, mapComp, _, _, _, _, _⟩, _, hId⟩, _, hComp⟩
  rcases H with ⟨⟨⟨⟨⟨⟨obj', map'⟩, map₂'⟩, _, _⟩, mapId', mapComp', _, _, _, _, _⟩, _, hId'⟩, _,
    hComp'⟩
  dsimp only at h₀ h₁ h₂ hId hId' hComp hComp'
  subst h₀
  obtain rfl : @map = @map' := by
    funext a b f
    exact eq_of_heq (h₁ f)
  obtain rfl : @map₂ = @map₂' := by
    funext a b f g η
    exact eq_of_heq (h₂ η)
  obtain rfl : mapId = mapId' := by
    funext a
    rw [hId, hId']
  obtain rfl : @mapComp = @mapComp' := by
    funext a b c f g
    rw [hComp, hComp']
  rfl

section unique

variable {D : Type} [Bicategory.{0, 0} D] [Bicategory.Strict D] (G : StrictPseudofunctor Sq D)

omit [Bicategory.Strict D] in
lemma comp_strict_mapId (x : Arrow2 × Arrow2) :
    (univ.comp G.toPseudofunctor.toLax).mapId x =
      (G.mapId (univ.obj x)).inv ≫ G.map₂ (univ.mapId x) :=
  rfl

omit [Bicategory.Strict D] in
lemma comp_strict_mapComp {x y z : Arrow2 × Arrow2} (f : x ⟶ y) (g : y ⟶ z) :
    (univ.comp G.toPseudofunctor.toLax).mapComp f g =
      (G.mapComp (univ.map f) (univ.map g)).inv ≫ G.map₂ (univ.mapComp f g) :=
  rfl

omit [Bicategory.Strict D] in
lemma comp_strict_mapComp_eqToHom {x y z : Arrow2 × Arrow2} (f : x ⟶ y) (g : y ⟶ z)
    (e' : univ.map f ≫ univ.map g = univ.map (f ≫ g)) (he' : univ.mapComp f g = eqToHom e') :
    ∃ e, (univ.comp G.toPseudofunctor.toLax).mapComp f g = eqToHom e :=
  ⟨(G.map_comp _ _).symm.trans (congrArg G.map e'), by
    rw [comp_strict_mapComp, G.mapComp_eq_eqToIso, he', PrelaxFunctor.map₂_eqToHom,
      eqToIso.inv, eqToHom_trans]
    rfl⟩

omit [Bicategory.Strict D] in
/-- Restricting a strict 2-functor out of `[1] ⊠ [1]` along `univ` gives a lax cubical
functor. -/
theorem comp_isCubical : (univ.comp G.toPseudofunctor.toLax).IsCubical := by
  refine ⟨fun x => ?_, fun f g₁ g₂ => ?_, fun f₁ f₂ g => ?_⟩
  · obtain ⟨e', he'⟩ := univ_isCubical.1 x
    refine ⟨(G.map_id _).symm.trans (congrArg G.map e'), ?_⟩
    rw [comp_strict_mapId, G.mapId_eq_eqToIso, he', PrelaxFunctor.map₂_eqToHom, eqToIso.inv,
      eqToHom_trans]
    rfl
  · obtain ⟨e', he'⟩ := univ_isCubical.2.1 f g₁ g₂
    exact comp_strict_mapComp_eqToHom G _ _ e' he'
  · obtain ⟨e', he'⟩ := univ_isCubical.2.2 f₁ f₂ g
    exact comp_strict_mapComp_eqToHom G _ _ e' he'

omit [Bicategory.Strict D] in
lemma lift_map_eq {p q : Sq} (s : p ⟶ q) :
    G.map s = liftMap (univ.comp G.toPseudofunctor.toLax) s := by
  cases h : SqHom.vh s
  · refine (congrArg G.map (SqHom.ext h : s = univ.map (dg p q s.le_i s.le_j))).trans ?_
    exact (liftMap_of_false (univ.comp G.toPseudofunctor.toLax) s h).symm
  · obtain ⟨h1, h2, h3, h4⟩ := s.spec h
    obtain ⟨pi, pj⟩ := p
    obtain ⟨qi, qj⟩ := q
    dsimp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    refine (congrArg G.map (SqHom.ext (by simp [h, SqHom.comp, univ, corner]) :
      s = SqHom.comp (univ.map (dg ⟨0, 0⟩ ⟨0, 1⟩ le_rfl (by decide)))
        (univ.map (dg ⟨0, 1⟩ ⟨1, 1⟩ (by decide) le_rfl)))).trans ?_
    exact (G.map_comp _ _).trans (liftMap_of_true (univ.comp G.toPseudofunctor.toLax) s h).symm

/-- Every strict 2-functor out of `[1] ⊠ [1]` is the lift of its restriction along `univ`. -/
theorem eq_lift : G = lift (comp_isCubical G) := by
  refine strictPseudofunctor_ext rfl (fun s => heq_of_eq (lift_map_eq G s))
    (fun {p q s t} η => ?_)
  by_cases h : SqHom.vh s = SqHom.vh t
  · obtain rfl : s = t := SqHom.ext h
    obtain rfl : η = 𝟙 s := Subsingleton.elim _ _
    rw [G.map₂_id]
    refine HEq.trans (heq_of_id (lift_map_eq G s)) ?_
    exact HEq.symm (heq_of_eq ((lift (comp_isCubical G)).map₂_id s))
  · obtain ⟨hs, ht⟩ := vh_of_ne η h
    obtain ⟨h1, h2, h3, h4⟩ := s.spec hs
    obtain ⟨pi, pj⟩ := p
    obtain ⟨qi, qj⟩ := q
    dsimp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    obtain rfl : s = SqHom.comp (univ.map (dg ⟨0, 0⟩ ⟨0, 1⟩ le_rfl (by decide)))
        (univ.map (dg ⟨0, 1⟩ ⟨1, 1⟩ (by decide) le_rfl)) :=
      SqHom.ext (by simp [hs, SqHom.comp, univ, corner])
    obtain rfl : t = univ.map (dg ⟨0, 0⟩ ⟨0, 1⟩ le_rfl (by decide) ≫
        dg ⟨0, 1⟩ ⟨1, 1⟩ (by decide) le_rfl) :=
      SqHom.ext (by simp [ht, univ])
    obtain rfl : η = univ.mapComp _ _ := Subsingleton.elim _ _
    apply HEq.symm
    refine HEq.trans (heq_of_eq (liftMap₂_of_ne (univ.comp G.toPseudofunctor.toLax)
      (univ.mapComp (dg ⟨0, 0⟩ ⟨0, 1⟩ le_rfl (by decide)) (dg ⟨0, 1⟩ ⟨1, 1⟩ (by decide) le_rfl))
      h)) ?_
    refine HEq.trans (eqToHom_comp_heq _ _) ?_
    refine HEq.trans (comp_eqToHom_heq _ _) ?_
    refine HEq.trans (comp_eqToHom_heq _ _) ?_
    refine HEq.trans (heq_of_eq (comp_strict_mapComp G _ _)) ?_
    rw [G.mapComp_eq_eqToIso, eqToIso.inv]
    exact eqToHom_comp_heq _ _

lemma lift_congr {K K' : Arrow2 × Arrow2 ⥤ᴸ D} (hK : K.IsCubical) (hK' : K'.IsCubical)
    (h : K = K') : lift hK = lift hK' := by
  subst h
  rfl

end unique

/-- The lax square `[1] ⊠ [1]`: Gray's lax tensor product of the arrow `[1]` with itself, the
2-category with four objects whose hom-category from `(0, 0)` to `(1, 1)` is `[1]` (the two
composites and the non-invertible interchanger between them), together with the universal lax
cubical functor `[1] × [1] ⥤ᴸ [1] ⊠ [1]` and Gray's universal property, proved in full for lax
cubical functors into every strict 2-category.
See more: Gepner–Heine, An Oriented Street–Roberts Conjecture, §1.1, unnumbered (p. 2): the Gray
tensor product of two 1-categories is a 2-category.
Catalogue: ht-con-gray-tensor-product-2. -/
def laxSq : LaxGrayTensorProduct Arrow2 Arrow2 where
  carrier := Sq
  univ := univ
  univ_isCubical := univ_isCubical
  lift _ hF := lift hF
  univ_comp_lift _ hF := univ_comp_lift hF
  lift_unique G G' h := (eq_lift G).trans ((lift_congr _ _ h).trans (eq_lift G').symm)

/-- Sanity of the witness: in `[1] ⊠ [1]` the interchanger of the two generating arrows is not
invertible. -/
theorem laxSq_interchange_not_isIso :
    ¬ IsIso (laxSq.univ.interchange
      _root_.CategoryTheory.Bicategory.GraySanity.arr
      _root_.CategoryTheory.Bicategory.GraySanity.arr) :=
  _root_.CategoryTheory.Bicategory.GraySanity.laxGrayTensorProduct_arrow_interchange_not_isIso _

end HT.Witnesses.CategoryTheory.Bicategory.Gray
