import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.ChainDiagrams
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.ChainsMap
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Simplex

/-!
# Chains of strings in a bicategory

Let the objects of a category be strings in a bicategory: 1-cells between given vertices, with
comparisons of composites and identities.  A chain of normal strings is a simplex of the Duskin
nerve of the bicategory of chains of 2-cells.

## Main definitions

* `ComparisonTheorems.TCPresentation.StringCore`: strings in a bicategory.
* `ComparisonTheorems.TCPresentation.StringCore.simplex`: the simplex of a chain of normal strings.
-/

universe u w v u₁ v' u'

noncomputable section

open CategoryTheory Bicategory Simplicial SSet Published2.DuskinNerve

namespace ComparisonTheorems.TCPresentation

variable {B : Type u₁} [Bicategory.{w, v} B]

/-- Functors from a category to the categories of 1-cells between given objects of a bicategory,
with comparisons of composites and identities: the objects of the category are strings in the
bicategory. -/
structure StringCore (S : Type u') [Category.{v'} S] {R : Type} [Preorder R] (V : R → B) where
  /-- The 1-cell of a string between two vertices. -/
  map {i j : R} (h : i ≤ j) : S ⥤ (V i ⟶ V j)
  /-- The comparison of identities. -/
  one (i : R) (x : S) : 𝟙 (V i) ≅ (map (le_refl i)).obj x
  /-- The comparison of composites. -/
  comp {i j l : R} (h : i ≤ j) (h' : j ≤ l) (x : S) :
    (map h).obj x ≫ (map h').obj x ≅ (map (h.trans h')).obj x
  one_naturality (i : R) {x y : S} (u : x ⟶ y) :
    (one i x).hom ≫ (map (le_refl i)).map u = (one i y).hom
  comp_naturality {i j l : R} (h : i ≤ j) (h' : j ≤ l) {x y : S} (u : x ⟶ y) :
    ((map h).map u ▷ (map h').obj x ≫ (map h).obj y ◁ (map h').map u) ≫ (comp h h' y).hom =
      (comp h h' x).hom ≫ (map (h.trans h')).map u
  one_comp {i j : R} (h : i ≤ j) (x : S) :
    (one i x).hom ▷ (map h).obj x ≫ (comp (le_refl i) h x).hom = (λ_ ((map h).obj x)).hom
  comp_one {i j : R} (h : i ≤ j) (x : S) :
    (map h).obj x ◁ (one j x).hom ≫ (comp h (le_refl j) x).hom = (ρ_ ((map h).obj x)).hom
  assoc {i j l p : R} (h₁ : i ≤ j) (h₂ : j ≤ l) (h₃ : l ≤ p) (x : S) :
    (comp h₁ h₂ x).hom ▷ (map h₃).obj x ≫ (comp (h₁.trans h₂) h₃ x).hom =
      (α_ _ _ _).hom ≫ (map h₁).obj x ◁ (comp h₂ h₃ x).hom ≫ (comp h₁ (h₂.trans h₃) x).hom

namespace StringCore

section

variable {S : Type u'} [Category.{v'} S] {R : Type} [Preorder R] {V : R → B} (T : StringCore S V)

/-- A string is *normal* if its 1-cells from each vertex to itself are identities, with identity
comparisons. -/
def IsNormal (x : S) : Prop :=
  ∀ i, ∃ h : 𝟙 (V i) = (T.map (le_refl i)).obj x, T.one i x = eqToIso h

/-- Morphisms of normal strings are identities on the 1-cells from a vertex to itself. -/
theorem map_refl_map {x y : S} (hx : T.IsNormal x) (hy : T.IsNormal y) (u : x ⟶ y) (i : R) :
    ∃ h : (T.map (le_refl i)).obj x = (T.map (le_refl i)).obj y,
      (T.map (le_refl i)).map u = eqToHom h := by
  obtain ⟨h, h'⟩ := hx i
  obtain ⟨e, e'⟩ := hy i
  have := T.one_naturality i u
  rw [h', e', eqToIso.hom, eqToIso.hom, eqToHom_comp_iff] at this
  exact ⟨h.symm.trans e, this.trans (eqToHom_trans _ _)⟩

end

variable {S : Type u'} [Category.{v'} S] {b : ℕ} {V : Fin (b + 1) → B} (T : StringCore S V)
  {l : SimplexCategory} (X : Fin (l.len + 1) ⥤ S) (hX : ∀ q, T.IsNormal (X.obj q))

/-- The data of the simplex of a chain of normal strings. -/
def simplexData : SimplexData b (Chains B l) where
  obj := V
  map h := X ⋙ T.map h
  comp h h' := NatIso.ofComponents (fun q => T.comp h h' (X.obj q))
    fun u => T.comp_naturality h h' (X.map u)
  map_refl i := CategoryTheory.Functor.ext (fun q => (hX q i).choose.symm) fun q r u => by
    obtain ⟨h, h'⟩ := T.map_refl_map (hX q) (hX r) (X.map u) i
    exact h'.trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm
  comp_refl_left {i j} h := NatTrans.ext (funext fun q => by
    obtain ⟨e, e'⟩ := hX q i
    have := T.one_comp h (X.obj q)
    rw [e', eqToIso.hom, eqToHom_whiskerRight, eqToHom_comp_iff] at this
    refine this.trans (congrArg (· ≫ _) ?_)
    symm
    apply Chains.eqToHom_app_chain)
  comp_refl_right {i j} h := NatTrans.ext (funext fun q => by
    obtain ⟨e, e'⟩ := hX q j
    have := T.comp_one h (X.obj q)
    rw [e', eqToIso.hom, whiskerLeft_eqToHom, eqToHom_comp_iff] at this
    refine this.trans (congrArg (· ≫ _) ?_)
    symm
    apply Chains.eqToHom_app_chain)
  assoc h₁ h₂ h₃ _ _ _ := NatTrans.ext (funext fun q => T.assoc h₁ h₂ h₃ (X.obj q))

/-- The simplex of a chain of normal strings. -/
def simplex : Diagram (Δ[b] : SSet.{u}) (Chains B l) :=
  (T.simplexData X hX).toDiagram

end StringCore

section Restriction

universe w₁ v₁ u₂

variable {B' : Type u₂} [Bicategory.{w₁, v₁} B']

/-- The restriction of a simplex of a row along maps of ordinals and a functor of bicategories. -/
def restrictSimplex (ρ : StrictlyUnitaryPseudofunctor B B') {b b' l l' : SimplexCategory}
    (g : b' ⟶ b) (c : l' ⟶ l) (X : Diagram (SSet.stdSimplex.{u}.obj b) (Chains B l)) :
    Diagram (SSet.stdSimplex.{u}.obj b') (Chains B' l') :=
  Chains.reindex c (mapDiagram (Chains.mapFunctor ρ l) (X.comap (SSet.stdSimplex.map g)))

namespace StringCore

universe v₂ u₃

variable {S : Type u'} [Category.{v'} S] {S' : Type u₃} [Category.{v₂} S']
  {ρ : StrictlyUnitaryPseudofunctor B B'}

/-- A functor between categories of strings is the restriction along a monotone map of the vertices
and a functor of bicategories. -/
structure IsRestriction {R R' : Type} [Preorder R] [Preorder R'] {V : R → B}
    (T : StringCore S V) (ρ : StrictlyUnitaryPseudofunctor B B') (g : R' →o R)
    (T' : StringCore S' fun i => ρ.obj (V (g i))) (r : S ⥤ S') : Prop where
  map_eq {i j : R'} (h : i ≤ j) : r ⋙ T'.map h = T.map (g.monotone h) ⋙ ρ.mapFunctor _ _
  comp_heq {i j l : R'} (h : i ≤ j) (h' : j ≤ l) (x : S) : T'.comp h h' (r.obj x) ≍
    (ρ.mapComp _ _).symm ≪≫ ρ.map₂Iso (T.comp (g.monotone h) (g.monotone h') x)

/-- The simplex of a restriction is the restriction of the simplex. -/
theorem simplex_restriction {b b' l l' : SimplexCategory} {V : Fin (b.len + 1) → B}
    {T : StringCore S V} {g : b' ⟶ b} {T' : StringCore S' fun i => ρ.obj (V (g.toOrderHom i))}
    {r : S ⥤ S'} (h : T.IsRestriction ρ g.toOrderHom T' r) (c : l' ⟶ l)
    (X : Fin (l.len + 1) ⥤ S) (hX : ∀ q, T.IsNormal (X.obj q))
    (hX' : ∀ q, T'.IsNormal ((c.toOrderHom.monotone.functor ⋙ X ⋙ r).obj q)) :
    simplex.{u} T' (c.toOrderHom.monotone.functor ⋙ X ⋙ r) hX' =
      restrictSimplex ρ g c (simplex.{u} T X hX) := by
  have hmap {s t : (SSet.stdSimplex.{u}.obj b') _⦋0⦌} (e : Edge s t) :
      (simplex.{u} T' (c.toOrderHom.monotone.functor ⋙ X ⋙ r) hX').map e =
        (restrictSimplex ρ g c (simplex.{u} T X hX)).map e :=
    congrArg (fun F => (c.toOrderHom.monotone.functor ⋙ X) ⋙ F) (h.map_eq (le_of_edge e))
  exact Diagram.ext_heq (fun _ => rfl) (fun e => heq_of_eq (hmap e)) fun {_ _ _ e f g'} t =>
    Chains.comp_heq_of_app rfl rfl rfl (heq_of_eq (hmap e)) (heq_of_eq (hmap f))
      (heq_of_eq (hmap g')) fun i => h.comp_heq (le_of_edge e) (le_of_edge f) _

end StringCore

end Restriction

end ComparisonTheorems.TCPresentation
