/-
Strings of 1-cells of a bicategory with chosen composites.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.Spine

/-!
# Strings of 1-cells with chosen composites

A filled string in a bicategory has a 1-cell for every pair of indices `i ≤ j`, with isomorphisms
that make them the composites of those of the consecutive indices: a pseudofunctor from `{0, …, r}`.
Every formal composite of the 1-cells of the consecutive indices is identified with the chosen one,
and so the composites over the intervals of a monotone map are the chosen ones, compatibly with
composition.

* `ComparisonTheorems.TCPresentation.FilledStr`: filled strings.
* `ComparisonTheorems.TCPresentation.FilledStr.composeIso`: formal composites are the chosen ones.
* `ComparisonTheorems.TCPresentation.FilledStr.coarsenIso`: composites over the intervals of a monotone
  map.
* `ComparisonTheorems.TCPresentation.FilledStr.coarsenComp_comp_coarsenIso`: compatibility.
-/

universe w v u

open CategoryTheory Bicategory FreeBicategory

noncomputable section

namespace ComparisonTheorems.TCPresentation

open Spine (node_le)

variable {E : Type u} [Bicategory.{w, v} E] {n m p : ℕ}

/-- Composing squares of 2-cells horizontally, before another 2-cell. -/
theorem hcomp_square_assoc {A B C : E} {f f' l l' : A ⟶ B} {g g' k k' : B ⟶ C} {φ : f ⟶ f'}
    {κ' : f' ⟶ l'} {κ : f ⟶ l} {φ' : l ⟶ l'} {ψ : g ⟶ g'} {μ' : g' ⟶ k'} {μ : g ⟶ k} {ψ' : k ⟶ k'}
    (e : φ ≫ κ' = κ ≫ φ') (e' : ψ ≫ μ' = μ ≫ ψ') {q : A ⟶ C} (c : l' ≫ k' ⟶ q) :
    (φ ▷ g ≫ f' ◁ ψ) ≫ κ' ▷ g' ≫ l' ◁ μ' ≫ c = (κ ▷ g ≫ l ◁ μ) ≫ φ' ▷ k ≫ l' ◁ ψ' ≫ c := by
  have h := hcomp_square e e'
  simp only [Category.assoc] at h ⊢
  rw [reassoc_of% h]

/-- A *filled string* of 1-cells along the objects `a 0, …, a n`: a 1-cell from `a i` to `a j` for
every `i ≤ j`, with isomorphisms for their composites and for the identities, a pseudofunctor from
`{0, …, n}`. -/
structure FilledStr (a : Fin (n + 1) → E) where
  /-- The 1-cells. -/
  arrow {i j : Fin (n + 1)} (h : i ≤ j) : a i ⟶ a j
  /-- Their composites. -/
  comp {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l) : arrow h ≫ arrow h' ≅ arrow (h.trans h')
  /-- The identities. -/
  unit (i : Fin (n + 1)) : 𝟙 (a i) ≅ arrow (le_refl i)
  comp_assoc {i j l q : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ q) :
    (comp h h').hom ▷ arrow h'' ≫ (comp (h.trans h') h'').hom =
      (α_ _ _ _).hom ≫ arrow h ◁ (comp h' h'').hom ≫ (comp h (h'.trans h'')).hom
  unit_comp {i j : Fin (n + 1)} (h : i ≤ j) :
    (unit i).hom ▷ arrow h ≫ (comp le_rfl h).hom = (λ_ (arrow h)).hom
  comp_unit {i j : Fin (n + 1)} (h : i ≤ j) :
    arrow h ◁ (unit j).hom ≫ (comp h le_rfl).hom = (ρ_ (arrow h)).hom

namespace FilledStr

variable {a : Fin (n + 1) → E} (T : FilledStr a)

/-- The 1-cells between consecutive indices. -/
def str : Str a :=
  fun _ => T.arrow Fin.castSucc_lt_succ.le

/-- The 1-cells between the indices of a monotone map. -/
def restrict (γ : Fin (m + 1) →o Fin (n + 1)) : FilledStr (a ∘ γ) where
  arrow h := T.arrow (γ.monotone h)
  comp h h' := T.comp (γ.monotone h) (γ.monotone h')
  unit i := T.unit (γ i)
  comp_assoc h h' h'' := T.comp_assoc (γ.monotone h) (γ.monotone h') (γ.monotone h'')
  unit_comp h := T.unit_comp (γ.monotone h)
  comp_unit h := T.comp_unit (γ.monotone h)

/-- The formal composites of the 1-cells between consecutive indices are the chosen 1-cells. -/
def composeIso : ∀ {i j : Chain n} (v : FreeBicategory.Hom i j),
    liftHom T.str.toPrefunctor v ≅ T.arrow (node_le v)
  | _, _, .of ⟨_, rfl, rfl⟩ => Iso.refl _
  | _, _, .id i => T.unit i
  | _, _, .comp v v' => whiskerRightIso (composeIso v) _ ≪≫ whiskerLeftIso _ (composeIso v') ≪≫
      T.comp (node_le v) (node_le v')

/-- The identification for a product of two formal composites is made of those of the factors. -/
theorem composeIso_mul {i j l : FreeBicategory (Chain n)} (v : i ⟶ j) (v' : j ⟶ l) :
    (T.composeIso (v ≫ v')).hom = (T.composeIso v).hom ▷ _ ≫
      T.arrow (node_le v) ◁ (T.composeIso v').hom ≫ (T.comp (node_le v) (node_le v')).hom :=
  rfl

/-- The identification of the formal composites with the chosen ones is natural in the formal
composite. -/
theorem map₂_composeIso {i j : FreeBicategory (Chain n)} {v v' : i ⟶ j} (η : v ⟶ v') :
    (FreeBicategory.lift T.str.toPrefunctor).map₂ η ≫ (T.composeIso v').hom =
      (T.composeIso v).hom := by
  rcases η with ⟨η'⟩
  clear η
  change liftHom₂ T.str.toPrefunctor η' ≫ (T.composeIso _).hom = (T.composeIso _).hom
  induction η' with
  | id => exact Category.id_comp _
  | vcomp η θ h h' => exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h').trans h)
  | @whisker_left a b c v g g' η h =>
    change liftHom _ v ◁ liftHom₂ _ η ≫ (T.composeIso (v ≫ g')).hom = (T.composeIso (v ≫ g)).hom
    rw [composeIso_mul, composeIso_mul, whisker_exchange_assoc, ← whiskerLeft_comp_assoc, h]
  | @whisker_right a b c g g' v η h =>
    change liftHom₂ _ η ▷ liftHom _ v ≫ (T.composeIso (g' ≫ v)).hom = (T.composeIso (g ≫ v)).hom
    rw [composeIso_mul, composeIso_mul, ← comp_whiskerRight_assoc, h]
  | associator f g h => exact associator_compare _ _ _ (T.comp_assoc _ _ _)
  | associator_inv f g h =>
    exact (Iso.inv_comp_eq _).2 (associator_compare _ _ _ (T.comp_assoc _ _ _)).symm
  | right_unitor f => exact rightUnitor_compare _ (T.comp_unit _)
  | right_unitor_inv f =>
    exact (Iso.inv_comp_eq _).2 (rightUnitor_compare _ (T.comp_unit _)).symm
  | left_unitor f => exact leftUnitor_compare _ (T.unit_comp _)
  | left_unitor_inv f => exact (Iso.inv_comp_eq _).2 (leftUnitor_compare _ (T.unit_comp _)).symm

/-- The identification of the formal composites with the chosen ones is natural in the filled
string. -/
theorem mapHom_composeIso {T T' : FilledStr a}
    (φ : ∀ {i j : Fin (n + 1)} (h : i ≤ j), T.arrow h ⟶ T'.arrow h)
    (hφ : ∀ {i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l),
      (T.comp h h').hom ≫ φ (h.trans h') = (φ h ▷ _ ≫ _ ◁ φ h') ≫ (T'.comp h h').hom)
    (hφ' : ∀ i, (T.unit i).hom ≫ φ (le_refl i) = (T'.unit i).hom) {i j : Chain n}
    (v : FreeBicategory.Hom i j) :
    Str.mapHom (x := T.str) (y := T'.str) (fun _ => φ _) v ≫ (T'.composeIso v).hom =
      (T.composeIso v).hom ≫ φ (node_le v) := by
  induction v with
  | of a =>
    obtain ⟨t, rfl, rfl⟩ := a
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | id i => exact (Category.id_comp _).trans (hφ' i).symm
  | comp v v' h h' => exact hcomp_compare h h' (hφ (node_le v) (node_le v'))

/-- The composites over the intervals of a monotone map are the chosen 1-cells. -/
def coarsenIso (γ : Fin (m + 1) →o Fin (n + 1)) :
    (Str.coarsen a γ).obj T.str ≅ (T.restrict γ).str :=
  Pi.isoMk fun _ => T.composeIso (Chain.word (γ.monotone Fin.castSucc_lt_succ.le))

/-- The identification of the composites over intervals with the chosen 1-cells is compatible with
formal composites. -/
theorem mapHom_coarsenIso (γ : Fin (m + 1) →o Fin (n + 1)) {i j : Chain m}
    (v : FreeBicategory.Hom i j) :
    Str.mapHom (T.coarsenIso γ).hom v ≫ ((T.restrict γ).composeIso v).hom =
      (Str.substIso γ T.str v).hom ≫ (T.composeIso (liftHom (Chain.subst γ) v)).hom := by
  induction v with
  | of e =>
    obtain ⟨t, rfl, rfl⟩ := e
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | id i => rfl
  | comp v v' h h' => exact hcomp_square_assoc h h' _

/-- The identifications of the composites over intervals with the chosen 1-cells are compatible with
composition. -/
theorem coarsenComp_comp_coarsenIso (γ : Fin (m + 1) →o Fin (n + 1))
    (δ : Fin (p + 1) →o Fin (m + 1)) :
    (Str.coarsenComp a γ δ).hom.app T.str ≫ (T.coarsenIso (γ.comp δ)).hom =
      (Str.coarsen (a ∘ γ) δ).map (T.coarsenIso γ).hom ≫ ((T.restrict γ).coarsenIso δ).hom := by
  funext s
  have h := T.map₂_composeIso (Chain.substWordIso γ
    (δ.monotone (Fin.castSucc_lt_succ (i := s)).le)).hom
  refine (congrArg (· ≫ _) (Str.coarsenComp_hom_app_apply a γ δ T.str s)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_))
  exact (T.mapHom_coarsenIso γ _).symm

end FilledStr

end ComparisonTheorems.TCPresentation
