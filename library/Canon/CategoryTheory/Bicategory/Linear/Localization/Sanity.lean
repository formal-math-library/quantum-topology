import Canon.CategoryTheory.Bicategory.Linear.KLinear
import Canon.CategoryTheory.Bicategory.Linear.Localization
import Canon.KacMoody.Half
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

universe w v u w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory.Bicategory CategoryTheory.Limits Opposite

namespace CategoryTheory.LocalizationSanity

section Linearization

variable {k : Type w₁} [CommRing k] {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- `kA` is a `k`-linear 2-category: juxtaposition is additive and `k`-linear in the 2-arrow.
Fails if the hom-categories are linearized over another ring (`ℤ`) than `k`, or juxtaposition is
not the linear extension of that of `A`.
Catalogue: qt-def-k-linearization-of-a-bicategory. -/
theorem linearization_bicategoryLinear : BicategoryLinear k (Bicategory.Linearization k B) where
  whiskerLeft_add _ _ _ _ _ := Functor.map_add ..
  whiskerLeft_smul _ _ _ _ _ := Functor.map_smul ..
  add_whiskerRight _ _ _ := Functor.map_add ..
  smul_whiskerRight _ _ _ := Functor.map_smul ..

/-- On the embedded 2-arrows `single η 1`, juxtaposition in `kA` is that of `A`. Fails if the
hom-categories of `kA` are not `Free k` of those of `A`, or the embedding or whiskering is wrong.
Catalogue: qt-def-k-linearization-of-a-bicategory. -/
theorem linearization_whiskerLeft_embedding {a b c : Bicategory.Linearization k B}
    (f : a.as ⟶ b.as) {g h : b.as ⟶ c.as} (η : g ⟶ h) :
    @Bicategory.whiskerLeft (Bicategory.Linearization k B) _ a b c f g h
        ((Free.embedding k (b.as ⟶ c.as)).map η) =
      (Free.embedding k (a.as ⟶ c.as)).map (f ◁ η) := by
  show (Free.lift k (precomp (B := B) c.as f ⋙ Free.embedding k _)).map
    (Finsupp.single η 1) = _
  rw [Free.lift_map_single, one_smul]
  rfl

end Linearization

section Closure

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- The closure of the empty set is exactly the invertible 2-arrows. Fails if `S̃` omits the
invertible 2-arrows, or adds non-invertible ones.
Catalogue: qt-def-closure-s-of-a-set-of-2-arrows-under-composition-and-juxtapo. -/
theorem localizingClosure_empty_iff {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    LocalizingClosure (fun _ _ _ _ => ∅) η ↔ IsIso η := by
  refine ⟨fun h => ?_, fun _ => .isIso η⟩
  induction h with
  | of h => simp at h
  | isIso η => infer_instance
  | comp _ _ ih₁ ih₂ => exact IsIso.comp_isIso' ih₁ ih₂
  | juxtapose _ _ ih₁ ih₂ => have := ih₁; have := ih₂; infer_instance

/-- `S̃` is closed under whiskering on the left by a 1-arrow (juxtaposition with an identity).
Fails if `S̃` is not closed under juxtaposition or omits identities.
Catalogue: qt-def-closure-s-of-a-set-of-2-arrows-under-composition-and-juxtapo. -/
theorem whiskerLeft_mem_localizingClosure (S : ∀ ⦃a b : B⦄ ⦃f g : a ⟶ b⦄, Set (f ⟶ g))
    {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} {θ : g ⟶ h} (hθ : LocalizingClosure S θ) :
    LocalizingClosure S (f ◁ θ) := by
  simpa using LocalizingClosure.juxtapose (LocalizingClosure.isIso (S := S) (𝟙 f)) hθ

/-- `S̃` is closed under whiskering on the right by a 1-arrow.
Fails if `S̃` is not closed under juxtaposition or omits identities.
Catalogue: qt-def-closure-s-of-a-set-of-2-arrows-under-composition-and-juxtapo. -/
theorem whiskerRight_mem_localizingClosure (S : ∀ ⦃a b : B⦄ ⦃f g : a ⟶ b⦄, Set (f ⟶ g))
    {a b c : B} {f g : a ⟶ b} {η : f ⟶ g} (hη : LocalizingClosure S η) (h : b ⟶ c) :
    LocalizingClosure S (η ▷ h) := by
  simpa using LocalizingClosure.juxtapose hη (LocalizingClosure.isIso (S := S) (𝟙 h))

/-- Degenerate case: the identity 2-functor exhibits `A` as `A[∅⁻¹]`. Fails if the local
condition localizes at more than `S̃` (e.g. at all 2-arrows) or the bijectivity conditions are
wrong.
Catalogue: qt-con-localization-a-s-1-of-a-2-category-at-a-set-of-2-arrows-and. -/
theorem isLocalization_id_empty :
    (StrictPseudofunctor.id B).IsLocalization (fun _ _ _ _ => ∅) where
  obj_bijective := Function.bijective_id
  map_bijective _ _ := Function.bijective_id
  isLocalization _ _ := by
    refine Functor.IsLocalization.for_id _ ?_
    intro _ _ η h
    exact (localizingClosure_empty_iff η).1 h

/-- A localization at `S` inverts every 2-arrow of `S`. Fails if the local condition ignores `S`
(localizes only at the invertible 2-arrows) or asks for an equivalence instead of a localization.
Catalogue: qt-con-localization-a-s-1-of-a-2-category-at-a-set-of-2-arrows-and. -/
theorem isIso_map₂_of_isLocalization {C : Type u₂} [Bicategory.{w₂, v₂} C]
    {S : ∀ ⦃a b : B⦄ ⦃f g : a ⟶ b⦄, Set (f ⟶ g)} {Q : StrictPseudofunctor B C}
    (hQ : Q.IsLocalization S) {a b : B} {f g : a ⟶ b} {η : f ⟶ g} (hη : η ∈ @S a b f g) :
    IsIso (Q.map₂ η) := by
  have := hQ.isLocalization a b
  exact Localization.inverts (Q.toPrelaxFunctor.mapFunctor a b)
    (fun _ _ θ => LocalizingClosure S θ) η (LocalizingClosure.of hη)

/-- The construction `A[S⁻¹]` satisfies the characterising predicate: its canonical strict
2-functor is bijective on objects and 1-arrows and locally the localization at `S̃`. Fails if the
hom-categories of `A[S⁻¹]` are localized at `S` alone or at all 2-arrows, or if the 1-arrows of
`A[S⁻¹]` are not those of `A`.
Catalogue: qt-con-localization-a-s-1-of-a-2-category-at-a-set-of-2-arrows-and. -/
theorem localization_Q_isLocalization (S : ∀ ⦃a b : B⦄ ⦃f g : a ⟶ b⦄, Set (f ⟶ g)) :
    (Bicategory.Localization.Q S).IsLocalization S where
  obj_bijective := ⟨fun _ _ h => congrArg Bicategory.Localization.as h, fun a => ⟨a.as, rfl⟩⟩
  map_bijective a b :=
    (Localization.Construction.objEquiv (Bicategory.Localization.homW S a b)).bijective
  isLocalization a b := inferInstanceAs ((Bicategory.Localization.homW S a b).Q.IsLocalization
    (Bicategory.Localization.homW S a b))

end Closure

section LocalizationExample

open MonoidalCategory

/-- The monoidal preorder `(ℕ, ≤, +, 0)`. -/
@[instance_reducible] def natAddMonoidal : MonoidalCategory ℕ where
  tensorObj m n := m + n
  whiskerLeft l _ _ f := homOfLE (Nat.add_le_add_left f.le l)
  whiskerRight f l := homOfLE (Nat.add_le_add_right f.le l)
  tensorHom f g := homOfLE (Nat.add_le_add f.le g.le)
  tensorUnit := 0
  associator l m n := eqToIso (Nat.add_assoc l m n)
  leftUnitor n := eqToIso (Nat.zero_add n)
  rightUnitor n := eqToIso (Nat.add_zero n)
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- The codiscrete category on `ℕ`, monoidal under `+`. -/
@[instance_reducible] def codiscreteNatAddMonoidal : MonoidalCategory (Codiscrete ℕ) where
  tensorObj m n := ⟨m.as + n.as⟩
  whiskerLeft _ _ _ _ := ⟨⟩
  whiskerRight _ _ := ⟨⟩
  tensorHom _ _ := ⟨⟩
  tensorUnit := ⟨0⟩
  associator l m n := Codiscrete.iso _ _
  leftUnitor n := Codiscrete.iso _ _
  rightUnitor n := Codiscrete.iso _ _

attribute [local instance] natAddMonoidal codiscreteNatAddMonoidal

/-- The one-object 2-category of `(ℕ, ≤, +)`. -/
abbrev NatTwoCat : Type := MonoidalSingleObj ℕ

/-- The one-object 2-category of `(Codiscrete ℕ, +)`. -/
abbrev CodiscreteNatTwoCat : Type := MonoidalSingleObj (Codiscrete ℕ)

/-- The 1-arrow `n` of `NatTwoCat`. -/
abbrev natCell (n : ℕ) : MonoidalSingleObj.star ℕ ⟶ MonoidalSingleObj.star ℕ := n

/-- The 2-arrow `m ⇒ n` of `NatTwoCat`, for `m ≤ n`. -/
def natTwoCell {m n : ℕ} (h : m ≤ n) : natCell m ⟶ natCell n := (homOfLE h : m ⟶ n)

/-- `S = {0 ⇒ 1}`, a single non-invertible 2-arrow. -/
def zeroToOneSet : ∀ ⦃a b : NatTwoCat⦄ ⦃f g : a ⟶ b⦄, Set (f ⟶ g) :=
  fun _ _ f g => {_η | (show ℕ from f) = 0 ∧ (show ℕ from g) = 1}

/-- The strict 2-functor `NatTwoCat → CodiscreteNatTwoCat`. -/
def natToCodiscrete : StrictPseudofunctor NatTwoCat CodiscreteNatTwoCat :=
  StrictPseudofunctor.mk'
    { obj := fun _ => MonoidalSingleObj.star _
      map := fun (n : ℕ) => (⟨n⟩ : Codiscrete ℕ)
      map₂ := fun _ => ⟨⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      map₂_whisker_left := fun _ _ _ _ => rfl
      map₂_whisker_right := fun _ _ => rfl
      map₂_left_unitor := fun _ => rfl
      map₂_right_unitor := fun _ => rfl
      map₂_associator := fun _ _ _ => rfl }

/-- Every 2-arrow `m ⇒ m + k` of `NatTwoCat` lies in the closure of `{0 ⇒ 1}`: juxtaposing
`0 ⇒ 1` with `m + k` and composing generates all of them. -/
theorem closure_all (m k : ℕ) (η : natCell m ⟶ natCell (m + k)) :
    LocalizingClosure zeroToOneSet η := by
  induction k with
  | zero =>
    obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
    exact .isIso _
  | succ k ih =>
    have h₁ := ih (natTwoCell (Nat.le_add_right m k))
    have h₂ := LocalizingClosure.juxtapose (LocalizingClosure.isIso (S := zeroToOneSet)
      (𝟙 (natCell (m + k))))
      (LocalizingClosure.of (S := zeroToOneSet)
        (η := natTwoCell zero_le_one) ⟨rfl, rfl⟩)
    have key : ∀ θ : natCell m ⟶ natCell (m + (k + 1)),
        LocalizingClosure zeroToOneSet θ → LocalizingClosure zeroToOneSet η :=
      fun θ hθ => Subsingleton.elim θ η ▸ hθ
    exact key _ (h₁.comp h₂)

section Codiscrete

variable (W : MorphismProperty ℕ) (hW : ∀ {m n : ℕ} (f : m ⟶ n), W f)
  {E : Type u} [Category.{v} E]

/-- For `F` inverting every arrow of `ℕ`, the isomorphism `F 0 ≅ F n`. -/
noncomputable def fromZero (F : ℕ ⥤ E) (hF : W.IsInvertedBy F) (n : ℕ) : F.obj 0 ≅ F.obj n :=
  haveI := hF _ (hW (homOfLE (Nat.zero_le n)))
  asIso (F.map (homOfLE (Nat.zero_le n)))

/-- The lift `Codiscrete ℕ ⥤ E` of a functor `F` inverting every arrow of `ℕ`. -/
noncomputable def codiscreteLift (F : ℕ ⥤ E) (hF : W.IsInvertedBy F) : Codiscrete ℕ ⥤ E where
  obj x := F.obj x.as
  map {x y} _ := (fromZero W hW F hF x.as).inv ≫ (fromZero W hW F hF y.as).hom
  map_id _ := Iso.inv_hom_id _
  map_comp _ _ := by simp

/-- The lift of `F` restricts to `F` along `ℕ → Codiscrete ℕ`. -/
theorem codiscreteLift_comp (F : ℕ ⥤ E) (hF : W.IsInvertedBy F) :
    Codiscrete.functor (fun n : ℕ => n) ⋙ codiscreteLift W hW F hF = F := by
  refine Functor.ext (fun _ => rfl) (fun m n f => ?_)
  show (fromZero W hW F hF m).inv ≫ (fromZero W hW F hF n).hom = 𝟙 _ ≫ F.map f ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  rw [Iso.inv_comp_eq]
  simp only [fromZero, asIso_hom, ← F.map_comp]
  exact congrArg F.map (Subsingleton.elim _ _)

/-- A functor out of `Codiscrete ℕ` is the lift of its restriction to `ℕ`. -/
theorem eq_codiscreteLift (G : Codiscrete ℕ ⥤ E)
    (hG : W.IsInvertedBy (Codiscrete.functor (fun n : ℕ => n) ⋙ G)) :
    G = codiscreteLift W hW _ hG := by
  refine Functor.ext (fun _ => rfl) (fun x y f => ?_)
  show G.map f = 𝟙 _ ≫ ((fromZero W hW _ hG x.as).inv ≫ (fromZero W hW _ hG y.as).hom) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  refine (Iso.eq_inv_comp _).2 ?_
  exact (G.map_comp _ _).symm

/-- `ℕ → Codiscrete ℕ` has the strict universal property of the localization at `W`. -/
noncomputable def codiscreteStrictUniversal :
    Localization.StrictUniversalPropertyFixedTarget
      (Codiscrete.functor (fun n : ℕ => n)) W E where
  inverts _ _ _ _ := (Codiscrete.iso _ _).isIso_hom
  lift F hF := codiscreteLift W hW F hF
  fac F hF := codiscreteLift_comp W hW F hF
  uniq F₁ F₂ h := by
    have h₁ : W.IsInvertedBy (Codiscrete.functor (fun n : ℕ => n) ⋙ F₁) :=
      fun _ _ _ _ => Functor.map_isIso F₁ ((Codiscrete.iso _ _).hom)
    have h₂ : W.IsInvertedBy (Codiscrete.functor (fun n : ℕ => n) ⋙ F₂) :=
      fun _ _ _ _ => Functor.map_isIso F₂ ((Codiscrete.iso _ _).hom)
    rw [eq_codiscreteLift W hW F₁ h₁, eq_codiscreteLift W hW F₂ h₂]
    congr 1

/-- `ℕ → Codiscrete ℕ` is the localization of `ℕ` at all of its arrows. -/
theorem codiscrete_isLocalization (hW : ∀ {m n : ℕ} (f : m ⟶ n), W f) :
    (Codiscrete.functor (fun n : ℕ => n)).IsLocalization W :=
  Functor.IsLocalization.mk' _ _ (codiscreteStrictUniversal W hW)
    (codiscreteStrictUniversal W hW)

end Codiscrete

/-- Inhabitant: inverting the single non-invertible 2-arrow `0 ⇒ 1` of the one-object
2-category `(ℕ, ≤, +)` gives the one-object 2-category `(Codiscrete ℕ, +)`; the closure of
`{0 ⇒ 1}` is every 2-arrow. Fails if the local condition localizes at `S` without its closure
(then `1 ⇒ 2` would not be inverted) or asks for an equivalence of hom-categories.
Catalogue: qt-con-localization-a-s-1-of-a-2-category-at-a-set-of-2-arrows-and. -/
theorem natToCodiscrete_isLocalization : natToCodiscrete.IsLocalization zeroToOneSet where
  obj_bijective := ⟨fun _ _ _ => rfl, fun _ => ⟨(), rfl⟩⟩
  map_bijective _ _ := ⟨fun _ _ h => congrArg Codiscrete.as h, fun y => ⟨y.as, rfl⟩⟩
  isLocalization _ _ := codiscrete_isLocalization _ (fun {m n} f => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom f)
    exact closure_all m k f)

end LocalizationExample

section CellQuiver

variable {V : Type u} [Quiver.{v + 1} V]

/-- A 2-cell `c : p ⇒ q` is an edge `p → q` of `I(x, y)` (with `d = d' = ∅`). Fails if edges
are not indexed by 2-cells or run in the wrong direction.
Catalogue: qt-con-the-quiver-i-a-a-of-2-cells-between-two-vertices-of-a-2-quiv. -/
theorem cellQuiver_edge_of_cell (I₂ : ∀ {a b : V}, Quiver.Path a b → Quiver.Path a b → Type w)
    {x y : V} {p q : Quiver.Path x y} (c : I₂ p q) :
    Nonempty ((⟨p⟩ : Quiver.CellQuiver I₂ x y) ⟶ ⟨q⟩) := by
  refine ⟨?_⟩
  show Quiver.CellEdge I₂ p q
  rw [← Quiver.Path.nil_comp p, ← Quiver.Path.nil_comp q]
  exact Quiver.CellEdge.mk .nil c .nil

/-- Non-instance: a 2-quiver without 2-cells has no edges in `I(x, y)`, not even loops. Fails if
`I(x, y)` also has identity edges or edges not coming from 2-cells.
Catalogue: qt-con-the-quiver-i-a-a-of-2-cells-between-two-vertices-of-a-2-quiv. -/
theorem cellQuiver_isEmpty_hom {x y : V}
    (s t : Quiver.CellQuiver (fun {_ _ : V} _ _ => PEmpty.{w + 1}) x y) : IsEmpty (s ⟶ t) :=
  ⟨fun e => by
    obtain ⟨s⟩ := s
    obtain ⟨t⟩ := t
    change Quiver.CellEdge _ s t at e
    cases e
    rename_i c _
    exact PEmpty.elim c⟩

end CellQuiver

/-- The vertices `s`, `t` of the globe 2-quiver. -/
inductive GlobeVertex : Type
  | src
  | tgt

/-- The two parallel arrows `l, r : s → t` of the globe 2-quiver. -/
inductive GlobeArrow : GlobeVertex → GlobeVertex → Type 1
  | left : GlobeArrow .src .tgt
  | right : GlobeArrow .src .tgt

/-- The underlying quiver of the globe 2-quiver. -/
instance : Quiver.{1} GlobeVertex := ⟨GlobeArrow⟩

/-- The one 2-cell `α : l ⇒ r` of the globe 2-quiver. -/
inductive GlobeCell : ∀ {a b : GlobeVertex}, Quiver.Path a b → Quiver.Path a b → Type
  | α : GlobeCell (Quiver.Path.nil.cons GlobeArrow.left) (Quiver.Path.nil.cons GlobeArrow.right)

/-- Inhabitant: the path `l` is a vertex of `I(s, t)` for the globe 2-quiver.
Catalogue: qt-con-the-quiver-i-a-a-of-2-cells-between-two-vertices-of-a-2-quiv. -/
def globeVertexLeft : Quiver.CellQuiver GlobeCell GlobeVertex.src GlobeVertex.tgt :=
  ⟨Quiver.Path.nil.cons GlobeArrow.left⟩

/-- In `I(s, t)` of the globe 2-quiver the 2-cell `α` is an edge `l → r`. Fails if edges of
`I(a, a')` are not indexed by 2-cells.
Catalogue: qt-con-the-quiver-i-a-a-of-2-cells-between-two-vertices-of-a-2-quiv. -/
theorem globeVertexLeft_edge :
    Nonempty (globeVertexLeft ⟶ ⟨Quiver.Path.nil.cons GlobeArrow.right⟩) :=
  cellQuiver_edge_of_cell GlobeCell GlobeCell.α

/-- Non-instance: on the globe 2-quiver (one 2-cell `l ⇒ r` between the two arrows `s → t`) no
two 2-cells sit in disjoint positions, so the exchange relation relates nothing. Fails if `∼` also
relates overlapping cells or is reflexive.
Catalogue: qt-con-the-quiver-i-a-a-of-2-cells-between-two-vertices-of-a-2-quiv. -/
theorem not_exchange_globe {X Y : Paths (Quiver.CellQuiver GlobeCell GlobeVertex.src
    GlobeVertex.tgt)} (f g : X ⟶ Y) : ¬ Quiver.CellQuiver.Exchange GlobeCell f g := by
  intro h
  obtain ⟨d₀, c, d₁, c', d₂⟩ := h
  cases c
  cases c'
  cases d₁ with
  | cons _ e => cases e

/-- The vertices `s`, `m`, `t` of a 2-quiver with two composable 2-cells. -/
inductive ChainVertex : Type
  | src
  | mid
  | tgt

/-- The arrows `l, l' : s → m` and `r, r' : m → t`. -/
inductive ChainArrow : ChainVertex → ChainVertex → Type 1
  | l : ChainArrow .src .mid
  | l' : ChainArrow .src .mid
  | r : ChainArrow .mid .tgt
  | r' : ChainArrow .mid .tgt

/-- The underlying quiver of the chain 2-quiver. -/
instance : Quiver.{1} ChainVertex := ⟨ChainArrow⟩

/-- The 2-cells `α : l ⇒ l'` and `β : r ⇒ r'` of the chain 2-quiver. -/
inductive ChainCell : ∀ {a b : ChainVertex}, Quiver.Path a b → Quiver.Path a b → Type
  | α : ChainCell (Quiver.Path.nil.cons ChainArrow.l) (Quiver.Path.nil.cons ChainArrow.l')
  | β : ChainCell (Quiver.Path.nil.cons ChainArrow.r) (Quiver.Path.nil.cons ChainArrow.r')

/-- Instance: in `I(s, t)` of the chain 2-quiver, ⸢`β` then `α`⸣ and ⸢`α` then `β`⸣, two paths
`l r → l' r'` through different vertices, are related by the exchange relation. Fails if `∼`
applies both cells in the same order on both sides or does not relate disjoint cells.
Catalogue: qt-con-the-quiver-i-a-a-of-2-cells-between-two-vertices-of-a-2-quiv. -/
theorem exchange_chain :
    Quiver.CellQuiver.Exchange ChainCell
      (Quiver.CellQuiver.edge ChainCell (Quiver.Path.nil.cons ChainArrow.l) ChainCell.β .nil ≫
        Quiver.CellQuiver.edge ChainCell .nil ChainCell.α (Quiver.Path.nil.cons ChainArrow.r'))
      (Quiver.CellQuiver.edge ChainCell .nil ChainCell.α (Quiver.Path.nil.cons ChainArrow.r) ≫
        Quiver.CellQuiver.edge ChainCell (Quiver.Path.nil.cons ChainArrow.l') ChainCell.β .nil) :=
  Quiver.CellQuiver.Exchange.mk .nil ChainCell.α .nil ChainCell.β .nil

section GlobeDiagram

open MonoidalCategory

attribute [local instance] natAddMonoidal

/-- The globe diagram in `(ℕ, ≤, +)` sending `l ↦ 0`, `r ↦ 1` and `α` to `0 ⇒ 1`. -/
def natGlobeDiagram : TwoQuiverDiagram GlobeCell NatTwoCat where
  obj _ := MonoidalSingleObj.star ℕ
  map e := match e with
    | .left => natCell 0
    | .right => natCell 1
  map₂ c := match c with
    | .α => natTwoCell zero_le_one

/-- The 2-cell of an I-diagram may be any 2-arrow, here the non-invertible `0 ⇒ 1` of
`(ℕ, ≤, +)`. Fails if the 2-cells of a diagram are required invertible.
Catalogue: qt-def-i-diagram-in-a-strict-2-category. -/
theorem exists_globeDiagram_not_isIso_map₂ :
    ∃ D : TwoQuiverDiagram GlobeCell NatTwoCat, ¬ IsIso (D.map₂ GlobeCell.α) :=
  ⟨natGlobeDiagram, fun h => by
    obtain ⟨g, -, -⟩ := h.out
    exact Nat.not_succ_le_zero 0 (leOfHom g)⟩

end GlobeDiagram

section MaybeDiagram

/-- The `Option` functor on `Type`. -/
@[simps obj]
def optionFunctor : Type ⥤ Type where
  obj := Option
  map f := TypeCat.ofHom (Option.map f)
  map_id X := by ext x; cases x <;> rfl
  map_comp f g := by ext x; cases x <;> rfl

/-- The unit `some : 𝟭 ⇒ Option` of the `Option` monad. -/
def someNatTrans : 𝟭 Type ⟶ optionFunctor where
  app X := TypeCat.ofHom (some : X → Option X)
  naturality _ _ _ := rfl

/-- The involution of `Option (Option X)` exchanging `none` and `some none`. -/
def swapNone {X : Type} : Option (Option X) → Option (Option X)
  | none => some none
  | some none => none
  | some (some x) => some (some x)

/-- `swapNone` is an involution. -/
theorem swapNone_swapNone {X : Type} (x : Option (Option X)) : swapNone (swapNone x) = x := by
  rcases x with _ | _ | _ <;> rfl

/-- The natural automorphism `swapNone` of `Option ∘ Option`. -/
def swapNoneIso : optionFunctor ⋙ optionFunctor ≅ optionFunctor ⋙ optionFunctor :=
  NatIso.ofComponents (fun X =>
    { hom := TypeCat.ofHom swapNone
      inv := TypeCat.ofHom swapNone
      hom_inv_id := by ext x; exact swapNone_swapNone x
      inv_hom_id := by ext x; exact swapNone_swapNone x })
    (fun f => by ext x; rcases x with _ | _ | _ <;> rfl)

/-- The category of types, an object of the strict 2-category `Cat`. -/
abbrev typeCat : Cat.{0, 1} := Cat.of Type

/-- The globe diagram `some : 𝟭 ⇒ Option` of endofunctors of `Type`, in `Cat`. -/
def maybeDiagram : TwoQuiverDiagram GlobeCell Cat.{0, 1} where
  obj _ := typeCat
  map e := match e with
    | .left => 𝟙 typeCat
    | .right => optionFunctor.toCatHom
  map₂ c := match c with
    | .α => ⟨someNatTrans⟩

/-- The identity morphism of `maybeDiagram`, with the unitor squares. -/
def maybeIdHom : TwoQuiverDiagram.Hom maybeDiagram maybeDiagram where
  app _ := 𝟙 typeCat
  naturality _ := λ_ _ ≪≫ (ρ_ _).symm
  naturality_cell c := by
    cases c
    rfl

/-- The squares `Option b_e ≅ b_e Option`; at `r` it is `swapNone`, not the identity. -/
def optionNaturality : ∀ {i j : GlobeVertex} (e : i ⟶ j),
    optionFunctor.toCatHom ≫ maybeDiagram.map e ≅ maybeDiagram.map e ≫ optionFunctor.toCatHom
  | _, _, .left => ρ_ _ ≪≫ (λ_ _).symm
  | _, _, .right => Cat.Hom.isoMk swapNoneIso

/-- `Option` applied at both vertices is a morphism `maybeDiagram → maybeDiagram`; the
compatibility with `some` holds only because the square at `r` is `swapNone`. -/
def maybeOptionHom : TwoQuiverDiagram.Hom maybeDiagram maybeDiagram where
  app _ := optionFunctor.toCatHom
  naturality := optionNaturality
  naturality_cell c := by
    cases c
    apply Cat.Hom₂.ext
    ext X
    refine ConcreteCategory.hom_ext (C := Type) _ _ (fun x => ?_)
    rcases x with _ | _ <;> rfl

/-- Inhabitant: in `Hom(I, Cat)` for the globe 2-quiver `I`, the unit `some : 𝟭 ⇒ Option` at both
vertices is a non-invertible 2-arrow from the identity of the diagram `some : 𝟭 ⇒ Option` to its
endomorphism `Option`; at `r` the square checks `swapNone ∘ Option.map some = some`.
Catalogue: qt-def-2-morphism-between-morphisms-of-i-diagrams-and-the-2-categor. -/
theorem nonempty_hom₂_maybe :
    Nonempty (TwoQuiverDiagram.Hom₂ maybeIdHom maybeOptionHom) :=
  ⟨{ app := fun _ => ⟨someNatTrans⟩
     naturality := fun e => by
       cases e
       all_goals
         apply Cat.Hom₂.ext
         ext X
         refine ConcreteCategory.hom_ext (C := Type) _ _ (fun x => ?_)
       · rfl
       · rcases x with _ | _ <;> rfl }⟩

/-- Composition in `Hom(I, Cat)`: the composite `Option ∘ Option` of `maybeOptionHom` with itself
has the squares pasted side by side, so at `r` its square is the 3-cycle
`none ↦ some (some none) ↦ some none ↦ none` of `Option³`, not the involution `swapNone`. Fails if
the composite's square at `e` pastes the squares of `σ` and `τ` in the other order
(`none ↦ some none`), or is not the pasting of both.
Catalogue: qt-def-2-morphism-between-morphisms-of-i-diagrams-and-the-2-categor. -/
theorem maybeOptionHom_comp_naturality_right :
    (∀ i, TwoQuiverDiagram.Hom.app (maybeOptionHom ≫ maybeOptionHom :
      maybeDiagram ⟶ maybeDiagram) i = optionFunctor.toCatHom ≫ optionFunctor.toCatHom) ∧
    ((show Option (Option (Option PUnit)) ⟶ Option (Option (Option PUnit)) from
      (TwoQuiverDiagram.Hom.naturality
        (maybeOptionHom ≫ maybeOptionHom : maybeDiagram ⟶ maybeDiagram)
        GlobeArrow.right).hom.toNatTrans.app PUnit) none = some (some none)) :=
  ⟨fun _ => rfl, rfl⟩

end MaybeDiagram

section Diagram

variable {V : Type u} [Quiver.{v + 1} V] {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {I₂ : ∀ {a b : V}, Quiver.Path a b → Quiver.Path a b → Type w}

/-- `b_p` for a path of two arrows is `(𝟙 ≫ b_{e₁}) ≫ b_{e₂}`: the arrows in path order,
bracketed to the left. Fails if the composite is taken in the opposite order or bracketing.
Catalogue: qt-def-i-diagram-in-a-strict-2-category. -/
theorem composePath_two (obj : V → B) (map : ∀ {i j : V}, (i ⟶ j) → (obj i ⟶ obj j))
    {i j l : V} (e₁ : i ⟶ j) (e₂ : j ⟶ l) :
    Bicategory.composePath obj map ((Quiver.Path.nil.cons e₁).cons e₂) =
      (𝟙 (obj i) ≫ map e₁) ≫ map e₂ :=
  rfl

/-- On a globe diagram, `cellPrefunctor` sends the edge `(∅, α, ∅)` of `I(s, t)` to the 2-cell
`c_α` itself. Fails if the edge map whiskers on the wrong side, drops `c_α`, or is not conjugated
by the coherence isomorphisms.
Catalogue: qt-def-i-diagram-in-a-strict-2-category. -/
theorem cellPrefunctor_globe_map (D : TwoQuiverDiagram GlobeCell B) :
    (D.cellPrefunctor GlobeVertex.src GlobeVertex.tgt).map (X := globeVertexLeft)
      (Y := ⟨Quiver.Path.nil.cons GlobeArrow.right⟩) (Quiver.CellEdge.mk .nil GlobeCell.α .nil) =
      D.map₂ GlobeCell.α := by
  dsimp only [TwoQuiverDiagram.cellPrefunctor, TwoQuiverDiagram.cellEdgeMap, composePathComp₃,
    composePathComp, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerRightIso_inv]
  generalize D.map₂ GlobeCell.α = c
  dsimp only [Bicategory.composePath] at c
  dsimp only [Quiver.Path.comp_nil, Quiver.Path.comp_cons, Bicategory.composePath]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerRightIso_hom,
    whiskerRightIso_inv]
  bicategory

/-- A morphism of I-diagrams with identity component at `i` forces the two diagrams to agree on
every 2-cell `c : ∅ ⇒ ∅` at `i`. Fails if the compatibility with the 2-cells is dropped.
Catalogue: qt-def-morphism-of-i-diagrams. -/
theorem map₂_eq_of_hom_of_app_eq_id (D : TwoQuiverDiagram I₂ B)
    (m : ∀ {i j : V} {p q : Quiver.Path i j}, I₂ p q →
      (Bicategory.composePath D.obj D.map p ⟶ Bicategory.composePath D.obj D.map q))
    (σ : TwoQuiverDiagram.Hom D { D with map₂ := m }) {i : V} (hσ : σ.app i = 𝟙 (D.obj i))
    (c : I₂ (Quiver.Path.nil : Quiver.Path i i) .nil) : m c = D.map₂ c := by
  have h := σ.naturality_cell c
  dsimp only [TwoQuiverDiagram.pathNaturality, Bicategory.composePath, Iso.trans_hom,
    Iso.symm_hom] at h
  rw [hσ] at h
  simp only [unitors_inv_equal, Iso.hom_inv_id, Category.comp_id] at h
  have key : ∀ x y : 𝟙 (D.obj i) ⟶ 𝟙 (D.obj i),
      𝟙 (D.obj i) ◁ x = 𝟙 (𝟙 (D.obj i) ≫ 𝟙 (D.obj i)) ≫ y ▷ 𝟙 (D.obj i) → x = y := by
    intro x y hxy
    rw [Category.id_comp, id_whiskerLeft, whiskerRight_id, unitors_equal,
      unitors_inv_equal] at hxy
    simpa only [Iso.cancel_iso_hom_left, Iso.cancel_iso_inv_right] using hxy
  exact key (m c) (D.map₂ c) h

/-- Identity components, with the unitor squares `𝟙 b_e ≅ b_e 𝟙`, give a morphism from any
globe diagram to itself. Fails if the pasting `σ_p` or the compatibility with the 2-cells is
mis-stated (the identity family then fails the compatibility).
Catalogue: qt-def-morphism-of-i-diagrams. -/
theorem exists_hom_globe_self (D : TwoQuiverDiagram GlobeCell B) :
    ∃ σ : TwoQuiverDiagram.Hom D D, ∀ i, σ.app i = 𝟙 (D.obj i) := by
  refine ⟨⟨fun i => 𝟙 (D.obj i), fun _ => λ_ _ ≪≫ (ρ_ _).symm, ?_⟩, fun _ => rfl⟩
  intro i j p q c
  cases c
  dsimp only [TwoQuiverDiagram.pathNaturality, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom]
  generalize D.map₂ GlobeCell.α = c
  dsimp only [Bicategory.composePath] at c
  dsimp only [Quiver.Path.comp_nil, Quiver.Path.comp_cons, Bicategory.composePath]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  bicategory

/-- A 2-arrow `γ : σ → τ` of `Hom(I, B)` with invertible components has an inverse: the inverse
components satisfy the naturality square at every arrow. Fails if the square of `Hom₂` is not an
equation between `σ_e`, `τ_e` and the whiskerings of `γ` on opposite sides.
Catalogue: qt-def-2-morphism-between-morphisms-of-i-diagrams-and-the-2-categor. -/
theorem exists_hom₂_inv {D D' : TwoQuiverDiagram I₂ B} {σ τ : TwoQuiverDiagram.Hom D D'}
    (γ : σ ⟶ τ) [∀ i, IsIso (TwoQuiverDiagram.Hom₂.app γ i)] :
    ∃ δ : τ ⟶ σ, ∀ i, TwoQuiverDiagram.Hom₂.app δ i = inv (TwoQuiverDiagram.Hom₂.app γ i) := by
  refine ⟨⟨fun i => inv (TwoQuiverDiagram.Hom₂.app γ i), fun {i j} e => ?_⟩, fun _ => rfl⟩
  rw [← cancel_epi (TwoQuiverDiagram.Hom₂.app γ i ▷ D'.map e),
    ← cancel_mono (D.map e ◁ TwoQuiverDiagram.Hom₂.app γ j)]
  simp only [Category.assoc, ← whiskerLeft_comp, IsIso.inv_hom_id, whiskerLeft_id,
    Category.comp_id, ← comp_whiskerRight_assoc, IsIso.hom_inv_id, id_whiskerRight,
    Category.id_comp]
  exact (TwoQuiverDiagram.Hom₂.naturality γ e).symm

/-- Without arrows, every family of 2-arrows `γ_i : σ_i → τ_i` is a 2-arrow of `Hom(I, B)`: the
naturality squares are the only constraint. Fails if `Hom₂` constrains its components otherwise.
Catalogue: qt-def-2-morphism-between-morphisms-of-i-diagrams-and-the-2-categor. -/
theorem exists_hom₂_of_isEmpty [∀ i j : V, IsEmpty (i ⟶ j)] {D D' : TwoQuiverDiagram I₂ B}
    {σ τ : TwoQuiverDiagram.Hom D D'} (app : ∀ i, σ.app i ⟶ τ.app i) :
    ∃ γ : σ ⟶ τ, TwoQuiverDiagram.Hom₂.app γ = app :=
  ⟨⟨app, fun e => isEmptyElim e⟩, rfl⟩

end Diagram

section Coyoneda

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]

/-- `Hom(a, −)` sends `a'` to the category `Hom(a, a')`. Fails for the contravariant `Hom(−, a)`.
Catalogue: qt-con-representable-2-functor. -/
theorem coyoneda₀_obj (a x : B) : (coyoneda₀ a).obj x = Cat.of (a ⟶ x) :=
  rfl

/-- `Hom(a, −)` acts on `g` by juxtaposition on the right, `f ↦ f g`. Fails if it juxtaposes on
the wrong side or acts trivially.
Catalogue: qt-con-representable-2-functor. -/
theorem coyoneda₀_map_obj (a : B) {x y : B} (g : x ⟶ y) (f : a ⟶ x) :
    ((coyoneda₀ a).map g).toFunctor.obj f = f ≫ g :=
  rfl

/-- The unit constraint of `Hom(a, −)` is the right unitor of `A`.
Catalogue: qt-con-representable-2-functor. -/
theorem coyoneda₀_mapId_app (a x : B) (f : a ⟶ x) :
    ((coyoneda₀ a).mapId x).hom.toNatTrans.app f = (ρ_ f).hom :=
  rfl

/-- `Hom(a, −)` sends an equivalence `e : x ≃ y` of `A` to an equivalence of categories
`Hom(a, x) ≌ Hom(a, y)`, with inverse `Hom(a, e⁻¹)`; the unit and counit are assembled from the
unit and composition constraints of `Hom(a, −)`. Fails if those constraints are not invertible
(e.g. a lax 2-functor) or the action on 1-arrows is not functorial up to them.
Catalogue: qt-con-representable-2-functor. -/
theorem coyoneda₀_map_isEquivalence (a : B) {x y : B} (e : Bicategory.Equivalence x y) :
    ((coyoneda₀ a).map e.hom).toFunctor.IsEquivalence :=
  (CategoryTheory.Equivalence.mk ((coyoneda₀ a).map e.hom).toFunctor
    ((coyoneda₀ a).map e.inv).toFunctor
    (Cat.Hom.toNatIso (((coyoneda₀ a).mapId x).symm ≪≫ (coyoneda₀ a).map₂Iso e.unit ≪≫
      (coyoneda₀ a).mapComp e.hom e.inv))
    (Cat.Hom.toNatIso (((coyoneda₀ a).mapComp e.inv e.hom).symm ≪≫
      (coyoneda₀ a).map₂Iso e.counit ≪≫ (coyoneda₀ a).mapId y))).isEquivalence_functor

section NatCoyoneda

open MonoidalCategory

attribute [local instance] natAddMonoidal

/-- Non-instance: on the one-object 2-category `(ℕ, ≤, +)`, `Hom(∗, −)` sends the 1-arrow `1`,
which is not an equivalence, to the functor `m ↦ m + 1` of `(ℕ, ≤)`, which misses `0` up to
isomorphism. Fails if `Hom(a, −)` acts trivially on 1-arrows (the identity functor is essentially
surjective).
Catalogue: qt-con-representable-2-functor. -/
theorem not_essSurj_coyoneda₀_map_one :
    ¬ ((coyoneda₀ (MonoidalSingleObj.star ℕ)).map (natCell 1)).toFunctor.EssSurj := by
  intro h
  obtain ⟨m, ⟨i⟩⟩ := h.mem_essImage (natCell 0)
  have : (show ℕ from m) + 1 ≤ 0 := leOfHom i.hom
  omega

end NatCoyoneda

end Coyoneda

section Sketch

/-- `ĥ(2, 3) = h(2) - h(3) = -1` for `h = id` on `ℤ`. Fails if the weight of the second
factor, the category of the duals, is added.
Catalogue: qt-con-the-category-b-1-b-b-opp-and-the-sketch-2-category-1. -/
theorem prodOpDegree_two_three :
    prodOpDegree (C := ℤ) (id : ℤ → ℤ) ((2 : ℤ), op (3 : ℤ)) = -1 := by
  norm_num [prodOpDegree]

/-- `(2, 3)` of weight `-1` is an object of `Hom_{Â₁}(6, 5)`. Fails if the hom is `ĥ⁻¹(λ - λ')`.
Catalogue: qt-con-the-category-b-1-b-b-opp-and-the-sketch-2-category-1. -/
theorem sketchHom_obj :
    ∃ P : SketchHom (C := ℤ) (id : ℤ → ℤ) 6 5, P.obj = ((2 : ℤ), op (3 : ℤ)) :=
  ⟨⟨((2 : ℤ), op (3 : ℤ)), by norm_num [prodOpDegree]⟩, rfl⟩

/-- Non-instance: `(2, 3)` is not an object of `Hom_{Â₁}(5, 6)`. Fails if the hom is
`ĥ⁻¹(λ - λ')`.
Catalogue: qt-con-the-category-b-1-b-b-opp-and-the-sketch-2-category-1. -/
theorem not_sketchHom_obj :
    ¬ ∃ P : SketchHom (C := ℤ) (id : ℤ → ℤ) 5 6, P.obj = ((2 : ℤ), op (3 : ℤ)) := by
  rintro ⟨⟨P, hP⟩, rfl⟩
  norm_num [prodOpDegree] at hP

section KacMoody

variable {I : Type u} (k : Type w) [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  {X : Type v} [AddCommGroup X] (α : I → X)

/-- The weight of an object of Rouquier's category `B`, a product of objects `E_s`: the sum of the
simple roots `α_s`. -/
def rootSum (M : KacMoody.B.obj k Q ⟶ KacMoody.B.obj k Q) : X := (M.1.map α).sum

/-- The weight of the product of the objects `E_s` of a word. -/
theorem rootSum_word (w : List I) :
    rootSum k Q α (KacMoody.B.word k Q w) = (w.map α).sum := rfl

/-- In Rouquier's category `B`, the arrow `E_s` leads from the weight `λ` to `λ + α_s`. -/
theorem sketchHom_raise (s : I) (l : X) : ∃ P : SketchHom (rootSum k Q α) l (l + α s),
    P.obj = (KacMoody.B.E k Q s, op (KacMoody.B.word k Q [])) :=
  ⟨⟨(KacMoody.B.E k Q s, op (KacMoody.B.word k Q [])), by
    simp [prodOpDegree, KacMoody.B.E, rootSum_word]⟩, rfl⟩

/-- The arrow `F_s`, the object `E_s` of the opposite of Rouquier's category `B`, leads from the
weight `λ` to `λ - α_s`. -/
theorem sketchHom_lower (s : I) (l : X) : ∃ P : SketchHom (rootSum k Q α) l (l - α s),
    P.obj = (KacMoody.B.word k Q [], op (KacMoody.B.E k Q s)) :=
  ⟨⟨(KacMoody.B.word k Q [], op (KacMoody.B.E k Q s)), by
    simp [prodOpDegree, KacMoody.B.E, rootSum_word]⟩, rfl⟩

/-- The composite of `E_s` and `F_s` leads from every weight `λ` to itself. -/
theorem sketchHom_loop (s : I) (l : X) : ∃ P : SketchHom (rootSum k Q α) l l,
    P.obj = (KacMoody.B.E k Q s, op (KacMoody.B.E k Q s)) :=
  ⟨⟨(KacMoody.B.E k Q s, op (KacMoody.B.E k Q s)), by simp [prodOpDegree]⟩, rfl⟩

end KacMoody

end Sketch

section Pointification

/-- An isomorphism of types is injective. -/
theorem types_iso_injective {X Y : Type u} (e : X ≅ Y) : Function.Injective e.hom :=
  fun x y h => by simpa using congrArg e.inv h

/-- The basepoint of `T₊` is the inclusion of the terminal summand of `T ⨿ ⊤`. Fails if `T₊` is
not the coproduct with a disjoint basepoint.
Catalogue: qt-con-pointification-functor-on-n-k-categories. -/
theorem pointification_obj_hom (C : Type u) [Category.{v} C] [HasTerminal C]
    [HasBinaryCoproducts C] (T : C) :
    ((Limits.pointification C).obj T).hom = (coprod.inr : ⊤_ C ⟶ T ⨿ ⊤_ C) :=
  rfl

/-- The pointification of the empty type is a point. Fails if `T₊` adds more than one
point.
Catalogue: qt-con-pointification-functor-on-n-k-categories. -/
theorem pointification_pempty_subsingleton :
    Subsingleton ((Limits.pointification (Type u)).obj PEmpty.{u + 1}).right := by
  have ht : Subsingleton (⊤_ Type u) := ⟨fun _ _ => types_iso_injective Types.terminalIso rfl⟩
  refine ⟨fun x y => types_iso_injective (Types.binaryCoproductIso PEmpty.{u + 1} (⊤_ Type u)) ?_⟩
  generalize (Types.binaryCoproductIso PEmpty.{u + 1} (⊤_ Type u)).hom x = s
  generalize (Types.binaryCoproductIso PEmpty.{u + 1} (⊤_ Type u)).hom y = t
  rcases s with ⟨⟨⟩⟩ | s
  rcases t with ⟨⟨⟩⟩ | t
  exact congrArg Sum.inr (Subsingleton.elim s t)

/-- Non-instance: the pointification of a point has two points (the basepoint is disjoint). Fails
if `T₊` is `⊤` or the basepoint is taken inside `T`.
Catalogue: qt-con-pointification-functor-on-n-k-categories. -/
theorem pointification_punit_not_subsingleton :
    ¬ Subsingleton ((Limits.pointification (Type u)).obj PUnit.{u + 1}).right := by
  intro h
  have := congrArg (Types.binaryCoproductIso PUnit.{u + 1} (⊤_ Type u)).hom
    (h.elim ((coprod.inl : PUnit.{u + 1} ⟶ PUnit.{u + 1} ⨿ ⊤_ Type u) PUnit.unit)
      ((coprod.inr : ⊤_ Type u ⟶ PUnit.{u + 1} ⨿ ⊤_ Type u) (Types.terminalIso.inv PUnit.unit)))
  simp at this

end Pointification

end CategoryTheory.LocalizationSanity
