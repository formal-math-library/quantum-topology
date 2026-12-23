import Canon.AlgebraicTopology.Quasicategory.Cosmos.KanExtension
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

universe u

open CategoryTheory Bicategory Limits

namespace KanExtensionSanity

open CategoryTheory.Bicategory

section LocallyDiscrete

variable {C : Type*} [Category C]

/-- In a locally discrete 2-category a right extension is Kan iff it is the only one. -/
theorem rightKan_iff {a b c : LocallyDiscrete C} {k : a ⟶ b} {f : a ⟶ c}
    (t : RightExtension k f) :
    Nonempty t.IsKan ↔ ∀ s : RightExtension k f, s.extension = t.extension := by
  constructor
  · rintro ⟨H⟩ s
    exact LocallyDiscrete.eq_of_hom (H.from s).left
  · intro h
    exact ⟨IsTerminal.ofUniqueHom
      (fun s ↦ CostructuredArrow.homMk (eqToHom (h s)) (Subsingleton.elim _ _))
      (fun s m ↦ CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _))⟩

/-- In a locally discrete 2-category a left extension is Kan iff it is the only one. -/
theorem leftKan_iff {a b c : LocallyDiscrete C} {k : a ⟶ b} {f : a ⟶ c}
    (t : LeftExtension k f) :
    Nonempty t.IsKan ↔ ∀ s : LeftExtension k f, s.extension = t.extension := by
  constructor
  · rintro ⟨H⟩ s
    exact (LocallyDiscrete.eq_of_hom (H.to s).right).symm
  · intro h
    exact ⟨IsInitial.ofUniqueHom
      (fun s ↦ StructuredArrow.homMk (eqToHom (h s).symm) (Subsingleton.elim _ _))
      (fun s m ↦ StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _))⟩

/-- Pointwise right extensions are right extensions (any 2-category).
Catalogue: ht-def-pointwise-right-kan-extension. -/
theorem isKan_of_isPointwise {B : Type*} [Bicategory B] {a b c : B} {k : a ⟶ b} {f : a ⟶ c}
    (t : RightExtension k f) (h : t.IsPointwise) : Nonempty t.IsKan :=
  h.1

/-- In a locally discrete 2-category, the right extension of `f` along the identity is pointwise:
pasting with any comma square over `m, 𝟙` yields a right extension. Fails if ⸢comma square⸣ is
dropped (pasting with an arbitrary square need not preserve extensions).
Catalogue: ht-def-pointwise-right-kan-extension. -/
theorem isPointwise_alongId {a c : LocallyDiscrete C} (f : a ⟶ c) :
    (RightExtension.alongId f).IsPointwise := by
  refine ⟨(rightKan_iff _).2 fun s ↦ ?_, ?_⟩
  · have h := LocallyDiscrete.eq_of_hom s.counit
    rw [Strict.id_comp] at h
    exact h
  · intro d e g h m α hc
    unfold RightExtension.IsStableUnderPasting
    refine (rightKan_iff _).2 fun s ↦ ?_
    obtain ⟨u, i, i', -⟩ := hc.lift e (𝟙 e) m (eqToHom (by rw [Strict.id_comp, Strict.comp_id]))
    have h1 := LocallyDiscrete.eq_of_hom i.hom
    have h2 := LocallyDiscrete.eq_of_hom i'.hom
    have h3 := LocallyDiscrete.eq_of_hom s.counit
    change s.extension = m ≫ f
    calc s.extension = 𝟙 e ≫ s.extension := (Strict.id_comp _).symm
      _ = (u ≫ h) ≫ s.extension := by rw [h1]
      _ = u ≫ (g ≫ f) := by rw [Strict.assoc]; exact congrArg (u ≫ ·) h3
      _ = m ≫ f := by rw [← Strict.assoc, h2]

/-- In a locally discrete 2-category, the left extension of `f` along the identity is pointwise.
Catalogue: ht-def-colimit-of-a-diagram. -/
theorem leftIsPointwise_alongId {a c : LocallyDiscrete C} (f : a ⟶ c) :
    (LeftExtension.alongId f).IsPointwise := by
  refine ⟨(leftKan_iff _).2 fun s ↦ ?_, ?_⟩
  · have h := LocallyDiscrete.eq_of_hom s.unit
    rw [Strict.id_comp] at h
    exact h.symm
  · intro d e g h m α hc
    refine (leftKan_iff _).2 fun s ↦ ?_
    obtain ⟨u, i, i', -⟩ := hc.lift e m (𝟙 e) (eqToHom (by rw [Strict.id_comp, Strict.comp_id]))
    have h1 := LocallyDiscrete.eq_of_hom i.hom
    have h2 := LocallyDiscrete.eq_of_hom i'.hom
    have h3 := LocallyDiscrete.eq_of_hom s.unit
    change s.extension = m ≫ f
    calc s.extension = 𝟙 e ≫ s.extension := (Strict.id_comp _).symm
      _ = (u ≫ h) ≫ s.extension := by rw [h2]
      _ = u ≫ (g ≫ f) := by rw [Strict.assoc]; exact congrArg (u ≫ ·) h3.symm
      _ = m ≫ f := by rw [← Strict.assoc, h1]

end LocallyDiscrete

/-- The locally discrete 2-category on the multiplicative monoid `ℕ`. -/
abbrev N := LocallyDiscrete (SingleObj ℕ)

/-- Its object. -/
abbrev star : N := ⟨SingleObj.star ℕ⟩

/-- The 1-cell `n : ℕ`. -/
def nc (n : ℕ) : star ⟶ star := Discrete.mk (show SingleObj.star ℕ ⟶ SingleObj.star ℕ from n)

theorem nc_one_comp (x : star ⟶ star) : nc 1 ≫ x = x :=
  Discrete.ext (Nat.mul_one (show ℕ from x.as))

theorem nc_ne {m n : ℕ} (h : nc m = nc n) (hmn : m ≠ n) : False :=
  hmn (congrArg Discrete.as h)

/-- The right extension `1 ≫ 1 = 1` in `N`. -/
def t₁ : RightExtension (nc 1) (nc 1) := .mk (nc 1) (eqToHom rfl)

theorem t₁_isKan : Nonempty t₁.IsKan :=
  (rightKan_iff _).2 fun s ↦ by
    have h := LocallyDiscrete.eq_of_hom s.counit
    rw [nc_one_comp] at h
    exact h

/-- A right extension that is Kan but not stable under pasting with the square
`0 ≫ 0 = 0 ≫ 1` (the pasted extension of `0` along `0` is not unique). Fails if stability
ignores the square.
Catalogue: ht-def-stability-of-a-right-extension-diagram-under-pasting-with-a. -/
theorem not_isStableUnderPasting :
    Nonempty t₁.IsKan ∧
      ¬ t₁.IsStableUnderPasting (g := nc 0) (h := nc 0) (m := nc 0) (eqToHom rfl) := by
  refine ⟨t₁_isKan, fun hK ↦ ?_⟩
  have := (rightKan_iff _).1 hK (.mk (nc 5) (eqToHom rfl))
  exact nc_ne (n := 0) this (by decide)

/-- The Kan extension `t₁` is stable under pasting with the identity square.
Catalogue: ht-def-stability-of-a-right-extension-diagram-under-pasting-with-a. -/
theorem isStableUnderPasting_id :
    t₁.IsStableUnderPasting (g := nc 1) (h := nc 1) (m := nc 1) (𝟙 _) :=
  (rightKan_iff _).2 fun s ↦ by
    have h : nc 1 ≫ s.extension = nc 1 ≫ nc 1 := LocallyDiscrete.eq_of_hom s.counit
    exact (nc_one_comp _).symm.trans h

theorem not_isTwoTerminal_star : ¬ IsTwoTerminal star := fun hT ↦ by
  obtain ⟨U⟩ := (hT star).2 (nc 0) (nc 1)
  exact nc_ne (LocallyDiscrete.eq_of_hom U.default) (by decide)

/-- In `N` (whose object is not 2-terminal) no diagram has a limit, though the extension along
the identity is pointwise.
Catalogue: ht-def-limit-of-a-diagram. -/
theorem not_isDiagramLimit (n : ℕ) : ¬ (RightExtension.alongId (nc n)).IsDiagramLimit :=
  fun h ↦ by
    obtain ⟨U⟩ := (h.1 star).2 (nc 0) (nc 1)
    exact nc_ne (LocallyDiscrete.eq_of_hom U.default) (by decide)

/-- In `N` no diagram has a colimit.
Catalogue: ht-def-colimit-of-a-diagram. -/
theorem not_isDiagramColimit (n : ℕ) : ¬ (LeftExtension.alongId (nc n)).IsDiagramColimit :=
  fun h ↦ not_isTwoTerminal_star h.1

/-- 2-cells of `LocallyDiscrete (Discrete X)` are unique. -/
abbrev uniqueTwoCell {X : Type} {x y : LocallyDiscrete (Discrete X)} (u u' : x ⟶ y) :
    Unique (u ⟶ u') :=
  ⟨⟨eqToHom (Discrete.ext (Subsingleton.elim _ _))⟩, fun _ ↦ Subsingleton.elim _ _⟩

/-- The trivial 2-category. -/
abbrev D1 := LocallyDiscrete (Discrete PUnit.{1})

/-- Its object. -/
abbrev o : D1 := ⟨⟨PUnit.unit⟩⟩

theorem isTwoTerminal_o : IsTwoTerminal o := fun _ ↦
  ⟨⟨⟨eqToHom (Discrete.ext (Subsingleton.elim _ _))⟩⟩, fun u u' ↦ ⟨uniqueTwoCell u u'⟩⟩

/-- In the trivial 2-category the identity diagram has a limit.
Catalogue: ht-def-limit-of-a-diagram. -/
theorem isDiagramLimit_o : (RightExtension.alongId (𝟙 o)).IsDiagramLimit :=
  ⟨isTwoTerminal_o, isPointwise_alongId _⟩

/-- In the trivial 2-category the identity diagram has a colimit.
Catalogue: ht-def-colimit-of-a-diagram. -/
theorem isDiagramColimit_o : (LeftExtension.alongId (𝟙 o)).IsDiagramColimit :=
  ⟨isTwoTerminal_o, leftIsPointwise_alongId _⟩

section Discrete

/-- The homotopy 2-category of discrete ∞-categories (sets). -/
abbrev Dis := LocallyDiscrete (Type)

/-- The 1-cell of `Dis` given by a function. -/
def fc {X Y : Type} (f : X → Y) : (⟨X⟩ : Dis) ⟶ ⟨Y⟩ := Discrete.mk (TypeCat.ofHom f)

theorem ext_as {a b : Dis} {u v : a ⟶ b} (h : ∀ x, u.as x = v.as x) : u = v :=
  Discrete.ext (TypeCat.Hom.ext (by ext x; exact h x))

variable {X Y Z : Type} (f : X → Z) (g : Y → Z)

/-- The pullback of `f` and `g`: the comma ∞-category of discrete ∞-categories. -/
def Pb : Type := {p : X × Y // f p.1 = g p.2}

/-- The first leg of the comma square. -/
def pr₁ : (⟨Pb f g⟩ : Dis) ⟶ ⟨X⟩ := fc fun p ↦ p.1.1

/-- The second leg of the comma square. -/
def pr₂ : (⟨Pb f g⟩ : Dis) ⟶ ⟨Y⟩ := fc fun p ↦ p.1.2

theorem pb_comm : pr₁ f g ≫ fc f = pr₂ f g ≫ fc g :=
  ext_as fun p ↦ p.2

/-- The comma square of `f` and `g` in `Dis`. -/
def pbSq : pr₁ f g ≫ fc f ⟶ pr₂ f g ≫ fc g := eqToHom (pb_comm f g)

/-- The pullback square of sets is a comma square in the homotopy 2-category of discrete
∞-categories.
Catalogue: ht-def-pointwise-right-kan-extension. -/
theorem isWeakCommaSquare_pb : IsWeakCommaSquare (pbSq f g) where
  lift e s s' ψ := by
    have hψ := LocallyDiscrete.eq_of_hom ψ
    let u : e ⟶ ⟨Pb f g⟩ := Discrete.mk (TypeCat.ofHom fun x ↦ ⟨(s.as x, s'.as x),
      congrArg (fun w : e ⟶ ⟨Z⟩ ↦ w.as x) hψ⟩)
    exact ⟨u, eqToIso (ext_as fun _ ↦ rfl), eqToIso (ext_as fun _ ↦ rfl), Subsingleton.elim _ _⟩
  lift₂ e u u' τ τ' _ := by
    have h₁ := LocallyDiscrete.eq_of_hom τ
    have h₂ := LocallyDiscrete.eq_of_hom τ'
    refine ⟨eqToHom (ext_as fun x ↦ Subtype.ext (Prod.ext ?_ ?_)), Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩
    · exact congrArg (fun w : e ⟶ ⟨X⟩ ↦ w.as x) h₁
    · exact congrArg (fun w : e ⟶ ⟨Y⟩ ↦ w.as x) h₂
  conservative _ _ _ θ _ _ :=
    ⟨⟨eqToHom (LocallyDiscrete.eq_of_hom θ).symm, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

/-- The comma square of the parity map `ℕ → ℕ` with itself, in the homotopy 2-category of
discrete ∞-categories; its apex is the set of pairs of naturals of equal parity.
Catalogue: ht-def-pointwise-right-kan-extension. -/
theorem isWeakCommaSquare_parity :
    IsWeakCommaSquare (pbSq (fun n : ℕ ↦ n % 2) (fun n : ℕ ↦ n % 2)) :=
  isWeakCommaSquare_pb _ _

/-- In `Dis`, the square over `(𝟙 Bool, 𝟙 Bool)` with apex `∅` is not a comma square: the
identity square of `Bool` does not factor through `∅`. Fails if 1-cell induction is dropped.
Catalogue: ht-def-pointwise-right-kan-extension. -/
theorem not_isWeakCommaSquare_empty :
    ¬ IsWeakCommaSquare (𝟙 (fc (Empty.elim : Empty → Bool) ≫ 𝟙 (⟨Bool⟩ : Dis))) := fun h ↦ by
  obtain ⟨u, -⟩ := h.lift ⟨Bool⟩ (𝟙 _) (𝟙 _) (𝟙 _)
  exact (u.as true).elim

/-- In `Dis`, the square over `(𝟙 1, 𝟙 1)` with apex `Bool` is not a comma square: its legs do not
tell the two points of `Bool` apart. Fails if 2-cell induction is dropped.
Catalogue: ht-def-pointwise-right-kan-extension. -/
theorem not_isWeakCommaSquare_bool :
    ¬ IsWeakCommaSquare (𝟙 (fc (fun _ : Bool ↦ PUnit.unit) ≫ 𝟙 (⟨PUnit⟩ : Dis))) := fun h ↦ by
  obtain ⟨θ, -⟩ := h.lift₂ ⟨PUnit⟩ (fc fun _ ↦ true) (fc fun _ ↦ false)
    (eqToHom (ext_as fun _ ↦ rfl)) (eqToHom (ext_as fun _ ↦ rfl)) (Subsingleton.elim _ _)
  exact Bool.false_ne_true (congrArg (fun w : (⟨PUnit⟩ : Dis) ⟶ ⟨Bool⟩ ↦ w.as PUnit.unit)
    (LocallyDiscrete.eq_of_hom θ)).symm

/-- The point is 2-terminal in `Dis`. -/
theorem isTwoTerminal_unit : IsTwoTerminal (⟨PUnit⟩ : Dis) := fun _ ↦
  ⟨⟨Discrete.mk (TypeCat.ofHom fun _ ↦ PUnit.unit)⟩, fun _ _ ↦
    ⟨⟨⟨eqToHom (ext_as fun _ ↦ Subsingleton.elim _ _)⟩, fun _ ↦ Subsingleton.elim _ _⟩⟩⟩

/-- In `Dis` the empty ∞-category is not 2-terminal: no 1-cell reaches it from the point, although
any two 1-cells into it are related by a unique 2-cell. Fails if nonemptiness is dropped.
Catalogue: ht-def-limit-of-a-diagram. -/
theorem not_isTwoTerminal_empty : ¬ IsTwoTerminal (⟨Empty⟩ : Dis) := fun h ↦ by
  obtain ⟨u⟩ := (h ⟨PUnit⟩).1
  exact (u.as PUnit.unit).elim

theorem eq_of_subsingleton {E A : Dis} [Subsingleton A.as] (u v : E ⟶ A) : u = v :=
  ext_as fun _ ↦ Subsingleton.elim _ _

/-- A retract of the point in `Dis` is a singleton. -/
theorem subsingleton_of_retract {A : Dis} {i : (⟨PUnit⟩ : Dis) ⟶ A} {bang : A ⟶ ⟨PUnit⟩}
    (h : bang ≫ i = 𝟙 A) : Subsingleton A.as :=
  ⟨fun y y' ↦ by
    have hy := congrArg (fun w : A ⟶ A ↦ w.as y) h
    have hy' := congrArg (fun w : A ⟶ A ↦ w.as y') h
    exact hy.symm.trans ((congrArg i.as (Subsingleton.elim _ _)).trans hy')⟩

/-- Into a singleton of `Dis`, every right extension is pointwise. -/
theorem isPointwise_of_subsingleton {J K A : Dis} [Subsingleton A.as] {k : J ⟶ K} {f : J ⟶ A}
    (t : RightExtension k f) : t.IsPointwise :=
  ⟨(rightKan_iff _).2 fun _ ↦ eq_of_subsingleton _ _,
    fun _ _ _ _ _ _ _ ↦ (rightKan_iff _).2 fun _ ↦ eq_of_subsingleton _ _⟩

/-- Into a singleton of `Dis`, every left extension is pointwise. -/
theorem leftIsPointwise_of_subsingleton {J K A : Dis} [Subsingleton A.as] {k : J ⟶ K}
    {f : J ⟶ A} (t : LeftExtension k f) : t.IsPointwise :=
  ⟨(leftKan_iff _).2 fun _ ↦ eq_of_subsingleton _ _,
    fun _ _ _ _ _ _ _ ↦ (leftKan_iff _).2 fun _ ↦ eq_of_subsingleton _ _⟩

/-- Test, Proposition 9.4.10(ii), in the homotopy 2-category `Dis` of discrete ∞-categories: an
initial element `i ⊣ !` of `A` is the limit of the identity diagram `𝟙 A`, with limit cone the
counit of the adjunction.
Catalogue: ht-def-limit-of-a-diagram. -/
theorem isDiagramLimit_of_adjunction {A : Dis} (i : (⟨PUnit⟩ : Dis) ⟶ A) (bang : A ⟶ ⟨PUnit⟩)
    (adj : Bicategory.Adjunction i bang) :
    (RightExtension.mk i adj.counit : RightExtension bang (𝟙 A)).IsDiagramLimit :=
  haveI := subsingleton_of_retract (LocallyDiscrete.eq_of_hom adj.counit)
  ⟨isTwoTerminal_unit, isPointwise_of_subsingleton _⟩

/-- The empty diagram `∅ ⟶ A` of discrete ∞-categories has a limit iff `A` is a singleton: a limit
is a point of `A`, and it is a right extension only if it is the only point.
Catalogue: ht-def-limit-of-a-diagram. -/
theorem exists_isDiagramLimit_empty_iff (A : Type) :
    (∃ t : RightExtension (fc (Empty.elim : Empty → PUnit)) (fc (Empty.elim : Empty → A)),
      t.IsDiagramLimit) ↔ Nonempty (Unique A) := by
  constructor
  · rintro ⟨t, -, hK, -⟩
    refine ⟨⟨⟨t.extension.as PUnit.unit⟩, fun a ↦ ?_⟩⟩
    have := (rightKan_iff t).1 hK (.mk (fc fun _ ↦ a) (eqToHom (ext_as fun x ↦ x.elim)))
    exact congrArg (fun w : (⟨PUnit⟩ : Dis) ⟶ ⟨A⟩ ↦ w.as PUnit.unit) this
  · rintro ⟨_⟩
    exact ⟨.mk (fc fun _ ↦ default) (eqToHom (ext_as fun x ↦ x.elim)), isTwoTerminal_unit,
      isPointwise_of_subsingleton _⟩

/-- Test, Proposition 9.4.10(i), in `Dis`: a terminal element `! ⊣ t` of `A` is the colimit of
the identity diagram `𝟙 A`, with colimit cone the unit of the adjunction.
Catalogue: ht-def-colimit-of-a-diagram. -/
theorem isDiagramColimit_of_adjunction {A : Dis} (t : (⟨PUnit⟩ : Dis) ⟶ A) (bang : A ⟶ ⟨PUnit⟩)
    (adj : Bicategory.Adjunction bang t) :
    (LeftExtension.mk t adj.unit : LeftExtension bang (𝟙 A)).IsDiagramColimit :=
  haveI := subsingleton_of_retract (LocallyDiscrete.eq_of_hom adj.unit).symm
  ⟨isTwoTerminal_unit, leftIsPointwise_of_subsingleton _⟩

/-- The empty diagram `∅ ⟶ A` of discrete ∞-categories has a colimit iff `A` is a singleton.
Catalogue: ht-def-colimit-of-a-diagram. -/
theorem exists_isDiagramColimit_empty_iff (A : Type) :
    (∃ t : LeftExtension (fc (Empty.elim : Empty → PUnit)) (fc (Empty.elim : Empty → A)),
      t.IsDiagramColimit) ↔ Nonempty (Unique A) := by
  constructor
  · rintro ⟨t, -, hK, -⟩
    refine ⟨⟨⟨t.extension.as PUnit.unit⟩, fun a ↦ ?_⟩⟩
    have := (leftKan_iff t).1 hK (.mk (fc fun _ ↦ a) (eqToHom (ext_as fun x ↦ x.elim)))
    exact congrArg (fun w : (⟨PUnit⟩ : Dis) ⟶ ⟨A⟩ ↦ w.as PUnit.unit) this
  · rintro ⟨_⟩
    exact ⟨.mk (fc fun _ ↦ default) (eqToHom (ext_as fun x ↦ x.elim)), isTwoTerminal_unit,
      leftIsPointwise_of_subsingleton _⟩

end Discrete

end KanExtensionSanity
