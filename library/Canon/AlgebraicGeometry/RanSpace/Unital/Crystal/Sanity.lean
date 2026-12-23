import Canon.AlgebraicGeometry.RanSpace.Unital.Crystal
import Canon.AlgebraicGeometry.RanSpace.Unital
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Order.Category.Preord
import Mathlib.CategoryTheory.Limits.Lattice
import Mathlib.CategoryTheory.Monoidal.OfHasFiniteProducts

universe v v₁ v₂ u u₁ u₂

open CategoryTheory Limits MonoidalCategory Opposite

noncomputable section

namespace AlgebraicGeometry.UnitalCrystal

section General

variable {𝒜 : Type u} [Category.{v} 𝒜] {D : 𝒜ᵒᵖ ⥤ Cat.{v₂, u₂}}
  [∀ S : 𝒜ᵒᵖ, MonoidalCategory (D.obj S)] {Y : 𝒜ᵒᵖ ⥤ Cat.{v₁, u₁}}

/-- Over a categorical prestack whose categories of points `Y(S)` are groupoids (the non-unital
`Ran`), every lax section is strict: `Γ^lax = Γ^strict`.
Catalogue: rt-def-lax-sections-crystal-categories-unital-ran-space. -/
theorem laxSections_isStrict_of_isIso (C : UnitalCrystal D Y)
    (hY : ∀ (S : 𝒜ᵒᵖ) (x x' : Y.obj S) (f : x ⟶ x'), IsIso f) (c : C.LaxSections) :
    LaxSection.isStrict C.cat c.obj :=
  fun _ _ φ => c.property φ (hY _ _ _ φ.fiber)

variable [∀ {S S' : 𝒜ᵒᵖ} (f : S ⟶ S'), (D.map f).toFunctor.Monoidal]

/-- For the unit crystal `D-mod_Y` every insertion of the unit is the identity of `D-mod(S)`.
Catalogue: rt-def-unital-crystal-categories-ran-space. -/
theorem unit_insUnit {S : 𝒜ᵒᵖ} {x₁ x₂ : Y.obj S} (α : x₁ ⟶ x₂) :
    (unit D Y).insUnit α = 𝟭 (D.obj S) := by
  change (D.map (𝟙 S)).toFunctor = 𝟭 (D.obj S)
  rw [D.map_id]
  rfl

/-- The unit crystal satisfies the standing right-adjoint assumption.
Catalogue: rt-def-standing-right-adjoint-assumption-crystal-categories-ran-unt. -/
theorem unit_rightAdjointAssumption : (unit D Y).RightAdjointAssumption := by
  intro S x₁ x₂ α
  refine ⟨𝟭 (D.obj S), ?_, (inferInstance : PreservesFilteredColimits (𝟭 (D.obj S)))⟩
  rw [unit_insUnit]
  exact ⟨Adjunction.id⟩

/-- For an adjunction `F ⊣ R` with `F` an equivalence, the adjoint transpose
`X → R Z` of `f : F X → Z` is invertible exactly when `f` is. -/
theorem isIso_homEquiv_iff_of_isEquivalence {A B : Type*} [Category A] [Category B]
    {F : A ⥤ B} {R : B ⥤ A} [F.IsEquivalence] (adj : F ⊣ R) {X : A} {Z : B}
    (f : F.obj X ⟶ Z) : IsIso (adj.homEquiv X Z f) ↔ IsIso f := by
  have := adj.isEquivalence_right_of_isEquivalence_left
  rw [Adjunction.homEquiv_unit, isIso_comp_left_iff]
  exact ⟨fun _ => isIso_of_reflects_iso f R, fun _ => inferInstance⟩

/-- The degenerate case of independence (GLC II §H.2.1): for the unit crystal `D-mod_Y`,
`ins.unit_α = id`, so `ins.unit_α^R ≅ id` and a lax section is independent exactly when its
structure maps `c_{S,x₁} → c_{S,x₂}` along the arrows of `Y(S)` are invertible
(`Vect_{Ran^untl,indep}` for `Y = Ran^untl`).
Catalogue: rt-def-independent-category-crystal-categories-ran-untl. -/
theorem unit_independent_iff (c : (unit D Y).LaxSections) :
    (unit D Y).independent unit_rightAdjointAssumption c ↔
      ∀ ⦃S : 𝒜ᵒᵖ⦄ ⦃x₁ x₂ : Y.obj S⦄ (α : x₁ ⟶ x₂),
        IsIso (c.obj.map ((Grothendieck.ι Y S).map α)) := by
  have hF : ∀ {S : 𝒜ᵒᵖ} {x₁ x₂ : Y.obj S} (α : x₁ ⟶ x₂),
      ((unit D Y).insUnit α).IsEquivalence := fun {S} _ _ α => by
    rw [unit_insUnit]
    exact (CategoryTheory.Equivalence.refl : D.obj S ≌ D.obj S).isEquivalence_functor
  constructor
  · intro h S x₁ x₂ α
    obtain ⟨R, ⟨adj⟩, -⟩ := unit_rightAdjointAssumption (D := D) (Y := Y) α
    have := hF α
    exact (isIso_homEquiv_iff_of_isEquivalence adj _).1 (h α R adj)
  · intro h S x₁ x₂ α R adj
    have := hF α
    exact (isIso_homEquiv_iff_of_isEquivalence adj _).2 (h α)

/-- The lax sections of the unit crystal over `Y` are the D-modules on `Y` (GLC II §H.2.4).
Catalogue: rt-def-lax-sections-crystal-categories-unital-ran-space. -/
theorem laxSections_unit_eq_dmod : (unit D Y).LaxSections = DMod D Y :=
  rfl

/-- The unital crystal underlying the unit crystal of categories is the unit crystal. -/
theorem ofCrystal_unit [ComplementaryLemmas.ModuleAction.IsCocompletePresheaf D] :
    ofCrystal (CrystalOfCategories.unit D Y) = unit D Y :=
  rfl

/-- A strict section of the unit crystal is a lax section.
Catalogue: rt-def-lax-sections-crystal-categories-unital-ran-space. -/
theorem strict_laxSections_unit (c : StrictGlobalSections (unit D Y).cat) :
    laxSections (unit D Y).cat c.obj :=
  fun _ _ φ _ => c.property φ

end General

namespace Toy

/-- The one test affine. -/
abbrev Pt : Type := Discrete PUnit.{1}

/-- The object `pt`. -/
abbrev pt : Ptᵒᵖ := op ⟨PUnit.unit⟩

/-- `D-mod(pt)` replaced by the unit monoidal category `Discrete PUnit`. -/
def trivD : Ptᵒᵖ ⥤ Cat.{0, 0} := (Functor.const _).obj (Cat.of (Discrete PUnit.{1}))

/-- The monoidal structure of `trivD(pt)`. -/
instance (S : Ptᵒᵖ) : MonoidalCategory (trivD.obj S) :=
  inferInstanceAs (MonoidalCategory (Discrete PUnit.{1}))

/-- The trivial action of `Discrete PUnit` on a category. -/
abbrev trivAct (A : Type*) [Category A] : MonoidalLeftAction (Discrete PUnit.{1}) A where
  actionObj _ a := a
  actionHomLeft _ a := 𝟙 a
  actionHomRight _ _ _ f := f
  actionAssocIso _ _ a := Iso.refl a
  actionUnitIso a := Iso.refl a

/-- The categorical prestack over `pt` with category of points `0 → 1`. -/
def twoY : Ptᵒᵖ ⥤ Cat.{0, 0} := (Functor.const _).obj (Cat.of (Fin 2))

/-- The point `0` of `twoY(pt)`. -/
abbrev p0 : twoY.obj pt := (0 : Fin 2)

/-- The point `1` of `twoY(pt)`. -/
abbrev p1 : twoY.obj pt := (1 : Fin 2)

/-- The arrow `0 → 1` of `twoY(pt)`, the toy `x₁ ⊆ x₂`. -/
def arr : p0 ⟶ p1 := (homOfLE (by decide) : (0 : Fin 2) ⟶ 1)

/-- The projection `∫ twoY ⥤ Fin 2` to the point. -/
def fib : Grothendieck twoY ⥤ Fin 2 where
  obj i := i.fiber
  map φ := homOfLE (leOfHom (X := Fin 2) φ.fiber)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `C(pt, 0) = A`, `C(pt, 1) = B`, `ins.unit_{0→1} = F`. -/
def twoCat {A B : Type} [Category.{0} A] [Category.{0} B] (F : A ⥤ B) :
    Grothendieck twoY ⥤ Cat.{0, 0} :=
  fib ⋙ ComposableArrows.mk₁ F.toCatHom

/-- The unital crystal over `twoY` with trivial `D-mod(pt)` and `ins.unit_{0→1} = F`. -/
def twoCrystal {A B : Type} [Category.{0} A] [Category.{0} B] (F : A ⥤ B) :
    UnitalCrystal trivD twoY where
  cat := twoCat F
  act _ := trivAct _
  actMap φ := NatIso.ofComponents (fun _ => Iso.refl _) fun {_ _} f => by
    show (𝟙 _ ≫ ((twoCat F).map φ).toFunctor.map f.2) ≫ 𝟙 _ =
      𝟙 _ ≫ ((twoCat F).map φ).toFunctor.map (𝟙 _ ≫ f.2)
    simp only [Category.id_comp, Category.comp_id]

variable {A B : Type} [Preorder A] [Preorder B]

/-- The lax section `(c₀, c₁, F c₀ ≤ c₁)` over `0 → 1`. -/
def sec (F : A ⥤ B) (c₀ : A) (c₁ : B) (f : F.obj c₀ ⟶ c₁) :
    LaxSection (ComposableArrows.mk₁ F.toCatHom) where
  obj
    | ⟨0, _⟩ => c₀
    | ⟨1, _⟩ => c₁
  map {j j'} φ := match j, j', φ with
    | ⟨0, _⟩, ⟨0, _⟩, _ => 𝟙 c₀
    | ⟨0, _⟩, ⟨1, _⟩, _ => f
    | ⟨1, _⟩, ⟨1, _⟩, _ => 𝟙 c₁
    | ⟨1, _⟩, ⟨0, _⟩, φ => (Nat.not_succ_le_zero 0 (Fin.le_def.1 (leOfHom φ))).elim
  map_id
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  map_comp {j j' j''} φ ψ := match j, j', j'', φ, ψ with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, _, _ => rfl
    | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, _, _ => rfl
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, _, _ => rfl
    | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, _, _ => rfl
    | ⟨1, _⟩, ⟨0, _⟩, _, φ, _ => (Nat.not_succ_le_zero 0 (Fin.le_def.1 (leOfHom φ))).elim
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, _, ψ => (Nat.not_succ_le_zero 0 (Fin.le_def.1 (leOfHom ψ))).elim
    | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, _, ψ => (Nat.not_succ_le_zero 0 (Fin.le_def.1 (leOfHom ψ))).elim

/-- The structure maps of `sec` between equal points are invertible. -/
theorem sec_isIso (F : A ⥤ B) (c₀ : A) (c₁ : B) (f : F.obj c₀ ⟶ c₁) :
    ∀ {j j' : Fin 2} (φ : j ⟶ j'), j = j' → IsIso ((sec F c₀ c₁ f).map φ)
  | ⟨0, _⟩, ⟨0, _⟩, _, _ => inferInstanceAs (IsIso (𝟙 c₀))
  | ⟨1, _⟩, ⟨1, _⟩, _, _ => inferInstanceAs (IsIso (𝟙 c₁))
  | ⟨0, _⟩, ⟨1, _⟩, _, h => (Nat.zero_ne_one (congrArg Fin.val h)).elim
  | ⟨1, _⟩, ⟨0, _⟩, _, h => (Nat.one_ne_zero (congrArg Fin.val h)).elim

/-- An arrow of `∫ twoY` with invertible fibre part lies over one point. -/
theorem fib_eq {i j : Grothendieck twoY} (φ : i ⟶ j) (hφ : IsIso φ.fiber) :
    fib.obj i = fib.obj j := by
  have g := inv φ.fiber
  exact le_antisymm (leOfHom (fib.map φ)) (leOfHom (X := Fin 2) g)

/-- `sec` as an object of `C^loc_{Ran^untl}` for `twoCrystal F`. -/
def lsec (F : A ⥤ B) (c₀ : A) (c₁ : B) (f : F.obj c₀ ⟶ c₁) : (twoCrystal F).LaxSections :=
  ⟨(LaxSection.pullback _ fib).obj (sec F c₀ c₁ f),
    fun _ _ φ hφ => sec_isIso F c₀ c₁ f (fib.map φ) (fib_eq φ hφ)⟩

/-- The constant functor `A ⥤ B` at `b`. -/
def constF (b : B) : A ⥤ B := (monotone_const : Monotone fun _ : A => b).functor

/-- A constant functor between preorders preserves filtered colimits. -/
theorem constF_preservesFilteredColimits (b : B) :
    PreservesFilteredColimits (constF (A := A) b) :=
  ⟨fun J _ _ => ⟨fun {_} => ⟨fun {_} _ => ⟨{
    desc := fun s => s.ι.app (IsFiltered.nonempty (C := J)).some
    fac := fun _ _ => rfl
    uniq := fun _ _ _ => Subsingleton.elim _ _ }⟩⟩⟩⟩

/-- The Galois connection `const ⊥ ⊣ const ⊤` on `Bool`. -/
theorem gcBot : GaloisConnection (fun _ : Bool => (⊥ : Bool)) (fun _ => ⊤) :=
  fun _ _ => ⟨fun _ => le_top, fun _ => bot_le⟩

/-- An arrow out of `⊤` in `Bool` is invertible. -/
theorem isIso_of_top {y : Bool} (g : (⊤ : Bool) ⟶ y) : IsIso g := ⟨⟨homOfLE le_top, rfl, rfl⟩⟩

/-- An arrow into `⊥` in `Bool` is invertible. -/
theorem isIso_of_bot {x : Bool} (g : x ⟶ (⊥ : Bool)) : IsIso g := ⟨⟨homOfLE bot_le, rfl, rfl⟩⟩

/-- The toy crystal with `ins.unit_{0→1} = const ⊥ : Bool → Bool`. -/
abbrev botC : UnitalCrystal trivD twoY := twoCrystal (constF (A := Bool) (⊥ : Bool))

/-- An insertion of the unit need not be an equivalence: a unital crystal with
`ins.unit_{0→1} = const ⊥ : Bool → Bool`.
Catalogue: rt-def-unital-crystal-categories-ran-space. -/
theorem exists_insUnit_not_isEquivalence :
    ∃ C : UnitalCrystal trivD twoY, ¬ (C.insUnit arr).IsEquivalence :=
  ⟨{ cat := twoCat (constF (A := Bool) (⊥ : Bool))
     act := fun _ => trivAct _
     actMap := (twoCrystal (constF (A := Bool) (⊥ : Bool))).actMap }, fun h => by
    obtain ⟨a, ⟨e⟩⟩ := @Functor.EssSurj.mem_essImage _ _ _ _ _ h.essSurj (⊤ : Bool)
    exact absurd (leOfHom (X := Bool) e.inv) (by decide : ¬ ((⊤ : Bool) ≤ ⊥))⟩

/-- The toy unit sheaf (`ins.unit = id` on `Bool`): `C^loc_{Ran^untl}` has an object whose
structure map `c₀ → c₁` is not invertible; it is the lax `D-mod(Ran^untl)`, not `Γ_strict`.
Catalogue: rt-def-lax-sections-crystal-categories-unital-ran-space. -/
theorem exists_laxSection_not_isIso : ∃ c : (twoCrystal (𝟭 Bool)).LaxSections,
    ¬ IsIso (c.obj.map ((Grothendieck.ι twoY pt).map arr)) :=
  ⟨lsec (𝟭 Bool) ⊥ ⊤ (homOfLE bot_le), fun h => by
    obtain ⟨g, -⟩ := h.out
    exact absurd (leOfHom (X := Bool) g) (by decide : ¬ ((⊤ : Bool) ≤ ⊥))⟩

/-- The toy crystal with `ins.unit_{0→1} = const ⊥` satisfies the standing assumption: the
right adjoint `const ⊤` is continuous.
Catalogue: rt-def-standing-right-adjoint-assumption-crystal-categories-ran-unt. -/
theorem botC_rightAdjointAssumption : botC.RightAdjointAssumption := by
  intro S x₁ x₂ α
  obtain ⟨n₁, h₁⟩ := x₁
  obtain ⟨n₂, h₂⟩ := x₂
  rcases n₁ with _ | _ | n₁ <;> rcases n₂ with _ | _ | n₂
  · exact ⟨𝟭 Bool, ⟨Adjunction.id⟩, (inferInstance : PreservesFilteredColimits (𝟭 Bool))⟩
  · exact ⟨(constF (A := Bool) (B := Bool) ⊤ : Bool ⥤ Bool), ⟨gcBot.adjunction⟩,
      constF_preservesFilteredColimits (A := Bool) (B := Bool) ⊤⟩
  · omega
  · exact (Nat.not_succ_le_zero 0 (Fin.le_def.1 (leOfHom (X := Fin 2) α))).elim
  · exact ⟨𝟭 Bool, ⟨Adjunction.id⟩, (inferInstance : PreservesFilteredColimits (𝟭 Bool))⟩
  all_goals omega

/-- If `ins.unit_{0→1} = const ⊤ : Bool → Bool` (not a left adjoint: it does not preserve the
initial object), the standing assumption fails.
Catalogue: rt-def-standing-right-adjoint-assumption-crystal-categories-ran-unt. -/
theorem topC_not_rightAdjointAssumption :
    ¬ (twoCrystal (constF (A := Bool) (⊤ : Bool))).RightAdjointAssumption := by
  intro h
  obtain ⟨R, ⟨adj⟩, -⟩ := h arr
  have := leOfHom (X := Bool)
    ((adj.homEquiv (⊥ : Bool) (⊥ : Bool)).symm (homOfLE (X := Bool) bot_le))
  exact absurd this (by decide : ¬ ((⊤ : Bool) ≤ ⊥))

/-- `L : Bool → ℕ∞`, `false ↦ ⊥`, `true ↦ ⊤`. -/
def lω (b : Bool) : WithTop ℕ := if b then ⊤ else ⊥

/-- `L` is monotone. -/
theorem lω_mono : Monotone lω := by
  intro a b h
  cases a <;> cases b
  · exact le_rfl
  · exact bot_le
  · exact absurd h (by decide)
  · exact le_rfl

/-- The chain `n ↦ n` in `ℕ∞`. -/
def chain : ℕ ⥤ WithTop ℕ :=
  Monotone.functor (f := (WithTop.some : ℕ → WithTop ℕ)) fun _ _ h => WithTop.coe_le_coe.2 h

/-- An upper bound of all `n ∈ ℕ` in `ℕ∞` is `⊤`. -/
theorem eq_top_of_forall_coe_le (x : WithTop ℕ) (hx : ∀ n : ℕ, WithTop.some n ≤ x) : x = ⊤ := by
  cases x with
  | top => rfl
  | coe m => exact absurd (WithTop.coe_le_coe.1 (hx (m + 1))) (by omega)

/-- The cocone `n ≤ ⊤` of the chain. -/
def chainCocone : Cocone chain where
  pt := ⊤
  ι := { app := fun _ => homOfLE le_top, naturality := fun _ _ _ => rfl }

/-- `⊤ = sup_n n` in `ℕ∞`. -/
def chainIsColimit : IsColimit chainCocone where
  desc s := homOfLE (eq_top_of_forall_coe_le s.pt fun n => leOfHom (X := WithTop ℕ) (s.ι.app n)).ge
  fac _ _ := rfl
  uniq _ _ _ := rfl

/-- If `ins.unit_{0→1} = L : Bool → ℕ∞` (`false ↦ ⊥`, `true ↦ ⊤`), its right adjoint
`b ↦ [b = ⊤]` exists but does not preserve the filtered colimit `sup_n n = ⊤`, so the standing
assumption fails: continuity is not automatic.
Catalogue: rt-def-standing-right-adjoint-assumption-crystal-categories-ran-unt. -/
theorem omegaC_not_rightAdjointAssumption :
    ¬ (twoCrystal lω_mono.functor).RightAdjointAssumption := by
  intro h
  obtain ⟨R, ⟨adj⟩, hR⟩ := h arr
  have hR' : PreservesColimitsOfShape ℕ R := hR.preserves_filtered_colimits ℕ
  have h1 : ∀ n : ℕ, lω (R.obj (WithTop.some n)) ≤ WithTop.some n := fun n =>
    leOfHom (X := WithTop ℕ)
      ((adj.homEquiv (R.obj (WithTop.some n)) (WithTop.some n)).symm (𝟙 _))
  have h2 : ∀ n : ℕ, @LE.le Bool _ (R.obj (WithTop.some n)) false := fun n => by
    cases hb : R.obj (WithTop.some n)
    · exact le_rfl
    · have := h1 n
      rw [hb] at this
      exact absurd this (WithTop.not_top_le_coe n)
  let s : Cocone (chain ⋙ R) :=
    { pt := (false : Bool)
      ι := { app := fun n => homOfLE (X := Bool) (h2 n)
             naturality := fun _ _ _ => rfl } }
  have h3 := leOfHom (X := Bool)
    (adj.homEquiv (true : Bool) (⊤ : WithTop ℕ) (homOfLE (X := WithTop ℕ) le_top))
  have h4 := leOfHom (X := Bool)
    (((hR'.preservesColimit (K := chain)).preserves chainIsColimit).some.desc s)
  exact absurd (h3.trans h4) (by decide : ¬ ((true : Bool) ≤ false))

/-- For `ins.unit_{0→1} = const ⊥` on `Bool`, the section `(⊤, ⊤)` is independent (its transpose
`⊤ → R(⊤)` is invertible) although its structure map `⊥ → ⊤` is not invertible.
Catalogue: rt-def-independent-category-crystal-categories-ran-untl. -/
theorem exists_independent_not_isIso : ∃ c : botC.LaxSections,
    botC.independent botC_rightAdjointAssumption c ∧
      ¬ IsIso (c.obj.map ((Grothendieck.ι twoY pt).map arr)) := by
  refine ⟨lsec _ (⊤ : Bool) (⊤ : Bool) (homOfLE bot_le), ?_, fun h => ?_⟩
  · intro S x₁ x₂ α R adj
    obtain ⟨n₁, h₁⟩ := x₁
    rcases n₁ with _ | _ | n₁
    · exact isIso_of_top _
    · exact isIso_of_top _
    · omega
  · obtain ⟨g, -⟩ := h.out
    exact absurd (leOfHom (X := Bool) g) (by decide : ¬ ((⊤ : Bool) ≤ ⊥))

/-- For `ins.unit_{0→1} = const ⊥` on `Bool`, the section `(⊥, ⊥)` has invertible structure map
`⊥ → ⊥` but is not independent: its transpose `⊥ → const ⊤ (⊥) = ⊤` is not invertible.
Catalogue: rt-def-independent-category-crystal-categories-ran-untl. -/
theorem exists_isIso_not_independent : ∃ c : botC.LaxSections,
    IsIso (c.obj.map ((Grothendieck.ι twoY pt).map arr)) ∧
      ¬ botC.independent botC_rightAdjointAssumption c := by
  refine ⟨lsec _ (⊥ : Bool) (⊥ : Bool) (homOfLE le_rfl), isIso_of_bot _, fun h => ?_⟩
  obtain ⟨g, -⟩ := (h arr (constF (A := Bool) (B := Bool) ⊤ : Bool ⥤ Bool) gcBot.adjunction).out
  exact absurd (leOfHom (X := Bool) g) (by decide : ¬ ((⊤ : Bool) ≤ ⊥))

end Toy

namespace RanLine

open AlgebraicGeometry.Prestack

/-- The base `B = Spec ℚ`. -/
abbrev baseQ : Scheme.{0} := Spec (CommRingCat.of ℚ)

/-- The affine line `𝔸¹_ℚ = Spec ℚ[t] → Spec ℚ`. -/
def lineQ : Spec (CommRingCat.of (Polynomial ℚ)) ⟶ baseQ :=
  Spec.map (CommRingCat.ofHom Polynomial.C)

/-- `T ↦` the poset of non-empty finite subsets of `T` under inclusion, by images (as
in `RanSpace.Unital.Structure`, outside this module's imports). -/
def nonemptyFinsetsPreord : Type ⥤ Preord.{0} where
  obj T := Preord.of {s : Set T // s.Finite ∧ s.Nonempty}
  map f := Preord.ofHom
    ⟨fun s => ⟨f '' s.1, s.2.1.image f, s.2.2.image f⟩, fun _ _ h => Set.image_mono h⟩
  map_id _ := Preord.ext fun s => Subtype.ext (Set.image_id s.1)
  map_comp f g := Preord.ext fun s => Subtype.ext (Set.image_comp g f s.1)

/-- The unital Ran space `Ran^untl(𝔸¹_ℚ)`: `Ran^untl(S)` is the poset of non-empty
finite subsets of `Maps_B(S, X_dR)`, with an arrow `x₁ → x₂` iff `x₁ ⊆ x₂`. -/
def ranUntl : (AffineOver baseQ)ᵒᵖ ⥤ Cat.{0, 0} :=
  redPointsOver lineQ ⋙ nonemptyFinsetsPreord ⋙ preordToCat

/-- The coefficient categories, constantly `Vect_ℚ` with identity transitions
(D-modules on affine schemes are not in Mathlib). -/
def vectQ : (AffineOver baseQ)ᵒᵖ ⥤ Cat.{0, 1} :=
  (Functor.const _).obj (Cat.of (ModuleCat.{0} ℚ))

/-- `vectQ(S) = Vect_ℚ` is monoidal under `⊗_ℚ`. -/
instance (S : (AffineOver baseQ)ᵒᵖ) : MonoidalCategory (vectQ.obj S) :=
  inferInstanceAs (MonoidalCategory (ModuleCat.{0} ℚ))

/-- The transitions of `vectQ` (identities) are monoidal. -/
instance {S S' : (AffineOver baseQ)ᵒᵖ} (f : S ⟶ S') : (vectQ.map f).toFunctor.Monoidal :=
  inferInstanceAs (𝟭 (ModuleCat.{0} ℚ)).Monoidal

/-- The unit unital crystal over the unital Ran space `Ran^untl(𝔸¹_ℚ)` of `𝔸¹_ℚ → Spec ℚ`:
`C(S, x) = Vect_ℚ` acting on itself by `⊗_ℚ`, the transitions and every `ins.unit_{x₁ ⊆ x₂}`
the identity (the unit crystal `D-mod_{Ran^untl}` of GLC II §H.1.1, p. 415, with constant
coefficients `Vect_ℚ` in place of `D-mod(S)`).
Catalogue: rt-def-unital-crystal-categories-ran-space. -/
def unitCrystal : UnitalCrystal vectQ ranUntl :=
  unit vectQ ranUntl

end RanLine

namespace Union

open Toy

/-- `Ran^untl(Bool)`, the poset of non-empty (finite) subsets of `Bool` under inclusion. -/
abbrev FinNE : Type := {s : Set Bool // s.Finite ∧ s.Nonempty}

/-- `Set Bool` as a monoid under union, unit `∅`. -/
def SetUnion : Type := Set Bool

/-- The union monoid structure on `SetUnion`. -/
instance : CommMonoid SetUnion where
  mul A B := Set.union (α := Bool) A B
  one := (∅ : Set Bool)
  mul_assoc := Set.union_assoc (α := Bool)
  one_mul := Set.empty_union (α := Bool)
  mul_one := Set.union_empty (α := Bool)
  mul_comm := Set.union_comm (α := Bool)

/-- The coefficients `D(pt) = Discrete (Set Bool)`, monoidal under union. -/
def unionD : Ptᵒᵖ ⥤ Cat.{0, 0} := (Functor.const _).obj (Cat.of (Discrete SetUnion))

/-- The monoidal structure of `unionD(pt)`. -/
instance (S : Ptᵒᵖ) : MonoidalCategory (unionD.obj S) :=
  inferInstanceAs (MonoidalCategory (Discrete SetUnion))

/-- The prestack over `pt` with category of points `Ran^untl(Bool)`. -/
def finY : Ptᵒᵖ ⥤ Cat.{0, 0} := (Functor.const _).obj (Cat.of FinNE)

/-- The projection `∫ finY ⥤ Ran^untl(Bool)` to the point. -/
def fibU : Grothendieck finY ⥤ FinNE where
  obj i := i.fiber
  map φ := homOfLE (leOfHom (X := FinNE) φ.fiber)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Arrows of `Discrete (Set Bool)` are unique. -/
theorem discHom_ext {A B : Discrete SetUnion} (f g : A ⟶ B) : f = g := Subsingleton.elim _ _

/-- `ins.unit_{S⊆T} = (· ∪ (T \ S))` on `Discrete (Set Bool)`. -/
def insU (S T : FinNE) : Discrete SetUnion ⥤ Discrete SetUnion :=
  Discrete.functor fun A => ⟨Set.union (α := Bool) A (T.1 \ S.1)⟩

/-- `A ∪ (U \ S) = (A ∪ (T \ S)) ∪ (U \ T)` for `S ⊆ T ⊆ U`. -/
theorem union_diff_trans {A S T U : Set Bool} (hST : S ⊆ T) (hTU : T ⊆ U) :
    A ∪ (U \ S) = (A ∪ (T \ S)) ∪ (U \ T) := by
  ext x
  have h1 := @hST x
  have h2 := @hTU x
  simp only [Set.mem_union, Set.mem_sdiff]
  by_cases hx : x ∈ T <;> tauto

/-- `S ↦ Discrete (Set Bool)`, `(S ⊆ T) ↦ ins.unit_{S⊆T}`. -/
def unionCat : FinNE ⥤ Cat.{0, 0} where
  obj _ := Cat.of (Discrete SetUnion)
  map {S T} _ := (insU S T).toCatHom
  map_id S := by
    show (insU S S).toCatHom = (𝟭 (Discrete SetUnion)).toCatHom
    congr 1
    refine CategoryTheory.Functor.ext (fun A => Discrete.ext ?_) fun _ _ _ => discHom_ext _ _
    show Set.union (α := Bool) A.as (S.1 \ S.1) = A.as
    rw [Set.sdiff_self]
    exact Set.union_empty _
  map_comp {S T U} f g := by
    show (insU S U).toCatHom = (insU S T ⋙ insU T U).toCatHom
    congr 1
    refine CategoryTheory.Functor.ext (fun A => Discrete.ext ?_) fun _ _ _ => discHom_ext _ _
    show Set.union (α := Bool) A.as (U.1 \ S.1) =
      Set.union (α := Bool) (Set.union (α := Bool) A.as (T.1 \ S.1)) (U.1 \ T.1)
    exact union_diff_trans (A := A.as) (leOfHom f) (leOfHom g)

/-- The unital crystal over `Ran^untl(Bool)` (one test affine `pt`) with `C(S) = D(pt) =
Discrete (Set Bool)`, `D(pt)` acting on `C(S)` by union, the transitions `C(S) → C(T)` along
`S ⊆ T` the insertions of the unit `ins.unit_{S⊆T} = (· ∪ (T \ S))`, strictly functorial, not
equivalences for `S ⊊ T` (`unionCrystal_insUnit_not_isEquivalence`). A sanity model only: over
one test affine the `D`-transitions and the pullback part of `actMap` are identities; the labelled
MODEL is `Fam.famCrystal`.
Catalogue: rt-def-unital-crystal-categories-ran-space. -/
def unionCrystal : UnitalCrystal unionD finY where
  cat := fibU ⋙ unionCat
  act _ := selfLeftAction (Discrete SetUnion)
  actMap _ := NatIso.ofComponents
    (fun _ => eqToIso (Discrete.ext (Set.union_assoc (α := Bool) _ _ _).symm))
    fun _ => discHom_ext _ _

/-- The point `{false}` of `Ran^untl(Bool)`. -/
def s0 : finY.obj pt := (⟨{false}, Set.toFinite _, Set.singleton_nonempty _⟩ : FinNE)

/-- The point `{false, true}` of `Ran^untl(Bool)`. -/
def s01 : finY.obj pt := (⟨Set.univ, Set.toFinite _, Set.univ_nonempty⟩ : FinNE)

/-- The arrow `{false} ⊊ {false, true}` of `Ran^untl(Bool)`. -/
def incl : s0 ⟶ s01 := homOfLE (X := FinNE) (Set.subset_univ _)

/-- `true ∈ {false, true} \ {false}`. -/
theorem true_mem_diff : true ∈ (Set.univ \ {false} : Set Bool) :=
  ⟨Set.mem_univ _, fun h => Bool.noConfusion (Set.mem_singleton_iff.1 h)⟩

/-- In the model `unionCrystal`, `ins.unit_{{false}⊆{false,true}} = (· ∪ {true})` is not an
equivalence: `∅` is not in its essential image.
Catalogue: rt-def-unital-crystal-categories-ran-space. -/
theorem unionCrystal_insUnit_not_isEquivalence :
    ¬ (unionCrystal.insUnit incl).IsEquivalence := fun h => by
  obtain ⟨a, ⟨e⟩⟩ := @Functor.EssSurj.mem_essImage _ _ _ _ _ h.essSurj
    (⟨(∅ : Set Bool)⟩ : Discrete SetUnion)
  have he : Set.union (α := Bool) a.as (Set.univ \ {false}) = ∅ := Discrete.eq_of_hom e.hom
  have : true ∈ Set.union (α := Bool) a.as (Set.univ \ {false}) := Or.inr true_mem_diff
  rw [he] at this
  exact this

/-- The coefficients `D(pt) = Set Bool` ordered by inclusion (a category with
non-invertible arrows), monoidal under the coproduct `∪`. -/
def setD : Ptᵒᵖ ⥤ Cat.{0, 0} := (Functor.const _).obj (Cat.of (Set Bool))

/-- The monoidal structure of `setD(pt)` (coproduct, unit `∅`). -/
instance (S : Ptᵒᵖ) : MonoidalCategory (setD.obj S) :=
  monoidalOfHasFiniteCoproducts (Set Bool)

/-- The transitions of `setD` (identities) are monoidal. -/
instance {S S' : Ptᵒᵖ} (f : S ⟶ S') : (setD.map f).toFunctor.Monoidal :=
  inferInstanceAs (𝟭 (setD.obj S)).Monoidal

/-- Arrows of `Set Bool` (ordered by inclusion) are unique. -/
theorem setHom_ext {A B : Set Bool} (f g : A ⟶ B) : f = g := Subsingleton.elim _ _

/-- The tautological lax section `(pt, S) ↦ S ∈ Set Bool`, `S ⊆ T` along `S ⊆ T`. -/
def tautSec : LaxSection (Grothendieck.forget finY ⋙ setD) where
  obj i := ((i.fiber : FinNE).1 : Set Bool)
  map φ := homOfLE (X := Set Bool) (leOfHom (X := FinNE) φ.fiber)
  map_id _ := setHom_ext _ _
  map_comp _ _ := setHom_ext _ _

/-- `tautSec` is invertible along arrows of `∫ finY` with invertible fibre part. -/
theorem tautSec_laxSections : laxSections (unit setD finY).cat tautSec := fun _ _ φ hφ => by
  obtain ⟨g, -⟩ := hφ.out
  exact ⟨⟨homOfLE (X := Set Bool) (leOfHom (X := FinNE) g), setHom_ext _ _, setHom_ext _ _⟩⟩

/-- For the unit crystal of `D(pt) = Set Bool` over `Ran^untl(Bool)` (a prestack with
non-invertible arrows), `C^loc_{Ran^untl}` has an object, `S ↦ S`, whose structure map along
`{false} ⊊ {false, true}` is not invertible; it is a lax section which is not strict.
Catalogue: rt-def-lax-sections-crystal-categories-unital-ran-space. -/
theorem exists_unit_laxSection_not_isIso : ∃ c : (unit setD finY).LaxSections,
    ¬ IsIso (c.obj.map ((Grothendieck.ι finY pt).map incl)) :=
  ⟨⟨tautSec, tautSec_laxSections⟩, fun h => by
    obtain ⟨g, -⟩ := h.out
    exact absurd (leOfHom (X := Set Bool) g true_mem_diff.1) fun h' =>
      true_mem_diff.2 h'⟩

end Union

namespace Fam

/-- Arrows of a discrete category are unique. -/
theorem discHom_eq {α : Type} {A B : Discrete α} (f g : A ⟶ B) : f = g := Subsingleton.elim _ _

/-- `Set S` as a monoid under union, unit `∅`. -/
def USet (S : Type) : Type := Set S

/-- The union monoid structure on `USet S`. -/
instance (S : Type) : CommMonoid (USet S) where
  mul A B := Set.union (α := S) A B
  one := (∅ : Set S)
  mul_assoc := Set.union_assoc (α := S)
  one_mul := Set.empty_union (α := S)
  mul_one := Set.union_empty (α := S)
  mul_comm := Set.union_comm (α := S)

/-- The coefficients over the test category `Type`: `D(S) = Discrete (Set S)`, monoidal
under union, and `D(f) = f⁻¹` (preimage) along `f : S' → S`. -/
def famD : Typeᵒᵖ ⥤ Cat.{0, 0} where
  obj S := Cat.of (Discrete (USet S.unop))
  map f := (Discrete.functor fun M : USet _ =>
    (⟨Set.preimage (fun s => f.unop s) M⟩ : Discrete (USet _))).toCatHom
  map_id S := by
    show (Discrete.functor _).toCatHom = (𝟭 (Discrete (USet S.unop))).toCatHom
    congr 1
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => discHom_eq _ _
  map_comp _ _ := by
    show (Discrete.functor _).toCatHom = (Discrete.functor _ ⋙ Discrete.functor _).toCatHom
    congr 1

/-- The monoidal structure (union) of `famD(S)`. -/
instance (S : Typeᵒᵖ) : MonoidalCategory (famD.obj S) :=
  inferInstanceAs (MonoidalCategory (Discrete (USet S.unop)))

/-- The prestack over `Type` constant at `Ran^untl(Bool)`. -/
def famY : Typeᵒᵖ ⥤ Cat.{0, 0} := (Functor.const _).obj (Cat.of Union.FinNE)

/-- The action `M · c = (M × Bool) ∪ c` of `Set S` on `Set (S × Bool)`. -/
def famActObj {S : Type} (M : Set S) (c : Set (S × Bool)) : Set (S × Bool) :=
  M ×ˢ Set.univ ∪ c

/-- `famActObj` is associative in `M` for `∪`. -/
theorem famAct_assoc {S : Type} (M M' : Set S) (c : Set (S × Bool)) :
    famActObj (M ∪ M') c = famActObj M (famActObj M' c) := by
  rw [famActObj, famActObj, famActObj, Set.union_prod, Set.union_assoc]

/-- `(∅ × Bool) ∪ c = c`. -/
theorem famAct_one {S : Type} (c : Set (S × Bool)) : famActObj (∅ : Set S) c = c := by
  rw [famActObj, Set.empty_prod, Set.empty_union]

/-- The action of `D(S) = Discrete (Set S)` on `Discrete (Set (S × Bool))`,
`M · c = (M × Bool) ∪ c`. -/
abbrev famAct (S : Type) :
    MonoidalLeftAction (Discrete (USet S)) (Discrete (Set (S × Bool))) where
  actionObj M c := ⟨famActObj M.as c.as⟩
  actionHomLeft f c := eqToHom (by rw [Discrete.eq_of_hom f])
  actionHomRight M _ _ f := eqToHom (by rw [Discrete.eq_of_hom f])
  actionAssocIso M M' c := eqToIso (Discrete.ext (famAct_assoc M.as M'.as c.as))
  actionUnitIso c := eqToIso (Discrete.ext (famAct_one c.as))
  actionHom_def _ _ := discHom_eq _ _
  actionHomRight_id _ _ := discHom_eq _ _
  id_actionHomLeft _ _ := discHom_eq _ _
  actionHom_comp _ _ _ _ := discHom_eq _ _
  actionAssocIso_hom_naturality _ _ _ := discHom_eq _ _
  actionUnitIso_hom_naturality _ := discHom_eq _ _
  whiskerLeft_actionHomLeft := by intros; exact discHom_eq _ _
  whiskerRight_actionHomLeft := by intros; exact discHom_eq _ _
  associator_actionHom _ _ _ _ := discHom_eq _ _
  leftUnitor_actionHom _ _ := discHom_eq _ _
  rightUnitor_actionHom _ _ := discHom_eq _ _

/-- The transition `c ↦ (f × id)⁻¹ c ∪ (S' × (x' \ x))` along `(f, x ⊆ x')`. -/
def famTrans {S S' : Type} (f : S' → S) (x x' : Set Bool) (c : Set (S × Bool)) :
    Set (S' × Bool) :=
  {p | (f p.1, p.2) ∈ c} ∪ Set.univ ×ˢ (x' \ x)

/-- `famTrans` along `(id, x ⊆ x)` is the identity. -/
theorem famTrans_id {S : Type} (x : Set Bool) (c : Set (S × Bool)) :
    famTrans (fun s : S => s) x x c = c := by
  rw [famTrans, Set.sdiff_self, Set.prod_empty, Set.union_empty]
  rfl

/-- `famTrans` is functorial for `x ⊆ x' ⊆ x''`. -/
theorem famTrans_comp {S S' S'' : Type} (f : S' → S) (g : S'' → S') {x x' x'' : Set Bool}
    (hx : x ⊆ x') (hx' : x' ⊆ x'') (c : Set (S × Bool)) :
    famTrans (fun s => f (g s)) x x'' c = famTrans g x' x'' (famTrans f x x' c) := by
  ext ⟨s, b⟩
  have h1 := @hx b
  have h2 := @hx' b
  simp only [famTrans, Set.mem_union, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and,
    Set.mem_sdiff]
  by_cases hb : b ∈ x' <;> tauto

/-- `famTrans f x x' (M · c) = f⁻¹ M · famTrans f x x' c`. -/
theorem famTrans_act {S S' : Type} (f : S' → S) (x x' : Set Bool) (M : Set S)
    (c : Set (S × Bool)) :
    famActObj (Set.preimage f M) (famTrans f x x' c) = famTrans f x x' (famActObj M c) := by
  ext ⟨s, b⟩
  simp only [famActObj, famTrans, Set.mem_union, Set.mem_preimage, Set.mem_prod, Set.mem_univ,
    and_true, Set.mem_ofPred_eq]
  tauto

/-- `(S, x) ↦ Discrete (Set (S × Bool))`, `(f, x ⊆ x') ↦ famTrans f x x'`. -/
def famCat : Grothendieck famY ⥤ Cat.{0, 0} where
  obj i := Cat.of (Discrete (Set (i.base.unop × Bool)))
  map {i j} φ := (Discrete.functor fun c : Set (i.base.unop × Bool) =>
    (⟨famTrans (fun s => φ.base.unop s) (i.fiber : Union.FinNE).1 (j.fiber : Union.FinNE).1
      c⟩ : Discrete (Set (j.base.unop × Bool)))).toCatHom
  map_id i := by
    show (Discrete.functor _).toCatHom = (𝟭 (Discrete (Set (i.base.unop × Bool)))).toCatHom
    congr 1
    refine CategoryTheory.Functor.ext (fun c => Discrete.ext ?_) fun _ _ _ => discHom_eq _ _
    exact famTrans_id _ c.as
  map_comp {i j k} φ ψ := by
    show (Discrete.functor _).toCatHom = (Discrete.functor _ ⋙ Discrete.functor _).toCatHom
    congr 1
    refine CategoryTheory.Functor.ext (fun c => Discrete.ext ?_) fun _ _ _ => discHom_eq _ _
    exact famTrans_comp (fun s => φ.base.unop s) (fun s => ψ.base.unop s)
      (leOfHom (X := Union.FinNE) φ.fiber) (leOfHom (X := Union.FinNE) ψ.fiber) c.as

/-- The unital crystal over the test category `Type` (arrows: all maps `f : S' → S`) and the
prestack `Y` constant at `Ran^untl(Bool)`: coefficients `D(S) = Discrete (Set S)`, monoidal under
`∪`, with `D(f) = f⁻¹` (not all equivalences: `famD_map_not_isEquivalence`);
`C(S, x) = Discrete (Set (S × Bool))` with `D(S)` acting by `M · c = (M × Bool) ∪ c`; the
transition along `(f, x ⊆ x')` is `c ↦ (f × id)⁻¹ c ∪ (S' × (x' \ x))`, strictly functorial,
`D`-linear on the nose (`actMap` an `eqToIso`), and along `{false} ⊊ {false, true}` the
insertion of the unit is not an equivalence (`famCrystal_insUnit_not_isEquivalence`).
Catalogue: rt-def-unital-crystal-categories-ran-space. -/
def famCrystal : UnitalCrystal famD famY where
  cat := famCat
  act i := famAct i.base.unop
  actMap {i j} φ := NatIso.ofComponents
    (fun X => eqToIso (Discrete.ext (by
      change famActObj (Set.preimage (fun s => φ.base.unop s) X.1.as) _ = _
      change _ = famTrans (fun s => φ.base.unop s) (i.fiber : Union.FinNE).1
        (j.fiber : Union.FinNE).1 (famActObj X.1.as X.2.as)
      exact famTrans_act (fun s => φ.base.unop s)
        (i.fiber : Union.FinNE).1 (j.fiber : Union.FinNE).1 X.1.as X.2.as)))
    fun _ => discHom_eq (α := Set (j.base.unop × Bool)) _ _

/-- The map `Bool → Unit` as an arrow `Unit ⟶ Bool` of `Typeᵒᵖ`. -/
def toUnit : op PUnit.{1} ⟶ op Bool := (TypeCat.ofHom fun _ : Bool => PUnit.unit).op

/-- In the model `famCrystal`, the coefficient transition `D(f) = f⁻¹ : Discrete (Set Unit) →
Discrete (Set Bool)` along `f : Bool → Unit` is not an equivalence: `{true}` is not a preimage.
Catalogue: rt-def-unital-crystal-categories-ran-space. -/
theorem famD_map_not_isEquivalence : ¬ (famD.map toUnit).toFunctor.IsEquivalence := fun h => by
  obtain ⟨a, ⟨e⟩⟩ := @Functor.EssSurj.mem_essImage _ _ _ _ _ h.essSurj
    (⟨({true} : Set Bool)⟩ : Discrete (USet Bool))
  have he : Set.preimage (fun _ : Bool => PUnit.unit) a.as = {true} := Discrete.eq_of_hom e.hom
  have h1 : true ∈ Set.preimage (fun _ : Bool => PUnit.unit) a.as := by rw [he]; rfl
  have h2 : false ∈ ({true} : Set Bool) := by rw [← he]; exact h1
  exact Bool.noConfusion (Set.mem_singleton_iff.1 h2)

/-- The test object `Unit`. -/
abbrev ptT : Typeᵒᵖ := op PUnit.{1}

/-- The point `{false}` of `famY(Unit) = Ran^untl(Bool)`. -/
def t0 : famY.obj ptT := (⟨{false}, Set.toFinite _, Set.singleton_nonempty _⟩ : Union.FinNE)

/-- The point `{false, true}` of `famY(Unit)`. -/
def t01 : famY.obj ptT := (⟨Set.univ, Set.toFinite _, Set.univ_nonempty⟩ : Union.FinNE)

/-- The arrow `{false} ⊊ {false, true}` of `famY(Unit)`. -/
def inclT : t0 ⟶ t01 := homOfLE (X := Union.FinNE) (Set.subset_univ _)

/-- In the model `famCrystal`, `ins.unit_{{false}⊆{false,true}} = (· ∪ (Unit × {true}))` on
`Discrete (Set (Unit × Bool))` is not an equivalence: `∅` is not in its essential image.
Catalogue: rt-def-unital-crystal-categories-ran-space. -/
theorem famCrystal_insUnit_not_isEquivalence :
    ¬ (famCrystal.insUnit inclT).IsEquivalence := fun h => by
  obtain ⟨a, ⟨e⟩⟩ := @Functor.EssSurj.mem_essImage _ _ _ _ _ h.essSurj
    (⟨(∅ : Set (PUnit × Bool))⟩ : Discrete (Set (PUnit × Bool)))
  have he := Discrete.eq_of_hom e.hom
  have : ((PUnit.unit, true) : PUnit × Bool) ∈ ((famCrystal.insUnit inclT).obj a).as :=
    Or.inr ⟨trivial, Union.true_mem_diff⟩
  rw [he] at this
  exact this

end Fam

namespace VectRan

open Toy

variable (P : Type) (V : Type u₂) [Category.{v₂} V] [MonoidalCategory V]

/-- `Ran^untl(P)`, the non-empty finite subsets of `P` under inclusion. -/
abbrev FinNE : Type := {S : Finset P // S.Nonempty}

/-- The prestack over `pt` with category of points `Ran^untl(P)`. -/
def ranY : Ptᵒᵖ ⥤ Cat.{0, 0} := (Functor.const _).obj (Cat.of (FinNE P))

/-- The coefficients, constantly `V`. -/
def constD : Ptᵒᵖ ⥤ Cat.{v₂, u₂} := (Functor.const _).obj (Cat.of V)

/-- The monoidal structure of `constD(pt) = V`. -/
instance (S : Ptᵒᵖ) : MonoidalCategory ((constD V).obj S) :=
  inferInstanceAs (MonoidalCategory V)

/-- The transitions of `constD` (identities) are monoidal. -/
instance {S S' : Ptᵒᵖ} (f : S ⟶ S') : ((constD V).map f).toFunctor.Monoidal :=
  inferInstanceAs (𝟭 V).Monoidal

variable {P}

/-- The projection `∫ ranY ⥤ Ran^untl(P)` to the point. -/
def fibR : Grothendieck (ranY P) ⥤ FinNE P where
  obj i := i.fiber
  map φ := homOfLE (leOfHom (X := FinNE P) φ.fiber)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Arrows of `∫ ranY` are unique. -/
theorem hom_eq {i j : Grothendieck (ranY P)} (φ ψ : i ⟶ j) : φ = ψ :=
  Grothendieck.ext _ _ (Subsingleton.elim _ _) (by
    have key : ∀ (a b : FinNE P) (f g : a ⟶ b), f = g := fun _ _ _ _ => Subsingleton.elim _ _
    exact key _ _ _ _)

variable (P)

/-- The restriction `C^loc_{Ran^untl,indep} → Vect_{Ran^untl,indep}` along `pt`. -/
def restrictIndep : (unit (constD V) (ranY P)).IndependentCategory unit_rightAdjointAssumption ⥤
    VectRanUntlIndep P (Cat.of V) :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ ObjectProperty.ι _ ⋙
    LaxSection.pullback _ (Grothendieck.ι (ranY P) pt))
    fun s _ _ φ => (unit_independent_iff s.obj).1 s.property φ

variable {P V}

/-- The pullback of a strict section of `V` over `Ran^untl(P)` to `∫ ranY`, an
independent lax section of the unit crystal. -/
def extendIndep (t : VectRanUntlIndep P (Cat.of V)) :
    (unit (constD V) (ranY P)).IndependentCategory unit_rightAdjointAssumption :=
  ⟨⟨(LaxSection.pullback _ fibR).obj t.obj, fun _ _ φ _ => t.property (fibR.map φ)⟩,
    (unit_independent_iff _).2 fun _ _ _ _ => t.property (fibR.map _)⟩

/-- The restriction is faithful. -/
instance : (restrictIndep P V).Faithful where
  map_injective {s s'} f g h := by
    refine ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
      (LaxSection.Hom.ext (funext fun i => ?_)))
    exact congrArg (fun τ => τ.hom.app i.fiber) h

/-- The restriction is full. -/
instance : (restrictIndep P V).Full where
  map_surjective {s s'} g := by
    refine ⟨ObjectProperty.homMk (ObjectProperty.homMk
      ⟨fun i => g.hom.app i.fiber, fun {i j} φ => ?_⟩), rfl⟩
    rw [hom_eq φ ((Grothendieck.ι (ranY P) pt).map (fibR.map φ))]
    exact g.hom.naturality (fibR.map φ)

/-- The restriction is essentially surjective, with inverse `extendIndep`. -/
instance : (restrictIndep P V).EssSurj where
  mem_essImage t := ⟨extendIndep t, ⟨eqToIso (ObjectProperty.FullSubcategory.ext
    (LaxSection.ext_of_heq rfl fun _ _ _ => t.obj.map_heq (Subsingleton.elim _ _)))⟩⟩

/-- The restriction is an equivalence. -/
instance : (restrictIndep P V).IsEquivalence where

variable (P V)

/-- For the unit crystal of `V` over the one-point model of `Ran^untl(P)`, the independent
category `C^loc_{Ran^untl,indep}` is `Vect_{Ran^untl,indep}` (`VectRanUntlIndep`, fibre `V`),
GLC II §H.2.1.
Catalogue: rt-def-independent-category-crystal-categories-ran-untl. -/
theorem independentCategory_equiv :
    Nonempty ((unit (constD V) (ranY P)).IndependentCategory unit_rightAdjointAssumption ≌
      VectRanUntlIndep P (Cat.of V)) :=
  ⟨(restrictIndep P V).asEquivalence⟩

end VectRan

end AlgebraicGeometry.UnitalCrystal

namespace AlgebraicGeometry.Ran

/-- The point `{n}` of `Ran(ℕ)`. -/
def single (n : ℕ) : Points ℕ := ⟨{n}, Set.toFinite _, Set.singleton_nonempty n⟩

/-- The point `{0, 1}` of `Ran(ℕ)`. -/
def pair01 : Points ℕ := ⟨{0, 1}, Set.toFinite _, Set.insert_nonempty 0 {1}⟩

/-- The support of the empty subset of `Ran(Σ)` is empty.
Catalogue: rt-def-independent-opens. -/
theorem support_empty : support (∅ : Set (Points ℕ)) = ∅ := by
  simp only [support, Set.biUnion_empty]

/-- `{{0}}` and `{{1}}` are independent in `Ran(ℕ)`.
Catalogue: rt-def-independent-opens. -/
theorem independent_single : Independent {single 0} {single 1} := by
  simp only [Independent, support, Set.biUnion_singleton]
  show Disjoint ({0} : Set ℕ) {1}
  exact Set.disjoint_singleton.2 (by decide)

/-- `{{0, 1}}` and `{{1}}` are not independent (although disjoint as subsets of `Ran(ℕ)`).
Catalogue: rt-def-independent-opens. -/
theorem not_independent_pair : ¬ Independent {pair01} {single 1} := by
  simp only [Independent, support, Set.biUnion_singleton]
  show ¬ Disjoint ({0, 1} : Set ℕ) {1}
  exact fun h => Set.disjoint_singleton_right.1 h (Or.inr rfl)

/-- For independent `U, V`, the union map `U × V → U ⋆ V ⊆ Ran(Σ)` is injective.
Catalogue: rt-def-independent-opens. -/
theorem starMap_injective {M : Type u} {U V : Set (Points M)} (h : Independent U V) :
    Function.Injective (starMap U V) := by
  have key : ∀ {A B P Q : Set M}, A ⊆ P → B ⊆ Q → Disjoint P Q → (A ∪ B) ∩ P = A := by
    intro A B P Q hA hB hPQ
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union]
    constructor
    · rintro ⟨hx | hx, hxP⟩
      · exact hx
      · exact absurd (hB hx) (Set.disjoint_left.1 hPQ hxP)
    · intro hx
      exact ⟨Or.inl hx, hA hx⟩
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩ hxy
  have hW : x.1 ∪ y.1 = x'.1 ∪ y'.1 := congrArg Subtype.val hxy
  have sx : x.1 ⊆ support U := Set.subset_biUnion_of_mem (u := fun z : Points M => z.1) hx
  have sx' : x'.1 ⊆ support U := Set.subset_biUnion_of_mem (u := fun z : Points M => z.1) hx'
  have sy : y.1 ⊆ support V := Set.subset_biUnion_of_mem (u := fun z : Points M => z.1) hy
  have sy' : y'.1 ⊆ support V := Set.subset_biUnion_of_mem (u := fun z : Points M => z.1) hy'
  have e1 : x.1 = x'.1 :=
    calc x.1 = (x.1 ∪ y.1) ∩ support U := (key sx sy h).symm
      _ = (x'.1 ∪ y'.1) ∩ support U := by rw [hW]
      _ = x'.1 := key sx' sy' h
  have e2 : y.1 = y'.1 :=
    calc y.1 = (y.1 ∪ x.1) ∩ support V := (key sy sx h.symm).symm
      _ = (y'.1 ∪ x'.1) ∩ support V := by rw [Set.union_comm, hW, Set.union_comm]
      _ = y'.1 := key sy' sx' h.symm
  exact Prod.ext (Subtype.ext (Subtype.ext e1)) (Subtype.ext (Subtype.ext e2))

end AlgebraicGeometry.Ran
