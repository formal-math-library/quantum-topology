/-
Functors on disks whose values are products of the values at smaller objects.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Squares

/-!
# Pairing at jointly invertible picks

Let morphisms `p i : X ⟶ Xs i` be such that the functors of a functor on disks at them identify
its value at `X` with the product of the values at the `Xs i`.  Then maps and isomorphisms
of functors to the value at `X` are determined and given pick by pick.

* `DiskFunctor.picks`: the identification.
* `DiskFunctor.picks_hom_ext`, `DiskFunctor.picksIso`: maps are determined and given pick by pick.
* `DiskFunctor.square_path`: comparisons of squares are natural in paths of squares.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

universe v u vC uC

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} (F : DiskFunctor.{v, u} hC P)
  {ι ι' ι'' : Type} {X X' X'' : {D : C // P D}} {Xs : ι → {D : C // P D}}
  {Xs' : ι' → {D : C // P D}} {Xs'' : ι'' → {D : C // P D}}
  (p : ∀ i, X.1 ⟶ (Xs i).1) (p' : ∀ j, X'.1 ⟶ (Xs' j).1) (p'' : ∀ l, X''.1 ⟶ (Xs'' l).1)

/-- The functors of the picks, together. -/
abbrev picks : F.obj X ⥤ ∀ i, F.obj (Xs i) :=
  Functor.pi' fun i => (F.map X (Xs i)).obj ⟨p i⟩

/-- Maps are determined pick by pick. -/
theorem picks_hom_ext [(F.picks p).Faithful] {x y : F.obj X} {f g : x ⟶ y}
    (h : ∀ i, ((F.map X (Xs i)).obj ⟨p i⟩).map f = ((F.map X (Xs i)).obj ⟨p i⟩).map g) : f = g :=
  (F.picks p).map_injective (funext h)

section Iso

variable [(F.picks p).Full] [(F.picks p).Faithful] {A : Type*} [Category A] {G H : A ⥤ F.obj X}

/-- Functors to the value at `X` are isomorphic when they are so pick by pick. -/
def picksIso (e : ∀ i, G ⋙ (F.map X (Xs i)).obj ⟨p i⟩ ≅ H ⋙ (F.map X (Xs i)).obj ⟨p i⟩) :
    G ≅ H :=
  NatIso.ofComponents (fun z => (F.picks p).preimageIso (Pi.isoMk fun i => (e i).app z))
    fun {z z'} f => F.picks_hom_ext p fun i => by
      refine ((((F.map X (Xs i)).obj ⟨p i⟩).map_comp _ _).trans ?_).trans
        (((F.map X (Xs i)).obj ⟨p i⟩).map_comp _ _).symm
      exact ((congrArg (_ ≫ ·) (congrFun ((F.picks p).map_preimage _) i)).trans
        ((e i).hom.naturality f)).trans
          (congrArg (· ≫ _) (congrFun ((F.picks p).map_preimage _) i)).symm

@[simp]
theorem map_picksIso_hom (e : ∀ i, G ⋙ (F.map X (Xs i)).obj ⟨p i⟩ ≅
    H ⋙ (F.map X (Xs i)).obj ⟨p i⟩) (z : A) (i : ι) :
    ((F.map X (Xs i)).obj ⟨p i⟩).map ((F.picksIso p e).hom.app z) = (e i).hom.app z :=
  congrFun ((F.picks p).map_preimage _) i

end Iso

/-- The comparisons of commutative squares are natural in paths of squares. -/
theorem square_path {Y Y' : {D : C // P D}} {a₀ a₁ : X.1 ⟶ Y.1} (α : Path a₀ a₁)
    {b₀ b₁ : X'.1 ⟶ Y'.1} (β : Path b₀ b₁) (q : Y.1 ⟶ Y'.1) (r : X.1 ⟶ X'.1)
    (w₀ : a₀ ≫ q = r ≫ b₀) (w₁ : a₁ ≫ q = r ≫ b₁) (h : ∀ t, α t ≫ q = r ≫ β t) (x : F.obj X) :
    ((F.map Y Y').obj ⟨q⟩).map
          (((F.map X Y).map (X := ⟨a₀⟩) (Y := ⟨a₁⟩) (Path.Homotopic.Quotient.mk α)).app x) ≫
        (F.square a₁ q r b₁ w₁).hom.app x =
      (F.square a₀ q r b₀ w₀).hom.app x ≫
        ((F.map X' Y').map (X := ⟨b₀⟩) (Y := ⟨b₁⟩) (Path.Homotopic.Quotient.mk β)).app
          (((F.map X X').obj ⟨r⟩).obj x) := by
  have hp : pathPrecomp hC r β w₀.symm w₁.symm = pathPostcomp hC α q rfl rfl :=
    Path.ext (funext fun t => (h t).symm)
  have h₁ := F.mapComp_left α q rfl rfl x
  have h₂ := F.mapComp_right r β w₀.symm w₁.symm x
  rw [hp] at h₂
  rw [square_app, square_app, ← cancel_epi ((F.mapComp a₀ q (a₀ ≫ q) rfl).hom.app x),
    ← reassoc_of% h₁, Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app_assoc]
  exact h₂

variable [(F.picks p).IsEquivalence] [(F.picks p').IsEquivalence] [(F.picks p'').IsEquivalence]

variable (σ : ι' → ι) (b : ∀ j, (Xs (σ j)).1 ⟶ (Xs' j).1)

end FactorizationHomology.Bridge.DiskFunctor

end
