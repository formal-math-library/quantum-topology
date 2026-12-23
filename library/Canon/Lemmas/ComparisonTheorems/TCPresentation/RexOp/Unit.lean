/-
The category of finite-dimensional vector spaces is the unit for functors of several variables.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.RexOp.Cells
import Canon.Lemmas.Links.TensorCategory.VectActionExact
import Canon.Lemmas.TensorCat.UnitGenerated
import Mathlib.Algebra.Category.FGModuleCat.Colimits
import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall

/-!
# The unit for functors of several variables

Over a field `k`, the line in the category of finite-dimensional vector spaces is a universal
object: the right exact linear functors from this category to a finitely cocomplete linear category
`D` are the objects of `D`, and the natural transformations between them are the morphisms between
these objects.

## Main results

* `existsUnique_natTrans_app_unit`: the natural transformations between two linear functors on the
  category of finite-dimensional vector spaces are the morphisms between their values at the line.
* `RexOp.exists_lineHom_comp_iso`, `RexOp.existsUnique_lineHom_whiskerLeft_eq`: the 1-cell
  `RexOp.lineHom k` from the empty family to the category of finite-dimensional vector spaces, which
  stands for the line, is universal.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace ComparisonTheorems.TCPresentation

/-- A natural transformation between linear functors on the category of finite-dimensional vector
spaces is determined by its component at the line, and every morphism between the values at the line
is such a component. -/
theorem existsUnique_natTrans_app_unit {k : Type w} [Field k] {D : Type u} [Category.{v} D]
    [Preadditive D] [Linear k D] (F G : FGModuleCat.{w} k ⥤ D) [F.Additive] [F.Linear k]
    [G.Additive] [G.Linear k]
    (a : F.obj (𝟙_ (FGModuleCat.{w} k)) ⟶ G.obj (𝟙_ (FGModuleCat.{w} k))) :
    ∃! θ : F ⟶ G, θ.app (𝟙_ (FGModuleCat.{w} k)) = a := by
  choose n π ι h using TensorCat.fgModuleCat_exists_unit_decomposition (k := k)
  have comm : ∀ e : 𝟙_ (FGModuleCat.{w} k) ⟶ 𝟙_ (FGModuleCat.{w} k),
      F.map e ≫ a = a ≫ G.map e := fun e => by
    obtain ⟨c, rfl⟩ := TensorCat.fgModuleCat_unit_end_exists_smul k e
    rw [F.map_smul, G.map_smul, F.map_id, G.map_id, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id]
  let t : ∀ V, F.obj V ⟶ G.obj V := fun V => ∑ i, F.map (π V i) ≫ a ≫ G.map (ι V i)
  have ht : ∀ {V W : FGModuleCat.{w} k} (f : V ⟶ W), F.map f ≫ t W = t V ≫ G.map f :=
    fun {V W} f => by
      have h₁ : F.map f ≫ t W =
          ∑ i, ∑ j, F.map (π V i) ≫ a ≫ G.map (ι V i ≫ f ≫ π W j ≫ ι W j) := by
        simp only [t, Preadditive.comp_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have e : f ≫ π W j = ∑ i, π V i ≫ ι V i ≫ f ≫ π W j := by
          simp only [← Category.assoc]
          rw [← Preadditive.sum_comp, ← Preadditive.sum_comp, h V, Category.id_comp]
        rw [← Category.assoc, ← F.map_comp, e, F.map_sum, Preadditive.sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        have e' := comm (ι V i ≫ f ≫ π W j)
        rw [F.map_comp, Category.assoc, ← Category.assoc (F.map (ι V i ≫ f ≫ π W j)), e']
        simp only [Functor.map_comp, Category.assoc]
      rw [h₁]
      simp only [t, Preadditive.sum_comp, Category.assoc]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← G.map_comp, ← Preadditive.comp_sum, ← Preadditive.comp_sum, ← G.map_sum,
        ← Preadditive.comp_sum, ← Preadditive.comp_sum, h W, Category.comp_id]
  have ht₁ : t (𝟙_ _) = a := by
    have e : ∀ i, F.map (π (𝟙_ _) i) ≫ a ≫ G.map (ι (𝟙_ _) i) =
        a ≫ G.map (π (𝟙_ _) i ≫ ι (𝟙_ _) i) := fun i => by
      rw [← Category.assoc, comm, Category.assoc, G.map_comp]
    simp only [t]
    rw [Finset.sum_congr rfl fun i _ => e i, ← Preadditive.comp_sum, ← G.map_sum, h, G.map_id,
      Category.comp_id]
  refine ⟨{ app := t, naturality := fun V W f => ht f }, ht₁, fun θ hθ => ?_⟩
  ext V
  change θ.app V = t V
  have e : θ.app V = ∑ i, F.map (π V i ≫ ι V i) ≫ θ.app V := by
    rw [← Preadditive.sum_comp, ← F.map_sum, h V, F.map_id, Category.id_comp]
  rw [e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [F.map_comp, Category.assoc, θ.naturality, hθ]

namespace RexOp

/-- The category of finitely generated modules over a commutative ring `k`, as a finitely cocomplete
`k`-linear category. -/
noncomputable abbrev fgModules (k : Type w) [CommRing k] : RexCat.{w, w, w + 1} k where
  carrier := FGModuleCat.{w} k

variable (k : Type w) [Field k]

/-- The 1-cell from the empty family to the category of finite-dimensional vector spaces that stands
for the line. -/
noncomputable def lineHom : empty k ⟶ one (fgModules k) :=
  Hom.ofObj (D := fgModules k) (𝟙_ (FGModuleCat.{w} k))

variable {k} {D : RexCat.{w, w, w + 1} k}

/-- Every 1-cell from the empty family to a category is, up to isomorphism, the composite of the
line with a right exact linear functor. -/
theorem exists_lineHom_comp_iso (g : empty k ⟶ one D) :
    ∃ h : one (fgModules k) ⟶ one D, h.index (0 : Fin 1) = some (0 : Fin 1) ∧
      Nonempty (lineHom k ≫ h ≅ g) := by
  have : HasFiniteBiproducts (D : Type (w + 1)) := HasFiniteBiproducts.of_hasFiniteCoproducts
  refine ⟨Hom.ofFunctor (Published.TensorCategory.copowerRight (k := k) (Hom.toObj g))
    (Published.TensorCategory.isRightExactLinear_copowerRight _), rfl, ?_⟩
  rw [← Hom.ofObj_toObj g]
  exact ⟨isoMk (NatIso.ofComponents (fun x => Pi.isoMk fun _ =>
    Published.TensorCategory.copowerUnit (Hom.toObj g)) fun {x y} f => by
      obtain rfl : x = y := funext fun i => i.elim0
      obtain rfl : f = 𝟙 _ := funext fun i => i.elim0
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
        Category.comp_id]) (funext fun i => i.elim0)⟩

/-- The 2-cells between the composites of the line with two right exact linear functors are induced
by exactly one 2-cell between the functors. -/
theorem existsUnique_lineHom_whiskerLeft_eq (h h' : one (fgModules k) ⟶ one D)
    (hh : h.index (0 : Fin 1) = some (0 : Fin 1)) (hh' : h'.index (0 : Fin 1) = some (0 : Fin 1))
    (β : lineHom k ≫ h ⟶ lineHom k ≫ h') :
    ∃! θ : h ⟶ h', Bicategory.whiskerLeft (lineHom k) θ = β := by
  obtain ⟨_, _, -⟩ := Hom.rexFunctors_toFunctor h hh
  obtain ⟨_, _, -⟩ := Hom.rexFunctors_toFunctor h' hh'
  obtain ⟨θ, hθ, huniq⟩ := existsUnique_natTrans_app_unit (Hom.toFunctor h) (Hom.toFunctor h')
    (β.natTrans.app (fun i => i.elim0) (0 : Fin 1))
  have hi : h.index = h'.index := funext fun j => by
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
    exact hh.trans hh'.symm
  obtain ⟨η, hη, hη'⟩ := Hom.existsUnique_toFunctor hi θ
  refine ⟨η, ?_, fun η' h'' => hη' η' ?_⟩
  · refine hom₂_ext (NatTrans.ext (funext fun x => funext fun j => ?_))
    obtain rfl : x = fun i => i.elim0 := funext fun i => i.elim0
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
    exact (hη _).trans hθ
  · let θ' : Hom.toFunctor h ⟶ Hom.toFunctor h' :=
      Functor.whiskerLeft _ (Functor.whiskerRight η'.natTrans _)
    have e : θ' = θ := huniq θ' (by rw [← h'']; rfl)
    exact NatTrans.congr_app e

end RexOp

end ComparisonTheorems.TCPresentation
