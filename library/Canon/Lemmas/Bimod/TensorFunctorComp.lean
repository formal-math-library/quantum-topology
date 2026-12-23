/-
Composites of tensor functors.
-/
import Canon.CategoryTheory.Monoidal.Module.RelativeTensor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

/-!
# Identity and composite tensor functors

The identity functor of the left modules over `R` is `R ⊗_R -`, and when a bimodule `L` is
exhibited as `N' ⊗_S N` the composite of `N ⊗_R -` and `N' ⊗_S -` is `L ⊗_R -`.

* `Bimod.tensorFunctorDataId R`: the projections of the identity functor, the actions.
* `Bimod.TensorFunctorData.comp`: the projections of a composite.
-/

universe v u

open CategoryTheory Limits MonoidalCategory MonoidalRightAction Functor.LaxRightLinear
open scoped MonObj

namespace Bimod

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] {R S U : Mon A}

/-- The identity functor is the tensor product with the regular bimodule. -/
noncomputable def tensorFunctorDataId (R : Mon A) :
    TensorFunctorData (Bimod.regular R) (𝟭 (Mod A R.X)) where
  π X := ModObj.smul (M := R.X) (X := X.X)
  balanced X := (ModObj.mul_smul_self R.X X.X).trans (Category.assoc _ _ _).symm
  isColimit X := Cofork.IsColimit.mk _ (fun c => (λ_ X.X).inv ≫ η[R.X] ▷ X.X ≫ c.π)
    (fun c => by
      have hc : μ[R.X] ▷ X.X ≫ c.π =
          (α_ R.X R.X X.X).hom ≫ R.X ◁ ModObj.smul (M := R.X) (X := X.X) ≫ c.π :=
        c.condition.trans (Category.assoc _ _ _)
      change ModObj.smul (M := R.X) (X := X.X) ≫ (λ_ X.X).inv ≫ η[R.X] ▷ X.X ≫ c.π = c.π
      have key : ∀ {Z : A} (k : R.X ⊗ X.X ⟶ Z), μ[R.X] ▷ X.X ≫ k =
          (α_ R.X R.X X.X).hom ≫ R.X ◁ ModObj.smul (M := R.X) (X := X.X) ≫ k →
          ModObj.smul (M := R.X) (X := X.X) ≫ (λ_ X.X).inv ≫ η[R.X] ▷ X.X ≫ k = k := by
        intro Z k hk
        calc ModObj.smul (M := R.X) (X := X.X) ≫ (λ_ X.X).inv ≫ η[R.X] ▷ X.X ≫ k
            = (λ_ (R.X ⊗ X.X)).inv ≫
                (𝟙_ A ◁ ModObj.smul (M := R.X) (X := X.X) ≫ η[R.X] ▷ X.X) ≫ k := by monoidal
          _ = (λ_ (R.X ⊗ X.X)).inv ≫
                (η[R.X] ▷ (R.X ⊗ X.X) ≫ R.X ◁ ModObj.smul (M := R.X) (X := X.X)) ≫ k := by
              rw [whisker_exchange]
          _ = (λ_ (R.X ⊗ X.X)).inv ≫ (α_ (𝟙_ A) R.X X.X).inv ≫ η[R.X] ▷ R.X ▷ X.X ≫
                ((α_ R.X R.X X.X).hom ≫ R.X ◁ ModObj.smul (M := R.X) (X := X.X) ≫ k) := by
              monoidal
          _ = (λ_ (R.X ⊗ X.X)).inv ≫ (α_ (𝟙_ A) R.X X.X).inv ≫
                (η[R.X] ▷ R.X ≫ μ[R.X]) ▷ X.X ≫ k := by
              rw [← hk, comp_whiskerRight_assoc]
          _ = k := by rw [MonObj.one_mul]; monoidal
      exact key _ hc)
    (fun c m hm => by
      change ModObj.smul (M := R.X) (X := X.X) ≫ m = c.π at hm
      rw [← hm]
      erw [ModObj.one_smul_self_assoc, Iso.inv_hom_id_assoc])
  π_smul X := (ModObj.mul_smul_self_flip X.X).trans rfl
  naturality f := f.isModHom.smul_hom.symm
  π_μᵣ X a := by
    change (α_ R.X X.X a).inv ≫ ModObj.smul (M := R.X) (X := X.X) ▷ a ≫ 𝟙 _ =
      (α_ R.X X.X a).inv ≫ ModObj.smul (M := R.X) (X := X.X) ▷ a
    rw [Category.comp_id]

namespace TensorFunctorData

variable {N : Bimod S R} {N' : Bimod U S} {L : Bimod U R}
  {G : Mod A R.X ⥤ Mod A S.X} {G' : Mod A S.X ⥤ Mod A U.X}
  [G.RightLinear A] [G'.RightLinear A]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  (T : TensorFunctorData N G) (T' : TensorFunctorData N' G')
  {p : N'.X ⊗ N.X ⟶ L.X}
  {hp : N'.actRight ▷ N.X ≫ p = ((α_ N'.X S.X N.X).hom ≫ N'.X ◁ N.actLeft) ≫ p}
  (hcol : IsColimit (Cofork.ofπ p hp))

/-- The map `(N' ⊗ N) ⊗ X ⟶ N' ⊗_S (N ⊗_R X)`. -/
def compAux (X : Mod A R.X) : (N'.X ⊗ N.X) ⊗ X.X ⟶ (G'.obj (G.obj X)).X :=
  (α_ N'.X N.X X.X).hom ≫ N'.X ◁ T.π X ≫ T'.π (G.obj X)

omit [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The map `(N' ⊗ N) ⊗ X ⟶ N' ⊗_S (N ⊗_R X)` identifies the middle actions. -/
theorem compAux_balanced (X : Mod A R.X) :
    N'.actRight ▷ N.X ▷ X.X ≫ compAux T T' X =
      ((α_ N'.X S.X N.X).hom ≫ N'.X ◁ N.actLeft) ▷ X.X ≫ compAux T T' X := by
  calc N'.actRight ▷ N.X ▷ X.X ≫ compAux T T' X
      = (α_ (N'.X ⊗ S.X) N.X X.X).hom ≫ (N'.actRight ▷ (N.X ⊗ X.X) ≫ N'.X ◁ T.π X) ≫
          T'.π (G.obj X) := by unfold compAux; monoidal
    _ = (α_ (N'.X ⊗ S.X) N.X X.X).hom ≫ (N'.X ⊗ S.X) ◁ T.π X ≫
          (N'.actRight ▷ (G.obj X).X ≫ T'.π (G.obj X)) := by
        rw [← whisker_exchange, Category.assoc]
    _ = (α_ (N'.X ⊗ S.X) N.X X.X).hom ≫ (α_ N'.X S.X (N.X ⊗ X.X)).hom ≫
          N'.X ◁ (S.X ◁ T.π X ≫ ModObj.smul (M := S.X) (X := (G.obj X).X)) ≫
            T'.π (G.obj X) := by rw [T'.balanced]; monoidal
    _ = _ := by rw [T.π_smul]; unfold compAux; monoidal

/-- The projection `L ⊗ X ⟶ N' ⊗_S (N ⊗_R X)`. -/
noncomputable def compπ (X : Mod A R.X) : L.X ⊗ X.X ⟶ (G'.obj (G.obj X)).X :=
  Cofork.IsColimit.desc (isColimitCoforkMapOfIsColimit (tensorRight X.X) hp hcol)
    (compAux T T' X) (compAux_balanced T T' X)

omit [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)] in
@[reassoc]
theorem whiskerRight_compπ (X : Mod A R.X) :
    p ▷ X.X ≫ compπ T T' hcol X = compAux T T' X :=
  Cofork.IsColimit.π_desc' (isColimitCoforkMapOfIsColimit (tensorRight X.X) hp hcol) _ _

variable (hl : U.X ◁ p ≫ L.actLeft = (α_ U.X N'.X N.X).inv ≫ N'.actLeft ▷ N.X ≫ p)
  (hr : p ▷ R.X ≫ L.actRight = (α_ N'.X N.X R.X).hom ≫ N'.X ◁ N.actRight ≫ p)

include hcol in
omit [G.RightLinear A] [G'.RightLinear A]
  [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)] in
/-- Tensoring on the right with the projection onto `L` gives an epimorphism. -/
theorem epi_whiskerRight_proj (Z : A) : Epi (p ▷ Z) :=
  haveI : Epi p := ⟨fun _ _ h => Cofork.IsColimit.hom_ext hcol h⟩
  (tensorRight Z).map_epi p

include hr in
omit [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)] in
theorem compπ_balanced (X : Mod A R.X) :
    L.actRight ▷ X.X ≫ compπ T T' hcol X =
      ((α_ L.X R.X X.X).hom ≫ L.X ◁ ModObj.smul (M := R.X) (X := X.X)) ≫
        compπ T T' hcol X := by
  have := epi_whiskerRight_proj hcol R.X
  have : Epi (p ▷ R.X ▷ X.X) := (tensorRight X.X).map_epi (p ▷ R.X)
  rw [← cancel_epi (p ▷ R.X ▷ X.X), ← comp_whiskerRight_assoc, hr, Category.assoc,
    associator_naturality_left_assoc, ← whisker_exchange_assoc, whiskerRight_compπ]
  simp only [comp_whiskerRight, Category.assoc]
  rw [whiskerRight_compπ]
  calc (α_ N'.X N.X R.X).hom ▷ X.X ≫ (N'.X ◁ N.actRight) ▷ X.X ≫ compAux T T' X
      = (α_ N'.X N.X R.X).hom ▷ X.X ≫ (α_ N'.X (N.X ⊗ R.X) X.X).hom ≫
          N'.X ◁ (N.actRight ▷ X.X ≫ T.π X) ≫ T'.π (G.obj X) := by unfold compAux; monoidal
    _ = _ := by rw [T.balanced]; unfold compAux; monoidal

include hl in
theorem compπ_smul (X : Mod A R.X) :
    U.X ◁ compπ T T' hcol X ≫ ModObj.smul (M := U.X) (X := (G'.obj (G.obj X)).X) =
      (α_ U.X L.X X.X).inv ≫ L.actLeft ▷ X.X ≫ compπ T T' hcol X := by
  have := epi_whiskerRight_proj hcol X.X
  have : Epi (U.X ◁ p ▷ X.X) := (tensorLeft U.X).map_epi (p ▷ X.X)
  rw [← cancel_epi (U.X ◁ p ▷ X.X), ← whiskerLeft_comp_assoc, whiskerRight_compπ,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, hl]
  simp only [comp_whiskerRight, Category.assoc]
  rw [whiskerRight_compπ]
  calc U.X ◁ compAux T T' X ≫ ModObj.smul (M := U.X) (X := (G'.obj (G.obj X)).X)
      = U.X ◁ (α_ N'.X N.X X.X).hom ≫ U.X ◁ N'.X ◁ T.π X ≫
          (U.X ◁ T'.π (G.obj X) ≫ ModObj.smul (M := U.X) (X := (G'.obj (G.obj X)).X)) := by
        unfold compAux; monoidal
    _ = U.X ◁ (α_ N'.X N.X X.X).hom ≫ (α_ U.X N'.X (N.X ⊗ X.X)).inv ≫
          ((U.X ⊗ N'.X) ◁ T.π X ≫ N'.actLeft ▷ (G.obj X).X) ≫ T'.π (G.obj X) := by
        rw [T'.π_smul]; monoidal
    _ = _ := by rw [whisker_exchange]; unfold compAux; monoidal

omit [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)] in
theorem compπ_naturality {X Y : Mod A R.X} (f : X ⟶ Y) :
    L.X ◁ f.hom ≫ compπ T T' hcol Y = compπ T T' hcol X ≫ (G'.map (G.map f)).hom := by
  have := epi_whiskerRight_proj hcol X.X
  rw [← cancel_epi (p ▷ X.X), ← whisker_exchange_assoc, whiskerRight_compπ,
    whiskerRight_compπ_assoc]
  calc (N'.X ⊗ N.X) ◁ f.hom ≫ compAux T T' Y
      = (α_ N'.X N.X X.X).hom ≫ N'.X ◁ (N.X ◁ f.hom ≫ T.π Y) ≫ T'.π (G.obj Y) := by
        unfold compAux; monoidal
    _ = (α_ N'.X N.X X.X).hom ≫ N'.X ◁ T.π X ≫
          (N'.X ◁ (G.map f).hom ≫ T'.π (G.obj Y)) := by rw [T.naturality]; monoidal
    _ = _ := by rw [T'.naturality]; simp only [compAux, Category.assoc]

omit [∀ X : A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)] in
theorem compπ_μᵣ (X : Mod A R.X) (a : A) :
    (α_ L.X X.X a).inv ≫ compπ T T' hcol X ▷ a ≫ (μᵣ (G ⋙ G') X a).hom =
      compπ T T' hcol (X ⊙ᵣ a) := by
  have := epi_whiskerRight_proj hcol (X.X ⊗ a)
  rw [← cancel_epi (p ▷ (X.X ⊗ a))]
  refine Eq.trans ?_ (whiskerRight_compπ T T' hcol (X ⊙ᵣ a)).symm
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, whiskerRight_compπ]
  change (α_ (N'.X ⊗ N.X) X.X a).inv ≫ compAux T T' X ▷ a ≫
      (μᵣ G' (G.obj X) a).hom ≫ (G'.map (μᵣ G X a)).hom = compAux T T' (X ⊙ᵣ a)
  have h := T'.naturality (μᵣ G X a)
  calc (α_ (N'.X ⊗ N.X) X.X a).inv ≫ compAux T T' X ▷ a ≫
        (μᵣ G' (G.obj X) a).hom ≫ (G'.map (μᵣ G X a)).hom
      = (α_ N'.X N.X (X.X ⊗ a)).hom ≫ N'.X ◁ (α_ N.X X.X a).inv ≫ N'.X ◁ T.π X ▷ a ≫
          ((α_ N'.X (G.obj X).X a).inv ≫ T'.π (G.obj X) ▷ a ≫ (μᵣ G' (G.obj X) a).hom) ≫
            (G'.map (μᵣ G X a)).hom := by unfold compAux; monoidal
    _ = (α_ N'.X N.X (X.X ⊗ a)).hom ≫ N'.X ◁ (α_ N.X X.X a).inv ≫ N'.X ◁ T.π X ▷ a ≫
          N'.X ◁ (μᵣ G X a).hom ≫ T'.π (G.obj (X ⊙ᵣ a)) := by
        rw [T'.π_μᵣ]; erw [← h]
    _ = _ := by
        rw [← whiskerLeft_comp_assoc (N'.X) (T.π X ▷ a)]
        rw [← whiskerLeft_comp_assoc, T.π_μᵣ]
        rfl

include hr in
/-- The projection onto the composite is a coequalizer. -/
noncomputable def compπIsColimit (X : Mod A R.X) :
    IsColimit (Cofork.ofπ (compπ T T' hcol X) (compπ_balanced T T' hcol hr X)) := by
  let inner (c : Cofork (L.actRight ▷ X.X)
      ((α_ L.X R.X X.X).hom ≫ L.X ◁ ModObj.smul (M := R.X) (X := X.X))) :
      N'.X ⊗ (G.obj X).X ⟶ c.pt :=
    Cofork.IsColimit.desc (isColimitCoforkMapOfIsColimit (tensorLeft N'.X) _ (T.isColimit X))
      ((α_ N'.X N.X X.X).inv ≫ p ▷ X.X ≫ c.π) (by
        have hc : L.actRight ▷ X.X ≫ c.π =
            (α_ L.X R.X X.X).hom ≫ L.X ◁ ModObj.smul (M := R.X) (X := X.X) ≫ c.π :=
          c.condition.trans (Category.assoc _ _ _)
        change N'.X ◁ (N.actRight ▷ X.X) ≫ (α_ N'.X N.X X.X).inv ≫ p ▷ X.X ≫ c.π =
          N'.X ◁ ((α_ N.X R.X X.X).hom ≫ N.X ◁ ModObj.smul (M := R.X) (X := X.X)) ≫
            (α_ N'.X N.X X.X).inv ≫ p ▷ X.X ≫ c.π
        calc N'.X ◁ (N.actRight ▷ X.X) ≫ (α_ N'.X N.X X.X).inv ≫ p ▷ X.X ≫ c.π
            = (α_ N'.X (N.X ⊗ R.X) X.X).inv ≫ (α_ N'.X N.X R.X).inv ▷ X.X ≫
                ((α_ N'.X N.X R.X).hom ≫ N'.X ◁ N.actRight ≫ p) ▷ X.X ≫ c.π := by monoidal
          _ = (α_ N'.X (N.X ⊗ R.X) X.X).inv ≫ (α_ N'.X N.X R.X).inv ▷ X.X ≫
                p ▷ R.X ▷ X.X ≫ (L.actRight ▷ X.X ≫ c.π) := by
              rw [← hr, comp_whiskerRight_assoc]
          _ = (α_ N'.X (N.X ⊗ R.X) X.X).inv ≫ (α_ N'.X N.X R.X).inv ▷ X.X ≫
                (α_ (N'.X ⊗ N.X) R.X X.X).hom ≫
                  (p ▷ (R.X ⊗ X.X) ≫ L.X ◁ ModObj.smul (M := R.X) (X := X.X)) ≫ c.π := by
              rw [hc]; monoidal
          _ = _ := by rw [← whisker_exchange]; monoidal)
  have hinner : ∀ c, N'.X ◁ T.π X ≫ inner c = (α_ N'.X N.X X.X).inv ≫ p ▷ X.X ≫ c.π :=
    fun c => Cofork.IsColimit.π_desc'
      (isColimitCoforkMapOfIsColimit (tensorLeft N'.X) _ (T.isColimit X)) _ _
  refine Cofork.IsColimit.mk _
    (fun c => Cofork.IsColimit.desc (T'.isColimit (G.obj X)) (inner c) ?_) (fun c => ?_)
    (fun c m hm => ?_)
  · have hT : Epi (T.π X) := ⟨fun _ _ h => Cofork.IsColimit.hom_ext (T.isColimit X) h⟩
    have : Epi ((N'.X ⊗ S.X) ◁ T.π X) := (tensorLeft (N'.X ⊗ S.X)).map_epi (T.π X)
    rw [← cancel_epi ((N'.X ⊗ S.X) ◁ T.π X), whisker_exchange_assoc, hinner,
      Category.assoc, associator_naturality_right_assoc,
      ← whiskerLeft_comp_assoc, T.π_smul]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [hinner, associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hp]
    monoidal
  · change compπ T T' hcol X ≫ _ = c.π
    have := epi_whiskerRight_proj hcol X.X
    rw [← cancel_epi (p ▷ X.X), whiskerRight_compπ_assoc]
    unfold compAux
    simp only [Category.assoc]
    erw [Cofork.IsColimit.π_desc' (T'.isColimit (G.obj X)), hinner, Iso.hom_inv_id_assoc]
  · change compπ T T' hcol X ≫ m = c.π at hm
    refine Cofork.IsColimit.hom_ext (T'.isColimit (G.obj X)) ?_
    refine Eq.trans ?_ (Cofork.IsColimit.π_desc' (T'.isColimit (G.obj X)) _ _).symm
    refine Cofork.IsColimit.hom_ext
      (isColimitCoforkMapOfIsColimit (tensorLeft N'.X) _ (T.isColimit X)) ?_
    change N'.X ◁ T.π X ≫ T'.π (G.obj X) ≫ m = N'.X ◁ T.π X ≫ inner c
    rw [hinner, ← hm, whiskerRight_compπ_assoc]
    simp [compAux]

include hl hr in
/-- The composite of tensor functors is a tensor functor. -/
noncomputable def comp : TensorFunctorData L (G ⋙ G') where
  π := compπ T T' hcol
  balanced := compπ_balanced T T' hcol hr
  isColimit := compπIsColimit T T' hcol hr
  π_smul := compπ_smul T T' hcol hl
  naturality := compπ_naturality T T' hcol
  π_μᵣ := compπ_μᵣ T T' hcol

end TensorFunctorData

end Bimod
