/-
Monoidal transformations and crossings from generators.
-/
import Canon.Lemmas.BraidedDualizability.BopDual.Frame
import Canon.Lemmas.BraidedDualizability.Dense.Transformations
import Canon.PrTensor.Cells
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Monoidal transformations on generators

Lemmas on functors out of a tensor category with a monoidal dense functor `U : X ⥤ P`.

* `BraidedDualizability.BrDual.isMonoidal_of_dense`: a transformation of cocontinuous linear
  monoidal functors is monoidal when it is monoidal along a dense monoidal functor.
* `BraidedDualizability.BrDual.exists_monoidal_natIso`: a monoidal isomorphism between the
  restrictions along `U` of two cocontinuous linear monoidal functors extends to a monoidal
  isomorphism of the two functors.
* `BraidedDualizability.BrDual.crossing_of_dense`: a transformation between two families of
  central pairs crosses every pair as soon as it does so on generators.
* `BraidedDualizability.BrDual.exists_isCrossed_of_dense`: a monoidal isomorphism of the two
  legs on generators, crossed on generators, extends to a crossed isomorphism.
-/

namespace BraidedDualizability.BrDual

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u v₁ v₂ v₃ u₁ u₂ u₃

section Monoidal

variable {k : Type u} [Field k] {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L] [MonoidalCategory L]
  {U : X ⥤ P} [U.Monoidal]

/-- A transformation between cocontinuous linear monoidal functors out of a tensor category is
monoidal as soon as it is so along a monoidal dense functor. -/
theorem isMonoidal_of_dense (hP : IsPrTensor k P) (hL : IsPrTensor k L)
    (hU : TensDual.IsCocontDense k U) {F G : P ⥤ L} [F.Monoidal] [G.Monoidal]
    (hF : IsCocontinuousLinear k F) (hG : IsCocontinuousLinear k G) (γ : F ⟶ G)
    [NatTrans.IsMonoidal (Functor.whiskerLeft U γ)] : NatTrans.IsMonoidal γ := by
  have := hL.locallyPresentable
  have hP' := hP.isCocontinuousBilinear_curriedTensor
  have hL' := hL.isCocontinuousBilinear_curriedTensor
  refine ⟨?_, fun p q => ?_⟩
  · have h : ε (U ⋙ F) ≫ γ.app (U.obj (𝟙_ X)) = ε (U ⋙ G) :=
      NatTrans.IsMonoidal.unit (τ := Functor.whiskerLeft U γ)
    simp only [Functor.LaxMonoidal.comp_ε, Category.assoc, NatTrans.naturality] at h
    have : IsIso (G.map (ε U)) := inferInstance
    rw [← cancel_mono (G.map (ε U)), Category.assoc]
    exact h
  · let lhs : F ⋙ curriedTensor L ⋙ (Functor.whiskeringLeft P L L).obj F ⟶
        curriedTensor P ⋙ (Functor.whiskeringRight P P L).obj G :=
      { app := fun a =>
          { app := fun b => μ F a b ≫ γ.app (a ⊗ b)
            naturality := fun b b' ψ => by
              change F.obj a ◁ F.map ψ ≫ μ F a b' ≫ γ.app (a ⊗ b') =
                (μ F a b ≫ γ.app (a ⊗ b)) ≫ G.map (a ◁ ψ)
              rw [μ_natural_right_assoc, γ.naturality, Category.assoc] }
        naturality := fun a a' φ => NatTrans.ext (funext fun b => by
          change F.map φ ▷ F.obj b ≫ μ F a' b ≫ γ.app (a' ⊗ b) =
            (μ F a b ≫ γ.app (a ⊗ b)) ≫ G.map (φ ▷ b)
          rw [μ_natural_left_assoc, γ.naturality, Category.assoc]) }
    let rhs : F ⋙ curriedTensor L ⋙ (Functor.whiskeringLeft P L L).obj F ⟶
        curriedTensor P ⋙ (Functor.whiskeringRight P P L).obj G :=
      { app := fun a =>
          { app := fun b => (γ.app a ⊗ₘ γ.app b) ≫ μ G a b
            naturality := fun b b' ψ => by
              change F.obj a ◁ F.map ψ ≫ (γ.app a ⊗ₘ γ.app b') ≫ μ G a b' =
                ((γ.app a ⊗ₘ γ.app b) ≫ μ G a b) ≫ G.map (a ◁ ψ)
              rw [Category.assoc, ← μ_natural_right, ← id_tensorHom, ← id_tensorHom,
                tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, γ.naturality,
                Category.id_comp, Category.comp_id] }
        naturality := fun a a' φ => NatTrans.ext (funext fun b => by
          change F.map φ ▷ F.obj b ≫ (γ.app a' ⊗ₘ γ.app b) ≫ μ G a' b =
            ((γ.app a ⊗ₘ γ.app b) ≫ μ G a b) ≫ G.map (φ ▷ b)
          rw [Category.assoc, ← μ_natural_left, ← tensorHom_id, ← tensorHom_id,
            tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, γ.naturality,
            Category.id_comp, Category.comp_id]) }
    refine congrArg (fun t => (t.app p).app q) (hU.natTrans_ext₂ hU
      (F := F ⋙ curriedTensor L ⋙ (Functor.whiskeringLeft P L L).obj F)
      (G := curriedTensor P ⋙ (Functor.whiskeringRight P P L).obj G)
      (γ := lhs) (γ' := rhs)
      ⟨fun a => hF.comp k (hL'.1 (F.obj a)), fun b => hF.comp k (hL'.2 (F.obj b))⟩
      ⟨fun a => (hP'.1 a).comp k hG, fun b => (hP'.2 b).comp k hG⟩ fun x y => ?_)
    have h : μ (U ⋙ F) x y ≫ γ.app (U.obj (x ⊗ y)) =
        (γ.app (U.obj x) ⊗ₘ γ.app (U.obj y)) ≫ μ (U ⋙ G) x y :=
      NatTrans.IsMonoidal.tensor (τ := Functor.whiskerLeft U γ) x y
    simp only [Functor.LaxMonoidal.comp_μ, Category.assoc, NatTrans.naturality] at h
    have : IsIso (G.map (μ U x y)) := inferInstance
    rw [← cancel_mono (G.map (μ U x y)), Category.assoc, Category.assoc]
    exact h

/-- A monoidal isomorphism between the restrictions of two cocontinuous linear monoidal functors
along a monoidal dense functor extends to a monoidal isomorphism of the functors. -/
theorem exists_monoidal_natIso (hP : IsPrTensor k P) (hL : IsPrTensor k L)
    (hU : TensDual.IsCocontDense k U) {F G : P ⥤ L} [F.Monoidal] [G.Monoidal]
    (hF : IsCocontinuousLinear k F) (hG : IsCocontinuousLinear k G) (e : U ⋙ F ≅ U ⋙ G)
    [NatTrans.IsMonoidal e.hom] :
    ∃ E : F ≅ G, NatTrans.IsMonoidal E.hom ∧ ∀ x, E.hom.app (U.obj x) = e.hom.app x := by
  have := hL.locallyPresentable
  obtain ⟨E, hE⟩ := hU.exists_natIso hF hG e.app fun f => e.hom.naturality f
  have he : Functor.whiskerLeft U E.hom = e.hom := NatTrans.ext (funext hE)
  have : NatTrans.IsMonoidal (Functor.whiskerLeft U E.hom) := by rw [he]; infer_instance
  exact ⟨E, isMonoidal_of_dense hP hL hU hF hG E.hom, hE⟩

end Monoidal

section Crossing

variable {k : Type u} [Field k]
  {W : Type (u + 1)} [Category.{u} W] [Preadditive W] [Linear k W]
  {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type (u + 1)} [Category.{u} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  (F : C × D ⥤ E) [F.Monoidal]

omit [Preadditive W] [Preadditive C] [Preadditive D] [Preadditive E] in
/-- The image of the crossing of a pair of central objects past a pair is natural in both. -/
theorem crossing_naturality {Z Z' : Center C} (φ : Z ⟶ Z') {Y Y' : Center D} (ψ : Y ⟶ Y')
    {p p' : C × D} (g : p ⟶ p') :
    (F.map (Prod.mkHom φ.f ψ.f) ⊗ₘ F.map g) ≫ μ F (Z'.1, Y'.1) p' ≫
        F.map (Prod.mkHom (Z'.2.β p'.1).hom (Y'.2.β p'.2).hom) ≫ δ F p' (Z'.1, Y'.1) =
      (μ F (Z.1, Y.1) p ≫ F.map (Prod.mkHom (Z.2.β p.1).hom (Y.2.β p.2).hom) ≫
          δ F p (Z.1, Y.1)) ≫ (F.map g ⊗ₘ F.map (Prod.mkHom φ.f ψ.f)) := by
  have h₁ : (φ.f ⊗ₘ g.1) ≫ (Z'.2.β p'.1).hom = (Z.2.β p.1).hom ≫ (g.1 ⊗ₘ φ.f) := by
    rw [tensorHom_def', Category.assoc, φ.comm p'.1, HalfBraiding.naturality_assoc, tensorHom_def]
  have h₂ : (ψ.f ⊗ₘ g.2) ≫ (Y'.2.β p'.2).hom = (Y.2.β p.2).hom ≫ (g.2 ⊗ₘ ψ.f) := by
    rw [tensorHom_def', Category.assoc, ψ.comm p'.2, HalfBraiding.naturality_assoc, tensorHom_def]
  rw [← Category.assoc, μ_natural, Category.assoc, Category.assoc, Category.assoc, δ_natural,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  exact congrArg (fun t => μ F (Z.1, Y.1) p ≫ F.map t ≫ δ F p' (Z'.1, Y'.1)) (Prod.ext h₁ h₂)

/-- A transformation `σ` between the images of two functorial families of central pairs crosses
the image of every pair, as soon as it crosses those of pairs of generators at generators of
the acting category. -/
theorem crossing_of_dense (hE : IsPrTensor k E)
    (hF : IsCocontinuousBilinear k (Functor.curry.obj F)) (Z Z' : W ⥤ Center C × Center D)
    (hZ : IsCocontinuousLinear k (Z ⋙ (Center.forget C).prod (Center.forget D) ⋙ F))
    (hZ' : IsCocontinuousLinear k (Z' ⋙ (Center.forget C).prod (Center.forget D) ⋙ F))
    (σ : Z ⋙ (Center.forget C).prod (Center.forget D) ⋙ F ⟶
      Z' ⋙ (Center.forget C).prod (Center.forget D) ⋙ F)
    {X : Type u₁} [Category.{v₁} X] {U : X ⥤ W} (hU : TensDual.IsCocontDense k U)
    {Y : Type u₂} [Category.{v₂} Y] {V : Y ⥤ C} (hV : TensDual.IsCocontDense k V)
    {Y' : Type u₃} [Category.{v₃} Y'] {V' : Y' ⥤ D} (hV' : TensDual.IsCocontDense k V')
    (h : ∀ (x : X) (y : Y) (y' : Y'),
      (μ F ((Z.obj (U.obj x)).1.1, (Z.obj (U.obj x)).2.1) (V.obj y, V'.obj y') ≫
          F.map (Prod.mkHom ((Z.obj (U.obj x)).1.2.β (V.obj y)).hom
            ((Z.obj (U.obj x)).2.2.β (V'.obj y')).hom) ≫
          δ F (V.obj y, V'.obj y') ((Z.obj (U.obj x)).1.1, (Z.obj (U.obj x)).2.1)) ≫
          F.obj (V.obj y, V'.obj y') ◁ σ.app (U.obj x) =
        σ.app (U.obj x) ▷ F.obj (V.obj y, V'.obj y') ≫
          μ F ((Z'.obj (U.obj x)).1.1, (Z'.obj (U.obj x)).2.1) (V.obj y, V'.obj y') ≫
          F.map (Prod.mkHom ((Z'.obj (U.obj x)).1.2.β (V.obj y)).hom
            ((Z'.obj (U.obj x)).2.2.β (V'.obj y')).hom) ≫
          δ F (V.obj y, V'.obj y') ((Z'.obj (U.obj x)).1.1, (Z'.obj (U.obj x)).2.1))
    (w : W) (p : C × D) :
    (μ F ((Z.obj w).1.1, (Z.obj w).2.1) p ≫
        F.map (Prod.mkHom ((Z.obj w).1.2.β p.1).hom ((Z.obj w).2.2.β p.2).hom) ≫
        δ F p ((Z.obj w).1.1, (Z.obj w).2.1)) ≫ F.obj p ◁ σ.app w =
      σ.app w ▷ F.obj p ≫
        μ F ((Z'.obj w).1.1, (Z'.obj w).2.1) p ≫
        F.map (Prod.mkHom ((Z'.obj w).1.2.β p.1).hom ((Z'.obj w).2.2.β p.2).hom) ≫
        δ F p ((Z'.obj w).1.1, (Z'.obj w).2.1) := by
  have := hE.locallyPresentable
  have hE' := hE.isCocontinuousBilinear_curriedTensor
  let H := Z ⋙ (Center.forget C).prod (Center.forget D) ⋙ F
  let H' := Z' ⋙ (Center.forget C).prod (Center.forget D) ⋙ F
  let cr : ∀ (w : W) (p : C × D), H.obj w ⊗ F.obj p ⟶ F.obj p ⊗ H.obj w := fun w p =>
    μ F ((Z.obj w).1.1, (Z.obj w).2.1) p ≫
      F.map (Prod.mkHom ((Z.obj w).1.2.β p.1).hom ((Z.obj w).2.2.β p.2).hom) ≫
      δ F p ((Z.obj w).1.1, (Z.obj w).2.1)
  let cr' : ∀ (w : W) (p : C × D), H'.obj w ⊗ F.obj p ⟶ F.obj p ⊗ H'.obj w := fun w p =>
    μ F ((Z'.obj w).1.1, (Z'.obj w).2.1) p ≫
      F.map (Prod.mkHom ((Z'.obj w).1.2.β p.1).hom ((Z'.obj w).2.2.β p.2).hom) ≫
      δ F p ((Z'.obj w).1.1, (Z'.obj w).2.1)
  have cr_nat : ∀ {w w' : W} (φ : w ⟶ w') {p p' : C × D} (g : p ⟶ p'),
      (H.map φ ⊗ₘ F.map g) ≫ cr w' p' = cr w p ≫ (F.map g ⊗ₘ H.map φ) := fun φ _ _ g =>
    crossing_naturality F (Z.map φ).1 (Z.map φ).2 g
  have cr'_nat : ∀ {w w' : W} (φ : w ⟶ w') {p p' : C × D} (g : p ⟶ p'),
      (H'.map φ ⊗ₘ F.map g) ≫ cr' w' p' = cr' w p ≫ (F.map g ⊗ₘ H'.map φ) := fun φ _ _ g =>
    crossing_naturality F (Z'.map φ).1 (Z'.map φ).2 g
  let lhs : ∀ (w : W) (p : C × D), H.obj w ⊗ F.obj p ⟶ F.obj p ⊗ H'.obj w :=
    fun w p => cr w p ≫ F.obj p ◁ σ.app w
  let rhs : ∀ (w : W) (p : C × D), H.obj w ⊗ F.obj p ⟶ F.obj p ⊗ H'.obj w :=
    fun w p => σ.app w ▷ F.obj p ≫ cr' w p
  have lhs_nat : ∀ {w w' : W} (φ : w ⟶ w') {p p' : C × D} (g : p ⟶ p'),
      (H.map φ ⊗ₘ F.map g) ≫ lhs w' p' = lhs w p ≫ (F.map g ⊗ₘ H'.map φ) := fun φ _ _ g => by
    simp only [lhs]
    rw [reassoc_of% cr_nat φ g, Category.assoc, ← id_tensorHom, ← id_tensorHom,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, σ.naturality, Category.id_comp,
      Category.comp_id]
  have rhs_nat : ∀ {w w' : W} (φ : w ⟶ w') {p p' : C × D} (g : p ⟶ p'),
      (H.map φ ⊗ₘ F.map g) ≫ rhs w' p' = rhs w p ≫ (F.map g ⊗ₘ H'.map φ) := fun φ _ _ g => by
    simp only [rhs]
    rw [Category.assoc, ← cr'_nat φ g, ← tensorHom_id, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, σ.naturality,
      Category.id_comp, Category.comp_id]
  let bundle : ∀ (e : ∀ (w : W) (p : C × D), H.obj w ⊗ F.obj p ⟶ F.obj p ⊗ H'.obj w)
      (_ : ∀ {w w' : W} (φ : w ⟶ w') {p p' : C × D} (g : p ⟶ p'),
        (H.map φ ⊗ₘ F.map g) ≫ e w' p' = e w p ≫ (F.map g ⊗ₘ H'.map φ)) (w : W),
      Functor.curry.obj F ⋙ (Functor.whiskeringRight D E E).obj (tensorLeft (H.obj w)) ⟶
        Functor.curry.obj F ⋙ (Functor.whiskeringRight D E E).obj (tensorRight (H'.obj w)) :=
    fun e he w =>
      { app := fun c =>
          { app := fun d => e w (c, d)
            naturality := fun d d' g => by
              have := he (𝟙 w) (Prod.mkHom (𝟙 c) g)
              rw [H.map_id, H'.map_id, id_tensorHom, tensorHom_id] at this
              exact this }
        naturality := fun c c' f => NatTrans.ext (funext fun d => by
          have := he (𝟙 w) (Prod.mkHom f (𝟙 d))
          rw [H.map_id, H'.map_id, id_tensorHom, tensorHom_id] at this
          exact this) }
  have hgen : ∀ (y : Y) (y' : Y'), lhs w (V.obj y, V'.obj y') = rhs w (V.obj y, V'.obj y') := by
    intro y y'
    let bundleW : ∀ (e : ∀ (w : W) (p : C × D), H.obj w ⊗ F.obj p ⟶ F.obj p ⊗ H'.obj w)
        (_ : ∀ {w w' : W} (φ : w ⟶ w') {p p' : C × D} (g : p ⟶ p'),
          (H.map φ ⊗ₘ F.map g) ≫ e w' p' = e w p ≫ (F.map g ⊗ₘ H'.map φ)),
        H ⋙ tensorRight (F.obj (V.obj y, V'.obj y')) ⟶
          H' ⋙ tensorLeft (F.obj (V.obj y, V'.obj y')) :=
      fun e he =>
        { app := fun w => e w (V.obj y, V'.obj y')
          naturality := fun w w' φ => by
            have := he φ (𝟙 (V.obj y, V'.obj y'))
            rw [F.map_id, id_tensorHom, tensorHom_id] at this
            exact this }
    exact congrArg (fun t => t.app w)
      (hU.natTrans_ext (hZ.comp k (hE'.2 _)) (hZ'.comp k (hE'.1 _))
        (γ := bundleW lhs lhs_nat) (γ' := bundleW rhs rhs_nat) fun x => h x y y')
  exact congrArg (fun t => (t.app p.1).app p.2)
    (hV.natTrans_ext₂ hV' (TensDual.isCocontinuousBilinear_comp hF (hE'.1 _))
      (TensDual.isCocontinuousBilinear_comp hF (hE'.2 _))
      (γ := bundle lhs lhs_nat w) (γ' := bundle rhs rhs_nat w) hgen)

end Crossing

section Legs

variable {k : Type u} [Field k]
  {W : Type (u + 1)} [Category.{u} W] [Preadditive W] [Linear k W] [MonoidalCategory W]
  {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type (u + 1)} [Category.{u} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  {F : C × D ⥤ E} [F.Monoidal] {R : W ⥤ Center C} {L : W ⥤ Center D} [R.Monoidal] [L.Monoidal]

attribute [local instance] sectLCompMonoidal sectRCompMonoidal

omit [F.Monoidal] [MonoidalCategory W] [MonoidalCategory E] [R.Monoidal] in
/-- The first leg of a functor cocontinuous linear in each variable is cocontinuous linear. -/
theorem isCocontinuousLinear_firstLeg (hF : IsCocontinuousBilinear k (Functor.curry.obj F))
    (hR : IsCocontinuousLinear k (R ⋙ Center.forget C)) :
    IsCocontinuousLinear k (firstLeg R F) :=
  (hR.comp k (hF.2 (𝟙_ D))).of_iso (NatIso.ofComponents (fun _ => Iso.refl _)
    fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

omit [F.Monoidal] [MonoidalCategory W] [MonoidalCategory E] [L.Monoidal] in
/-- The second leg of a functor cocontinuous linear in each variable is cocontinuous linear. -/
theorem isCocontinuousLinear_secondLeg (hF : IsCocontinuousBilinear k (Functor.curry.obj F))
    (hL : IsCocontinuousLinear k (L ⋙ Center.forget D)) :
    IsCocontinuousLinear k (secondLeg L F) :=
  (hL.comp k (hF.1 (𝟙_ C))).of_iso (NatIso.ofComponents (fun _ => Iso.refl _)
    fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

/-- An isomorphism of the two legs that is monoidal and crossed on generators of the acting
category and of the two factors is crossed. -/
theorem isCrossed_of_dense (hW : IsPrTensor k W) (hE : IsPrTensor k E)
    (hF : IsCocontinuousBilinear k (Functor.curry.obj F))
    (hR : IsCocontinuousLinear k (R ⋙ Center.forget C))
    (hL : IsCocontinuousLinear k (L ⋙ Center.forget D)) (σ : firstLeg R F ≅ secondLeg L F)
    {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X] {U : X ⥤ W} [U.Monoidal]
    (hU : TensDual.IsCocontDense k U) [NatTrans.IsMonoidal (Functor.whiskerLeft U σ.hom)]
    {Y : Type u₂} [Category.{v₂} Y] {V : Y ⥤ C} (hV : TensDual.IsCocontDense k V)
    {Y' : Type u₃} [Category.{v₃} Y'] {V' : Y' ⥤ D} (hV' : TensDual.IsCocontDense k V')
    (h : ∀ (x : X) (y : Y) (y' : Y'),
      σ.hom.app (U.obj x) ▷ F.obj (V.obj y, V'.obj y') ≫
          crossSecond F (L.obj (U.obj x)) (V.obj y, V'.obj y') =
        crossFirst F (R.obj (U.obj x)) (V.obj y, V'.obj y') ≫
          F.obj (V.obj y, V'.obj y') ◁ σ.hom.app (U.obj x)) :
    IsCrossed F σ where
  isMonoidal := isMonoidal_of_dense hW hE hU (isCocontinuousLinear_firstLeg hF hR)
    (isCocontinuousLinear_secondLeg hF hL) σ.hom
  cross w p := (crossing_of_dense F hE hF (R.prod' ((Functor.const W).obj (𝟙_ (Center D))))
    (((Functor.const W).obj (𝟙_ (Center C))).prod' L)
    ((isCocontinuousLinear_firstLeg hF hR).of_iso (NatIso.ofComponents (fun _ => Iso.refl _)
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
    ((isCocontinuousLinear_secondLeg hF hL).of_iso (NatIso.ofComponents (fun _ => Iso.refl _)
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
    { app := fun w => σ.hom.app w, naturality := fun _ _ φ => σ.hom.naturality φ }
    hU hV hV' (fun x y y' => (h x y y').symm) w p).symm

/-- A monoidal isomorphism between the two legs on generators of the acting category, crossed on
generators of the two factors, extends to a crossed isomorphism of the legs. -/
theorem exists_isCrossed_of_dense (hW : IsPrTensor k W) (hE : IsPrTensor k E)
    (hF : IsCocontinuousBilinear k (Functor.curry.obj F))
    (hR : IsCocontinuousLinear k (R ⋙ Center.forget C))
    (hL : IsCocontinuousLinear k (L ⋙ Center.forget D))
    {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X] {U : X ⥤ W} [U.Monoidal]
    (hU : TensDual.IsCocontDense k U)
    {Y : Type u₂} [Category.{v₂} Y] {V : Y ⥤ C} (hV : TensDual.IsCocontDense k V)
    {Y' : Type u₃} [Category.{v₃} Y'] {V' : Y' ⥤ D} (hV' : TensDual.IsCocontDense k V')
    (e : U ⋙ firstLeg R F ≅ U ⋙ secondLeg L F) [NatTrans.IsMonoidal e.hom]
    (h : ∀ (x : X) (y : Y) (y' : Y'),
      e.hom.app x ▷ F.obj (V.obj y, V'.obj y') ≫
          crossSecond F (L.obj (U.obj x)) (V.obj y, V'.obj y') =
        crossFirst F (R.obj (U.obj x)) (V.obj y, V'.obj y') ≫
          F.obj (V.obj y, V'.obj y') ◁ e.hom.app x) :
    ∃ σ : firstLeg R F ≅ secondLeg L F, IsCrossed F σ ∧
      ∀ x, σ.hom.app (U.obj x) = e.hom.app x := by
  have := hE.locallyPresentable
  obtain ⟨σ, hm, hσ⟩ := exists_monoidal_natIso hW hE hU (isCocontinuousLinear_firstLeg hF hR)
    (isCocontinuousLinear_secondLeg hF hL) e
  exact ⟨σ, isCrossed_of_dense hW hE hF hR hL σ hU hV hV' (fun x y y' => by
    rw [hσ]; exact h x y y'), hσ⟩

end Legs

end BraidedDualizability.BrDual
