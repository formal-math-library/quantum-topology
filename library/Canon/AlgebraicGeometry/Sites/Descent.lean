import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime

universe u

open CategoryTheory Limits Opposite CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

namespace AlgebraicGeometry.Scheme.Modules

/-- The pseudofunctor `X ↦ X.Modules`, `g ↦ g^*` on `Schemeᵒᵖ`, i.e. the contravariant (pullback)
half of Mathlib's `Scheme.Modules.pseudofunctor`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.1, Remark 1.7.
Catalogue: ht-def-descent-datum. -/
noncomputable abbrev pullbackPseudofunctor :
    Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat :=
  Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

namespace DescentDatum

/-- The triple fibre product `X ×_Y X ×_Y X`, realised as `(X ×_Y X) ×_X (X ×_Y X)` glued
along `d₀ = pullback.snd f f` on the left factor and `d₁ = pullback.fst f f` on the right.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.1, Remark 1.7.
Catalogue: ht-def-descent-datum. -/
noncomputable abbrev triple : Scheme.{u} :=
  Limits.pullback (pullback.snd f f) (pullback.fst f f)

/-- The face `d₂ : X ×_Y X ×_Y X → X ×_Y X`, `(x₀, x₁, x₂) ↦ (x₀, x₁)`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.1, Remark 1.7.
Catalogue: ht-def-descent-datum. -/
noncomputable abbrev pr₀₁ : triple f ⟶ Limits.pullback f f := pullback.fst _ _

/-- The face `d₀ : X ×_Y X ×_Y X → X ×_Y X`, `(x₀, x₁, x₂) ↦ (x₁, x₂)`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.1, Remark 1.7.
Catalogue: ht-def-descent-datum. -/
noncomputable abbrev pr₁₂ : triple f ⟶ Limits.pullback f f := pullback.snd _ _

/-- The face `d₁ : X ×_Y X ×_Y X → X ×_Y X`, `(x₀, x₁, x₂) ↦ (x₀, x₂)`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.1, Remark 1.7.
Catalogue: ht-def-descent-datum. -/
noncomputable abbrev pr₀₂ : triple f ⟶ Limits.pullback f f :=
  pullback.lift (pr₀₁ f ≫ pullback.fst f f) (pr₁₂ f ≫ pullback.snd f f) (by
    simp only [Category.assoc, pullback.condition (f := f) (g := f)]
    rw [pullback.condition_assoc (f := pullback.snd f f) (g := pullback.fst f f),
      pullback.condition (f := f) (g := f)])

/-- `X ×_Y X` as a Mathlib `ChosenPullback` of `f` and `f`, with `p₁ = d₁ = pullback.fst f f` and
`p₂ = d₀ = pullback.snd f f`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.1, Remark 1.7.
Catalogue: ht-def-descent-datum. -/
noncomputable abbrev chosenPullback : ChosenPullback f f where
  pullback := Limits.pullback f f
  p₁ := pullback.fst f f
  p₂ := pullback.snd f f
  condition := pullback.condition
  isLimit := pullbackIsPullback f f

/-- The triple fibre product `triple f` as a Mathlib `ChosenPullback₃` of `chosenPullback f` with
itself, so that `p₁₂ = pr₀₁`, `p₂₃ = pr₁₂` and `p₁₃ = pr₀₂`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.1, Remark 1.7.
Catalogue: ht-def-descent-datum. -/
noncomputable def chosenPullback₃ :
    ChosenPullback₃ (chosenPullback f) (chosenPullback f) (chosenPullback f) where
  chosenPullback :=
    { pullback := triple f
      p₁ := pr₀₁ f
      p₂ := pr₁₂ f
      condition := pullback.condition
      isLimit := pullbackIsPullback _ _ }
  l :=
    { f := pr₀₂ f
      f_p₁ := pullback.lift_fst _ _ _
      f_p₂ := pullback.lift_snd _ _ _
      f_p := by
        change pr₀₂ f ≫ pullback.fst f f ≫ f = pr₀₁ f ≫ pullback.fst f f ≫ f
        rw [pullback.lift_fst_assoc, Category.assoc] }

end DescentDatum

open DescentDatum in
/-- A descent problem (descent datum) for a morphism of schemes `f : X → Y`: a sheaf of
`𝒪_X`-modules `F` and an isomorphism `ψ : d₁^* F ≅ d₀^* F` of sheaves on `X ×_Y X` (with
`d₁ = pullback.fst f f`, `d₀ = pullback.snd f f`), subject to the cocycle condition
`d₁^* ψ = d₀^* ψ ∘ d₂^* ψ` on `X ×_Y X ×_Y X`, written here as `pr₀₁^* ψ ≫ pr₁₂^* ψ = pr₀₂^* ψ`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.1, Remark 1.7.
Catalogue: ht-def-descent-datum. -/
structure DescentDatum where
  /-- The sheaf of `𝒪_X`-modules `F` to be descended (an object of `X.Modules`). -/
  sheaf : pullbackPseudofunctor.obj (.mk (op X))
  /-- The gluing isomorphism `ψ : d₁^* F ≅ d₀^* F` on `X ×_Y X`. -/
  glue : (pullbackPseudofunctor.map (pullback.fst f f).op.toLoc).toFunctor.obj sheaf ≅
    (pullbackPseudofunctor.map (pullback.snd f f).op.toLoc).toFunctor.obj sheaf
  /-- The cocycle condition on `X ×_Y X ×_Y X`. -/
  cocycle :
    pullHom glue.hom (pr₀₁ f) (pr₀₁ f ≫ pullback.fst f f) (pr₀₁ f ≫ pullback.snd f f) rfl rfl ≫
      pullHom glue.hom (pr₁₂ f) (pr₀₁ f ≫ pullback.snd f f) (pr₁₂ f ≫ pullback.snd f f)
        (pullback.condition (f := pullback.snd f f) (g := pullback.fst f f)).symm rfl =
    pullHom glue.hom (pr₀₂ f) (pr₀₁ f ≫ pullback.fst f f) (pr₁₂ f ≫ pullback.snd f f)
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

namespace DescentDatum

variable {f}

section Aux

private lemma idem_eq_id {C : Type*} [Category C] {A : C} (e e' : A ⟶ A) (h : e ≫ e = e)
    (h' : e ≫ e' = 𝟙 A) : e = 𝟙 A :=
  calc e = e ≫ e ≫ e' := by rw [h', Category.comp_id]
    _ = e ≫ e' := by rw [← Category.assoc, h]
    _ = 𝟙 A := h'

variable {C : Type*} [Category C] {G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}

private lemma pullHom_comp_eq {X₁ Z Z' : C} {M : G.obj (.mk (op X₁))} {p₁ p₂ p₃ : Z ⟶ X₁}
    {A : (G.map p₁.op.toLoc).toFunctor.obj M ⟶ (G.map p₂.op.toLoc).toFunctor.obj M}
    {B : (G.map p₂.op.toLoc).toFunctor.obj M ⟶ (G.map p₃.op.toLoc).toFunctor.obj M}
    {E : (G.map p₁.op.toLoc).toFunctor.obj M ⟶ (G.map p₃.op.toLoc).toFunctor.obj M}
    (h : A ≫ B = E) (g : Z' ⟶ Z) (a b c : Z' ⟶ X₁) (ha : g ≫ p₁ = a) (hb : g ≫ p₂ = b)
    (hc : g ≫ p₃ = c) :
    pullHom A g a b ha hb ≫ pullHom B g b c hb hc = pullHom E g a c ha hc := by
  subst h
  simp [pullHom]

private lemma pullHom_id_id {X₁ Z Z' : C} {M : G.obj (.mk (op X₁))} {p : Z ⟶ X₁} (g : Z' ⟶ Z)
    (a : Z' ⟶ X₁) (h : g ≫ p = a) :
    pullHom (𝟙 ((G.map p.op.toLoc).toFunctor.obj M)) g a a h h = 𝟙 _ := by
  simp [pullHom]

private lemma pullHom_congr_g {X₁ X₂ Z Z' : C} {M₁ : G.obj (.mk (op X₁))}
    {M₂ : G.obj (.mk (op X₂))} {f₁ : Z ⟶ X₁} {f₂ : Z ⟶ X₂}
    {φ : (G.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (G.map f₂.op.toLoc).toFunctor.obj M₂}
    {g g' : Z' ⟶ Z} (hg : g = g') {gf₁ : Z' ⟶ X₁} {gf₂ : Z' ⟶ X₂}
    {h₁ : g ≫ f₁ = gf₁} {h₂ : g ≫ f₂ = gf₂} :
    pullHom φ g gf₁ gf₂ h₁ h₂ = pullHom φ g' gf₁ gf₂ (hg ▸ h₁) (hg ▸ h₂) := by
  subst hg; rfl

end Aux

section Agreement

/-- The cocycle condition forces `ψ` to be the identity along the diagonal. -/
private lemma pullHom_glue_diagonal (D : DescentDatum f) :
    pullHom D.glue.hom (pullback.diagonal f) (𝟙 X) (𝟙 X) (by simp) (by simp) = 𝟙 _ := by
  let δ : X ⟶ triple f :=
    pullback.lift (pullback.diagonal f) (pullback.diagonal f) (by simp)
  have hδ₁ : δ ≫ pr₀₁ f = pullback.diagonal f := pullback.lift_fst _ _ _
  have hδ₂ : δ ≫ pr₁₂ f = pullback.diagonal f := pullback.lift_snd _ _ _
  have hδ₃ : δ ≫ pr₀₂ f = pullback.diagonal f := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hδ₁]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hδ₂]
  have key := pullHom_comp_eq D.cocycle δ (𝟙 X) (𝟙 X) (𝟙 X)
    (by rw [← Category.assoc, hδ₁, pullback.diagonal_fst])
    (by rw [← Category.assoc, hδ₁, pullback.diagonal_snd])
    (by rw [← Category.assoc, hδ₂, pullback.diagonal_snd])
  rw [pullHom_pullHom, pullHom_pullHom, pullHom_pullHom, pullHom_congr_g hδ₁,
    pullHom_congr_g hδ₂, pullHom_congr_g hδ₃] at key
  exact idem_eq_id _ _ key ((pullHom_comp_eq D.glue.hom_inv_id _ _ _ _ _ _ _).trans
    (pullHom_id_id _ _ _))

/-- The descent datum attached to a Mathlib descent datum `D'` for the one-element family `{f}`:
the sheaf `D'.obj ()` with `ψ` the gluing isomorphism of `D'` on `X ×_Y X`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.1, Remark 1.7.
Catalogue: ht-def-descent-datum. -/
noncomputable def ofDescentData
    (D' : pullbackPseudofunctor.DescentData (fun _ : Unit ↦ f)) : DescentDatum f where
  sheaf := D'.obj ()
  glue := D'.iso (pullback.fst f f ≫ f) (i₁ := ()) (i₂ := ()) (pullback.fst f f)
    (pullback.snd f f) rfl (pullback.condition (f := f) (g := f)).symm
  cocycle := by
    have h12 : pr₁₂ f ≫ pullback.fst f f ≫ f = pr₀₁ f ≫ pullback.fst f f ≫ f := by
      rw [← pullback.condition_assoc (f := pullback.snd f f) (g := pullback.fst f f),
        pullback.condition (f := f) (g := f)]
    have h02 : pr₀₂ f ≫ pullback.fst f f ≫ f = pr₀₁ f ≫ pullback.fst f f ≫ f := by
      rw [pullback.lift_fst_assoc, Category.assoc]
    have hb : (pr₀₁ f ≫ pullback.snd f f) ≫ f = pr₀₁ f ≫ pullback.fst f f ≫ f := by
      rw [Category.assoc, pullback.condition (f := f) (g := f)]
    have hc : (pr₁₂ f ≫ pullback.snd f f) ≫ f = pr₀₁ f ≫ pullback.fst f f ≫ f := by
      rw [Category.assoc, ← pullback.condition (f := f) (g := f), h12]
    have e₁ := D'.pullHom_hom (pr₀₁ f) (pullback.fst f f ≫ f) (pr₀₁ f ≫ pullback.fst f f ≫ f) rfl
      (i₁ := ()) (i₂ := ()) (pullback.fst f f) (pullback.snd f f) rfl
      (pullback.condition (f := f) (g := f)).symm
      (pr₀₁ f ≫ pullback.fst f f) (pr₀₁ f ≫ pullback.snd f f) rfl rfl
    have e₂ := D'.pullHom_hom (pr₁₂ f) (pullback.fst f f ≫ f) (pr₀₁ f ≫ pullback.fst f f ≫ f) h12
      (i₁ := ()) (i₂ := ()) (pullback.fst f f) (pullback.snd f f) rfl
      (pullback.condition (f := f) (g := f)).symm
      (pr₀₁ f ≫ pullback.snd f f) (pr₁₂ f ≫ pullback.snd f f)
      (pullback.condition (f := pullback.snd f f) (g := pullback.fst f f)).symm rfl
    have e₃ := D'.pullHom_hom (pr₀₂ f) (pullback.fst f f ≫ f) (pr₀₁ f ≫ pullback.fst f f ≫ f) h02
      (i₁ := ()) (i₂ := ()) (pullback.fst f f) (pullback.snd f f) rfl
      (pullback.condition (f := f) (g := f)).symm
      (pr₀₁ f ≫ pullback.fst f f) (pr₁₂ f ≫ pullback.snd f f)
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    have e := D'.hom_comp (pr₀₁ f ≫ pullback.fst f f ≫ f) (i₁ := ()) (i₂ := ()) (i₃ := ())
      (pr₀₁ f ≫ pullback.fst f f) (pr₀₁ f ≫ pullback.snd f f) (pr₁₂ f ≫ pullback.snd f f)
      (Category.assoc _ _ _) hb hc
    exact (congrArg₂ (· ≫ ·) e₁ e₂).trans (e.trans e₃.symm)

set_option maxHeartbeats 1000000 in
/-- The cocycle condition holds on any chosen triple product `X ×_Y X ×_Y X`. -/
private lemma cocycle_chosenPullback₃ (D : DescentDatum f)
    (h : ChosenPullback₃ (chosenPullback f) (chosenPullback f) (chosenPullback f)) :
    pullHom D.glue.hom h.p₁₂ h.p₁ h.p₂ h.p₁₂_p₁ h.p₁₂_p₂ ≫
      pullHom D.glue.hom h.p₂₃ h.p₂ h.p₃ h.p₂₃_p₂ h.p₂₃_p₃ =
    pullHom D.glue.hom h.p₁₃ h.p₁ h.p₃ h.p₁₃_p₁ h.p₁₃_p₃ := by
  let φ : h.pullback ⟶ triple f := pullback.lift h.p₁₂ h.p₂₃ h.isPullback₂.w
  have h₁ : φ ≫ pr₀₁ f = h.p₁₂ := pullback.lift_fst _ _ _
  have h₂ : φ ≫ pr₁₂ f = h.p₂₃ := pullback.lift_snd _ _ _
  have h₃ : φ ≫ pr₀₂ f = h.p₁₃ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, h₁]
      exact h.p₁₂_p₁.trans h.p₁₃_p₁.symm
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, h₂]
      exact h.p₂₃_p₃.trans h.p₁₃_p₃.symm
  have key := pullHom_comp_eq D.cocycle φ h.p₁ h.p₂ h.p₃
    (by rw [← Category.assoc, h₁]; exact h.p₁₂_p₁)
    (by rw [← Category.assoc, h₁]; exact h.p₁₂_p₂)
    (by rw [← Category.assoc, h₂]; exact h.p₂₃_p₃)
  rw [pullHom_pullHom, pullHom_pullHom, pullHom_pullHom, pullHom_congr_g h₁,
    pullHom_congr_g h₂, pullHom_congr_g h₃] at key
  exact key

set_option maxHeartbeats 1000000 in
/-- The cocycle condition of Mathlib's `DescentData'` for `ψ`, over `chosenPullback f` and an
arbitrary chosen triple product `h`. -/
private lemma pullHom'_glue_comp (D : DescentDatum f)
    (h : ChosenPullback₃ (chosenPullback f) (chosenPullback f) (chosenPullback f)) :
    Pseudofunctor.DescentData'.pullHom' (F := pullbackPseudofunctor)
        (sq := fun _ _ ↦ chosenPullback f) (obj := fun _ : Unit ↦ D.sheaf)
        (fun _ _ ↦ D.glue.hom) h.p (i₁ := ()) (i₂ := ()) h.p₁ h.p₂ ≫
      Pseudofunctor.DescentData'.pullHom' (F := pullbackPseudofunctor)
        (sq := fun _ _ ↦ chosenPullback f) (obj := fun _ : Unit ↦ D.sheaf)
        (fun _ _ ↦ D.glue.hom) h.p (i₁ := ()) (i₂ := ()) h.p₂ h.p₃ =
    Pseudofunctor.DescentData'.pullHom' (F := pullbackPseudofunctor)
        (sq := fun _ _ ↦ chosenPullback f) (obj := fun _ : Unit ↦ D.sheaf)
        (fun _ _ ↦ D.glue.hom) h.p (i₁ := ()) (i₂ := ()) h.p₁ h.p₃ := by
  rw [Pseudofunctor.DescentData'.pullHom'_eq_pullHom _ _ _ _ h.p₁₂ h.w₁ h.w₂ h.p₁₂_p₁ h.p₁₂_p₂,
    Pseudofunctor.DescentData'.pullHom'_eq_pullHom _ _ _ _ h.p₂₃ h.w₂ h.w₃ h.p₂₃_p₂ h.p₂₃_p₃,
    Pseudofunctor.DescentData'.pullHom'_eq_pullHom _ _ _ _ h.p₁₃ h.w₁ h.w₃ h.p₁₃_p₁ h.p₁₃_p₃]
  exact cocycle_chosenPullback₃ D h

/-- The diagonal condition of Mathlib's `DescentData'` for `ψ`, over `chosenPullback f`. -/
private lemma pullHom'_glue_self (D : DescentDatum f) :
    Pseudofunctor.DescentData'.pullHom' (F := pullbackPseudofunctor)
      (sq := fun _ _ ↦ chosenPullback f) (obj := fun _ : Unit ↦ D.sheaf)
      (fun _ _ ↦ D.glue.hom) f (i₁ := ()) (i₂ := ()) (𝟙 X) (𝟙 X) = 𝟙 _ := by
  rw [Pseudofunctor.DescentData'.pullHom'_eq_pullHom _ _ _ _ (pullback.diagonal f)
    (Category.id_comp f) (Category.id_comp f) (pullback.diagonal_fst f)
    (pullback.diagonal_snd f)]
  exact pullHom_glue_diagonal D

set_option maxHeartbeats 1000000 in
/-- The Mathlib descent datum for the one-element family `{f}` attached to a descent datum
`(F, ψ)`: the datum relative to the chosen pullbacks `chosenPullback f` and `chosenPullback₃ f`
with gluing map `ψ` (Mathlib's `DescentData'`), passed through `DescentData'.toDescentDataFunctor`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.1, Remark 1.7.
Catalogue: ht-def-descent-datum. -/
noncomputable def toDescentData (D : DescentDatum f) :
    pullbackPseudofunctor.DescentData (fun _ : Unit ↦ f) :=
  (Pseudofunctor.DescentData'.toDescentDataFunctor pullbackPseudofunctor
    (fun _ _ ↦ chosenPullback f) (fun _ _ _ ↦ chosenPullback₃ f)).obj
    { obj _ := D.sheaf
      hom _ _ := D.glue.hom
      pullHom'_hom_self i := by
        cases i
        exact pullHom'_glue_self D
      pullHom'_hom_comp i₁ i₂ i₃ := by
        cases i₁; cases i₂; cases i₃
        exact pullHom'_glue_comp D (chosenPullback₃ f) }

end Agreement

/-- The canonical isomorphism `c : d₁^*(f^* E) ≅ d₀^*(f^* E)` on `X ×_Y X` for a sheaf `E` on
`Y`, arising from `f ∘ d₁ = f ∘ d₀`. It is the gluing map of Mathlib's descent datum
`Pseudofunctor.DescentData.ofObj E` attached to `E` along the one-element family `{f}`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.1, Remark 1.7.
Catalogue: ht-def-effective-descent-datum-solution-to-a-descent-problem. -/
noncomputable def canonicalIso (E : pullbackPseudofunctor.obj (.mk (op Y))) :
    (pullbackPseudofunctor.map (pullback.fst f f).op.toLoc).toFunctor.obj
        ((pullbackPseudofunctor.map f.op.toLoc).toFunctor.obj E) ≅
      (pullbackPseudofunctor.map (pullback.snd f f).op.toLoc).toFunctor.obj
        ((pullbackPseudofunctor.map f.op.toLoc).toFunctor.obj E) :=
  (Pseudofunctor.DescentData.ofObj (F := pullbackPseudofunctor) (f := fun _ : Unit ↦ f) E).iso
    (pullback.fst f f ≫ f) (i₁ := ()) (i₂ := ()) (pullback.fst f f) (pullback.snd f f) rfl
    pullback.condition.symm

/-- A solution to a descent problem `(F, ψ)` for `f : X → Y`: a sheaf of `𝒪_Y`-modules `E` and
an isomorphism `φ₀ : f^* E ≅ F` such that the square formed by the canonical isomorphism
`c : d₁^* f^* E ≅ d₀^* f^* E`, `d₁^* φ₀`, `ψ` and `d₀^* φ₀` commutes:
`c ≫ d₀^* φ₀ = d₁^* φ₀ ≫ ψ`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.1, Remark 1.7.
Catalogue: ht-def-effective-descent-datum-solution-to-a-descent-problem. -/
structure Solution (D : DescentDatum f) where
  /-- The descended sheaf `E` on `Y` (an object of `Y.Modules`). -/
  sheaf : pullbackPseudofunctor.obj (.mk (op Y))
  /-- The isomorphism `φ₀ : f^* E ≅ F`. -/
  iso : (pullbackPseudofunctor.map f.op.toLoc).toFunctor.obj sheaf ≅ D.sheaf
  /-- The compatibility square `c ≫ d₀^* φ₀ = d₁^* φ₀ ≫ ψ`. -/
  comm : (canonicalIso sheaf).hom ≫
      (pullbackPseudofunctor.map (pullback.snd f f).op.toLoc).toFunctor.map iso.hom =
    (pullbackPseudofunctor.map (pullback.fst f f).op.toLoc).toFunctor.map iso.hom ≫ D.glue.hom

/-- A descent datum is effective when the descent problem has a solution.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, §1.1, Remark 1.7.
Catalogue: ht-def-effective-descent-datum-solution-to-a-descent-problem. -/
def IsEffective (D : DescentDatum f) : Prop := Nonempty D.Solution

end DescentDatum

end AlgebraicGeometry.Scheme.Modules
