import Canon.Lemmas.CategoryTheory.EqToHomIdentification
import Canon.Lemmas.CategoryTheory.Monoidal.LinearExtensionEvaluation

/-!
# The translation in an evaluated extension

In the application `F` is the functor of colours of the multiplication, `ι` compares evaluation
before and after applying it, and `z` is the morphism along which evaluations are transported: it
is obtained from an invertible projection, and makes the transported translation followed by the
counit invertible.

## Main results

* `CategoryTheory.exists_isIso_eval_translation`: the morphism and the counit.
* `CategoryTheory.exists_exactPairing_of_translation`: the dual.
* `CategoryTheory.isIso_eval_pullback`, `CategoryTheory.exists_isIso_eval_of_pullback`: the
  coevaluation of a pulled back evaluation and of its extension.
-/

universe v v' v'' u u' u''

namespace CategoryTheory

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {A : Type u'} [Category.{v'} A] [MonoidalCategory A]

/-- An evaluation pulled back along a functor keeps an invertible coevaluation composite. -/
theorem isIso_eval_pullback {U : Type u} [Category.{v} U] [MonoidalCategory U] {K : Type u''}
    [Category.{v''} K] [MonoidalCategory K] (Q : U ⥤ K) [Q.Monoidal] (E : K ⥤ A) [E.Monoidal]
    (EU : U ⥤ A) [EU.Monoidal] (η : Q ⋙ E ≅ EU) [NatTrans.IsMonoidal η.hom] {r y z z₁ : U}
    (f : r ⊗ y ⟶ z) (f₁ : z ≅ z₁) {x' z' : K} (qx : x' ≅ Q.obj r) (qz : Q.obj z₁ ≅ z') {a : A}
    (κ : E.obj x' ≅ a) (e : 𝟙_ A ⟶ EU.obj y)
    (he : IsIso (EU.obj r ◁ e ≫ μ EU r y ≫ EU.map f)) :
    IsIso (a ◁ (e ≫ η.inv.app y) ≫ κ.inv ▷ E.obj (Q.obj y) ≫ μ E x' (Q.obj y) ≫
      E.map ((qx.hom ⊗ₘ 𝟙 (Q.obj y)) ≫ μ Q r y ≫ Q.map (f ≫ f₁.hom) ≫ qz.hom)) := by
  let k : a ≅ EU.obj r := κ.symm ≪≫ E.mapIso qx ≪≫ η.app r
  have hη := NatTrans.IsMonoidal.tensor (τ := η.hom) r y
  simp only [Functor.comp_obj, comp_μ, Category.assoc] at hη
  have hn := η.hom.naturality (f ≫ f₁.hom)
  simp only [Functor.comp_obj, Functor.comp_map] at hn
  have key : a ◁ (e ≫ η.inv.app y) ≫ κ.inv ▷ E.obj (Q.obj y) ≫ μ E x' (Q.obj y) ≫
      E.map ((qx.hom ⊗ₘ 𝟙 (Q.obj y)) ≫ μ Q r y ≫ Q.map (f ≫ f₁.hom) ≫ qz.hom) =
      k.hom ▷ 𝟙_ A ≫ (EU.obj r ◁ e ≫ μ EU r y ≫ EU.map f) ≫ EU.map f₁.hom ≫
        η.inv.app z₁ ≫ E.map qz.hom := by
    have h₁ : E.map (μ Q r y) ≫ E.map (Q.map (f ≫ f₁.hom)) =
        δ E (Q.obj r) (Q.obj y) ≫ (η.hom.app r ⊗ₘ η.hom.app y) ≫ μ EU r y ≫
          EU.map (f ≫ f₁.hom) ≫ η.inv.app z₁ := by
      rw [← reassoc_of% hη, Functor.Monoidal.δ_μ_assoc, ← reassoc_of% hn,
        Iso.hom_inv_id_app]
      simp
    simp only [Functor.map_comp, Category.assoc] at h₁ ⊢
    rw [reassoc_of% h₁, ← μ_natural_assoc, Functor.Monoidal.μ_δ_assoc,
      tensorHom_comp_tensorHom_assoc, ← tensorHom_id κ.inv, tensorHom_comp_tensorHom_assoc,
      ← id_tensorHom, tensorHom_comp_tensorHom_assoc]
    simp [k, tensorHom_def]
  rw [key]
  infer_instance

/-- The coevaluation of an extension of a pulled back evaluation. -/
theorem exists_isIso_eval_of_pullback [SymmetricCategory A] {W : Type u} [Category.{v} W]
    [MonoidalCategory W] {K : Type u} [Category.{v} K] [MonoidalCategory K] [SymmetricCategory K]
    {U : Type u''} [Category.{v''} U] [MonoidalCategory U] (Pre : W ⥤ K) [Pre.Monoidal] (E : K ⥤ A)
    [E.Braided] (Ep : W ⥤ A) [Ep.Monoidal] (η₁ : Pre ⋙ E ≅ Ep) [NatTrans.IsMonoidal η₁.hom]
    (Q : U ⥤ K) [Q.Monoidal] (EU : U ⥤ A) [EU.Monoidal] (η₂ : Q ⋙ E ≅ EU)
    [NatTrans.IsMonoidal η₂.hom] {aW H M : W} {a' N M₁ : K} {r y z z₁ : U} (f : r ⊗ y ⟶ z)
    (c : Pre.obj aW ≅ a') (φH : Pre.obj H ≅ N ⊗ Q.obj y) (φM : Pre.obj M ≅ N ⊗ M₁)
    (ev : a' ⊗ Q.obj y ⟶ M₁) (qx : a' ≅ Q.obj r) (f₁ : z ≅ z₁) (qz : Q.obj z₁ ≅ M₁)
    (hev : ev = (qx.hom ⊗ₘ 𝟙 (Q.obj y)) ≫ μ Q r y ≫ Q.map (f ≫ f₁.hom) ≫ qz.hom)
    (L : aW ⊗ H ⟶ M)
    (hL : μ Pre aW H ≫ Pre.map L ≫ φM.hom = (c.hom ⊗ₘ φH.hom) ≫ (α_ a' N (Q.obj y)).inv ≫
      (β_ a' N).hom ▷ Q.obj y ≫ (α_ N a' (Q.obj y)).hom ≫ N ◁ ev)
    {a : A} (κ : E.obj a' ≅ a) (κp : Ep.obj aW ≅ a)
    (hκ : η₁.hom.app aW ≫ κp.hom = E.map c.hom ≫ κ.hom) (i : 𝟙_ A ≅ E.obj N) (e : 𝟙_ A ⟶ EU.obj y)
    (he : IsIso (EU.obj r ◁ e ≫ μ EU r y ≫ EU.map f)) :
    ∃ e' : 𝟙_ A ⟶ Ep.obj H, IsIso (a ◁ e' ≫ κp.inv ▷ Ep.obj H ≫ μ Ep aW H ≫ Ep.map L) := by
  subst hev
  exact exists_isIso_eval_of_extension Pre E Ep η₁.hom c φH φM _ L hL κ κp hκ i
    (e ≫ η₂.inv.app y) (isIso_eval_pullback Q E EU η₂ f f₁ qx qz κ e he)

variable {B₁ : Type u} [Category.{v} B₁] [MonoidalCategory B₁] {A₁ : Type u} [Category.{v} A₁]
  [MonoidalCategory A₁] {B : Type u''} [Category.{v''} B] [MonoidalCategory B]

/-- **The morphism of an invertible projection, read in an evaluated translation.** -/
theorem exists_isIso_eval_translation [SymmetricCategory B] [SymmetricCategory A]
    (Mb : B₁ ⥤ A₁) [Mb.Monoidal] (E : A₁ ⥤ A) [E.Monoidal] (EB : B₁ ⥤ B) [EB.Monoidal]
    (F : B ⥤ A) [F.Braided] (ι : EB ⋙ F ≅ Mb ⋙ E) [NatTrans.IsMonoidal ι.hom]
    (hι : ∀ w, ∃ e, ι.hom.app w = eqToHom e) {Y x X : B₁} (ψ₀ : Y ≅ x ⊗ X) {tm : A₁}
    (τ : tm ⟶ Mb.obj Y) (hτ : ∃ e, τ = eqToHom e) {yc x₀ d r p : B} {u v : A}
    (qY : EB.obj Y ≅ yc) (hqY : ∃ e, qY.hom = eqToHom e) (qx : EB.obj x ≅ x₀)
    (qX : EB.obj X ≅ d) (c : F.obj d ⟶ u) (c' : F.obj r ⟶ v)
    (hc' : ∀ V, Function.Bijective fun z : V ⟶ r => F.map z ≫ c') (k : v ≅ u ⊗ F.obj x₀)
    (P : d ⊗ x₀ ≅ r) (hP : F.map P.hom ≫ c' ≫ k.hom = δ F d x₀ ≫ c ▷ F.obj x₀)
    (i : u ≅ 𝟙_ A) {a : A} (κ : E.obj (Mb.obj x) ≅ a) (j : F.obj p ≅ a ⊗ 𝟙_ A) :
    ∃ (ε : E.obj (Mb.obj X) ⟶ 𝟙_ A) (z : p ⟶ yc), ∀ {pm : A} (θ : pm ⟶ E.obj tm),
      (∃ e e', θ = eqToHom e ≫ F.map z ≫ eqToHom e') →
        IsIso (θ ≫ E.map (τ ≫ Mb.map ψ₀.hom ≫ δ Mb x X) ≫ δ E (Mb.obj x) (Mb.obj X) ≫
          (κ.hom ⊗ₘ ε)) := by
  let κ₀ : F.obj x₀ ≅ a := F.mapIso qx.symm ≪≫ ι.app x ≪≫ κ
  let ε : E.obj (Mb.obj X) ⟶ 𝟙_ A := ι.inv.app X ≫ F.map qX.hom ≫ c ≫ i.hom
  let J : yc ≅ x₀ ⊗ d := qY.symm ≪≫ EB.mapIso ψ₀ ≪≫ (Functor.Monoidal.μIso EB x X).symm ≪≫
    (qx ⊗ᵢ qX)
  obtain ⟨z, hz⟩ := exists_isIso_map_comp F c c' hc' k P hP κ₀ i j
  refine ⟨ε, z ≫ J.inv, fun {pm} θ hθ => ?_⟩
  obtain ⟨eY, hY⟩ := hι Y
  obtain ⟨eτ, rfl⟩ := hτ
  obtain ⟨e, e', rfl⟩ := hθ
  obtain ⟨eq, hq⟩ := hqY
  have hmid : E.map (Mb.map ψ₀.hom ≫ δ Mb x X) ≫ δ E (Mb.obj x) (Mb.obj X) ≫ (κ.hom ⊗ₘ ε) =
      ι.inv.app Y ≫ F.map (qY.hom ≫ J.hom) ≫ δ F x₀ d ≫ (κ₀.hom ⊗ₘ (c ≫ i.hom)) := by
    have hι' := NatTrans.IsMonoidal.tensor (τ := ι.hom) x X
    simp only [Functor.comp_obj, comp_μ, Category.assoc] at hι'
    have hn := ι.hom.naturality ψ₀.hom
    simp only [Functor.comp_obj, Functor.comp_map] at hn
    have h₁ : F.map (δ EB x X) ≫ δ F (EB.obj x) (EB.obj X) ≫ (ι.hom.app x ⊗ₘ ι.hom.app X) =
        ι.hom.app (x ⊗ X) ≫ E.map (δ Mb x X) ≫ δ E (Mb.obj x) (Mb.obj X) := by
      rw [← cancel_epi (F.map (μ EB x X)), ← cancel_epi (μ F (EB.obj x) (EB.obj X)),
        ← F.map_comp_assoc, Functor.Monoidal.μ_δ, F.map_id, Category.id_comp,
        Functor.Monoidal.μ_δ_assoc, reassoc_of% hι', ← E.map_comp_assoc,
        Functor.Monoidal.μ_δ, E.map_id, Category.id_comp, Functor.Monoidal.μ_δ, Category.comp_id]
    rw [← cancel_epi (ι.hom.app Y)]
    simp only [Functor.map_comp, Category.assoc]
    rw [← reassoc_of% hn, ← reassoc_of% h₁, Iso.hom_inv_id_app_assoc]
    simp only [J, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
      Category.assoc, tensorIso_hom, Functor.Monoidal.μIso_inv]
    rw [← F.map_comp_assoc qY.hom qY.inv, qY.hom_inv_id, F.map_id, Category.id_comp,
      ← δ_natural_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp [κ₀, ε]
  have hid : ∃ e, eqToHom e' ≫ E.map (eqToHom eτ) ≫ ι.inv.app Y ≫ F.map qY.hom = eqToHom e :=
    exists_eqToHom_comp ⟨e', rfl⟩ (exists_eqToHom_comp (exists_eqToHom_map E ⟨eτ, rfl⟩)
      (exists_eqToHom_comp (exists_eqToHom_inv (i := ι.app Y) ⟨eY, hY⟩)
        (exists_eqToHom_map F ⟨eq, hq⟩)))
  obtain ⟨_, hid⟩ := hid
  rw [E.map_comp]
  simp only [Category.assoc]
  rw [hmid]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hid, eqToHom_refl, Category.id_comp, ← F.map_comp_assoc J.inv, J.inv_hom_id,
    F.map_id, Category.id_comp]
  have : IsIso (F.map z ≫ δ F x₀ d ≫ (κ₀.hom ⊗ₘ (c ≫ i.hom))) := hz
  infer_instance

/-- **A dual from linear lifts, an invertible projection and transports.** -/
theorem exists_exactPairing_of_translation [IsIdempotentComplete A] [SymmetricCategory B]
    [SymmetricCategory A] [SymmetricCategory A₁] (Mb : B₁ ⥤ A₁) [Mb.Monoidal] (T : A₁ ⥤ A₁)
    [T.Monoidal] (E : A₁ ⥤ A) [E.Braided] (Ep : A₁ ⥤ A) [Ep.Monoidal] (EB : B₁ ⥤ B) [EB.Monoidal]
    (F : B ⥤ A) [F.Braided] (ι : EB ⋙ F ≅ Mb ⋙ E) [NatTrans.IsMonoidal ι.hom]
    (hι : ∀ w, ∃ e, ι.hom.app w = eqToHom e) {Y x X : B₁} (ψ₀ : Y ≅ x ⊗ X)
    (τ : T.obj (Mb.obj X) ⟶ Mb.obj Y) (hτ : ∃ e, τ = eqToHom e) {yc x₀ d r p : B} {u v : A}
    (qY : EB.obj Y ≅ yc) (hqY : ∃ e, qY.hom = eqToHom e) (qx : EB.obj x ≅ x₀)
    (qX : EB.obj X ≅ d) (c : F.obj d ⟶ u) (c' : F.obj r ⟶ v)
    (hc' : ∀ V, Function.Bijective fun z : V ⟶ r => F.map z ≫ c') (k : v ≅ u ⊗ F.obj x₀)
    (P : d ⊗ x₀ ≅ r) (hP : F.map P.hom ≫ c' ≫ k.hom = δ F d x₀ ≫ c ▷ F.obj x₀)
    (i : u ≅ 𝟙_ A) {a : A} (κ : E.obj (Mb.obj x) ≅ a) (hκ : ∃ e, κ.hom = eqToHom e)
    (κp : Ep.obj (Mb.obj x) ≅ a) (hκp : ∃ e, κp.hom = eqToHom e) (j : F.obj p ≅ a ⊗ 𝟙_ A)
    (htransport : ∀ z : p ⟶ yc, ∃ θ : Ep ⟶ T ⋙ E, NatTrans.IsMonoidal θ ∧
      (∃ e, θ.app (Mb.obj x) = eqToHom e) ∧
      ∃ e e', θ.app (Mb.obj X) = eqToHom e ≫ F.map z ≫ eqToHom e')
    (ct : T.obj (Mb.obj x) ≅ Mb.obj x) (hct : ∃ e, ct.hom = eqToHom e) {H : A₁}
    (L : Mb.obj x ⊗ H ⟶ Mb.obj X) (l : T.obj H ⟶ Mb.obj x ⊗ H)
    (hl : Mb.obj x ◁ l ≫ (α_ (Mb.obj x) (Mb.obj x) H).inv ≫
        (β_ (Mb.obj x) (Mb.obj x)).hom ▷ H ≫ (α_ (Mb.obj x) (Mb.obj x) H).hom ≫ Mb.obj x ◁ L =
      ct.inv ▷ T.obj H ≫ μ T (Mb.obj x) H ≫ T.map L ≫ τ ≫ Mb.map ψ₀.hom ≫ δ Mb x X)
    (e : 𝟙_ A ⟶ Ep.obj H)
    (h₁ : IsIso (a ◁ e ≫ κp.inv ▷ Ep.obj H ≫ μ Ep (Mb.obj x) H ≫ Ep.map L)) :
    ∃ b : A, Nonempty (ExactPairing a b) := by
  obtain ⟨ε, z, hz⟩ := exists_isIso_eval_translation Mb E EB F ι hι ψ₀ τ hτ qY hqY qx qX c c' hc'
    k P hP i κ j
  obtain ⟨θ, hθm, hθx, hθX⟩ := htransport z
  exact exists_exactPairing_of_linear_lifts T E Ep θ ct L l _ hl κ κp
    (eq_of_exists_eqToHom (exists_eqToHom_comp hθx
      (exists_eqToHom_comp (exists_eqToHom_map E hct) hκ)) hκp) ε e h₁ (hz (θ.app _) hθX)

end CategoryTheory
