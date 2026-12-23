/-
The selection by loops of halves at the regular boundary of graded vector spaces.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.LoopSpan
import Canon.FusionFieldTheory.Proofs.Boundary.SelectedInvariant
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.FusionFieldTheory.Boundary.GeneratorLines
import Canon.Lemmas.FusionFieldTheory.Boundary.RegularComponents
import Canon.Lemmas.FusionFieldTheory.Boundary.RegularPairs
import Canon.Lemmas.FusionFieldTheory.Boundary.TransferredComponents
import Canon.Lemmas.TensorCat.VecG.Grading

/-!
# The selection by loops at the regular boundary

Let `E = C ⊠ Cᵐᵒᵖ` for `C = Vec_G^ω`, let `u` and `u'` be halves between a boundary `c` with a
generator `o` and the regular boundary, whose values at the unit are moved lines, and let loops
absorb translations by pairs with second degree `g`, acting as `G` does on the images of the
halves in a bicategory to which a transfer leads. Then some invertible endomorphism of `c`
has a non-zero transformation into `u ≫ u'` fixed by all the actions carried back, through which
all fixed ones factor, and the actions carried back span the endomorphisms of `u ≫ u'`.

* `FusionFieldTheory.Boundary.simple_generator_pair`: moved generators are simple.
* `FusionFieldTheory.Boundary.exists_eq_smul_id_generator_pair`: they have scalar endomorphisms.
* `FusionFieldTheory.Boundary.exists_selected_regular_loops`: **the selection.**
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat
  TensorCat.VecG MonoidalOpposite
open FusionFieldTheory.Dualizable (HomTransfer)
open scoped Bicategory CategoryTheory.MonoidalCategory.MonoidalRightAction

namespace FusionFieldTheory.Boundary

open TensorCat.FinTensorCat (vect)

universe w₂ v₂ u₂

variable {k : Type} [Field k] {G : Type} [Group G] [Finite G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {E : FinTensorCat.{0, 0, 1} k}
  (P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)
  {c : FinBimodCat k (vect k) E} {o : c.carrier}
  (F : VecG k ω ⥤ E.carrier) [(F ⋙ MonoidalRightAction.actionLeft E.carrier o).IsEquivalence]
  (hF : ∀ a, Nonempty (F.obj (single k ω a) ≅ P.functor.obj (single k ω a, mop (single k ω 1))))
  (hc : ∀ b, ∃ a, Nonempty (o ⊙ᵣ P.functor.obj (single k ω a, mop (single k ω b)) ≅ o) ∧
    ∀ a', a' ≠ a → ∀ e : o ⊙ᵣ P.functor.obj (single k ω a', mop (single k ω b)) ⟶ o, e = 0)

include hF hc in
/-- A generator moved by a pair of lines is simple. -/
theorem simple_generator_pair (a b : G) :
    Simple (o ⊙ᵣ P.functor.obj (single k ω a, mop (single k ω b))) := by
  obtain ⟨a', ⟨i⟩, -⟩ := hc b
  obtain ⟨la⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) a' (a'⁻¹ * a)
  obtain ⟨lb⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) 1 b
  obtain ⟨iF⟩ := hF (a'⁻¹ * a)
  let T := F ⋙ MonoidalRightAction.actionLeft E.carrier o
  let p : P.functor.obj (single k ω a', mop (single k ω b)) ⊗
      P.functor.obj (single k ω (a'⁻¹ * a), mop (single k ω 1)) ≅
        P.functor.obj (single k ω a, mop (single k ω b)) :=
    Functor.Monoidal.μIso P.functor _ _ ≪≫ P.functor.mapIso
      ((la ≪≫ eqToIso (by rw [mul_inv_cancel_left])).prod
        ((lb ≪≫ eqToIso (by rw [one_mul])).mop))
  let e : T.obj (single k ω (a'⁻¹ * a)) ≅
      o ⊙ᵣ P.functor.obj (single k ω a, mop (single k ω b)) :=
    (MonoidalRightAction.actionRight c.carrier _).mapIso i.symm ≪≫
      (MonoidalRightAction.actionAssocIso o _ _).symm ≪≫
        (MonoidalRightAction.actionLeft E.carrier o).mapIso
          (whiskerLeftIso _ iF ≪≫ p)
  have := simple_obj T (single k ω (a'⁻¹ * a))
  exact Simple.of_iso e.symm

omit hc in
/-- A generator with scalar endomorphisms moved by a pair of lines has scalar endomorphisms. -/
theorem exists_eq_smul_id_generator_pair (hend : ∀ e : o ⟶ o, ∃ r : k, e = r • 𝟙 o) (a b : G)
    (e : o ⊙ᵣ P.functor.obj (single k ω a, mop (single k ω b)) ⟶
      o ⊙ᵣ P.functor.obj (single k ω a, mop (single k ω b))) : ∃ r : k, e = r • 𝟙 _ := by
  obtain ⟨i⟩ := nonempty_pair_tensor_inv P a b
  obtain ⟨i'⟩ := nonempty_pair_tensor_inv P a⁻¹ b⁻¹
  let q := P.functor.obj (single k ω a⁻¹, mop (single k ω b⁻¹))
  let R := MonoidalRightAction.actionRight c.carrier q
  have key : ∀ {X : c.carrier} (e : X ⟶ X), (R.obj X ≅ o) →
      ∃ r : k, R.map e = R.map (r • 𝟙 X) := fun e j => by
    obtain ⟨r, hr⟩ := hend (j.inv ≫ R.map e ≫ j.hom)
    refine ⟨r, ?_⟩
    rw [R.map_smul, R.map_id, ← cancel_epi j.inv, ← cancel_mono j.hom, Category.assoc, hr,
      Linear.comp_smul, Linear.smul_comp, Category.comp_id, j.inv_hom_id]
  obtain ⟨r, hr⟩ := key e ((MonoidalRightAction.actionAssocIso o _ q).symm ≪≫
    (MonoidalRightAction.actionLeft E.carrier o).mapIso i ≪≫ ρᵣ o)
  exact ⟨r, eq_of_actionHomLeft_eq i' hr⟩

variable [IsSemisimple c.carrier] [IsSemisimple E.carrier]
  {B : Type u₂} [Bicategory.{w₂, v₂} B] {p : Fin 2 → B}
  (Φ : HomTransfer ![c, vectRegular E] p) {u : c ⟶ vectRegular E} {u' L : vectRegular E ⟶ c}

omit [(F ⋙ MonoidalRightAction.actionLeft E.carrier o).IsEquivalence] in
set_option backward.isDefEq.respectTransparency false in
include hc in
/-- **The selection.** When loops at images of halves between `c` and the regular boundary absorb
translations by pairs with second degree `g` and compose as `G`, the actions carried back
fix a non-zero transformation into `u ≫ u'` from exactly one invertible endomorphism of `c`, and
span the endomorphisms of `u ≫ u'`. -/
theorem exists_selected_regular_loops [Fintype G] (hG : (Fintype.card G : k) ≠ 0)
    (hgen : ∀ X : c.carrier, ∃ e : E.carrier, Nonempty (X ≅ o ⊙ᵣ e))
    (hne : 𝟙 o ≠ 0) (hend : ∀ e : o ⟶ o, ∃ r : k, e = r • 𝟙 o)
    (adj : Bicategory.Adjunction L u) (x z : G)
    (eL : L.toFunctor.obj (𝟙_ E.carrier) ≅
      o ⊙ᵣ P.functor.obj (single k ω x, mop (single k ω 1)))
    (eu'₁ : u'.toFunctor.obj (𝟙_ E.carrier) ≅
      o ⊙ᵣ P.functor.obj (single k ω z, mop (single k ω 1)))
    {f : G → (vectRegular E ⟶ vectRegular E)} (h : G → G)
    (ef : ∀ g, (f g).toFunctor.obj (𝟙_ E.carrier) ≅
      P.functor.obj (single k ω (h g), mop (single k ω g)))
    {β : p 0 ⟶ p 1} {ε : p 1 ⟶ p 0} {t : G → (p 1 ⟶ p 1)}
    (eu : (Φ.equiv 0 1).functor.obj u ≅ β) (eu' : (Φ.equiv 1 0).functor.obj u' ≅ ε)
    (θ : ∀ g, (Φ.equiv 1 1).functor.obj (f g) ≅ t g)
    (φ : ∀ g, β ≫ t g ⟶ β) (ψ : ∀ g, ε ⟶ t g ≫ ε) [∀ g, IsIso (φ g)] [∀ g, IsIso (ψ g)]
    (hmul : ∀ g g', (β ◁ ψ g ≫ (Bicategory.associator _ _ _).inv ≫ φ g ▷ ε) ≫
        (β ◁ ψ g' ≫ (Bicategory.associator _ _ _).inv ≫ φ g' ▷ ε) =
      β ◁ ψ (g * g') ≫ (Bicategory.associator _ _ _).inv ≫ φ (g * g') ▷ ε) :
    ∃ A : G → (u ≫ u' ⟶ u ≫ u'),
      (∀ g, (Φ.equiv 0 0).functor.map (A g) =
        ((Φ.compIso (i := 0) (j := 1) (l := 0) u u').inv ≫
          eu.hom ▷ (Φ.equiv 1 0).functor.obj u' ≫ β ◁ eu'.hom) ≫
          (β ◁ ψ g ≫ (Bicategory.associator _ _ _).inv ≫ φ g ▷ ε) ≫
            β ◁ eu'.inv ≫ eu.inv ▷ (Φ.equiv 1 0).functor.obj u' ≫
              (Φ.compIso (i := 0) (j := 1) (l := 0) u u').hom) ∧
      (∀ χ : u ≫ u' ⟶ u ≫ u', ∃ r : G → k, χ = ∑ g, r g • A g) ∧
      ∃ (j j' : c ⟶ c) (σ : j ⟶ u ≫ u'), Nonempty (j ≫ j' ≅ 𝟙 c) ∧
        Nonempty (j' ≫ j ≅ 𝟙 c) ∧ σ ≠ 0 ∧ (∀ g, σ ≫ A g = σ) ∧
        ∀ (i : c ⟶ c) (τ : i ⟶ u ≫ u'), (∀ g, τ ≫ A g = τ) → ∃ ρ : i ⟶ j, ρ ≫ σ = τ := by
  have : HasFiniteBiproducts c.carrier := by
    obtain ⟨ab, hab⟩ := c.isFiniteAbelian.abelian
    have key : ∀ (Q : Preadditive c.carrier), ab.toPreadditive = Q →
        letI := Q; HasFiniteBiproducts c.carrier := fun Q hQ => by
      subst hQ
      exact @Abelian.hasFiniteBiproducts _ _ ab
    exact key _ hab
  obtain ⟨F, _, _, hF⟩ := exists_lineFunctor P hgen hne hend hc
  have hso : Simple o := by
    obtain ⟨a, ⟨i⟩, -⟩ := hc 1
    have := simple_generator_pair P F hF hc a 1
    exact Simple.of_iso i.symm
  obtain ⟨a, ι, hne, honly, hline⟩ :=
    exists_components_of_adjunction P adj x eL hne hend hc
  obtain ⟨π, hsum, hid, horth⟩ := exists_pair_components P a ι honly hline hne
  let s (g : G) : E.carrier := P.functor.obj (single k ω (a g), mop (single k ω g))
  -- the parts are permuted from the right, so by the opposite group from the left
  let _ : Fintype Gᵐᵒᵖ := Fintype.ofEquiv G MulOpposite.opEquiv
  obtain ⟨A, P', Q', hiso, hA, hmap, h₁, h₂, h₃, h₄⟩ := exists_transferred_components
    (G := Gᵐᵒᵖ) Φ eu eu' (fun g => θ g.unop) (fun g => φ g.unop) (fun g => ψ g.unop)
    (fun g h' => hmul h'.unop g.unop) (fun g => s g.unop) (fun g => π g.unop) (fun g => ι g.unop)
    ((Fintype.sum_equiv MulOpposite.opEquiv _ _ fun _ => rfl).symm.trans hsum)
    (fun g => hid g.unop)
    (fun g h' hgh => horth _ _ fun h'' => hgh (MulOpposite.unop_injective h''))
    1 (fun g b hb m => translation_hom_eq_zero P (f g.unop) (ef g.unop)
      (fun h'' => hb (MulOpposite.unop_injective h'')) m)
  let U : E.carrier ⥤ c.carrier := u'.toFunctor
  let _ : U.RightLinear E.carrier := u'.rightLinear
  have es : ∀ g, Nonempty (U.obj (s g) ≅
      o ⊙ᵣ P.functor.obj (single k ω (z * a g), mop (single k ω g))) := fun g => by
    obtain ⟨la⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) z (a g)
    obtain ⟨lb⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) g 1
    exact ⟨U.mapIso (MonoidalCategory.leftUnitor (s g)).symm ≪≫
      (Functor.RightLinear.μᵣIso U (𝟙_ E.carrier) (s g)).symm ≪≫
      (MonoidalRightAction.actionRight c.carrier (s g)).mapIso eu'₁ ≪≫
      (MonoidalRightAction.actionAssocIso o _ _).symm ≪≫
      (MonoidalRightAction.actionLeft E.carrier o).mapIso (Functor.Monoidal.μIso P.functor _ _ ≪≫
        P.functor.mapIso (la.prod ((lb ≪≫ eqToIso (by rw [mul_one])).mop)))⟩
  have : ∀ g, Simple (U.obj (s g)) := fun g => by
    have := simple_generator_pair P F hF hc (z * a g) g
    exact Simple.of_iso (es g).some
  have : (tensorLeft (single k ω (z * a 1))).IsEquivalence :=
    isEquivalence_tensorLeft_of_tensorIso
      (VecG.singleTensorIso _ (z * a 1)⁻¹ ≪≫ eqToIso (by rw [mul_inv_cancel]; rfl))
      (VecG.singleTensorIso (z * a 1)⁻¹ _ ≪≫ eqToIso (by rw [inv_mul_cancel]; rfl))
  obtain ⟨j, j', σ, hj, hj', hσ, hfix, huniq⟩ := exists_selected_invariant A
    (fun g => U.obj (s g.unop)) P' Q' h₁ h₂ h₃ h₄ hA
    (by rwa [Fintype.card_congr MulOpposite.opEquiv.symm]) hgen F (single k ω (z * a 1))
    ((es 1).some ≪≫ (MonoidalRightAction.actionLeft E.carrier o).mapIso (hF _).some.symm)
  have : Simple (u'.toFunctor.obj (𝟙_ E.carrier)) := by
    have := simple_generator_pair P F hF hc z 1
    exact Simple.of_iso eu'₁
  have hend' : ∀ e : u'.toFunctor.obj (𝟙_ E.carrier) ⟶ u'.toFunctor.obj (𝟙_ E.carrier),
      ∃ r : k, e = r • 𝟙 _ := fun e => by
    obtain ⟨r, hr⟩ := exists_eq_smul_id_generator_pair P hend z 1 (eu'₁.inv ≫ e ≫ eu'₁.hom)
    refine ⟨r, ?_⟩
    rw [← cancel_epi eu'₁.inv, ← cancel_mono eu'₁.hom, Category.assoc, hr, Linear.comp_smul,
      Linear.smul_comp, Category.comp_id, eu'₁.inv_hom_id]
  let e₀ : E.carrier := P.functor.obj (single k ω x, mop (single k ω 1))
  have : ∀ g : Gᵐᵒᵖ, Simple (U.obj (s g.unop) ⊙ᵣ e₀) := fun g => by
    have := simple_generator_pair P F hF hc (z * a g.unop * x) (1 * g.unop)
    let i : U.obj (s g.unop) ⊙ᵣ e₀ ≅ o ⊙ᵣ P.functor.obj
        (single k ω (z * a g.unop * x), mop (single k ω (1 * g.unop))) :=
      (MonoidalRightAction.actionRight c.carrier e₀).mapIso (es g.unop).some ≪≫
        (MonoidalRightAction.actionAssocIso o _ _).symm ≪≫
          (MonoidalRightAction.actionLeft E.carrier o).mapIso (nonempty_pair_tensor P _ _ x 1).some
    exact Simple.of_iso i
  refine ⟨fun g => A (MulOpposite.op g), fun g => hmap (MulOpposite.op g), fun χ => ?_,
    j, j', σ, hj, hj', hσ,
    fun g => hfix _, fun i τ h => huniq i τ fun g => h g.unop⟩
  obtain ⟨r, hr⟩ := exists_eq_sum_smul_loops_of_adjunction adj A (fun g => U.obj (s g.unop))
    P' Q' h₁ h₂ h₃ h₄ hA e₀ eL hend' χ
  exact ⟨fun g => r (MulOpposite.op g),
    hr.trans (Fintype.sum_equiv MulOpposite.opEquiv _ _ fun _ => rfl).symm⟩

end FusionFieldTheory.Boundary
