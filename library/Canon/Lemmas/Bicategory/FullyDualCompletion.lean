import Canon.CategoryTheory.Bicategory.Monoidal.FullyDualPair
import Canon.Lemmas.BraidedDualizability.AdjointCorrector
import Canon.Lemmas.Bicategory.SerreCharacterisation

/-!
# Fully dualizable objects complete to fully dual pairs

In a symmetric monoidal bicategory an object is fully dualizable exactly when it is the left object
of a fully dual pair.

For a fully dualizable object the Serre automorphism and its inverse express the left adjoints of
the evaluation and of the coevaluation in the required form.  Conversely, in a fully dual pair every
1-cell `t ≫ ev` and `coev ≫ t` with an equivalence `t` has both adjoints of the same kind.

## Main results

* `SymMonBicat.isFullyDualizableObject_iff_exists_fullyDualPair`: the characterisation.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.SymMonBicat

open MonoidalBicategory BraidedDualizability.ThreeCells

variable {C : SymMonBicat.{w, v, u}}

/-- An endomorphism may be moved through the braiding. -/
theorem nonempty_tensorHom_comp_braiding {L R : C.carrier} (f : L ⟶ L) :
    Nonempty (C.monoidal.tensorHom (𝟙 R) f ≫ C.symmetric.braiding.bApp R L ≅
      C.symmetric.braiding.bApp R L ≫ C.monoidal.tensorHom f (𝟙 R)) := by
  let := Ho.monoidalCategory C.monoidal
  let := Ho.symmetricCategory C
  exact Ho.nonempty_iso_of_homMk_eq
    (BraidedCategory.braiding_naturality_right (⟨R⟩ : Ho C.carrier) (Ho.homMk f))

/-- Inverse endomorphisms of an object give inverse endomorphisms of its products. -/
theorem nonempty_tensorHom_comp_tensorHom {L : C.carrier} (R : C.carrier) {f g : L ⟶ L}
    (i : f ≫ g ≅ 𝟙 L) :
    Nonempty (C.monoidal.tensorHom f (𝟙 R) ≫ C.monoidal.tensorHom g (𝟙 R) ≅ 𝟙 _) := by
  let := Ho.monoidalCategory C.monoidal
  refine Ho.nonempty_iso_of_homMk_eq ?_
  have h : Ho.homMk f ≫ Ho.homMk g = 𝟙 (⟨L⟩ : Ho C.carrier) := Ho.homMk_congr i
  refine (MonoidalCategory.comp_whiskerRight (Ho.homMk f) (Ho.homMk g)
    (⟨R⟩ : Ho C.carrier)).symm.trans ?_
  rw [h]
  exact MonoidalCategory.id_whiskerRight _ _

/-- The composite of two 1-cells with inverses has the composite of the inverses as inverse. -/
def compInverseIso {B : Type u} [Bicategory.{w, v} B] {x y z : B} {f : x ⟶ y} {f' : y ⟶ x}
    {g : y ⟶ z} {g' : z ⟶ y} (p : f ≫ f' ≅ 𝟙 x) (q : g ≫ g' ≅ 𝟙 y) :
    (f ≫ g) ≫ g' ≫ f' ≅ 𝟙 x :=
  α_ _ _ _ ≪≫ whiskerLeftIso f ((α_ _ _ _).symm ≪≫ whiskerRightIso q f' ≪≫ λ_ f') ≪≫ p

/-- The 1-cells `t ≫ e` and `c ≫ t` with an equivalence `t`. -/
inductive IsTurned {B : Type u} [Bicategory.{w, v} B] {a b i : B} (e : a ⟶ i) (c : i ⟶ b) :
    ∀ ⦃x y : B⦄, (x ⟶ y) → Prop
  | left {x : B} {h : x ⟶ i} (t : x ⟶ a) (t' : a ⟶ x) (p : t ≫ t' ≅ 𝟙 x) (q : t' ≫ t ≅ 𝟙 a)
      (k : t ≫ e ≅ h) : IsTurned e c h
  | right {y : B} {h : i ⟶ y} (t : b ⟶ y) (t' : y ⟶ b) (p : t ≫ t' ≅ 𝟙 b) (q : t' ≫ t ≅ 𝟙 y)
      (k : c ≫ t ≅ h) : IsTurned e c h

/-- If `c ≫ u` is left adjoint to `e` and `w ≫ e` is left adjoint to `c`, for equivalences `u` and
`w`, then `e` and `c` have all adjoints. -/
theorem hasAllAdjoints_of_turned {B : Type u} [Bicategory.{w, v} B] {a b i : B} {e : a ⟶ i}
    {c : i ⟶ b} {u w : b ⟶ a} {u' w' : a ⟶ b} (pu : u ≫ u' ≅ 𝟙 b) (qu : u' ≫ u ≅ 𝟙 a)
    (pw : w ≫ w' ≅ 𝟙 b) (qw : w' ≫ w ≅ 𝟙 a) (he : c ≫ u ⊣ e) (hc : w ≫ e ⊣ c) :
    HasAllAdjoints e ∧ HasAllAdjoints c := by
  -- the right adjoints of `e` and `c`
  obtain ⟨aw⟩ := nonempty_adjunction_of_iso qw pw
  obtain ⟨au⟩ := nonempty_adjunction_of_iso qu pu
  obtain ⟨au'⟩ := nonempty_adjunction_of_iso pu qu
  obtain ⟨he'⟩ : Nonempty (e ⊣ c ≫ w) :=
    nonempty_adjunction_of_iso_left (aw.comp hc)
      ((α_ _ _ _).symm ≪≫ whiskerRightIso qw e ≪≫ λ_ e)
  obtain ⟨hc'⟩ : Nonempty (c ⊣ u ≫ e) :=
    nonempty_adjunction_of_iso_left (he.comp au)
      (α_ _ _ _ ≪≫ whiskerLeftIso c pu ≪≫ ρ_ c)
  have key : ∀ ⦃x y : B⦄ (h : x ⟶ y), IsTurned e c h →
      (∃ l : y ⟶ x, IsTurned e c l ∧ Nonempty (l ⊣ h)) ∧
        ∃ r : y ⟶ x, IsTurned e c r ∧ Nonempty (h ⊣ r) := by
    rintro x y h (⟨t, t', p, q, k⟩ | ⟨t, t', p, q, k⟩)
    · obtain ⟨at₁⟩ := nonempty_adjunction_of_iso p q
      obtain ⟨at₂⟩ := nonempty_adjunction_of_iso q p
      exact ⟨⟨_, .right (u ≫ t') (t ≫ u') (compInverseIso pu q) (compInverseIso p qu)
          (α_ _ _ _).symm, nonempty_adjunction_of_iso_right (he.comp at₂) k⟩,
        ⟨_, .right (w ≫ t') (t ≫ w') (compInverseIso pw q) (compInverseIso p qw)
          (α_ _ _ _).symm, nonempty_adjunction_of_iso_left (at₁.comp he') k⟩⟩
    · obtain ⟨at₁⟩ := nonempty_adjunction_of_iso p q
      obtain ⟨at₂⟩ := nonempty_adjunction_of_iso q p
      exact ⟨⟨_, .left (t' ≫ w) (w' ≫ t) (compInverseIso q pw) (compInverseIso qw p)
          (α_ _ _ _), nonempty_adjunction_of_iso_right (at₂.comp hc) k⟩,
        ⟨_, .left (t' ≫ u) (u' ≫ t) (compInverseIso q pu) (compInverseIso qu p)
          (α_ _ _ _), nonempty_adjunction_of_iso_left (hc'.comp at₁) k⟩⟩
  exact ⟨⟨_, key, .left (𝟙 a) (𝟙 a) (λ_ _) (λ_ _) (λ_ e)⟩,
    ⟨_, key, .right (𝟙 b) (𝟙 b) (λ_ _) (λ_ _) (ρ_ c)⟩⟩

/-- An object of a symmetric monoidal bicategory is fully dualizable exactly when it can be
completed to a fully dual pair. -/
theorem isFullyDualizableObject_iff_exists_fullyDualPair (L : C.carrier) :
    C.monoidal.IsFullyDualizableObject L ↔
      ∃ P : C.monoidal.FullyDualPair C.symmetric, P.left = L := by
  constructor
  · rintro ⟨P, rfl, ⟨K, hK, hP⟩, ⟨K', hK', hP'⟩⟩
    obtain ⟨⟨evL, -, ⟨aL⟩⟩, evR, -, ⟨aR⟩⟩ := hK _ hP
    obtain ⟨-, coevR, -, ⟨cR⟩⟩ := hK' _ hP'
    let D : C.AdjointDualPair := ⟨P, evR, aR⟩
    obtain ⟨T, ⟨k⟩, ⟨p⟩, ⟨q⟩⟩ := D.exists_inverse_of_leftAdjoint cR aL
    obtain ⟨s⟩ := D.nonempty_coev_comp_serre_tensor_iso
    obtain ⟨n⟩ := nonempty_tensorHom_comp_braiding (R := P.right) T
    obtain ⟨p'⟩ := nonempty_tensorHom_comp_tensorHom P.right p
    obtain ⟨q'⟩ := nonempty_tensorHom_comp_tensorHom P.right q
    let σ := C.symmetric.syllepsis
    obtain ⟨ab⟩ := nonempty_adjunction_of_iso (σ.fullTwistIso P.right P.left)
      (σ.fullTwistIso P.left P.right)
    obtain ⟨aS⟩ := nonempty_adjunction_of_iso p' q'
    obtain ⟨e⟩ := nonempty_adjunction_of_iso_left aL
      (k.symm ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso P.coev n.symm)
    obtain ⟨c⟩ := nonempty_adjunction_of_iso_right
      (ab.comp (aS.comp aR)) (g := P.coev)
      (whiskerRightIso (whiskerRightIso s.symm _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ p' ≪≫ ρ_ _) _ ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso _ (σ.fullTwistIso P.right P.left) ≪≫ ρ_ _)
    exact ⟨⟨P, D.serre, T, p, q, e, c⟩, rfl⟩
  · rintro ⟨P, rfl⟩
    let σ := C.symmetric.syllepsis
    obtain ⟨n⟩ := nonempty_tensorHom_comp_braiding (R := P.right) P.serreInv
    obtain ⟨p⟩ := nonempty_tensorHom_comp_tensorHom P.right P.homInvIso
    obtain ⟨q⟩ := nonempty_tensorHom_comp_tensorHom P.right P.invHomIso
    obtain ⟨he⟩ := nonempty_adjunction_of_iso_left P.evAdj (whiskerLeftIso P.coev n)
    obtain ⟨hc⟩ := nonempty_adjunction_of_iso_left P.coevAdj (α_ _ _ _).symm
    obtain ⟨h₁, h₂⟩ := hasAllAdjoints_of_turned
      (compInverseIso (σ.fullTwistIso P.right P.left) q)
      (compInverseIso p (σ.fullTwistIso P.left P.right))
      (compInverseIso (σ.fullTwistIso P.right P.left) p)
      (compInverseIso q (σ.fullTwistIso P.left P.right)) he hc
    exact ⟨P.toDualPair, rfl, h₁, h₂⟩

end CategoryTheory.Bicategory.SymMonBicat
