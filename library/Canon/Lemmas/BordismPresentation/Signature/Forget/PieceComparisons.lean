/-
The comparisons of composites and tensor products as isomorphisms of bordisms.
-/
import Canon.Lemmas.BordismPresentation.Signature.Forget.Calculus
import Canon.Lemmas.Bordism.CircleCellsModels
import Canon.Lemmas.Bordism.Oriented.CompanionCell

/-!
# Comparisons as isomorphisms of bordisms

When the comparisons of the factors are mapping cylinders of isomorphisms of bordisms, so is the
comparison of a composite and that of a tensor product, and the isomorphism carries each piece to
the matching piece.  The comparison of an identity is exact on the collars.

## Main definitions

* `BordismB.MonoidalCells.bordEquiv`: the points of a bordism read between equal manifolds.

## Main results

* `BordismB.MonoidalCells.exists_compCmp_ofDiffeo`, `exists_tensorCmp_ofDiffeo`,
  `exists_idIso_ofDiffeo`.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory

noncomputable section

namespace BordismB

namespace MonoidalCells

open TwoBordism (Class)
open Oriented Oriented.CobBicat

variable {m : ℕ} {M : SymMonBicat.{1, 1, 1}} {obj : M.carrier → ClosedOrientedManifold m}
  {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  (K : MonoidalCells m M obj hom hom₂) {a a' b b' c : M.carrier}
  {X X' Y Y' Z : (BordismBicat m).carrier}

/-- The points of the bordism of `f`, read between manifolds equal to those of its ends. -/
def bordEquiv (hx : obj a = X) (hy : obj b = Y) (f : a ⟶ b) :
    (hom f).carrier ≃ BordismB.carrier (K.bord hx hy f) := by
  subst hx hy
  exact _root_.Equiv.refl _

omit K in
/-- An isomorphism of a composite of bordisms followed by isomorphisms of the factors. -/
private theorem whisker_ofDiffeo {U V W : CobBicat m} {S : U ⟶ W} {f f' : U ⟶ V} {g g' : V ⟶ W}
    (c : CollarDiffeo S (f ≫ g)) {i : f ≅ f'} {j : g ≅ g'} {φ : CollarDiffeo f f'}
    {χ : CollarDiffeo g g'} (hi : i.hom = Class.ofDiffeo φ) (hj : j.hom = Class.ofDiffeo χ) :
    (mapCyl c ≪≫ whiskerRightIso i g ≪≫ whiskerLeftIso f' j).hom =
      Class.ofDiffeo (c.trans ((glueDiffeo φ (CollarDiffeo.refl g)).trans
        (glueDiffeo (CollarDiffeo.refl f') χ))) := by
  obtain rfl : i = mapCyl φ := Iso.ext hi
  obtain rfl : j = mapCyl χ := Iso.ext hj
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, mapCyl_whiskerRight,
    mapCyl_whiskerLeft]
  exact (congrArg _ (Class.vcomp_ofDiffeo _ _)).trans (Class.vcomp_ofDiffeo _ _)

/-- The comparison of a composite is a mapping cylinder carrying pieces to pieces. -/
theorem exists_compCmp_ofDiffeo {hx : obj a = X} {hy : obj b = Y} {hz : obj c = Z} {f : a ⟶ b}
    {g : b ⟶ c} {f' : X ⟶ Y} {g' : Y ⟶ Z} {i : K.bord hx hy f ≅ f'} {j : K.bord hy hz g ≅ g'}
    {φ : CollarDiffeo (K.bord hx hy f) f'}
    {χ : CollarDiffeo (K.bord hy hz g) g'}
    (hi : i.hom = Class.ofDiffeo φ) (hj : j.hom = Class.ofDiffeo χ) :
    ∃ Φ : CollarDiffeo (K.bord hx hz (f ≫ g)) (f' ≫ g'),
      (K.compCmp i j).hom = Class.ofDiffeo Φ ∧
      (∀ p, Φ.toDiffeomorph (K.bordEquiv hx hz _ (K.inl f g p)) =
        glueL f' g' (φ.toDiffeomorph (K.bordEquiv hx hy f p))) ∧
      ∀ p, Φ.toDiffeomorph (K.bordEquiv hx hz _ (K.inr f g p)) =
        glueR f' g' (χ.toDiffeomorph (K.bordEquiv hy hz g p)) := by
  subst hx hy hz
  refine ⟨(K.compDiffeo f g).trans ((glueDiffeo φ (CollarDiffeo.refl (hom g))).trans
    (glueDiffeo (CollarDiffeo.refl f') χ)), ?_, fun p => ?_, fun p => ?_⟩
  · exact whisker_ofDiffeo (U := CobBicat.of (obj a)) (V := CobBicat.of (obj b))
      (W := CobBicat.of (obj c)) (K.compDiffeo f g) hi hj
  · refine (congrArg (glueDiffeo (CollarDiffeo.refl f') χ)
      ((congrArg (glueDiffeo φ (CollarDiffeo.refl (hom g))) (K.compDiffeo_inl f g p)).trans
        (glueDiffeo_glueL _ _ p))).trans (glueDiffeo_glueL _ _ _)
  · refine (congrArg (glueDiffeo (CollarDiffeo.refl f') χ)
      ((congrArg (glueDiffeo φ (CollarDiffeo.refl (hom g))) (K.compDiffeo_inr f g p)).trans
        (glueDiffeo_glueR _ _ p))).trans (glueDiffeo_glueR _ _ _)

/-- The comparison of an identity is a mapping cylinder exact on the collars. -/
theorem exists_idIso_ofDiffeo (hx : obj a = X) :
    ∃ Φ : CollarDiffeo (K.bord hx hx (𝟙 a)) (𝟙 X),
      (K.idIso hx).hom = Class.ofDiffeo Φ ∧
      (∀ q, Φ.toDiffeomorph ((K.bord hx hx (𝟙 a)).inCollar q) =
        (BordismB.cylinder X.as).inCollar q) ∧
      ∀ q, Φ.toDiffeomorph ((K.bord hx hx (𝟙 a)).outCollar q) =
        (BordismB.cylinder X.as).outCollar q := by
  subst hx
  exact ⟨K.idDiffeo a, rfl, (K.exists_idDiffeo a).choose_spec⟩

omit K in
/-- An identification of a bordism with a disjoint union, as an isomorphism of bordisms. -/
private theorem exists_sumCongr {T₁ T₂ M₁ N₁ M₂ N₂ : ClosedOrientedManifold m}
    (h₁ : T₁ = M₁.sum M₂) (h₂ : T₂ = N₁.sum N₂) {S : BordismB M₁ N₁} {S' : BordismB M₂ N₂}
    {P : BordismB T₁ T₂} {il : S.carrier → P.carrier} {ir : S'.carrier → P.carrier}
    {Q : BordismB (M₁.sum M₂) (N₁.sum N₂)} (hQ : HEq Q P) (e : Q = S.sum S')
    (hl : HEq il (Sum.inl : S.carrier → S.carrier ⊕ S'.carrier))
    (hr : HEq ir (Sum.inr : S'.carrier → S.carrier ⊕ S'.carrier)) (E : P.carrier ≃ Q.carrier)
    (hE : HEq (E : P.carrier → Q.carrier) (id : P.carrier → P.carrier)) :
    ∃ p : CollarDiffeo Q (S.sum S'),
      (eqToHom (C := CobBicat.of (M₁.sum M₂) ⟶ CobBicat.of (N₁.sum N₂)) e) = Class.ofDiffeo p ∧
      (∀ w, p (E (il w)) = (Sum.inl w : S.carrier ⊕ S'.carrier)) ∧
      ∀ w, p (E (ir w)) = (Sum.inr w : S.carrier ⊕ S'.carrier) := by
  subst h₁ h₂
  obtain rfl := eq_of_heq hQ
  subst e
  obtain rfl := eq_of_heq hl
  obtain rfl := eq_of_heq hr
  obtain rfl : E = _root_.Equiv.refl _ := _root_.Equiv.ext (congrFun (eq_of_heq hE))
  exact ⟨CollarDiffeo.refl _, (Class.ofDiffeo_refl _).symm, fun _ => rfl, fun _ => rfl⟩

omit K in
/-- The points of a bordism read between equal manifolds are its points. -/
private theorem bordEquiv_heq (K : MonoidalCells m M obj hom hom₂) (hx : obj a = X)
    (hy : obj b = Y) (f : a ⟶ b) :
    HEq (K.bordEquiv hx hy f : (hom f).carrier → BordismB.carrier (K.bord hx hy f))
        (id : (hom f).carrier → (hom f).carrier) ∧ HEq (K.bord hx hy f) (hom f) := by
  subst hx hy
  exact ⟨HEq.rfl, HEq.rfl⟩

omit K in
/-- An isomorphism with a disjoint union followed by isomorphisms of the summands. -/
private theorem sum_ofDiffeo_of_hom {U V U' V' : CobBicat m} {S : U.sum U' ⟶ V.sum V'}
    {f f' : U ⟶ V} {g g' : U' ⟶ V'} {e : S = BordismB.sum f g}
    {p : CollarDiffeo S (BordismB.sum f g)}
    (hp : eqToHom (C := U.sum U' ⟶ V.sum V') e = Class.ofDiffeo p) {i : f ≅ f'} {j : g ≅ g'}
    {φ : CollarDiffeo f f'} {χ : CollarDiffeo g g'} (hi : i.hom = Class.ofDiffeo φ)
    (hj : j.hom = Class.ofDiffeo χ) :
    (eqToIso (C := U.sum U' ⟶ V.sum V') e ≪≫
      (BordismBicat m).monoidal.tensorHomIso i j).hom = Class.ofDiffeo (p.trans (φ.sum χ)) := by
  change Class.vcomp (eqToHom (C := U.sum U' ⟶ V.sum V') e) (Class.sum i.hom j.hom) = _
  rw [hi, hj, Class.sum_ofDiffeo]
  exact (congrArg (Class.vcomp · _) hp).trans (Class.vcomp_ofDiffeo _ _)

/-- The comparison of a tensor product is a mapping cylinder carrying summands to summands. -/
theorem exists_tensorCmp_ofDiffeo {hx : obj a = X} {hx' : obj a' = X'} {hy : obj b = Y}
    {hy' : obj b' = Y'} {f : a ⟶ b} {g : a' ⟶ b'} {f' : X ⟶ Y} {g' : X' ⟶ Y'}
    {i : K.bord hx hy f ≅ f'} {j : K.bord hx' hy' g ≅ g'}
    {φ : CollarDiffeo (K.bord hx hy f) f'}
    {χ : CollarDiffeo (K.bord hx' hy' g) g'}
    (hi : i.hom = Class.ofDiffeo φ) (hj : j.hom = Class.ofDiffeo χ) :
    ∃ Φ : CollarDiffeo
        (K.bord (K.obj_tensor_eq hx hx') (K.obj_tensor_eq hy hy') (M.monoidal.tensorHom f g))
        (BordismB.sum f' g'),
      (K.tensorCmp i j).hom = Class.ofDiffeo Φ ∧
      (∀ p, Φ.toDiffeomorph (K.bordEquiv _ _ _ (K.sumInl f g p)) =
        (Sum.inl (φ.toDiffeomorph (K.bordEquiv hx hy f p)) :
          BordismB.carrier f' ⊕ BordismB.carrier g')) ∧
      ∀ p, Φ.toDiffeomorph (K.bordEquiv _ _ _ (K.sumInr f g p)) =
        (Sum.inr (χ.toDiffeomorph (K.bordEquiv hx' hy' g p)) :
          BordismB.carrier f' ⊕ BordismB.carrier g') := by
  subst hx hx' hy hy'
  obtain ⟨hE, hQ⟩ := bordEquiv_heq K (K.obj_tensor_eq rfl rfl) (K.obj_tensor_eq rfl rfl)
    (M.monoidal.tensorHom f g)
  obtain ⟨p, hp, hl, hr⟩ := exists_sumCongr (K.obj_tensor a a') (K.obj_tensor b b') hQ
    (K.bord_tensor rfl rfl rfl rfl f g) (K.hom_monoidal f g).2.1 (K.hom_monoidal f g).2.2 _ hE
  refine ⟨p.trans (φ.sum χ), ?_, fun w => ?_, fun w => ?_⟩
  · exact sum_ofDiffeo_of_hom (U := CobBicat.of (obj a)) (V := CobBicat.of (obj b))
      (U' := CobBicat.of (obj a')) (V' := CobBicat.of (obj b')) hp hi hj
  · exact congrArg (φ.sum χ) (hl w)
  · exact congrArg (φ.sum χ) (hr w)

end MonoidalCells

end BordismB
