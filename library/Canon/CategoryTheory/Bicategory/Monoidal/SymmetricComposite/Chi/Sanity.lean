/-
Tests for the tensor transformation of a composite homomorphism: monoidal functors, the laws of
composition, and values in small bicategories.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricComposite.Chi
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricIdentity
import Canon.CategoryTheory.Bicategory.Transformation
import Canon.Lemmas.Bicategory.ChaoticShift
import Canon.Lemmas.Bicategory.ChaoticSymmetricHomData
import Canon.Lemmas.Bicategory.CounitUnique
import Canon.Lemmas.Bicategory.DeloopFourExt
import Canon.Lemmas.Bicategory.ThinSymmetric
import Canon.Lemmas.Bicategory.LocallyDiscreteMonoidal
import Canon.Lemmas.Bicategory.TensorComparisonModels
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.MonadSplits
import Mathlib.Algebra.Order.Monoid.Prod

namespace SymBicatComp.ChiSanity

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

section Values

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {M'' : Type u₃} [Bicategory.{w₃, v₃} M''] {S : TensorAssociator M} {S' : TensorAssociator M'}
  {S'' : TensorAssociator M''} {F : M ⥤ᵖ M'} {G : M' ⥤ᵖ M''}
  (χF : Bicategory.Equivalence ((F.prod F).comp S'.tensor) (S.tensor.comp F))
  (χG : Bicategory.Equivalence ((G.prod G).comp S''.tensor) (S'.tensor.comp G))

/-- The component of `χ_{GF}` at `(a, b)` is `χ_G` at `(F a, F b)` followed by `G(χ_F)` at
`(a, b)`. -/
theorem compChi_hom_app (a b : M) :
    (compChi χF χG).hom.app (a, b) = χG.hom.app (F.obj a, F.obj b) ≫ G.map (χF.hom.app (a, b)) :=
  rfl

/-- The component at `(a, b)` of the adjoint inverse of `χ_{GF}` is `G(χ•_F)` at `(a, b)`
followed by `χ•_G` at `(F a, F b)`. -/
theorem compChi_inv_app (a b : M) :
    (compChi χF χG).inv.app (a, b) = G.map (χF.inv.app (a, b)) ≫ χG.inv.app (F.obj a, F.obj b) :=
  rfl

/-- Link to whiskering: `χ_{GF}` is the restriction of `χ_G` along `F × F` pasted with the image
of `χ_F` under `G`, on components and on naturality cells. -/
theorem compChi_hom_eq_whisker {X Y : M × M} (f : X ⟶ Y) :
    (compChi χF χG).hom.app X =
        (Pseudofunctor.StrongTrans.preWhisker (F.prod F) χG.hom).app X ≫
          (Pseudofunctor.StrongTrans.postWhisker χF.hom G).app X ∧
      (compChi χF χG).hom.naturality f =
        pasteNat ((Pseudofunctor.StrongTrans.preWhisker (F.prod F) χG.hom).naturality f)
          ((Pseudofunctor.StrongTrans.postWhisker χF.hom G).naturality f) :=
  ⟨rfl, rfl⟩

/-- Link to whiskering: the adjoint inverse of `χ_{GF}` is the image of `χ•_F` under `G` pasted
with the restriction of `χ•_G` along `F × F`. -/
theorem compChi_inv_eq_whisker {X Y : M × M} (f : X ⟶ Y) :
    (compChi χF χG).inv.app X =
        (Pseudofunctor.StrongTrans.postWhisker χF.inv G).app X ≫
          (Pseudofunctor.StrongTrans.preWhisker (F.prod F) χG.inv).app X ∧
      (compChi χF χG).inv.naturality f =
        pasteNat ((Pseudofunctor.StrongTrans.postWhisker χF.inv G).naturality f)
          ((Pseudofunctor.StrongTrans.preWhisker (F.prod F) χG.inv).naturality f) :=
  ⟨rfl, rfl⟩

/-- At every pair of objects the unit and the counit of `χ_{GF}` are those of the composite
adjunction, in the sense of Mathlib, of the adjunction of `χ_G` and the image under `G` of that of
`χ_F`. -/
theorem compChi_unit_counit_app (X : M × M) :
    (compChi χF χG).unit.hom.as.app X = ((χG.appAdjunction (F.obj X.1, F.obj X.2)).comp
        (HigherFusion.mapAdjunction G (χF.appAdjunction X))).unit ∧
      (compChi χF χG).counit.hom.as.app X = ((χG.appAdjunction (F.obj X.1, F.obj X.2)).comp
        (HigherFusion.mapAdjunction G (χF.appAdjunction X))).counit :=
  ⟨pasted_unit G (unitIsoApp χG.unit (F.obj X.1, F.obj X.2)) _ (unitIsoApp χF.unit X) _ rfl rfl,
    pasted_counit G (counitIsoApp χG.counit (F.obj X.1, F.obj X.2)) _ (counitIsoApp χF.counit X)
      _ rfl rfl⟩

end Values

section Unity

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {F : M ⥤ᵖ M'}
  (χF : Bicategory.Equivalence ((F.prod F).comp S'.tensor) (S.tensor.comp F))

/-- The left unitors carry a square pasted after an identity square to the square itself. -/
theorem idNat_paste {B : Type*} [Bicategory B] {a b a' b' : B} {u : a ⟶ a'} {v : b ⟶ b'}
    {x : a ⟶ b} {x' : a' ⟶ b'} (n n' : u ≫ x' ≅ x ≫ v) (h : n'.hom = n.hom) :
    u ◁ (λ_ x').hom ≫ n.hom = (pasteNat (idNat u) n').hom ≫ (λ_ x).hom ▷ v := by
  simp only [pasteNat, idNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, h]
  bicategory

/-- The comparison of the identity homomorphism is a unit after `χ_F`: the left unitors carry the
naturality cells of the composite to those of `χ_F`. -/
theorem compChi_chi_natural {X Y : M × M} (f : X ⟶ Y) :
    S'.tensorHom (F.map f.1) (F.map f.2) ◁ (λ_ (χF.hom.app Y)).hom ≫ (χF.hom.naturality f).hom =
      ((compChi χF (SymBicatId.chi S')).hom.naturality f).hom ≫
        (λ_ (χF.hom.app X)).hom ▷ F.map (S.tensorHom f.1 f.2) :=
  idNat_paste _ ((Pseudofunctor.id M').mapSquare (χF.hom.naturality f))
    ((Category.id_comp _).trans (Category.comp_id _))

/-- The right unitors carry a square pasted before the image of an identity square to the square
itself, up to the unit comparison of the pseudofunctor. -/
theorem paste_mapSquare_idNat {B : Type*} [Bicategory B] {C : Type*} [Bicategory C] (K : B ⥤ᵖ C)
    {a a' : C} {b b' : B} {u : a ⟶ a'} {v : b ⟶ b'} {x : a ⟶ K.obj b} {x' : a' ⟶ K.obj b'}
    (n : u ≫ x' ≅ x ≫ K.map v) :
    u ◁ (x' ◁ (K.mapId b').hom ≫ (ρ_ x').hom) ≫ n.hom =
      (pasteNat n (K.mapSquare (idNat v))).hom ≫
        (x ◁ (K.mapId b).hom ≫ (ρ_ x).hom) ▷ K.map v := by
  have h := aux2_mapId K v
  unfold aux2_IsoNat at h
  have h' : (K.mapSquare (idNat v)).hom = K.map v ◁ (K.mapId b').hom ≫ (idNat (K.map v)).hom ≫
      (K.mapId b).inv ▷ K.map v := by
    rw [← h, ← whiskerLeft_comp_assoc]
    simp
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, h']
  simp only [idNat, Iso.trans_hom, Iso.symm_hom]
  refine Eq.trans (b := 𝟙 _ ⊗≫ (u ≫ x') ◁ (K.mapId b').hom ⊗≫ n.hom ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  refine Eq.trans (b := 𝟙 _ ⊗≫ ((u ≫ x') ◁ (K.mapId b').hom ≫ n.hom ▷ 𝟙 _) ⊗≫ 𝟙 _) ?_ ?_
  · bicategory
  rw [whisker_exchange]
  refine Eq.trans (b := 𝟙 _ ⊗≫ n.hom ▷ K.map (𝟙 b') ⊗≫ x ◁ K.map v ◁ (K.mapId b').hom ⊗≫
      x ◁ ((K.mapId b).inv ≫ (K.mapId b).hom) ▷ K.map v ⊗≫ 𝟙 _) ?_ ?_
  · rw [Iso.inv_hom_id]; bicategory
  bicategory

/-- The comparison of the identity homomorphism is a unit before `χ_F`: the unit comparison of `F`
and the right unitors carry the naturality cells of the composite to those of `χ_F`. -/
theorem chi_compChi_natural {X Y : M × M} (f : X ⟶ Y) :
    S'.tensorHom (F.map f.1) (F.map f.2) ◁
        (χF.hom.app Y ◁ (F.mapId _).hom ≫ (ρ_ (χF.hom.app Y)).hom) ≫ (χF.hom.naturality f).hom =
      ((compChi (SymBicatId.chi S) χF).hom.naturality f).hom ≫
        (χF.hom.app X ◁ (F.mapId _).hom ≫ (ρ_ (χF.hom.app X)).hom) ▷
          F.map (S.tensorHom f.1 f.2) :=
  paste_mapSquare_idNat F _

end Unity

section Associativity

variable {M : Type u} [Bicategory.{w₁, v₁} M] {M' : Type u} [Bicategory.{w₁, v₁} M']
  {M'' : Type u} [Bicategory.{w₁, v₁} M''] {N : Type u} [Bicategory.{w₁, v₁} N]
  {S : TensorAssociator M} {S' : TensorAssociator M'} {S'' : TensorAssociator M''}
  {T : TensorAssociator N} {F : M ⥤ᵖ M'} {G : M' ⥤ᵖ M''} {L : M'' ⥤ᵖ N}
  (χF : Bicategory.Equivalence ((F.prod F).comp S'.tensor) (S.tensor.comp F))
  (χG : Bicategory.Equivalence ((G.prod G).comp S''.tensor) (S'.tensor.comp G))
  (χL : Bicategory.Equivalence ((L.prod L).comp T.tensor) (S''.tensor.comp L))

/-- The comparison between the two bracketings of a threefold composite at a pair of objects:
the composition comparison of the last homomorphism, then an associator. -/
def assocCell (X : M × M) :
    (compChi (compChi χF χG) χL).hom.app X ≅ (compChi χF (compChi χG χL)).hom.app X :=
  whiskerLeftIso (χL.hom.app _) (L.mapComp (χG.hom.app _) (G.map (χF.hom.app X))) ≪≫
    (α_ _ _ _).symm

/-- Composition of tensor comparisons is associative: the composition comparisons and associators
carry the naturality cells of `χ_{(LG)F}` to those of `χ_{L(GF)}`. -/
theorem compChi_assoc_natural {X Y : M × M} (f : X ⟶ Y) :
    T.tensorHom (L.map (G.map (F.map f.1))) (L.map (G.map (F.map f.2))) ◁
        (assocCell χF χG χL Y).hom ≫ ((compChi χF (compChi χG χL)).hom.naturality f).hom =
      ((compChi (compChi χF χG) χL).hom.naturality f).hom ≫
        (assocCell χF χG χL X).hom ▷ L.map (G.map (F.map (S.tensorHom f.1 f.2))) := by
  have key := aux2_comp
    (aux2_whiskerLeft (χL.hom.naturality (G.map (F.map f.1) ×ₘ G.map (F.map f.2)))
      (aux2_mapComp L (χG.hom.naturality (F.map f.1 ×ₘ F.map f.2))
        (G.mapSquare (χF.hom.naturality f))))
    (aux2_inv (e := α_ _ _ _) (e' := α_ _ _ _)
      (aux2_assoc (χL.hom.naturality (G.map (F.map f.1) ×ₘ G.map (F.map f.2)))
        (L.mapSquare (χG.hom.naturality (F.map f.1 ×ₘ F.map f.2)))
        (L.mapSquare (G.mapSquare (χF.hom.naturality f)))))
  exact aux2_congr (n := (compChi (compChi χF χG) χL).hom.naturality f)
    (m := (compChi χF (compChi χG χL)).hom.naturality f) rfl
    (congrArg (fun s => (pasteNat _ s).hom) (comp_mapSquare G L (χF.hom.naturality f)).symm) key

end Associativity

section Category

open MonoidalCategory Functor.LaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D] {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] (F : C ⥤ D)
  [F.Monoidal] (G : D ⥤ E) [G.Monoidal]

/-- For monoidal functors `F : C ⥤ D` and `G : D ⥤ E`, between locally discrete bicategories,
`χ_{GF}` is the tensorator of the monoidal functor `F ⋙ G`. -/
theorem category_compChi_app (X Y : C) :
    ((compChi (LocallyDiscrete.monoidalHomomorphismData F).χ
      (LocallyDiscrete.monoidalHomomorphismData G).χ).hom.app (⟨X⟩, ⟨Y⟩)).as = μ (F ⋙ G) X Y :=
  rfl

end Category

section Chaotic

open ChaoticSymmetric

/-- In the chaotic bicategory of a monoid `M`, where the 1-cells are the elements of `M` and
compose by its product, let `H` have the function `h` on 1-cells and `χ` of component `c`, and
`K` the function `h₂` and `χ` of component `c₂`. The component of `χ_{KH}` is the product
`c₂ · h₂(c)`: first `χ_K`, then the image under `K` of `χ_H`. -/
theorem chaotic_compChi_app {M : Type} [Monoid M] (h h₂ : M → M) (c i c₂ i₂ : M)
    (t : M → M → M) (a l r : M) (X Y : MonoidalSingleObj (ChaoticMonoid M)) :
    elt ((compChi (homDataOf h c i t a l r t a l r).χ
      (homDataOf h₂ c₂ i₂ t a l r t a l r).χ).hom.app (X, Y)) = c₂ * h₂ c :=
  rfl

/-- In the chaotic bicategory of a monoid the adjoint inverses of `χ_H` and `χ_K` have
component `1`, and that of `χ_{KH}` has component `h₂(1)`: the image under `K` of `χ•_H`, then
`χ•_K`. -/
theorem chaotic_compChi_inv_app {M : Type} [Monoid M] (h h₂ : M → M) (c i c₂ i₂ : M)
    (t : M → M → M) (a l r : M) (X Y : MonoidalSingleObj (ChaoticMonoid M)) :
    elt ((compChi (homDataOf h c i t a l r t a l r).χ
      (homDataOf h₂ c₂ i₂ t a l r t a l r).χ).inv.app (X, Y)) = h₂ 1 :=
  mul_one _

/-- The order of composition in `compChi`, read on two data of the chaotic bicategory of a
monoid: the first is the identity on 1-cells with `χ` of component `c`, the second has the
function `h₂` on 1-cells and `χ` of component `c₂`. The component of `χ_{KH}` is `c₂ · h₂(c)`:
that of the second argument, followed by the image under the second argument of that of the
first. With the arguments in the other order it would be `c · c₂`. -/
theorem chaotic_compChi_order {M : Type} [Monoid M] (h₂ : M → M) (c i c₂ i₂ : M)
    (t : M → M → M) (a l r : M) (X Y : MonoidalSingleObj (ChaoticMonoid M)) :
    elt ((compChi (homDataOf id c i t a l r t a l r).χ
      (homDataOf h₂ c₂ i₂ t a l r t a l r).χ).hom.app (X, Y)) = c₂ * h₂ c :=
  rfl

/-- The direction of `compChi`, read on two data of the chaotic bicategory of a monoid that are
the identity on 1-cells, with `χ` of components `c` and `c₂`. For these the source
`⊗ ∘ (KH × KH)` and the target `KH ∘ ⊗` of `χ_{KH}` are the same homomorphism, so the types do
not tell the two directions apart: the component of `χ_{KH}` is `c₂ · c`, and not the component
`1` of its adjoint inverse. -/
theorem chaotic_compChi_direction {M : Type} [Monoid M] (c i c₂ i₂ : M) (t : M → M → M)
    (a l r : M) (X Y : MonoidalSingleObj (ChaoticMonoid M)) :
    elt ((compChi (homDataOf id c i t a l r t a l r).χ
      (homDataOf id c₂ i₂ t a l r t a l r).χ).hom.app (X, Y)) = c₂ * c :=
  rfl

/-- No identity 1-cell enters `χ_{KH}`. In the chaotic bicategory of `x ⋆ y = x + y + 1`, where
`0` is the identity 1-cell and is not neutral, take the identity homomorphism twice, with `χ` of
components `x` and `y` and inverses of components `x'` and `y'`. The component of `χ_{KH}` is
`y + x + 1` and that of its inverse `x' + y' + 1`, one more than the sum each time: one
composition is formed and no identity 1-cell is composed with it. -/
theorem shift_compChi_app (x x' y y' : ℕ) (A B : MonoidalSingleObj (ChaoticMonoid ShiftNat)) :
    (elt ((compChi (S := assoc (fun u _ => u) 1) (S' := assoc (fun u _ => u) 1)
        (S'' := assoc (fun u _ => u) 1)
        (H := Pseudofunctor.id (MonoidalSingleObj (ChaoticMonoid ShiftNat)))
        (K := Pseudofunctor.id (MonoidalSingleObj (ChaoticMonoid ShiftNat)))
        (equiv _ _ (fun _ => cell ⟨x⟩) (fun _ => cell ⟨x'⟩))
        (equiv _ _ (fun _ => cell ⟨y⟩) (fun _ => cell ⟨y'⟩))).hom.app (A, B))).as =
      y + x + 1 ∧
    (elt ((compChi (S := assoc (fun u _ => u) 1) (S' := assoc (fun u _ => u) 1)
        (S'' := assoc (fun u _ => u) 1)
        (H := Pseudofunctor.id (MonoidalSingleObj (ChaoticMonoid ShiftNat)))
        (K := Pseudofunctor.id (MonoidalSingleObj (ChaoticMonoid ShiftNat)))
        (equiv _ _ (fun _ => cell ⟨x⟩) (fun _ => cell ⟨x'⟩))
        (equiv _ _ (fun _ => cell ⟨y⟩) (fun _ => cell ⟨y'⟩))).inv.app (A, B))).as =
      x' + y' + 1 :=
  ⟨rfl, rfl⟩

end Chaotic

section Deloop

open DeloopFour

/-- For tensor comparisons with naturality cells `i`, `i₂` over multiplication by `k`, `k₂`,
the naturality cell of the composite is `i₂ + k₂ i` and that of its adjoint inverse is the
negative: the cell of the first comparison is multiplied by `k₂`. -/
theorem deloop_compChi_naturality_val (k i u k₂ i₂ u₂ : ZMod 4) :
    val ((compChi (chiTw k i u) (chiTw k₂ i₂ u₂)).hom.naturality (𝟙 (pt, pt))).hom =
        i₂ + k₂ * i ∧
      val ((compChi (chiTw k i u) (chiTw k₂ i₂ u₂)).inv.naturality (𝟙 (pt, pt))).hom =
        -(i₂ + k₂ * i) :=
  have core : ∀ i k₂ i₂ : ZMod 4,
      val ((compChi (chiTw 0 i 0) (chiTw k₂ i₂ 0)).hom.naturality (𝟙 (pt, pt))).hom =
          i₂ + k₂ * i ∧
        val ((compChi (chiTw 0 i 0) (chiTw k₂ i₂ 0)).inv.naturality (𝟙 (pt, pt))).hom =
          -(i₂ + k₂ * i) := by
    decide +kernel
  core i k₂ i₂

/-- For units `u`, `u₂` the unit of the composite is `u₂ + k₂ u - 2 i₂`, where `-i₂` is the
value of the inverse unit constraint and of the composition constraint of the second
homomorphism, and the counit, which satisfies the triangle identity, is its negative. -/
theorem deloop_compChi_unit_val (k i u k₂ i₂ u₂ : ZMod 4) :
    val ((compChi (chiTw k i u) (chiTw k₂ i₂ u₂)).unit.hom.as.app (pt, pt)) =
        u₂ + k₂ * u - 2 * i₂ ∧
      val ((compChi (chiTw k i u) (chiTw k₂ i₂ u₂)).counit.hom.as.app (pt, pt)) =
        -(u₂ + k₂ * u - 2 * i₂) :=
  have core : ∀ i u k₂ i₂ u₂ : ZMod 4,
      val ((compChi (chiTw 0 i u) (chiTw k₂ i₂ u₂)).unit.hom.as.app (pt, pt)) =
          u₂ + k₂ * u - 2 * i₂ ∧
        val ((compChi (chiTw 0 i u) (chiTw k₂ i₂ u₂)).counit.hom.as.app (pt, pt)) =
          -(u₂ + k₂ * u - 2 * i₂) := by
    decide +kernel
  core i u k₂ i₂ u₂

/-- The composite of comparisons with naturality cells `1` and `1` over multiplication by `1`
and `3` has naturality cell `1 + 3 · 1 = 0`; in the other order it is `1 + 1 · 1 = 2`. -/
theorem deloop_compChi_naturality_order :
    val ((compChi (chiTw 1 1 0) (chiTw 3 1 0)).hom.naturality (𝟙 (pt, pt))).hom = 0 ∧
      val ((compChi (chiTw 3 1 0) (chiTw 1 1 0)).hom.naturality (𝟙 (pt, pt))).hom = 2 :=
  ⟨(deloop_compChi_naturality_val 1 1 0 3 1 0).1, (deloop_compChi_naturality_val 3 1 0 1 1 0).1⟩

/-- The order of composition, read on the units. Two comparisons over multiplication by `3`, with
naturality cells `2` and `0`, have composites over the same homomorphism in either order. With
units `1` and `0` the unit of the composite is `0 + 3 · 1 - 2 · 0 = 3`; in the other order it is
`1 + 3 · 0 - 2 · 2 = 1`. -/
theorem deloop_compChi_unit_order :
    val ((compChi (chiTw 3 2 1) (chiTw 3 0 0)).unit.hom.as.app (pt, pt)) = 3 ∧
      val ((compChi (chiTw 3 0 0) (chiTw 3 2 1)).unit.hom.as.app (pt, pt)) = 1 :=
  ⟨(deloop_compChi_unit_val 3 2 1 3 0 0).1, (deloop_compChi_unit_val 3 0 0 3 2 1).1⟩

end Deloop

section Skeletal

open SkeletalZTwo

/-- The 1-cell of `Pt × Pt` with entries `f₁`, `f₂`. -/
abbrev pair (f₁ f₂ : ZMod 2) : ((Pt.pt, Pt.pt) : Pt × Pt) ⟶ (Pt.pt, Pt.pt) := (f₁, f₂)

/-- At a 1-cell `(f₁, f₂)` the naturality cell of the composite is the sum of the cell of the
second comparison, `f₁ f₂ + s₂ f₁ + t₂ f₂`, and that of the first, `s f₁ + t f₂`. -/
theorem skeletal_compChi_naturality (s t s₂ t₂ f₁ f₂ : ZMod 2) :
    ((compChi (chiLinear s t) (chiProductTwist s₂ t₂)).hom.naturality (pair f₁ f₂)).hom.lbl =
        f₁ * f₂ + (s₂ + s) * f₁ + (t₂ + t) * f₂ ∧
      ((compChi (chiLinear s t) (chiProductTwist s₂ t₂)).inv.naturality (pair f₁ f₂)).hom.lbl =
        f₁ * f₂ + (s₂ + s) * f₁ + (t₂ + t) * f₂ :=
  (by decide +kernel : ∀ s t s₂ t₂ f₁ f₂ : ZMod 2,
    ((compChi (chiLinear s t) (chiProductTwist s₂ t₂)).hom.naturality (pair f₁ f₂)).hom.lbl =
        f₁ * f₂ + (s₂ + s) * f₁ + (t₂ + t) * f₂ ∧
      ((compChi (chiLinear s t) (chiProductTwist s₂ t₂)).inv.naturality (pair f₁ f₂)).hom.lbl =
        f₁ * f₂ + (s₂ + s) * f₁ + (t₂ + t) * f₂) s t s₂ t₂ f₁ f₂

/-- With both comparisons non-zero the cell is not that of either one: at `(1, 0)` their labels
are `1` and `0`, and at `(1, 1)` they are `1` and `1`, so the composite has `1` and `0`. -/
theorem skeletal_compChi_non_identity :
    ((compChi (chiLinear 1 0) (chiProductTwist 0 0)).hom.naturality (pair 1 0)).hom.lbl = 1 ∧
      ((compChi (chiLinear 1 0) (chiProductTwist 0 0)).hom.naturality (pair 1 1)).hom.lbl = 0 :=
  ⟨(skeletal_compChi_naturality 1 0 0 0 1 0).1, (skeletal_compChi_naturality 1 0 0 0 1 1).1⟩

/-- The cell of the second comparison is taken at the image of the 1-cell under the first
homomorphism: after `collapse`, which sends `(f₁, f₂)` to identities, it contributes nothing. -/
theorem skeletal_compChi_at_image (s t s₂ t₂ f₁ f₂ : ZMod 2) :
    ((compChi (chiCollapse s t) (chiProductTwist s₂ t₂)).hom.naturality (pair f₁ f₂)).hom.lbl =
      s * f₁ + t * f₂ :=
  (by decide +kernel : ∀ s t s₂ t₂ f₁ f₂ : ZMod 2,
    ((compChi (chiCollapse s t) (chiProductTwist s₂ t₂)).hom.naturality (pair f₁ f₂)).hom.lbl =
      s * f₁ + t * f₂) s t s₂ t₂ f₁ f₂

/-- The cell of the first comparison enters through its image under the second homomorphism:
`collapse` sends every 2-cell to an identity, and only the cell of the second one remains. -/
theorem skeletal_compChi_image (s t s₂ t₂ f₁ f₂ : ZMod 2) :
    ((compChi (chiProductTwist s₂ t₂) (chiCollapse s t)).hom.naturality (pair f₁ f₂)).hom.lbl =
      s * f₁ + t * f₂ :=
  (by decide +kernel : ∀ s t s₂ t₂ f₁ f₂ : ZMod 2,
    ((compChi (chiProductTwist s₂ t₂) (chiCollapse s t)).hom.naturality (pair f₁ f₂)).hom.lbl =
      s * f₁ + t * f₂) s t s₂ t₂ f₁ f₂

end Skeletal

section Thin

/-- The map `(x, y) ↦ (x, 0)` of the lexicographic product `ℕ ×ₗ ℕ`, monotone and additive. -/
def killSnd : ℕ ×ₗ ℕ →+o ℕ ×ₗ ℕ where
  toFun x := toLex ((ofLex x).1, 0)
  map_zero' := rfl
  map_add' _ _ := rfl
  monotone' a b h := by
    rcases Prod.Lex.le_iff.1 h with h1 | h1
    · exact Prod.Lex.le_iff.2 (Or.inl h1)
    · exact Prod.Lex.le_iff.2 (Or.inr ⟨h1.1, le_rfl⟩)

/-- The shear `(x, y) ↦ (x, x + y)` of the lexicographic product `ℕ ×ₗ ℕ`, monotone and
additive. -/
def shear : ℕ ×ₗ ℕ →+o ℕ ×ₗ ℕ where
  toFun x := toLex ((ofLex x).1, (ofLex x).1 + (ofLex x).2)
  map_zero' := rfl
  map_add' a b := by
    apply congrArg toLex
    refine Prod.ext rfl ?_
    change (ofLex a).1 + (ofLex b).1 + ((ofLex a).2 + (ofLex b).2) =
      (ofLex a).1 + (ofLex a).2 + ((ofLex b).1 + (ofLex b).2)
    omega
  monotone' a b h := by
    rcases Prod.Lex.le_iff.1 h with h1 | h1
    · exact Prod.Lex.le_iff.2 (Or.inl h1)
    · refine Prod.Lex.le_iff.2 (Or.inr ⟨h1.1, ?_⟩)
      have e : (ofLex a).1 = (ofLex b).1 := h1.1
      have l : (ofLex a).2 ≤ (ofLex b).2 := h1.2
      change (ofLex a).1 + (ofLex a).2 ≤ (ofLex b).1 + (ofLex b).2
      omega

/-- The object at which a 1-cell ends. -/
def cod {B : Type*} [Quiver B] {a b : B} (_ : a ⟶ b) : B := b

/-- The order of composition in `compChi`: its component at `(a, b)` is a 1-cell from
`KH(a) ⊗ KH(b)` to `KH(a ⊗ b)`, with `H` applied first. For `killSnd` then `shear` the component
at `((1, 0), (0, 0))` ends at `shear (killSnd (1, 0)) = (1, 1)`; for `shear` then `killSnd` it
ends at `killSnd (shear (1, 0)) = (1, 0)`. -/
theorem thin_compChi_order :
    (cod ((compChi (ThinModel.homData killSnd).χ (ThinModel.homData shear).χ).hom.app
        (⟨toLex (1, 0)⟩, ⟨toLex (0, 0)⟩))).as = toLex (1, 1) ∧
      (cod ((compChi (ThinModel.homData shear).χ (ThinModel.homData killSnd).χ).hom.app
        (⟨toLex (1, 0)⟩, ⟨toLex (0, 0)⟩))).as = toLex (1, 0) :=
  ⟨rfl, rfl⟩

end Thin

end SymBicatComp.ChiSanity
