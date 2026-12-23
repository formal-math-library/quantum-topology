/-
The tensorator of a bicategory of bordisms, forwarded to that of the bordism bicategory.
-/
import Canon.Lemmas.BordismPresentation.Signature.Forget.PieceComparisons

/-!
# The tensorator, forwarded

Both tensorators are mapping cylinders of maps which commute with the inclusions of four pieces,
so one is forwarded to the other through the comparisons of composites and tensor products, and by
naturality through all comparisons of the four 1-cells.

## Main results

* `BordismB.MonoidalCells.exists_forget_ofDiffeo`: mapping cylinders are read as mapping cylinders.
* `BordismB.MonoidalCells.Forwards.tensorator`: the tensorator is forwarded.
-/

open scoped Manifold ContDiff
open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

noncomputable section

namespace BordismB

namespace MonoidalCells

open TwoBordism (Class)
open Oriented Oriented.CobBicat

variable {m : ℕ} {M : SymMonBicat.{1, 1, 1}} {obj : M.carrier → ClosedOrientedManifold m}
  {hom : ∀ {a b : M.carrier}, (a ⟶ b) → BordismB (obj a) (obj b)}
  {hom₂ : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → TwoBordism.Class (hom f) (hom g)}
  (K : MonoidalCells m M obj hom hom₂) {a a' b b' c c' : M.carrier}
  {X X' Y Y' Z Z' : (BordismBicat m).carrier} {hx : obj a = X} {hx' : obj a' = X'}
  {hy : obj b = Y} {hy' : obj b' = Y'} {hz : obj c = Z} {hz' : obj c' = Z'}

include K

/-- A mapping cylinder, read between other manifolds, is the mapping cylinder of the same map. -/
theorem exists_forget_ofDiffeo (hx : obj a = X) (hy : obj b = Y) {f g : a ⟶ b} {η : f ⟶ g}
    {Θ : (hom f).carrier → (hom g).carrier} (h : (hom₂ η).IsMappingCylinder Θ) :
    ∃ P : CollarDiffeo (K.bord hx hy f) (K.bord hx hy g),
      K.forget hx hy η = Class.ofDiffeo P ∧
      ∀ w, P.toDiffeomorph (K.bordEquiv hx hy f w) = K.bordEquiv hx hy g (Θ w) := by
  subst hx hy
  obtain ⟨P, hP, hc⟩ := h.exists_eq_ofDiffeo
  exact ⟨P, hc, hP⟩

/-- A point of the bordism of a tensor product lies in one of the two summands. -/
theorem exists_sumInl_or_sumInr {f : a ⟶ b} {g : a' ⟶ b'}
    (u : (hom (M.monoidal.tensorHom f g)).carrier) :
    (∃ p, K.sumInl f g p = u) ∨ ∃ q, K.sumInr f g q = u := by
  suffices key : ∀ {X X' Y Y' : (BordismBicat m).carrier} (hx : obj a = X) (hx' : obj a' = X')
      (hy : obj b = Y) (hy' : obj b' = Y'),
      (∃ p, K.sumInl f g p = u) ∨ ∃ q, K.sumInr f g q = u from key rfl rfl rfl rfl
  intro X X' Y Y' hx hx' hy hy'
  obtain ⟨Φ, -, hl, hr⟩ := K.exists_tensorCmp_ofDiffeo
    (i := Iso.refl (K.bord hx hy f)) (j := Iso.refl (K.bord hx' hy' g))
    (Class.ofDiffeo_refl _).symm (Class.ofDiffeo_refl _).symm
  rcases h : Φ.toDiffeomorph (K.bordEquiv (K.obj_tensor_eq hx hx') (K.obj_tensor_eq hy hy') _ u)
    with p | q
  · obtain ⟨p, rfl⟩ := (K.bordEquiv hx hy f).surjective p
    exact Or.inl ⟨p, (K.bordEquiv _ _ _).injective
      (Φ.toDiffeomorph.injective ((hl p).trans h.symm))⟩
  · obtain ⟨q, rfl⟩ := (K.bordEquiv hx' hy' g).surjective q
    exact Or.inr ⟨q, (K.bordEquiv _ _ _).injective
      (Φ.toDiffeomorph.injective ((hr q).trans h.symm))⟩

omit K in
/-- The composition constraint of a pseudofunctor is natural in both 1-cells. -/
private theorem map₂_hcomp_mapComp {B C : Type*} [Bicategory B] [Bicategory C] (F : B ⥤ᵖ C)
    {p q r : B} {u u' : p ⟶ q} {v v' : q ⟶ r} (η : u ⟶ u') (θ : v ⟶ v') :
    F.map₂ ((η ▷ v) ≫ u' ◁ θ) ≫ (F.mapComp u' v').hom =
      (F.mapComp u v).hom ≫ (F.map₂ η ▷ F.map v) ≫ F.map u' ◁ F.map₂ θ := by
  simp [F.map₂_comp]

omit K in
/-- Whiskered composites, regrouped by the interchange law. -/
private theorem hcomp_comp_hcomp {B : Type*} [Bicategory B] {p q r : B} {S : p ⟶ r}
    {u u₁ u₂ : p ⟶ q}
    {v v₁ v₂ : q ⟶ r} (C : S ⟶ u ≫ v) (s : u ⟶ u₁) (α : u₁ ⟶ u₂) (t : v ⟶ v₁) (β : v₁ ⟶ v₂) :
    C ≫ ((s ≫ α) ▷ v) ≫ u₂ ◁ (t ≫ β) =
      (C ≫ (s ▷ v) ≫ u₁ ◁ t) ≫ (α ▷ v₁) ≫ u₂ ◁ β := by
  simp [whisker_exchange_assoc]

/-- The tensorator between the bordisms is forwarded. -/
private theorem forwards_mapComp_refl (f : a ⟶ b) (f' : b ⟶ c) (g : a' ⟶ b') (g' : b' ⟶ c') :
    K.Forwards (K.obj_tensor_eq hx hx') (K.obj_tensor_eq hz hz')
      (K.tensorCmp (K.compCmp (Iso.refl (K.bord hx hy f)) (Iso.refl (K.bord hy hz f')))
        (K.compCmp (Iso.refl (K.bord hx' hy' g)) (Iso.refl (K.bord hy' hz' g'))))
      (K.compCmp (hy := K.obj_tensor_eq hy hy') (K.tensorCmp (Iso.refl _) (Iso.refl _))
        (K.tensorCmp (Iso.refl _) (Iso.refl _)))
      (M.monoidal.tensor.mapComp (f ×ₘ g) (f' ×ₘ g')).hom
      ((BordismBicat m).monoidal.tensor.mapComp (K.bord hx hy f ×ₘ K.bord hx' hy' g)
        (K.bord hy hz f' ×ₘ K.bord hy' hz' g')).hom := by
  obtain ⟨Θ, hΘ, h₁, h₂, h₃, h₄⟩ := K.tensorComp f f' g g'
  obtain ⟨P, hP, hPΘ⟩ :=
    K.exists_forget_ofDiffeo (K.obj_tensor_eq hx hx') (K.obj_tensor_eq hz hz') hΘ
  obtain ⟨Θ', hΘ', k₁, k₂, k₃, k₄⟩ := (BordismBicat.monoidalCells m).tensorComp
    (K.bord hx hy f) (K.bord hy hz f') (K.bord hx' hy' g) (K.bord hy' hz' g')
  obtain ⟨P', hP', hP'c⟩ := hΘ'.exists_eq_ofDiffeo
  obtain ⟨Φ₁, hΦ₁, l₁, r₁⟩ := K.exists_compCmp_ofDiffeo
    (i := Iso.refl (K.bord hx hy f)) (j := Iso.refl (K.bord hy hz f'))
    (Class.ofDiffeo_refl _).symm (Class.ofDiffeo_refl _).symm
  obtain ⟨Φ₂, hΦ₂, l₂, r₂⟩ := K.exists_compCmp_ofDiffeo
    (i := Iso.refl (K.bord hx' hy' g)) (j := Iso.refl (K.bord hy' hz' g'))
    (Class.ofDiffeo_refl _).symm (Class.ofDiffeo_refl _).symm
  obtain ⟨Ψ, hΨ, sl, sr⟩ := K.exists_tensorCmp_ofDiffeo hΦ₁ hΦ₂
  obtain ⟨Ψ₁, hΨ₁, sl₁, sr₁⟩ := K.exists_tensorCmp_ofDiffeo
    (i := Iso.refl (K.bord hx hy f)) (j := Iso.refl (K.bord hx' hy' g))
    (Class.ofDiffeo_refl _).symm (Class.ofDiffeo_refl _).symm
  obtain ⟨Ψ₂, hΨ₂, sl₂, sr₂⟩ := K.exists_tensorCmp_ofDiffeo
    (i := Iso.refl (K.bord hy hz f')) (j := Iso.refl (K.bord hy' hz' g'))
    (Class.ofDiffeo_refl _).symm (Class.ofDiffeo_refl _).symm
  obtain ⟨Φ, hΦ, l, r⟩ := K.exists_compCmp_ofDiffeo (hy := K.obj_tensor_eq hy hy') hΨ₁ hΨ₂
  refine (congrArg₂ Class.vcomp hP hΦ).trans ((Class.vcomp_ofDiffeo P Φ).trans (Eq.trans ?_
    ((congrArg₂ Class.vcomp hΨ hP'c).trans (Class.vcomp_ofDiffeo Ψ P')).symm))
  refine congrArg Class.ofDiffeo (CollarDiffeo.ext fun w => ?_)
  obtain ⟨u, rfl⟩ := (K.bordEquiv _ _ _).surjective w
  refine (congrArg Φ.toDiffeomorph (hPΘ u)).trans ?_
  rcases K.exists_sumInl_or_sumInr u with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · rcases (K.isGluing f f').exists_eq p with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · refine (congrArg (fun z => Φ.toDiffeomorph (K.bordEquiv _ _ _ z)) (h₁ p)).trans ((l _).trans
        ((congrArg (glueL _ _) (sl₁ p)).trans (Eq.trans ?_
          (congrArg P'.toDiffeomorph ((sl _).trans (congrArg Sum.inl (l₁ p)))).symm)))
      exact ((hP' _).trans (k₁ _)).symm
    · refine (congrArg (fun z => Φ.toDiffeomorph (K.bordEquiv _ _ _ z)) (h₂ p)).trans ((r _).trans
        ((congrArg (glueR _ _) (sl₂ p)).trans (Eq.trans ?_
          (congrArg P'.toDiffeomorph ((sl _).trans (congrArg Sum.inl (r₁ p)))).symm)))
      exact ((hP' _).trans (k₂ _)).symm
  · rcases (K.isGluing g g').exists_eq q with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · refine (congrArg (fun z => Φ.toDiffeomorph (K.bordEquiv _ _ _ z)) (h₃ q)).trans ((l _).trans
        ((congrArg (glueL _ _) (sr₁ q)).trans (Eq.trans ?_
          (congrArg P'.toDiffeomorph ((sr _).trans (congrArg Sum.inr (l₂ q)))).symm)))
      exact ((hP' _).trans (k₃ _)).symm
    · refine (congrArg (fun z => Φ.toDiffeomorph (K.bordEquiv _ _ _ z)) (h₄ q)).trans ((r _).trans
        ((congrArg (glueR _ _) (sr₂ q)).trans (Eq.trans ?_
          (congrArg P'.toDiffeomorph ((sr _).trans (congrArg Sum.inr (r₂ q)))).symm)))
      exact ((hP' _).trans (k₄ _)).symm

/-- The composition constraint of the tensor product is forwarded. -/
theorem Forwards.mapComp {f : a ⟶ b} {f' : b ⟶ c} {g : a' ⟶ b'} {g' : b' ⟶ c'} {F : X ⟶ Y}
    {F' : Y ⟶ Z} {G : X' ⟶ Y'} {G' : Y' ⟶ Z'} (i : K.bord hx hy f ≅ F)
    (j : K.bord hy hz f' ≅ F') (k : K.bord hx' hy' g ≅ G) (l : K.bord hy' hz' g' ≅ G') :
    K.Forwards (K.obj_tensor_eq hx hx') (K.obj_tensor_eq hz hz')
      (K.tensorCmp (K.compCmp i j) (K.compCmp k l))
      (K.compCmp (hy := K.obj_tensor_eq hy hy') (K.tensorCmp i k) (K.tensorCmp j l))
      (M.monoidal.tensor.mapComp (f ×ₘ g) (f' ×ₘ g')).hom
      ((BordismBicat m).monoidal.tensor.mapComp (F ×ₘ G) (F' ×ₘ G')).hom := by
  have h := K.forwards_mapComp_refl (hx := hx) (hx' := hx') (hy := hy) (hy' := hy') (hz := hz)
    (hz' := hz') f f' g g'
  have hn := map₂_hcomp_mapComp (BordismBicat m).monoidal.tensor
    (i.hom ×ₘ k.hom : (K.bord hx hy f ×ₘ K.bord hx' hy' g) ⟶ (F ×ₘ G))
    (j.hom ×ₘ l.hom : (K.bord hy hz f' ×ₘ K.bord hy' hz' g') ⟶ (F' ×ₘ G'))
  have hT : ∀ {A B C D : (BordismBicat m).carrier} {p p' : A ⟶ B} {q q' : C ⟶ D} (e : p ≅ p')
      (e' : q ≅ q'), ((BordismBicat m).monoidal.tensorHomIso e e').hom =
        (BordismBicat m).monoidal.tensor.map₂ (e.hom ×ₘ e'.hom) := fun _ _ => rfl
  have h₁ : ∀ {A B C D : (BordismBicat m).carrier} (p : A ⟶ B) (q : C ⟶ D),
      (BordismBicat m).monoidal.tensor.map₂
          (((𝟙 p : p ⟶ p) ×ₘ (𝟙 q : q ⟶ q)) : (p ×ₘ q) ⟶ (p ×ₘ q)) =
        𝟙 ((BordismBicat m).monoidal.tensorHom p q) := fun p q =>
    (BordismBicat m).monoidal.tensor.map₂_id (p ×ₘ q)
  have h₂ : ∀ {A B C D : (BordismBicat m).carrier} {p₁ p₂ p₃ : A ⟶ B} {q₁ q₂ q₃ : C ⟶ D}
      (α : p₁ ⟶ p₂) (β : p₂ ⟶ p₃) (γ : q₁ ⟶ q₂) (δ : q₂ ⟶ q₃),
      (BordismBicat m).monoidal.tensor.map₂
          ((α ≫ β) ×ₘ (γ ≫ δ) : (p₁ ×ₘ q₁) ⟶ (p₃ ×ₘ q₃)) =
        (BordismBicat m).monoidal.tensor.map₂ (α ×ₘ γ : (p₁ ×ₘ q₁) ⟶ (p₂ ×ₘ q₂)) ≫
          (BordismBicat m).monoidal.tensor.map₂ (β ×ₘ δ : (p₂ ×ₘ q₂) ⟶ (p₃ ×ₘ q₃)) :=
    fun {A B C D p₁ p₂ p₃ q₁ q₂ q₃} α β γ δ =>
    (BordismBicat m).monoidal.tensor.map₂_comp (α ×ₘ γ : (p₁ ×ₘ q₁) ⟶ (p₂ ×ₘ q₂)) (β ×ₘ δ)
  unfold Forwards at h ⊢
  simp only [compCmp, tensorCmp, hT, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.refl_hom, h₁, h₂, id_whiskerRight, whiskerLeft_id, Category.comp_id,
    Category.assoc] at h ⊢
  refine (congrArg (CategoryStruct.comp (K.forget _ _ _)) (hcomp_comp_hcomp _ _ _ _ _)).trans ?_
  refine ((Category.assoc _ _ _).symm.trans
    (congrArg (fun z => CategoryStruct.comp z _) h)).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans (congrArg _ ?_)))
  exact hn.symm.trans ((congrArg (fun z => CategoryStruct.comp z _) (h₂ _ _ _ _)).trans
      (Category.assoc _ _ _))

/-- The tensorator is forwarded. -/
theorem Forwards.tensorator {f : a ⟶ b} {f' : b ⟶ c} {g : a' ⟶ b'} {g' : b' ⟶ c'} {F : X ⟶ Y}
    {F' : Y ⟶ Z} {G : X' ⟶ Y'} {G' : Y' ⟶ Z'} (i : K.bord hx hy f ≅ F)
    (j : K.bord hy hz f' ≅ F') (k : K.bord hx' hy' g ≅ G) (l : K.bord hy' hz' g' ≅ G') :
    K.Forwards (K.obj_tensor_eq hx hx') (K.obj_tensor_eq hz hz')
      (K.compCmp (hy := K.obj_tensor_eq hy hy') (K.tensorCmp i k) (K.tensorCmp j l))
      (K.tensorCmp (K.compCmp i j) (K.compCmp k l))
      (CategoryTheory.Bicategory.tensorator M.monoidal.tensor f f' g g').hom
      (CategoryTheory.Bicategory.tensorator (BordismBicat m).monoidal.tensor F F' G G').hom :=
  Forwards.inv (K := K) (e := M.monoidal.tensor.mapComp (f ×ₘ g) (f' ×ₘ g'))
    (e' := (BordismBicat m).monoidal.tensor.mapComp (F ×ₘ G) (F' ×ₘ G'))
    (Forwards.mapComp K i j k l)

end MonoidalCells

end BordismB
