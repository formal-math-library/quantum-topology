/-
Homomorphism data from unbundled data.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.Axioms
import Canon.Lemmas.Bicategory.StrongTransEquivalence

/-!
# Homomorphism data from unbundled data

Unbundled homomorphism data between two bundled symmetric monoidal bicategories that satisfy
(SHA1) are the unbundled data of bundled homomorphism data.

## Main definitions

* `Canon.Bridge.Hom.ofData`: the bundled data.

## Main results

* `Canon.Bridge.Hom.homData_ofData`: its unbundled data are the given ones.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace Canon.Bridge.Hom

/-- The law of a strong transformation at a composite, with the comparisons back on their
sides. -/
theorem comp_law_untranspose {B : Type*} [Bicategory B] {x y x' y' : B} {v : x ⟶ x'} {w : y ⟶ y'}
    {f fc : y ⟶ x} {g gc : y' ⟶ x'} {n : f ≫ v ⟶ w ≫ g} {P : fc ≫ v ⟶ w ≫ gc} (p : f ≅ fc)
    (q : g ≅ gc) (h : p.inv ▷ v ≫ n = P ≫ w ◁ q.inv) :
    n ≫ w ◁ q.hom = p.hom ▷ v ≫ P := by
  calc n ≫ w ◁ q.hom = p.hom ▷ v ≫ (p.inv ▷ v ≫ n) ≫ w ◁ q.hom := by simp
    _ = p.hom ▷ v ≫ P := by rw [h]; simp

/-- A triangle `a ≫ χ ≫ h ≅ l` from its transpose. -/
def triangleOfTranspose {C : Type*} [Bicategory C] {P Y X Z : C} {l : P ⟶ Y} {l' : Y ⟶ P}
    {h : X ⟶ Y} {h' : Y ⟶ X} {a : P ⟶ Z} {χ : Z ⟶ X} (u : 𝟙 P ≅ l ≫ l') (ε : h' ≫ h ≅ 𝟙 Y)
    (r : h' ≅ l' ≫ a ≫ χ) : a ≫ χ ≫ h ≅ l :=
  (λ_ _).symm ≪≫ whiskerRightIso u (a ≫ χ ≫ h) ≪⊗≫
    whiskerLeftIso l (whiskerRightIso r.symm h) ≪≫ whiskerLeftIso l ε ≪≫ ρ_ l

/-- The transpose of `triangleOfTranspose r` is `r` reversed. -/
theorem transpose_triangleOfTranspose {C : Type*} [Bicategory C] {P Y X Z : C} {l : P ⟶ Y}
    {l' : Y ⟶ P} {h : X ⟶ Y} {h' : Y ⟶ X} (al : l ⊣ l') (ah : h ⊣ h') {a : P ⟶ Z} {χ : Z ⟶ X}
    (u : 𝟙 P ≅ l ≫ l') (hu : u.hom = al.unit) (ε : h' ≫ h ≅ 𝟙 Y) (hε : ε.hom = ah.counit)
    (r : h' ≅ l' ≫ a ≫ χ) :
    PrintedUnitAxiom.transpose al ah ((α_ a χ h).hom ≫ (triangleOfTranspose u ε r).hom) =
      r.inv := by
  rw [PrintedUnitAxiom.transpose, ← Equiv.eq_symm_apply, ← Equiv.eq_symm_apply,
    Adjunction.homEquiv₁_symm_apply, Adjunction.homEquiv₂_symm_apply, ← hu, ← hε]
  simp only [triangleOfTranspose, bicategoricalIsoComp, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  bicategory

/-- The converse of `unit_prism_left`. -/
theorem unit_prism_left_converse {C : Type*} [Bicategory C] {p q p₁ q₁ p₂ q₂ y y' : C}
    {t : p ⟶ q} {c₁ : p ⟶ p₁} {c₂ : p₁ ⟶ p₂} {h : p₂ ⟶ y} {d₁ : q ⟶ q₁} {d₂ : q₁ ⟶ q₂}
    {h' : q₂ ⟶ y'} {k : y ⟶ y'} {l : p ⟶ y} {l' : q ⟶ y'} {m : p₁ ⟶ q₁} {n : p₂ ⟶ q₂}
    (R : t ≫ l' ≅ l ≫ k) (e : c₁ ≫ c₂ ≫ h ≅ l) (e' : d₁ ≫ d₂ ≫ h' ≅ l') (T : t ≫ d₁ ≅ c₁ ≫ m)
    (X : m ≫ d₂ ≅ c₂ ≫ n) (S : n ≫ h' ≅ h ≫ k)
    (hyp : (α_ t (d₁ ≫ d₂) h').inv ≫ (pasteNat T X).hom ▷ h' ≫ (α_ (c₁ ≫ c₂) n h').hom ≫
        (c₁ ≫ c₂) ◁ S.hom ≫ (α_ (c₁ ≫ c₂) h k).inv ≫ ((α_ c₁ c₂ h).hom ≫ e.hom) ▷ k ≫ R.inv =
      t ◁ (𝟙 (d₁ ≫ d₂) ▷ h' ≫ (α_ d₁ d₂ h').hom ≫ e'.hom)) :
    t ◁ e'.hom ≫ R.hom = (pasteNat T (pasteNat X S)).hom ≫ e.hom ▷ k := by
  calc _ = t ◁ (α_ d₁ d₂ h').inv ≫
        t ◁ (𝟙 (d₁ ≫ d₂) ▷ h' ≫ (α_ d₁ d₂ h').hom ≫ e'.hom) ≫ R.hom := by simp
    _ = _ := by rw [← hyp]; simp [pasteNat]

/-- The converse of `unit_prism_right`. -/
theorem unit_prism_right_converse {C : Type*} [Bicategory C] {a b a₁ b₁ a₂ b₂ a₃ b₃ : C}
    {f : a ⟶ b} {u : a ⟶ a₁} {x₁ : a ⟶ a₂} {x₂ : a₂ ⟶ a₃} {x₃ : a₃ ⟶ a₁} {u' : b ⟶ b₁}
    {y₁ : b ⟶ b₂} {y₂ : b₂ ⟶ b₃} {y₃ : b₃ ⟶ b₁} {g₂ : a₂ ⟶ b₂} {g₃ : a₃ ⟶ b₃} {g : a₁ ⟶ b₁}
    (L : f ≫ y₁ ≅ x₁ ≫ g₂) (T : g₂ ≫ y₂ ≅ x₂ ≫ g₃) (X : g₃ ≫ y₃ ≅ x₃ ≫ g) (S : f ≫ u' ≅ u ≫ g)
    (e : u ≅ x₁ ≫ x₂ ≫ x₃) (e' : u' ≅ y₁ ≫ y₂ ≫ y₃)
    (hyp : f ◁ e'.hom ≫ (pasteNat L (pasteNat T X)).hom = S.hom ≫ e.hom ▷ g) :
    (α_ f y₁ (y₂ ≫ y₃)).inv ≫ L.hom ▷ (y₂ ≫ y₃) ≫ (α_ x₁ g₂ (y₂ ≫ y₃)).hom ≫
        x₁ ◁ (pasteNat T X).hom ≫ (α_ x₁ (x₂ ≫ x₃) g).inv ≫ e.inv ▷ g ≫ S.inv =
      f ◁ e'.inv := by
  rw [← cancel_mono S.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    isCompatible_symm S (pasteNat L (pasteNat T X)) e e' hyp]
  simp [pasteNat]

variable {M : SymMonBicat.{w₁, v₁, u₁}} {N : SymMonBicat.{w₂, v₂, u₂}}

attribute [local instance] symMonData

variable (T : TheirData M N)

/-- The adjoint equivalence of pseudofunctors assembled from the componentwise comparisons of
tensor products. -/
def ofDataχ : (T.toPseudofunctor.prod T.toPseudofunctor).comp N.monoidal.tensor ≌
    M.monoidal.tensor.comp T.toPseudofunctor :=
  Pseudofunctor.equivalenceOfApp (fun x => T.tensorComparison x.1 x.2)
    (fun {x y} (f : (x.1 ⟶ y.1) × (x.2 ⟶ y.2)) => T.tensorComparisonNat f.1 f.2)
    (fun η => T.tensorComparisonNat_natural (Prod.fst η) (Prod.snd η))
    (fun x => congrArg Iso.hom (T.tensorComparisonNat_id x.1 x.2))
    (fun f g => comp_law_untranspose
      (((T.toPseudofunctor.prod T.toPseudofunctor).comp N.monoidal.tensor).mapComp f g)
      ((M.monoidal.tensor.comp T.toPseudofunctor).mapComp f g)
      (congrArg Iso.hom (T.tensorComparisonNat_comp (Prod.fst f) (Prod.fst g) (Prod.snd f) (Prod.snd g))))

/-- The cell `δ` for the right unitor `a ⊗ 1 ⟶ a`, transposed from the cell for `a ⟶ a ⊗ 1`. -/
def ofDataδ (a : M.carrier) :
    N.monoidal.tensorHom (𝟙 (T.obj a)) T.unitComparison.hom ≫
        (T.tensorComparison a M.monoidal.tensorUnit.unit).hom ≫
        T.map (M.monoidal.tensorUnit.rApp a) ≅
      N.monoidal.tensorUnit.rApp (T.obj a) :=
  triangleOfTranspose (N.monoidal.tensorUnit.rUnitIso (T.obj a)).symm
    ((T.mapComp _ _).symm ≪≫ T.map₂Iso (M.monoidal.tensorUnit.rCounitIso a) ≪≫ T.mapId _)
    (T.rightUnitCell a)

/-- The transpose of the cell `δ` is the given right unit cell. -/
theorem transpose_ofDataδ (a : M.carrier) :
    PrintedUnitAxiom.transpose (N.monoidal.tensorUnit.rAdjunction (T.obj a))
        (T.mapAdjunction (M.monoidal.tensorUnit.rAdjunction a))
        ((α_ _ _ _).hom ≫ (ofDataδ T a).hom) =
      (T.rightUnitCell a).inv :=
  transpose_triangleOfTranspose _ _ _ rfl _
    (by simp [Pseudofunctor.mapAdjunction]; rfl) _

/-- The cell `δ` is natural. -/
theorem ofDataδ_naturality {a a' : M.carrier} (f : a ⟶ a') :
    N.monoidal.tensorHom (T.map f) (𝟙 N.monoidal.tensorUnit.unit) ◁ (ofDataδ T a').hom ≫
        (N.monoidal.tensorUnit.rNat (T.map f)).hom =
      (pasteNat (N.monoidal.tensorNat (idNat (T.map f)) (λ_ T.unitComparison.hom ≪≫
            (ρ_ T.unitComparison.hom).symm ≪≫
            whiskerLeftIso T.unitComparison.hom (T.mapId M.monoidal.tensorUnit.unit).symm))
          (pasteNat (tensorComparisonNat (ofDataχ T).hom f (𝟙 M.monoidal.tensorUnit.unit))
            (T.toPseudofunctor.mapSquare (M.monoidal.tensorUnit.rNat f)))).hom ≫
        (ofDataδ T a).hom ▷ T.map f := by
  have hν := mateEquiv_map T.toPseudofunctor (M.monoidal.tensorUnit.rAdjunction a)
    (M.monoidal.tensorUnit.rAdjunction a') (M.monoidal.tensorUnit.rNat f).hom
  rw [M.monoidal.tensorUnit.mateEquiv_rNat] at hν
  refine unit_prism_left_converse (N.monoidal.tensorUnit.rNat (T.map f)) (ofDataδ T a)
    (ofDataδ T a')
    (N.monoidal.tensorNat (idNat (T.map f)) (λ_ T.unitComparison.hom ≪≫
      (ρ_ T.unitComparison.hom).symm ≪≫
      whiskerLeftIso T.unitComparison.hom (T.mapId M.monoidal.tensorUnit.unit).symm))
    (tensorComparisonNat (ofDataχ T).hom f (𝟙 M.monoidal.tensorUnit.unit))
    (T.toPseudofunctor.mapSquare (M.monoidal.tensorUnit.rNat f)) ?_
  refine (PrintedUnitAxiom.transposed_iff_printed
    (T.mapAdjunction (M.monoidal.tensorUnit.rAdjunction a))
    (T.mapAdjunction (M.monoidal.tensorUnit.rAdjunction a'))
    (N.monoidal.tensorUnit.rAdjunction (T.obj a)) (N.monoidal.tensorUnit.rAdjunction (T.obj a'))
    (N.monoidal.tensorUnit.rNat (T.map f)) (N.monoidal.tensorUnit.rInvNat (T.map f))
    (N.monoidal.tensorUnit.mateEquiv_rNat (T.map f))
    (pasteNat (N.monoidal.tensorNat (idNat (T.map f)) (λ_ T.unitComparison.hom ≪≫
        (ρ_ T.unitComparison.hom).symm ≪≫
        whiskerLeftIso T.unitComparison.hom (T.mapId M.monoidal.tensorUnit.unit).symm))
      (tensorComparisonNat (ofDataχ T).hom f (𝟙 M.monoidal.tensorUnit.unit))).hom
    _ _ hν _ (𝟙 _) _).2 ?_
  erw [transpose_ofDataδ T a, transpose_ofDataδ T a', whiskerLeft_id, Category.id_comp]
  have h := unit_prism_right_converse (N.monoidal.tensorUnit.rInvNat (T.map f))
    (N.monoidal.tensorNat (idNat (T.map f)) (λ_ T.unitComparison.hom ≪≫
      (ρ_ T.unitComparison.hom).symm ≪≫
      whiskerLeftIso T.unitComparison.hom (T.mapId M.monoidal.tensorUnit.unit).symm))
    (tensorComparisonNat (ofDataχ T).hom f (𝟙 M.monoidal.tensorUnit.unit))
    (T.toPseudofunctor.mapSquare (M.monoidal.tensorUnit.rInvNat f))
    (T.rightUnitCell a) (T.rightUnitCell a') (T.rightUnitCell_natural f)
  rw [show (T.toPseudofunctor.mapSquare (M.monoidal.tensorUnit.rInvNat f)).inv =
      (T.mapComp _ _).inv ≫ T.map₂ (M.monoidal.tensorUnit.rInvNat f).inv ≫ (T.mapComp _ _).hom from
    Category.assoc _ _ _] at h
  exact h

/-- Bundled homomorphism data from unbundled data that satisfy (SHA1). -/
def ofData (hT : ∀ a b : M.carrier, @Canon.SymmetricMonoidalHomomorphismData.SHA1 M.carrier _
    (symMonData M) N.carrier _ (symMonData N) T a b) : OurData M N where
  toPseudofunctor := T.toPseudofunctor
  χ := ofDataχ T
  ι := T.unitComparison
  ω a b c := (T.associativityCell a b c).symm
  ω_naturality {a b c a' b' c'} f g h := by
    exact isCompatible_symm _ _ (T.associativityCell a b c) (T.associativityCell a' b' c')
      (T.associativityCell_natural f g h)
  γ a := (T.leftUnitCell a).symm
  γ_naturality {a a'} f := by
    exact isCompatible_symm _ _ (T.leftUnitCell a) (T.leftUnitCell a') (T.leftUnitCell_natural f)
  δ a := ofDataδ T a
  δ_naturality f := ofDataδ_naturality T f
  u a b := (T.braidingCell a b).symm
  u_naturality {a b a' b'} f g := by
    exact isCompatible_symm _ _ (T.braidingCell a b) (T.braidingCell a' b')
      (T.braidingCell_natural f g)
  sha1 a b := by
    refine (sha1_core (N.symmetric.syllepsis.fullTwistIso (T.obj a) (T.obj b))
      ((T.mapComp _ _).symm ≪≫ T.map₂Iso (M.symmetric.syllepsis.fullTwistIso a b) ≪≫ T.mapId _)
      (T.braidingCell a b).symm (T.braidingCell b a).symm).2 ?_
    simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, PrelaxFunctor.map₂Iso_inv]
    exact hT a b

/-- The unbundled data of the bundled data are the given ones. -/
theorem homData_ofData (hT : ∀ a b : M.carrier, @Canon.SymmetricMonoidalHomomorphismData.SHA1
    M.carrier _ (symMonData M) N.carrier _ (symMonData N) T a b) :
    homData (ofData T hT) = T := by
  have h : ∀ a, (ofData T hT).δFig a = T.rightUnitCell a := fun a => by
    refine Iso.ext_inv ?_
    rw [MonoidalHomomorphismData.δFig_inv]
    exact transpose_ofDataδ T a
  cases T
  simp only [homData]
  congr 1
  exact funext h

end Canon.Bridge.Hom
