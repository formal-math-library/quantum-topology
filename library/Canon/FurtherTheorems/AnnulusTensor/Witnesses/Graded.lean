/-
Graded vector spaces with the braiding given by a parameter, and their part of degree zero.
-/
import Canon.Lemmas.BraidedDualizability.FreeTest.Graded
import Canon.Lemmas.CategoryTheory.Linear.GradedModuleBraiding
import Canon.FurtherTheorems.AnnulusTensor.Witnesses.Discs
import Canon.TensorCat.Ribbon

/-!
# Graded vector spaces on two discs

The vector spaces graded by the integers are braided by `q ^ (i * j)` in the degrees `i` and `j`,
and `q ^ (i * i)` in degree `i` is a twist.  Unless `q` is a root of unity, a disc that runs round
all discs on a sphere does nothing only if their total degree is `0`.

* `Supplements.AnnulusTensor.inDegreeZero`: a vector space as a graded one of degree `0`, which is
  left and right adjoint to the part of degree `0`.
* `Supplements.AnnulusTensor.scaleIso`: multiplication by a scalar in each degree.
* `Supplements.AnnulusTensor.isTwist_scaleIso`: the twist.
* `Supplements.AnnulusTensor.ι_discLoop`: the loops of a disc.
* `Supplements.AnnulusTensor.map_discLoop_eq_id_iff`: a cocontinuous functor makes the loops of a
  disc trivial if it factors through the part of degree `0`.
-/

universe w

open CategoryTheory MonoidalCategory PrTensor PrTensorLemmas TensorCat
open CategoryTheory.Linear
open GradedObject.Monoidal (ιTensorObj tensorObj_ext ι_tensorHom)

noncomputable section

namespace Supplements.AnnulusTensor

attribute [local instance] gradedObjectPreadditive gradedObjectLinear

section DegreeZero

variable (k : Type w) [Field k]

/-- A vector space in degree `0`. -/
def inDegreeZero : ModuleCat.{w} k ⥤ GradedObject ℤ (ModuleCat.{w} k) where
  obj V i := ModuleCat.of k (PLift (i = 0) → V)
  map f _ := ModuleCat.ofHom (f.hom.compLeft _)

variable {k} in
/-- Morphisms out of a vector space in degree `0` are determined there. -/
theorem inDegreeZero_hom_ext {V : ModuleCat.{w} k} {X : GradedObject ℤ (ModuleCat.{w} k)}
    {f g : (inDegreeZero k).obj V ⟶ X} (h : f 0 = g 0) : f = g := by
  funext i
  by_cases hi : i = 0
  · rw [hi, h]
  · ext v
    have hv : v = 0 := funext fun h' => absurd h'.down hi
    rw [hv, map_zero, map_zero]

/-- The part of degree `0` is right adjoint to the inclusion in degree `0`. -/
def inDegreeZeroAdj : inDegreeZero k ⊣ GradedObject.eval 0 :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ X =>
        { toFun := fun g => ModuleCat.ofHom (LinearMap.pi fun _ => LinearMap.id) ≫ g 0
          invFun := fun f i => if h : i = 0 then
            ModuleCat.ofHom (LinearMap.proj ⟨h⟩) ≫ f ≫ eqToHom (congrArg X h.symm) else 0
          left_inv := fun _ => inDegreeZero_hom_ext rfl
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ => inDegreeZero_hom_ext rfl
      homEquiv_naturality_right := fun _ _ => rfl }

/-- The part of degree `0` is left adjoint to the inclusion in degree `0`. -/
def evalZeroAdj : GradedObject.eval 0 ⊣ inDegreeZero k :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X _ =>
        { toFun := fun f _ =>
            ModuleCat.ofHom (LinearMap.pi fun h => (eqToHom (congrArg X h.down) ≫ f).hom)
          invFun := fun g => g 0 ≫ ModuleCat.ofHom (LinearMap.proj ⟨rfl⟩)
          left_inv := fun _ => rfl
          right_inv := fun g => by
            funext i
            refine ModuleCat.hom_ext (LinearMap.ext fun v => funext fun h => ?_)
            obtain ⟨rfl⟩ := h
            rfl }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

/-- The inclusion in degree `0` is fully faithful. -/
def inDegreeZeroFullyFaithful : (inDegreeZero k).FullyFaithful where
  preimage g := ModuleCat.ofHom (LinearMap.pi fun _ => LinearMap.id) ≫ g 0 ≫
    ModuleCat.ofHom (LinearMap.proj ⟨rfl⟩)
  map_preimage g := inDegreeZero_hom_ext <| ModuleCat.hom_ext <| LinearMap.ext fun v =>
    funext fun h => congrArg (fun u => (g 0).hom u h)
      (funext fun _ => congrArg v (Subsingleton.elim _ _))
  preimage_map _ := rfl

/-- The part of degree `0` is cocontinuous. -/
theorem isCocontinuousLinear_eval :
    IsCocontinuousLinear k (GradedObject.eval (C := ModuleCat.{w} k) (0 : ℤ)) :=
  ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩, (evalZeroAdj k).leftAdjoint_preservesColimits⟩

/-- The inclusion in degree `0` is cocontinuous. -/
theorem isCocontinuousLinear_inDegreeZero : IsCocontinuousLinear k (inDegreeZero k) :=
  ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩, (inDegreeZeroAdj k).leftAdjoint_preservesColimits⟩

end DegreeZero

section Scale

variable {k : Type w} [Field k]

/-- A functor that makes a scalar trivial in each degree, which is `1` in degree `0` alone, inverts
the morphisms that are isomorphisms in degree `0`. -/
theorem isIso_map {L : Type*} [Category* L] [Preadditive L]
    {H : GradedObject ℤ (ModuleCat.{w} k) ⥤ L} [H.Additive] {c : ℤ → k}
    (hc : ∀ i, c i = 1 ↔ i = 0) {t : ∀ X : GradedObject ℤ (ModuleCat.{w} k), X ⟶ X}
    (ht : ∀ X i, t X i = c i • 𝟙 (X i)) (hH : ∀ X, H.map (t X) = 𝟙 _)
    {X Y : GradedObject ℤ (ModuleCat.{w} k)} (f : X ⟶ Y) [IsIso (f 0)] : IsIso (H.map f) := by
  have h {X : GradedObject ℤ (ModuleCat.{w} k)} {p : X ⟶ X}
      (hp : ∀ i, p i = Pi.single (M := fun _ => k) 0 1 i • 𝟙 (X i)) : H.map p = 𝟙 _ := by
    let d : X ⟶ X := fun i => (c i - 1)⁻¹ • 𝟙 (X i)
    have : p = 𝟙 X - (t X - 𝟙 X) ≫ d := by
      funext i
      change p i = 𝟙 (X i) - (t X i - 𝟙 (X i)) ≫ ((c i - 1)⁻¹ • 𝟙 (X i))
      rw [hp, ht]
      by_cases hi : i = 0
      · rw [(hc i).2 hi, hi]
        simp
      · have h₁ : c i • 𝟙 (X i) - 𝟙 (X i) = (c i - 1) • 𝟙 (X i) := by rw [sub_smul, one_smul]
        rw [h₁, Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul,
          mul_inv_cancel₀ (sub_ne_zero.2 fun h => hi ((hc i).1 h))]
        simp [hi]
    rw [this, H.map_sub, H.map_comp, H.map_sub, hH]
    simp
  let g : Y ⟶ X := Function.update (0 : Y ⟶ X) 0 (inv (f 0))
  refine ⟨H.map g, ?_, ?_⟩
  · rw [← H.map_comp]
    refine h fun i => ?_
    change f i ≫ g i = _
    by_cases hi : i = 0
    · subst hi
      simp [g]
    · simp [g, hi]
  · rw [← H.map_comp]
    refine h fun i => ?_
    change g i ≫ f i = _
    by_cases hi : i = 0
    · subst hi
      simp [g]
    · simp [g, hi]

/-- Multiplication by `c i` in degree `i`. -/
def scaleIso (c : ℤ → kˣ) : 𝟭 (GradedObject ℤ (ModuleCat.{w} k)) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X =>
    { hom := fun i => (c i : k) • 𝟙 (X i)
      inv := fun i => (((c i)⁻¹ : kˣ) : k) • 𝟙 (X i)
      hom_inv_id := by
        funext i
        change ((c i : k) • 𝟙 (X i)) ≫ ((((c i)⁻¹ : kˣ) : k) • 𝟙 (X i)) = 𝟙 (X i)
        simp [smul_smul]
      inv_hom_id := by
        funext i
        change ((((c i)⁻¹ : kˣ) : k) • 𝟙 (X i)) ≫ ((c i : k) • 𝟙 (X i)) = 𝟙 (X i)
        simp [smul_smul] }) fun {X Y} f => by
    funext i
    change f i ≫ ((c i : k) • 𝟙 (Y i)) = ((c i : k) • 𝟙 (X i)) ≫ f i
    simp

/-- Multiplication by `q ^ (i * i)` in degree `i` is a twist. -/
theorem isTwist_scaleIso (q : kˣ) : letI := GradedModule.braidedCategory q
    IsTwist (scaleIso fun i => q ^ (i * i)) := by
  intro X Y
  funext n
  refine tensorObj_ext (X₁ := X) (X₂ := Y) _ _ fun i j hij => ?_
  subst hij
  change ιTensorObj X Y i j (i + j) rfl ≫ _ = ιTensorObj X Y i j (i + j) rfl ≫
    (GradedModule.braiding q X Y).hom (i + j) ≫ (GradedModule.braiding q Y X).hom (i + j) ≫
      ((scaleIso fun i => q ^ (i * i)).hom.app X ⊗ₘ
        (scaleIso fun i => q ^ (i * i)).hom.app Y) (i + j)
  have h : ιTensorObj X Y i j (i + j) rfl ≫ ((scaleIso fun i => q ^ (i * i)).hom.app X ⊗ₘ
      (scaleIso fun i => q ^ (i * i)).hom.app Y) (i + j) =
        ((q ^ (i * i + j * j) : kˣ) : k) • ιTensorObj X Y i j (i + j) rfl := by
    refine (ι_tensorHom _ _ _ _ _ _).trans ?_
    change (((q ^ (i * i) : kˣ) : k) • 𝟙 (X i) ⊗ₘ ((q ^ (j * j) : kˣ) : k) • 𝟙 (Y j)) ≫ _ = _
    rw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
      Linear.smul_comp, Linear.comp_smul, smul_smul, ← Units.val_mul, ← zpow_add,
      Linear.smul_comp, Category.comp_id, Category.id_comp]
    rfl
  have h' : ιTensorObj X Y i j (i + j) rfl ≫
      (scaleIso fun i => q ^ (i * i)).hom.app (X ⊗ Y) (i + j) =
        ((q ^ ((i + j) * (i + j)) : kˣ) : k) • ιTensorObj X Y i j (i + j) rfl :=
    (Linear.comp_smul _ _ _ _ _ _).trans (congrArg _ (Category.comp_id _))
  rw [reassoc_of% GradedModule.ι_braiding_hom q X Y i j (i + j) rfl, Linear.smul_comp,
    Category.assoc, reassoc_of% GradedModule.ι_braiding_hom q Y X j i (i + j) (add_comm j i),
    Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc, h, h', Linear.comp_smul,
    Linear.comp_smul, smul_smul, SymmetricCategory.symmetry_assoc, ← Units.val_mul,
    ← Units.val_mul, ← zpow_add, ← zpow_add]
  congr 3
  ring

end Scale

section Loops

variable {k : Type w} [Field k] (q : kˣ)

/-- The loops of a disc on graded vector spaces, in the degrees `i` and `j`. -/
theorem ι_discLoop (X Y : GradedObject ℤ (ModuleCat.{w} k)) (i j n : ℤ) (h : i + j = n) :
    letI := GradedModule.braidedCategory q
    ιTensorObj X Y i j n h ≫
      (discLoop (fun a => (scaleIso fun i => q ^ (-(2 * i * i))).app a) X Y).hom n =
        ((q ^ (-(2 * j * n)) : kˣ) : k) • ιTensorObj X Y i j n h := by
  let := GradedModule.braidedCategory q
  have h₁ : ιTensorObj X Y i j n h ≫ (β_ X Y ≪≫ β_ Y X).inv n =
      ((q ^ (-(2 * i * j)) : kˣ) : k) • ιTensorObj X Y i j n h := by
    have h₂ : ιTensorObj X Y i j n h ≫ (β_ X Y ≪≫ β_ Y X).hom n =
        ((q ^ (2 * i * j) : kˣ) : k) • ιTensorObj X Y i j n h := by
      change ιTensorObj X Y i j n h ≫
        (GradedModule.braiding q X Y).hom n ≫ (GradedModule.braiding q Y X).hom n = _
      rw [reassoc_of% GradedModule.ι_braiding_hom q X Y i j n h, Linear.smul_comp,
        Category.assoc, GradedModule.ι_braiding_hom q Y X j i n, Linear.comp_smul, smul_smul,
        SymmetricCategory.symmetry_assoc, ← Units.val_mul, ← zpow_add]
      congr 3
      ring
    have h₃ : ιTensorObj X Y i j n h ≫ (β_ X Y ≪≫ β_ Y X).hom n ≫ (β_ X Y ≪≫ β_ Y X).inv n =
        ιTensorObj X Y i j n h :=
      (congrArg _ (congrFun (β_ X Y ≪≫ β_ Y X).hom_inv_id _)).trans (Category.comp_id _)
    rw [reassoc_of% h₂, Linear.smul_comp] at h₃
    rw [zpow_neg, Units.val_inv_eq_inv_val]
    exact ((inv_smul_eq_iff₀ (Units.ne_zero _)).2 h₃.symm).symm
  change ιTensorObj X Y i j n h ≫ (X ◁ (scaleIso fun i => q ^ (-(2 * i * i))).hom.app Y) n ≫
    (β_ X Y ≪≫ β_ Y X).inv n = _
  rw [reassoc_of% GradedModule.ι_whiskerLeft _ _ _ _ _ _]
  change (X i ◁ (((q ^ (-(2 * j * j)) : kˣ) : k) • 𝟙 (Y j))) ≫ ιTensorObj X Y i j n h ≫ _ = _
  have h₂ : -(2 * j * j) + -(2 * i * j) = -(2 * j * n) := by
    rw [← h]
    ring
  rw [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.smul_comp,
    Category.id_comp, h₁, smul_smul, ← Units.val_mul, ← zpow_add, h₂]

/-- Unless `q` is a root of unity, a cocontinuous functor makes the loops of a disc trivial if it
factors through the part of degree `0`. -/
theorem map_discLoop_eq_id_iff {q : kˣ} (hq : ∀ n : ℤ, q ^ n = 1 → n = 0) {L : Type (w + 1)}
    [Category.{w} L] [Preadditive L] [Linear k L] {H : GradedObject ℤ (ModuleCat.{w} k) ⥤ L}
    (hH : IsCocontinuousLinear k H) :
    letI := GradedModule.braidedCategory q
    (∀ X Y, H.map (discLoop (fun a => (scaleIso fun i => q ^ (-(2 * i * i))).app a) X Y).hom =
      𝟙 _) ↔ ∃ G : ModuleCat.{w} k ⥤ L, IsCocontinuousLinear k G ∧
        Nonempty (GradedObject.eval 0 ⋙ G ≅ H) := by
  let := GradedModule.braidedCategory q
  let s : 𝟭 (GradedObject ℤ (ModuleCat.{w} k)) ≅ 𝟭 _ := scaleIso fun i => q ^ (-(2 * i * i))
  constructor
  · intro h
    have := hH.1
    have hs (X : GradedObject ℤ (ModuleCat.{w} k)) : H.map (s.hom.app X) = 𝟙 _ := by
      have h₁ : (discLoop (fun a => s.app a) (𝟙_ _) X).hom ≫ (λ_ X).hom =
          (λ_ X).hom ≫ s.hom.app X := by
        change (𝟙_ _ ◁ s.hom.app X ≫ (β_ (𝟙_ _) X ≪≫ β_ X (𝟙_ _)).inv) ≫ _ = _
        simp
      have h₂ := congrArg H.map h₁
      rw [H.map_comp, H.map_comp, h, Category.id_comp] at h₂
      exact ((cancel_epi (H.map (λ_ X).hom)).1 ((Category.comp_id _).trans h₂)).symm
    have hc (i : ℤ) : ((q ^ (-(2 * i * i)) : kˣ) : k) = 1 ↔ i = 0 := by
      refine ⟨fun h => ?_, ?_⟩
      · have := hq _ (Units.ext h)
        simpa using this
      · rintro rfl
        simp
    have h₁ (X : GradedObject ℤ (ModuleCat.{w} k)) : IsIso ((evalZeroAdj k).unit.app X 0) :=
      ⟨ModuleCat.ofHom (LinearMap.proj ⟨rfl⟩), rfl, rfl⟩
    have h₂ (X : GradedObject ℤ (ModuleCat.{w} k)) :
        IsIso ((Functor.whiskerRight (evalZeroAdj k).unit H).app X) :=
      isIso_map hc (fun _ _ => rfl) hs _
    have := NatIso.isIso_of_isIso_app (Functor.whiskerRight (evalZeroAdj k).unit H)
    exact ⟨inDegreeZero k ⋙ H, (isCocontinuousLinear_inDegreeZero k).comp k hH,
      ⟨(asIso (Functor.whiskerRight (evalZeroAdj k).unit H)).symm⟩⟩
  · rintro ⟨G, -, ⟨φ⟩⟩ X Y
    have h : (discLoop (fun a => s.app a) X Y).hom 0 = 𝟙 _ := by
      refine tensorObj_ext (X₁ := X) (X₂ := Y) _ _ fun i j hij => ?_
      refine (ι_discLoop q X Y i j 0 hij).trans ?_
      rw [mul_zero, neg_zero, zpow_zero, Units.val_one, one_smul]
      exact (Category.comp_id _).symm
    have h₁ := φ.hom.naturality (discLoop (fun a => s.app a) X Y).hom
    have h₂ : (GradedObject.eval 0 ⋙ G).map (discLoop (fun a => s.app a) X Y).hom = 𝟙 _ :=
      (congrArg G.map h).trans (G.map_id _)
    rw [h₂, Category.id_comp] at h₁
    exact ((cancel_epi (φ.hom.app _)).1 ((Category.comp_id _).trans h₁)).symm

end Loops

end Supplements.AnnulusTensor

end
