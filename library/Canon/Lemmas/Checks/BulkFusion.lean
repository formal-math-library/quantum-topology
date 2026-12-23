/-
The categories of excitations with fusion as braided monoidal categories up to equivalence.
-/
import Canon.Lemmas.StringNet.BulkFusion.BraidingUnique
import Canon.TensorCat.Functor

/-!
# Equivalences onto the bulk excitations as braided monoidal equivalences

A braided monoidal equivalence is a monoidal functor `(F, J)` that is an equivalence of categories
and carries one braiding to the other, `F(c) ∘ J = J ∘ c`. For the bulk excitations of a Levin–Wen
model the library gives such an equivalence by pairings of states instead of `J`. The two notions
agree: when one braided category describes the excitations, the others that do are those with a
braided monoidal equivalence to it.

## Main definitions

* `Checks.BulkFusion.comparison`: the functor between two categories that describe the excitations,
  with its monoidal structure `comparisonCore`.
* `Checks.BulkFusion.pullBack`: a description pulled back along a monoidal equivalence.

## Main results

* `Checks.BulkFusion.nonempty_bulkFusionEquivalence_iff`: the agreement.
* `Checks.BulkFusion.nonempty_iff_isBraidedEquivalent_drinfeldCenter`: the case of the centre.
-/

universe w v u v₂ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat
open TensorCat.BoundaryExcitation

namespace Checks.BulkFusion

section Fusion

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  {E E₁ E₂ E₃ F F₁ F₂ G : BoundaryExcitation k C M}

/-- A composite of morphisms of excitations acts on states by the first morphism and then the
second. -/
theorem comp_app (f : E ⟶ F) (g : F ⟶ G) (a b : M) (x : E.obj a b) :
    (f ≫ g).app a b x = g.app a b (f.app a b x) :=
  rfl

/-- On states an isomorphism of excitations followed by its inverse is the identity. -/
theorem inv_app_hom_app (i : E ≅ F) (a b : M) (x : E.obj a b) :
    i.inv.app a b (i.hom.app a b x) = x :=
  congrArg (fun t => Hom.app t a b x) i.hom_inv_id

/-- On states the inverse of an isomorphism of excitations followed by the isomorphism is the
identity. -/
theorem hom_app_inv_app (i : E ≅ F) (a b : M) (x : F.obj a b) :
    i.hom.app a b (i.inv.app a b x) = x :=
  congrArg (fun t => Hom.app t a b x) i.inv_hom_id

/-- Linear maps out of a fusion that agree on joined states are equal. -/
theorem linearMap_ext (P : Fusion E₁ E₂ E) {a c : M} {N : ModuleCat.{v₂} k}
    {h h' : E.obj a c →ₗ[k] N}
    (H : ∀ b x y, h (P.pairing a b c x y) = h' (P.pairing a b c x y)) : h = h' :=
  (P.universal a c N (fun b => (P.pairing a b c).compr₂ h') fun _ _ f x y =>
    congrArg h' (P.balanced a c f x y)).unique (fun b x y => H b x y) fun _ _ _ => rfl

/-- So are morphisms of excitations. -/
theorem hom_ext (P : Fusion E₁ E₂ E) {φ ψ : E ⟶ F}
    (h : ∀ a b c x y, φ.app a c (P.pairing a b c x y) = ψ.app a c (P.pairing a b c x y)) : φ = ψ :=
  Hom.ext (funext₂ fun a c => linearMap_ext P fun b x y => h a b c x y)

/-- Morphisms out of a fusion of three excitations. -/
theorem hom_ext_triple (P : Fusion E₁ E₂ E) (Q : Fusion E E₃ G) {φ ψ : G ⟶ F}
    (h : ∀ a b c d x y z, φ.app a d (Q.pairing a b d (P.pairing b c d x y) z) =
      ψ.app a d (Q.pairing a b d (P.pairing b c d x y) z)) : φ = ψ :=
  hom_ext Q fun a b d w z => LinearMap.congr_fun
    (linearMap_ext P (h := φ.app a d ∘ₗ (Q.pairing a b d).flip z)
      (h' := ψ.app a d ∘ₗ (Q.pairing a b d).flip z) fun c x y => h a b c d x y z) w

/-- Morphisms of two excitations fuse. -/
theorem exists_hom (P : Fusion E₁ E₂ E) (Q : Fusion F₁ F₂ F) (f : E₁ ⟶ F₁) (g : E₂ ⟶ F₂) :
    ∃ φ : E ⟶ F, ∀ a b c x y,
      φ.app a c (P.pairing a b c x y) = Q.pairing a b c (f.app b c x) (g.app a b y) := by
  choose φ hφ _ using fun a c => P.universal a c (F.obj a c)
    (fun b => (Q.pairing a b c).compl₁₂ (f.app b c) (g.app a b)) fun b b' h x y => by
      simp only [LinearMap.compl₁₂_apply, f.mapLeft_app, g.mapRight_app, Q.balanced]
  simp only [LinearMap.compl₁₂_apply] at hφ
  refine ⟨⟨φ, fun {a a'} c h => LinearMap.congr_fun (linearMap_ext P (h := φ a' c ∘ₗ E.mapLeft c h)
      (h' := F.mapLeft c h ∘ₗ φ a c) fun b x y => ?_),
    fun a {c c'} h => LinearMap.congr_fun (linearMap_ext P (h := φ a c' ∘ₗ E.mapRight a h)
      (h' := F.mapRight a h ∘ₗ φ a c) fun b x y => ?_),
    fun z a c => LinearMap.congr_fun (linearMap_ext P (h := φ _ _ ∘ₗ E.strip z a c)
      (h' := F.strip z a c ∘ₗ φ a c) fun b x y => ?_)⟩, fun a b c => hφ a c b⟩
  · simp only [LinearMap.comp_apply, ← P.pairing_mapLeft, hφ, g.mapLeft_app, Q.pairing_mapLeft]
  · simp only [LinearMap.comp_apply, ← P.pairing_mapRight, hφ, f.mapRight_app, Q.pairing_mapRight]
  · simp only [LinearMap.comp_apply, ← P.pairing_strip, hφ, f.strip_app, g.strip_app,
      Q.pairing_strip]

/-- So do isomorphisms. -/
theorem exists_iso (P : Fusion E₁ E₂ E) (Q : Fusion F₁ F₂ F) (f : E₁ ≅ F₁) (g : E₂ ≅ F₂) :
    ∃ φ : E ≅ F, ∀ a b c x y, φ.hom.app a c (P.pairing a b c x y) =
      Q.pairing a b c (f.hom.app b c x) (g.hom.app a b y) := by
  obtain ⟨φ, hφ⟩ := exists_hom P Q f.hom g.hom
  obtain ⟨ψ, hψ⟩ := exists_hom Q P f.inv g.inv
  refine ⟨⟨φ, ψ, hom_ext P fun a b c x y => ?_, hom_ext Q fun a b c x y => ?_⟩, hφ⟩
  · change ψ.app a c (φ.app a c _) = _
    rw [hφ, hψ, inv_app_hom_app, inv_app_hom_app]
    rfl
  · change φ.app a c (ψ.app a c _) = _
    rw [hψ, hφ, hom_app_inv_app, hom_app_inv_app]
    rfl

/-- An excitation isomorphic to a fusion is one. -/
noncomputable def fusionOfIso (P : Fusion E₁ E₂ E) (i : E ≅ F) : Fusion E₁ E₂ F where
  pairing a b c := (P.pairing a b c).compr₂ (i.hom.app a c)
  pairing_mapLeft b c f x y := by simp [P.pairing_mapLeft, i.hom.mapLeft_app]
  pairing_mapRight a b {c c'} f x y := by simp [P.pairing_mapRight, i.hom.mapRight_app]
  balanced a b b' c f x y := by simp [P.balanced]
  pairing_strip z a b c x y := by simp [P.pairing_strip, i.hom.strip_app]
  universal a c N ν hν := by
    obtain ⟨h, hh, hu⟩ := P.universal a c N ν hν
    refine ⟨h ∘ₗ i.inv.app a c, fun b x y => ?_, fun g hg => LinearMap.ext fun t => ?_⟩
    · simp [inv_app_hom_app, hh]
    · have := hu (g ∘ₗ i.hom.app a c) fun b x y => hg b x y
      rw [← this, LinearMap.comp_apply, LinearMap.comp_apply, hom_app_inv_app]

end Fusion

section Comparison

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [Fact (∀ (x : C) (a b : M), IsLinearMap k fun e : a ⟶ b => x ⊴ₗ e)] [IsLocallyFinite k M]
  {D D' : Type*} [Category D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [Category D'] [Preadditive D'] [Linear k D'] [MonoidalCategory D']
  (Φ : FusionEquivalence (k := k) (C := C) (M := M) D)
  (Ψ : FusionEquivalence (k := k) (C := C) (M := M) D')

/-- The functor between two descriptions of the excitations. -/
noncomputable def comparison : D ⥤ D' := Φ.equiv.functor ⋙ Ψ.equiv.inverse

/-- It commutes with the two descriptions. -/
noncomputable def comparisonIso (X : D) :
    Ψ.equiv.functor.obj ((comparison Φ Ψ).obj X) ≅ Φ.equiv.functor.obj X :=
  Ψ.equiv.counitIso.app (Φ.equiv.functor.obj X)

/-- The isomorphisms `comparisonIso` between the two descriptions of an object are natural in the
object. -/
theorem comparisonIso_natural {X Y : D} (f : X ⟶ Y) :
    Ψ.equiv.functor.map ((comparison Φ Ψ).map f) ≫ (comparisonIso Φ Ψ Y).hom =
      (comparisonIso Φ Ψ X).hom ≫ Φ.equiv.functor.map f :=
  Ψ.equiv.counitIso.hom.naturality (Φ.equiv.functor.map f)

/-- The naturality of `comparisonIso`, evaluated on a state. -/
theorem comparisonIso_app {X Y : D} (f : X ⟶ Y) (a b : M)
    (x : (Ψ.equiv.functor.obj ((comparison Φ Ψ).obj X)).obj a b) :
    (comparisonIso Φ Ψ Y).hom.app a b ((Ψ.equiv.functor.map ((comparison Φ Ψ).map f)).app a b x) =
      (Φ.equiv.functor.map f).app a b ((comparisonIso Φ Ψ X).hom.app a b x) :=
  congrArg (fun t => Hom.app t a b x) (comparisonIso_natural Φ Ψ f)

/-- The isomorphism of the fused excitations. -/
noncomputable def fusedIso (X Y : D) :
    Ψ.equiv.functor.obj ((comparison Φ Ψ).obj X ⊗ (comparison Φ Ψ).obj Y) ≅
      Φ.equiv.functor.obj (X ⊗ Y) :=
  (exists_iso (Ψ.fusion _ _) (Φ.fusion X Y) (comparisonIso Φ Ψ X) (comparisonIso Φ Ψ Y)).choose

/-- The isomorphism of the fused excitations takes a pair of joined states to the joined pair of the
images of the two states. -/
theorem fusedIso_pairing (X Y : D) (a b c : M)
    (x : (Ψ.equiv.functor.obj ((comparison Φ Ψ).obj X)).obj b c)
    (y : (Ψ.equiv.functor.obj ((comparison Φ Ψ).obj Y)).obj a b) :
    (fusedIso Φ Ψ X Y).hom.app a c ((Ψ.fusion _ _).pairing a b c x y) =
      (Φ.fusion X Y).pairing a b c ((comparisonIso Φ Ψ X).hom.app b c x)
        ((comparisonIso Φ Ψ Y).hom.app a b y) :=
  (exists_iso (Ψ.fusion _ _) (Φ.fusion X Y) (comparisonIso Φ Ψ X)
    (comparisonIso Φ Ψ Y)).choose_spec a b c x y

/-- The image of `f ▷ Z` acts on a pair of joined states through the image of `f` on the first
state. -/
theorem whiskerRight_pairing {X Y : D} (f : X ⟶ Y) (Z : D) (a b c : M)
    (x : (Φ.equiv.functor.obj X).obj b c) (z : (Φ.equiv.functor.obj Z).obj a b) :
    (Φ.equiv.functor.map (f ▷ Z)).app a c ((Φ.fusion X Z).pairing a b c x z) =
      (Φ.fusion Y Z).pairing a b c ((Φ.equiv.functor.map f).app b c x) z := by
  rw [← tensorHom_id, Φ.fusion_natural, CategoryTheory.Functor.map_id]
  rfl

/-- The image of `Z ◁ f` acts on a pair of joined states through the image of `f` on the second
state. -/
theorem whiskerLeft_pairing {X Y : D} (Z : D) (f : X ⟶ Y) (a b c : M)
    (z : (Φ.equiv.functor.obj Z).obj b c) (x : (Φ.equiv.functor.obj X).obj a b) :
    (Φ.equiv.functor.map (Z ◁ f)).app a c ((Φ.fusion Z X).pairing a b c z x) =
      (Φ.fusion Z Y).pairing a b c z ((Φ.equiv.functor.map f).app a b x) := by
  rw [← id_tensorHom, Φ.fusion_natural, CategoryTheory.Functor.map_id]
  rfl

/-- The product of two images is the image of the product. -/
noncomputable def muIso (X Y : D) :
    (comparison Φ Ψ).obj X ⊗ (comparison Φ Ψ).obj Y ≅ (comparison Φ Ψ).obj (X ⊗ Y) :=
  Ψ.equiv.functor.preimageIso (fusedIso Φ Ψ X Y ≪≫ (comparisonIso Φ Ψ (X ⊗ Y)).symm)

/-- On a pair of joined states the isomorphism `muIso` is the comparison of each of the two states.
-/
theorem muIso_pairing (X Y : D) (a b c : M)
    (x : (Ψ.equiv.functor.obj ((comparison Φ Ψ).obj X)).obj b c)
    (y : (Ψ.equiv.functor.obj ((comparison Φ Ψ).obj Y)).obj a b) :
    (comparisonIso Φ Ψ (X ⊗ Y)).hom.app a c
        ((Ψ.equiv.functor.map (muIso Φ Ψ X Y).hom).app a c ((Ψ.fusion _ _).pairing a b c x y)) =
      (Φ.fusion X Y).pairing a b c ((comparisonIso Φ Ψ X).hom.app b c x)
        ((comparisonIso Φ Ψ Y).hom.app a b y) := by
  rw [← fusedIso_pairing, muIso, Functor.preimageIso_hom, Functor.map_preimage]
  exact hom_app_inv_app _ _ _ _

/-- The unit is the image of the unit. -/
noncomputable def epsilonIso : 𝟙_ D' ≅ (comparison Φ Ψ).obj (𝟙_ D) :=
  Ψ.equiv.functor.preimageIso
    (Ψ.unitIso ≪≫ Φ.unitIso.symm ≪≫ (comparisonIso Φ Ψ (𝟙_ D)).symm)

/-- On states `epsilonIso` is compatible with the isomorphisms of the images of the two units with
the vacuum. -/
theorem epsilonIso_app (a b : M) (x : (Ψ.equiv.functor.obj (𝟙_ D')).obj a b) :
    Φ.unitIso.hom.app a b ((comparisonIso Φ Ψ (𝟙_ D)).hom.app a b
      ((Ψ.equiv.functor.map (epsilonIso Φ Ψ).hom).app a b x)) = Ψ.unitIso.hom.app a b x := by
  rw [epsilonIso, Functor.preimageIso_hom, Functor.map_preimage]
  exact (congrArg _ (hom_app_inv_app _ _ _ _)).trans (hom_app_inv_app _ _ _ _)

/-- Morphisms into an image are fixed by the states. -/
theorem eq_of_app {X : D'} {Y : D} {f g : X ⟶ (comparison Φ Ψ).obj Y}
    (h : Ψ.equiv.functor.map f ≫ (comparisonIso Φ Ψ Y).hom =
      Ψ.equiv.functor.map g ≫ (comparisonIso Φ Ψ Y).hom) : f = g :=
  Ψ.equiv.functor.map_injective ((cancel_mono _).1 h)

/-- The monoidal structure of the comparison. -/
noncomputable def comparisonCore : (comparison Φ Ψ).CoreMonoidal where
  εIso := epsilonIso Φ Ψ
  μIso := muIso Φ Ψ
  μIso_hom_natural_left {X Y} f Z := by
    refine eq_of_app Φ Ψ (hom_ext (Ψ.fusion _ _) fun a b c x y => ?_)
    simp only [Functor.map_comp, comp_app, whiskerRight_pairing, muIso_pairing, comparisonIso_app]
  μIso_hom_natural_right Z {X Y} f := by
    refine eq_of_app Φ Ψ (hom_ext (Ψ.fusion _ _) fun a b c x y => ?_)
    simp only [Functor.map_comp, comp_app, whiskerLeft_pairing, muIso_pairing, comparisonIso_app]
  associativity X Y Z := by
    refine eq_of_app Φ Ψ (hom_ext_triple (Ψ.fusion _ _) (Ψ.fusion _ _) fun a b c d x y z => ?_)
    simp only [Functor.map_comp, comp_app, whiskerRight_pairing, whiskerLeft_pairing,
      muIso_pairing, comparisonIso_app, FusionEquivalence.fusion_assoc]
  left_unitality X := by
    refine eq_of_app Φ Ψ (hom_ext (Ψ.fusion _ _) fun a b c x y => ?_)
    simp only [Functor.map_comp, comp_app, whiskerRight_pairing, muIso_pairing, comparisonIso_app,
      FusionEquivalence.unit_fusion, epsilonIso_app]
    exact Hom.mapRight_app _ _ _ _
  right_unitality X := by
    refine eq_of_app Φ Ψ (hom_ext (Ψ.fusion _ _) fun a b c x y => ?_)
    simp only [Functor.map_comp, comp_app, whiskerLeft_pairing, muIso_pairing, comparisonIso_app,
      FusionEquivalence.fusion_unit, epsilonIso_app]
    exact Hom.mapLeft_app _ _ _ _

/-- The comparison is linear. -/
theorem comparison_add_smul {X Y : D} (f g : X ⟶ Y) (r : k) : (comparison Φ Ψ).map (r • f + g) =
    r • (comparison Φ Ψ).map f + (comparison Φ Ψ).map g := by
  refine eq_of_app Φ Ψ (Hom.ext (funext₂ fun a b => LinearMap.ext fun x => ?_))
  simp only [comp_app, comparisonIso_app, FusionEquivalence.map_add_smul, map_add, map_smul]

end Comparison

section PullBack

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [Fact (∀ (x : C) (a b : M), IsLinearMap k fun e : a ⟶ b => x ⊴ₗ e)] [IsLocallyFinite k M]
  {D D' : Type*} [Category D] [MonoidalCategory D]
  [Category D'] [Preadditive D'] [Linear k D'] [MonoidalCategory D']
  (Ψ : FusionEquivalence (k := k) (C := C) (M := M) D') (F : D ⥤ D') [F.Monoidal]

open Functor.LaxMonoidal Functor.Monoidal

/-- The pairing of states transported along a monoidal functor `F` is natural in both objects. -/
theorem map_natural {X X' Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') (a b c : M)
    (x : (Ψ.equiv.functor.obj (F.obj X)).obj b c) (y : (Ψ.equiv.functor.obj (F.obj Y)).obj a b) :
    (Ψ.equiv.functor.map (F.map (f ⊗ₘ g))).app a c ((Ψ.equiv.functor.map (μ F X Y)).app a c
        ((Ψ.fusion _ _).pairing a b c x y)) = (Ψ.equiv.functor.map (μ F X' Y')).app a c
      ((Ψ.fusion _ _).pairing a b c ((Ψ.equiv.functor.map (F.map f)).app b c x)
        ((Ψ.equiv.functor.map (F.map g)).app a b y)) := by
  rw [← Ψ.fusion_natural, ← comp_app, ← comp_app, ← Functor.map_comp, ← Functor.map_comp,
    μ_natural]

/-- The pairing of states transported along a monoidal functor `F` is associative. -/
theorem map_assoc (X Y Z : D) (a b c d : M) (x : (Ψ.equiv.functor.obj (F.obj X)).obj c d)
    (y : (Ψ.equiv.functor.obj (F.obj Y)).obj b c) (z : (Ψ.equiv.functor.obj (F.obj Z)).obj a b) :
    (Ψ.equiv.functor.map (F.map (α_ X Y Z).hom)).app a d
        ((Ψ.equiv.functor.map (μ F (X ⊗ Y) Z)).app a d ((Ψ.fusion _ _).pairing a b d
          ((Ψ.equiv.functor.map (μ F X Y)).app b d ((Ψ.fusion _ _).pairing b c d x y)) z)) =
      (Ψ.equiv.functor.map (μ F X (Y ⊗ Z))).app a d ((Ψ.fusion _ _).pairing a c d x
        ((Ψ.equiv.functor.map (μ F Y Z)).app a c ((Ψ.fusion _ _).pairing a b c y z))) := by
  rw [← whiskerRight_pairing, ← comp_app, ← comp_app, ← Functor.map_comp, ← Functor.map_comp,
    associativity, Functor.map_comp, Functor.map_comp, comp_app, comp_app, Ψ.fusion_assoc,
    whiskerLeft_pairing]

/-- In the pairing of states transported along a monoidal functor `F` a state of the unit object
acts from the left as a morphism of labels. -/
theorem map_unit (X : D) (a b c : M) (x : (Ψ.equiv.functor.obj (F.obj (𝟙_ D))).obj b c)
    (y : (Ψ.equiv.functor.obj (F.obj X)).obj a b) :
    (Ψ.equiv.functor.map (F.map (λ_ X).hom)).app a c ((Ψ.equiv.functor.map (μ F (𝟙_ D) X)).app a c
        ((Ψ.fusion _ _).pairing a b c x y)) = (Ψ.equiv.functor.obj (F.obj X)).mapRight a
      (Ψ.unitIso.hom.app b c ((Ψ.equiv.functor.map (εIso F).inv).app b c x)) y := by
  obtain ⟨t, rfl⟩ : ∃ t, (Ψ.equiv.functor.map (ε F)).app b c t = x :=
    ⟨_, hom_app_inv_app (Ψ.equiv.functor.mapIso (εIso F)) b c x⟩
  rw [← whiskerRight_pairing, ← comp_app, ← comp_app, ← Functor.map_comp, ← Functor.map_comp,
    ← left_unitality, Ψ.unit_fusion]
  exact congrArg (fun t => (Ψ.equiv.functor.obj (F.obj X)).mapRight a (Ψ.unitIso.hom.app b c t) y)
    (inv_app_hom_app (Ψ.equiv.functor.mapIso (εIso F)) b c t).symm

/-- In the pairing of states transported along a monoidal functor `F` a state of the unit object
acts from the right as a morphism of labels. -/
theorem map_unit_right (X : D) (a b c : M) (x : (Ψ.equiv.functor.obj (F.obj X)).obj b c)
    (y : (Ψ.equiv.functor.obj (F.obj (𝟙_ D))).obj a b) :
    (Ψ.equiv.functor.map (F.map (ρ_ X).hom)).app a c ((Ψ.equiv.functor.map (μ F X (𝟙_ D))).app a c
        ((Ψ.fusion _ _).pairing a b c x y)) = (Ψ.equiv.functor.obj (F.obj X)).mapLeft c
      (Ψ.unitIso.hom.app a b ((Ψ.equiv.functor.map (εIso F).inv).app a b y)) x := by
  obtain ⟨t, rfl⟩ : ∃ t, (Ψ.equiv.functor.map (ε F)).app a b t = y :=
    ⟨_, hom_app_inv_app (Ψ.equiv.functor.mapIso (εIso F)) a b y⟩
  rw [← whiskerLeft_pairing, ← comp_app, ← comp_app, ← Functor.map_comp, ← Functor.map_comp,
    ← right_unitality, Ψ.fusion_unit]
  exact congrArg (fun t => (Ψ.equiv.functor.obj (F.obj X)).mapLeft c (Ψ.unitIso.hom.app a b t) x)
    (inv_app_hom_app (Ψ.equiv.functor.mapIso (εIso F)) a b t).symm

variable [Preadditive D] [Linear k D] [F.Additive] [F.Linear k] [F.IsEquivalence]

/-- A description of the excitations pulled back along a monoidal equivalence. -/
noncomputable def pullBack : FusionEquivalence (k := k) (C := C) (M := M) D where
  equiv := F.asEquivalence.trans Ψ.equiv
  fusion X Y := fusionOfIso (Ψ.fusion (F.obj X) (F.obj Y)) (Ψ.equiv.functor.mapIso (μIso F X Y))
  unitIso := Ψ.equiv.functor.mapIso (εIso F).symm ≪≫ Ψ.unitIso
  map_add_smul f g r a b x :=
    (congrArg (fun t => (Ψ.equiv.functor.map t).app a b x)
      (show F.map (r • f + g) = r • F.map f + F.map g by rw [F.map_add, F.map_smul])).trans
        (Ψ.map_add_smul (F.map f) (F.map g) r a b x)
  fusion_natural f g a b c x y := map_natural Ψ F f g a b c x y
  fusion_assoc X Y Z a b c d x y z := map_assoc Ψ F X Y Z a b c d x y z
  unit_fusion X a b c x y := map_unit Ψ F X a b c x y
  fusion_unit X a b c x y := map_unit_right Ψ F X a b c x y

end PullBack

section Bulk

attribute [local instance] twoSidedLeftAction

open StringNet Functor.LaxMonoidal

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsMultifusion k C]
  {D D' : Type*} [Category D] [MonoidalCategory D] [BraidedCategory D]
  [Category D'] [Preadditive D'] [Linear k D'] [MonoidalCategory D'] [BraidedCategory D']

/-- The exchange of two excitations pulled back along a braided functor. -/
theorem map_exchange (Ψ : BulkFusionEquivalence (k := k) (C := C) D') (F : D ⥤ D') [F.Braided]
    (X Y : D) {p u q v : C} (e : (Ψ.fusionEquivalence.equiv.functor.obj (F.obj X)).obj p u)
    (e' : (Ψ.fusionEquivalence.equiv.functor.obj (F.obj Y)).obj q v) :
    (Ψ.fusionEquivalence.equiv.functor.map (F.map (β_ X Y).hom)).app (p ⊗ q) (u ⊗ v)
        ((Ψ.fusionEquivalence.equiv.functor.map (μ F X Y)).app (p ⊗ q) (u ⊗ v)
          ((Ψ.fusionEquivalence.fusion _ _).pairing (p ⊗ q) (p ⊗ v) (u ⊗ v)
            (stripRight _ v p u e) (stripLeft _ p q v e'))) =
      (Ψ.fusionEquivalence.equiv.functor.map (μ F Y X)).app (p ⊗ q) (u ⊗ v)
        ((Ψ.fusionEquivalence.fusion _ _).pairing (p ⊗ q) (u ⊗ q) (u ⊗ v)
          (stripLeft _ u q v e') (stripRight _ q p u e)) := by
  rw [← Ψ.map_braiding, ← comp_app, ← comp_app, ← Functor.map_comp, ← Functor.map_comp,
    Functor.LaxBraided.braided]

variable [IsAlgClosed k] [Preadditive D] [Linear k D]

/-- The comparison carries one braiding to the other. -/
theorem comparison_braided (Φ : BulkFusionEquivalence (k := k) (C := C) D)
    (Ψ : BulkFusionEquivalence (k := k) (C := C) D') (X Y : D) :
    (muIso Φ.fusionEquivalence Ψ.fusionEquivalence X Y).hom ≫
        (comparison Φ.fusionEquivalence Ψ.fusionEquivalence).map (β_ X Y).hom =
      (β_ _ _).hom ≫ (muIso Φ.fusionEquivalence Ψ.fusionEquivalence Y X).hom := by
  obtain ⟨_⟩ := IsMultitensor.rigid k (C := C)
  refine eq_of_app _ _ (BulkFusion.hom_ext_of_exchange (Ψ.fusionEquivalence.fusion _ _)
    fun p u q v e e' => ?_)
  simp only [Functor.map_comp, comp_app, comparisonIso_app, muIso_pairing,
    BulkFusion.stripRight_app, BulkFusion.stripLeft_app, BulkFusionEquivalence.map_braiding]

/-- **Equivalences onto the bulk excitations are braided monoidal equivalences**: when the bulk
excitations are described by `D'`, they are described by `D` exactly when `D` and `D'` are braided
equivalent. -/
theorem nonempty_bulkFusionEquivalence_iff (Ψ : BulkFusionEquivalence (k := k) (C := C) D') :
    Nonempty (BulkFusionEquivalence (k := k) (C := C) D) ↔ IsBraidedEquivalent k D D' := by
  constructor
  · rintro ⟨Φ⟩
    let F := comparison Φ.fusionEquivalence Ψ.fusionEquivalence
    let _ : F.Monoidal := (comparisonCore Φ.fusionEquivalence Ψ.fusionEquivalence).toMonoidal
    have hF {X Y : D} (f g : X ⟶ Y) (r : k) : F.map (r • f + g) = r • F.map f + F.map g :=
      comparison_add_smul _ _ f g r
    have : F.IsEquivalence := inferInstanceAs (_ ⋙ _).IsEquivalence
    exact ⟨F, { braided := comparison_braided Φ Ψ },
      ⟨⟨fun {X Y f g} => by simpa using hF f g 1⟩, ⟨fun {X Y} f r => by simpa using hF f 0 r⟩,
        inferInstance, inferInstance, inferInstance⟩, this⟩
  · rintro ⟨F, _, ⟨_, _, -⟩, _⟩
    exact ⟨⟨pullBack Ψ.fusionEquivalence F, fun X Y {p u q v} e e' => map_exchange Ψ F X Y e e'⟩⟩

/-- The braided categories that describe the bulk excitations are those that are braided equivalent
to the Drinfeld centre. -/
theorem nonempty_iff_isBraidedEquivalent_drinfeldCenter :
    Nonempty (@BulkFusionEquivalence k _ C _ _ _ _ _ _ _ D _ _ _ _ _) ↔
      IsBraidedEquivalent k D (DrinfeldCenter C) :=
  nonempty_bulkFusionEquivalence_iff (BulkFusion.nonempty_bulkFusionEquivalence k C).some

end Bulk

end Checks.BulkFusion
