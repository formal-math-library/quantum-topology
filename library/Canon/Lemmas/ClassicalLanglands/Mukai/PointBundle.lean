import Canon.ClassicalLanglands.AbelianVariety.Dual
import Canon.Lemmas.ClassicalLanglands.Mukai.Vanishing.AbelianVariety
import Canon.Lemmas.ClassicalLanglands.SquareRoot.FrameTensor

/-!
# The bundles of the points of the dual abelian variety

A rational point `y` of the dual abelian variety gives a line bundle `L` on `A`, the restriction
of the Poincaré bundle to `A × y`. It satisfies `m^* L ≅ L ⊠ L`, it is trivial only for `y = 0`
by the universal property, and for `y ≠ 0` it therefore has no cohomology.

## Main results

* `AlgebraicGeometry.isomorphic_of_iso_unit`: rigidified trivial bundles over the base are
  isomorphic.
* `AlgebraicGeometry.IsDualAbelianVariety.eq_one_of_pullback_iso_unit`
* `AlgebraicGeometry.forall_openCohomology_pointBundle_eq_zero`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj GrpObj TopologicalSpace
  Opposite

noncomputable section

namespace AlgebraicGeometry

open Scheme Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Scheme.Modules

variable {X Y Z : Scheme.{u}}

/-- The pullback of an automorphism of the structure sheaf, on the structure sheaf. -/
def pullbackUnitAut (f : X ⟶ Y)
    (θ : SheafOfModules.unit Y.ringCatSheaf ≅ (SheafOfModules.unit Y.ringCatSheaf : Y.Modules)) :
    SheafOfModules.unit X.ringCatSheaf ≅ (SheafOfModules.unit X.ringCatSheaf : X.Modules) :=
  (pullbackUnitIso f).symm ≪≫ (pullback f).mapIso θ ≪≫ pullbackUnitIso f

lemma pullback_map_comp_pullbackUnitIso (f : X ⟶ Y)
    (θ : SheafOfModules.unit Y.ringCatSheaf ≅ (SheafOfModules.unit Y.ringCatSheaf : Y.Modules)) :
    (pullback f).map θ.hom ≫ (pullbackUnitIso f).hom =
      (pullbackUnitIso f).hom ≫ (pullbackUnitAut f θ).hom :=
  (Iso.hom_inv_id_assoc (pullbackUnitIso f) _).symm

/-- Pulling automorphisms of the structure sheaf back is compatible with composition. -/
lemma pullbackUnitAut_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    (θ : SheafOfModules.unit Z.ringCatSheaf ≅ (SheafOfModules.unit Z.ringCatSheaf : Z.Modules)) :
    pullbackUnitAut f (pullbackUnitAut g θ) = pullbackUnitAut (f ≫ g) θ := by
  refine Iso.ext ((cancel_epi (pullbackUnitIso (f ≫ g)).hom).1 ?_)
  rw [← pullback_map_comp_pullbackUnitIso (f ≫ g) θ]
  refine (cancel_epi ((pullbackComp f g).hom.app _)).1 ?_
  rw [reassoc_of% pullbackComp_hom_app_unit f g, ← pullback_map_comp_pullbackUnitIso f,
    ← Functor.map_comp_assoc, ← pullback_map_comp_pullbackUnitIso g, Functor.map_comp_assoc,
    ← pullbackComp_hom_app_unit f g]
  exact (reassoc_of% (pullbackComp f g).hom.naturality θ.hom) _

/-- Pulling an automorphism of the structure sheaf back along the identity changes nothing. -/
lemma pullbackUnitAut_id
    (θ : SheafOfModules.unit X.ringCatSheaf ≅ (SheafOfModules.unit X.ringCatSheaf : X.Modules)) :
    pullbackUnitAut (𝟙 X) θ = θ := by
  refine Iso.ext ((cancel_epi (pullbackUnitIso (𝟙 X)).hom).1 ?_)
  rw [← pullback_map_comp_pullbackUnitIso, ← pullbackId_hom_app_unit]
  exact (pullbackId X).hom.naturality θ.hom

lemma pullbackUnitAut_congr {f g : X ⟶ Y} (e : f = g)
    (θ : SheafOfModules.unit Y.ringCatSheaf ≅ (SheafOfModules.unit Y.ringCatSheaf : Y.Modules)) :
    pullbackUnitAut f θ = pullbackUnitAut g θ := by
  subst e
  rfl

end Scheme.Modules

variable {B : Scheme.{u}} {X : Over B} {x : 𝟙_ (Over B) ⟶ X} {S : Over B}

/-- A rigidified bundle with trivial bundle is isomorphic to the trivially rigidified one. -/
theorem exists_iso_unit_map_rigidification (L : RigidifiedLineBundle x S)
    (e : L.bundle.1 ≅ SheafOfModules.unit (X ⊗ S).left.ringCatSheaf) :
    ∃ e' : L.bundle.1 ≅ SheafOfModules.unit (X ⊗ S).left.ringCatSheaf,
      (Scheme.Modules.pullback (sectionAlong x S).left).map e'.hom ≫
        (pullbackUnitIso (sectionAlong x S).left).hom = L.rigidification.hom := by
  let σ := (sectionAlong x S).left
  let ρ := (pullbackUnitIso σ).symm ≪≫ (Scheme.Modules.pullback σ).mapIso e.symm ≪≫ L.rigidification
  have hσ : σ ≫ (snd X S).left = 𝟙 S.left := by
    rw [← Over.comp_left, sectionAlong, lift_snd, Over.id_left]
  have hρ : pullbackUnitAut σ (pullbackUnitAut (snd X S).left ρ) = ρ := by
    rw [pullbackUnitAut_comp, pullbackUnitAut_congr hσ, pullbackUnitAut_id]
  refine ⟨e ≪≫ pullbackUnitAut (snd X S).left ρ, ?_⟩
  rw [Iso.trans_hom, Functor.map_comp_assoc, pullback_map_comp_pullbackUnitIso, hρ]
  simp [ρ, σ]

/-- Rigidified bundles whose bundles are trivial are isomorphic. -/
theorem isomorphic_of_iso_unit {L L' : RigidifiedLineBundle x S}
    (e : L.bundle.1 ≅ SheafOfModules.unit (X ⊗ S).left.ringCatSheaf)
    (e' : L'.bundle.1 ≅ SheafOfModules.unit (X ⊗ S).left.ringCatSheaf) : L.Isomorphic L' := by
  obtain ⟨f, hf⟩ := exists_iso_unit_map_rigidification L e
  obtain ⟨f', hf'⟩ := exists_iso_unit_map_rigidification L' e'
  refine ⟨f ≪≫ f'.symm, ?_⟩
  rw [Iso.trans_hom, Functor.map_comp, ← hf', ← hf]
  simp [← Functor.map_comp_assoc]

variable {k : Type u} [Field k] {A : Over (Spec (CommRingCat.of k))} [GrpObj A]
  [IsAbelianVariety A] {B : Over (Spec (CommRingCat.of k))} [GrpObj B]
  {P : RigidifiedLineBundle η[A] B}

/-- The restriction of a family over `B` to `A × y`. -/
def pointBundle (P : RigidifiedLineBundle η[A] B) (y : 𝟙_ _ ⟶ B) : A.left.Modules :=
  (Scheme.Modules.pullback (ρ_ A).inv.left).obj (P.pullback y).bundle.1

omit [IsAbelianVariety A] [GrpObj B] in
lemma isInvertible_pointBundle (y : 𝟙_ _ ⟶ B) : (pointBundle P y).IsInvertible :=
  (P.pullback y).bundle.2.pullback _

omit [IsAbelianVariety A] [GrpObj B] in
/-- The bundle of a point is trivial if and only if its rigidified bundle is. -/
lemma nonempty_pointBundle_iso_unit_iff (y : 𝟙_ _ ⟶ B) :
    Nonempty (pointBundle P y ≅ SheafOfModules.unit A.left.ringCatSheaf) ↔
      Nonempty ((P.pullback y).bundle.1 ≅
        SheafOfModules.unit (A ⊗ 𝟙_ _).left.ringCatSheaf) := by
  refine ⟨fun ⟨e⟩ ↦ ⟨?_⟩, fun ⟨e⟩ ↦
    ⟨(Scheme.Modules.pullback _).mapIso e ≪≫ pullbackUnitIso _⟩⟩
  have h : (ρ_ A).hom.left ≫ (ρ_ A).inv.left = 𝟙 _ := by
    rw [← Over.comp_left, Iso.hom_inv_id, Over.id_left]
  exact ((pullbackId _).app _).symm ≪≫ ((pullbackCongr h).app _).symm ≪≫
    ((pullbackComp (ρ_ A).hom.left (ρ_ A).inv.left).app _).symm ≪≫
      (Scheme.Modules.pullback (ρ_ A).hom.left).mapIso e ≪≫ pullbackUnitIso _

omit [IsAbelianVariety A] [GrpObj B] in
/-- The bundle of a rational point is carried to its exterior square by the multiplication. -/
theorem nonempty_pullback_mul_pointBundle_iso (hP : HasPicZeroFibres P.bundle.1)
    (y : 𝟙_ _ ⟶ B) :
    Nonempty ((Scheme.Modules.pullback (μ[A]).left).obj (pointBundle P y) ≅
      exteriorTensor (fst A A).left (snd A A).left (pointBundle P y) (pointBundle P y)) := by
  let L := (P.pullback y).bundle.1
  have hL : L.IsInvertible := (P.pullback y).bundle.2
  obtain ⟨-, ⟨φ⟩⟩ : IsPicZero A L := hP k (𝟙 _) y
  let j := (ρ_ (A ⊗ A)).inv
  have hj {f : A ⊗ A ⟶ A} : j ≫ f ▷ 𝟙_ _ = f ≫ (ρ_ A).inv :=
    (MonoidalCategory.rightUnitor_inv_naturality f).symm
  let e (f : A ⊗ A ⟶ A) : (Scheme.Modules.pullback j.left).obj
      ((Scheme.Modules.pullback (f ▷ 𝟙_ _).left).obj L) ≅
        (Scheme.Modules.pullback f.left).obj (pointBundle P y) :=
    (pullbackComp _ _).app L ≪≫
      (pullbackCongr (by rw [← Over.comp_left, hj, Over.comp_left])).app L ≪≫
      ((pullbackComp _ _).app L).symm
  have := IsVectorBundle.isIso_tensorPullback j.left
    (hL.pullback (fst A A ▷ 𝟙_ _).left).isVectorBundle
    (hL.pullback (snd A A ▷ 𝟙_ _).left).isVectorBundle
  exact ⟨(e μ).symm ≪≫ (Scheme.Modules.pullback j.left).mapIso φ ≪≫
    asIso (tensorPullback j.left _ _) ≪≫ tensorMapIso (e (fst A A)) (e (snd A A))⟩

omit [GrpObj B] in
/-- A non-trivial bundle of a rational point of a family with fibres in `Pic⁰` has no
cohomology. -/
theorem forall_openCohomology_pointBundle_eq_zero [IsIntegral A.left]
    (hP : HasPicZeroFibres P.bundle.1) {y : 𝟙_ _ ⟶ B}
    (hy : ¬ Nonempty (pointBundle P y ≅ SheafOfModules.unit A.left.ringCatSheaf))
    (n : ℕ) (α : openCohomology (⊤ : A.left.Opens) (pointBundle P y) n) : α = 0 := by
  obtain ⟨φ⟩ := nonempty_pullback_mul_pointBundle_iso hP y
  exact forall_openCohomology_eq_zero_of_not_trivial (isInvertible_pointBundle y) φ hy n α

omit [IsAbelianVariety A] [GrpObj B] in
/-- The structure sheaf is a family with fibres in `Pic⁰`. -/
lemma hasPicZeroFibres_unit (T : Over (Spec (CommRingCat.of k))) :
    HasPicZeroFibres (SheafOfModules.unit (A ⊗ T).left.ringCatSheaf : (A ⊗ T).left.Modules) :=
  fun _ _ _ _ ↦ IsPicZero.of_iso
    ⟨isInvertible_unit _, ⟨pullbackUnitIso _ ≪≫ (tensorUnitIso _).symm ≪≫
      (tensorMapIso (pullbackUnitIso _) (pullbackUnitIso _)).symm⟩⟩
    (pullbackUnitIso _).symm

namespace IsDualAbelianVariety

variable (hP : IsDualAbelianVariety A B P)

include hP in
/-- Only the constant morphism to the origin pulls the Poincaré bundle back to a trivial one. -/
theorem eq_one_of_pullback_iso_unit (hT : P.IsTensorLaw) {T : Over (Spec (CommRingCat.of k))}
    {f : T ⟶ B}
    (h : Nonempty ((P.pullback f).bundle.1 ≅ SheafOfModules.unit (A ⊗ T).left.ringCatSheaf)) :
    f = 1 := by
  obtain ⟨e⟩ := h
  obtain ⟨e'⟩ := hT _ f f
  obtain ⟨f', -, huniq⟩ := hP.universal _ (P.pullback f) (hP.hasPicZeroFibres.pullback f)
  have h₁ := huniq (f * f) (isomorphic_of_iso_unit
    (e' ≪≫ tensorMapIso e e ≪≫ tensorUnitIso _) e)
  have h₂ := huniq f (RigidifiedLineBundle.Isomorphic.refl _)
  exact mul_eq_left.1 (h₁.trans h₂.symm)

include hP in
/-- The origin pulls the Poincaré bundle back to a trivial one. -/
theorem nonempty_pullback_one_iso_unit (hT : P.IsTensorLaw)
    (T : Over (Spec (CommRingCat.of k))) :
    Nonempty ((P.pullback (1 : T ⟶ B)).bundle.1 ≅
      SheafOfModules.unit (A ⊗ T).left.ringCatSheaf) := by
  let O : RigidifiedLineBundle η[A] T :=
    ⟨⟨_, Scheme.Modules.isInvertible_unit _⟩, pullbackUnitIso _⟩
  obtain ⟨f, hf, -⟩ := hP.universal T O (hasPicZeroFibres_unit T)
  obtain ⟨e, -⟩ := hf
  exact hP.eq_one_of_pullback_iso_unit hT ⟨e⟩ ▸ ⟨e⟩

include hP in
/-- Only the origin has a trivial bundle. -/
theorem eq_one_of_iso_unit (hT : P.IsTensorLaw) {y : 𝟙_ _ ⟶ B}
    (h : Nonempty (pointBundle P y ≅ SheafOfModules.unit A.left.ringCatSheaf)) : y = 1 :=
  hP.eq_one_of_pullback_iso_unit hT ((nonempty_pointBundle_iso_unit_iff y).1 h)

end IsDualAbelianVariety

end AlgebraicGeometry
