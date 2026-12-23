/-
The dimension of a space of a theory of extended bordisms as the number of a closed bordism.
-/
import Canon.Bordism.Bend
import Canon.Bordism.SumDiffeomorph
import Canon.Lemmas.Bordism.Dual
import Canon.Lemmas.Bordism.ExtendedThreeManifold
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.Trace

/-!
# Dimensions from closed bordisms

Two theories of extended bordisms over a field that take the same number on every closed bordism
have spaces of the same dimension, as the dimension of the space of a surface is the number of
two bent cylinders glued.  The theories are given by the laws this needs.

## Main definitions

* `FieldTheoryResults.Orbifold.IsPlainTheory`: the laws.

## Main results

* `FieldTheoryResults.Orbifold.exists_rank_eq_number`: dimension as a number.
* `FieldTheoryResults.Orbifold.finrank_eq_of_closed_values`: the comparison of dimensions.
-/

open scoped Manifold ContDiff TensorProduct
open CategoryTheory MonoidalCategory BordismB BordismB.ClosedOrientedManifold

noncomputable section

universe v

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k]

/-- The laws of a symmetric monoidal theory of extended bordisms that the duality of a surface
with its reverse needs. -/
structure IsPlainTheory (obj : ExtendedSurface → ModuleCat.{v} k)
    (map : ∀ {S T : ExtendedSurface}, ExtendedBordismB S T → (obj S ⟶ obj T))
    (μ : ∀ S T : ExtendedSurface, obj S ⊗ obj T ≅ obj (S.sum T))
    (unit : 𝟙_ (ModuleCat.{v} k) ≅ obj ExtendedSurface.empty) : Prop where
  /-- Bordisms of one class and one weight have one map. -/
  map_class : ∀ {S T : ExtendedSurface} (W W' : ExtendedBordismB S T),
    Hom.mk W.toBordismB = Hom.mk W'.toBordismB → W.weight = W'.weight → map W = map W'
  /-- Gluing goes to composition. -/
  map_gluing : ∀ {S T U : ExtendedSurface} (W₁ : ExtendedBordismB S T)
    (W₂ : ExtendedBordismB T U) (X : ExtendedBordismB S U)
    (j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier)
    (j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier),
    W₁.IsGluing W₂ X j₁ j₂ → map X = map W₁ ≫ map W₂
  /-- Cylinders of weight zero go to identities. -/
  map_cylinder : ∀ S : ExtendedSurface,
    map (⟨cylinder S.surface, 0⟩ : ExtendedBordismB S S) = 𝟙 (obj S)
  /-- Disjoint unions go to tensor products. -/
  map_sum : ∀ {S S' T T' : ExtendedSurface} (W : ExtendedBordismB S T)
    (W' : ExtendedBordismB S' T'),
    (μ S S').hom ≫ map (W.sum W') = (map W ⊗ₘ map W') ≫ (μ T T').hom
  /-- The associators agree. -/
  map_associator : ∀ S T U : ExtendedSurface,
    ((μ S T).hom ▷ obj U) ≫ (μ (S.sum T) U).hom ≫
        map (ExtendedBordismB.mappingCylinder (S := (S.sum T).sum U) (S' := S.sum (T.sum U))
          (sumAssoc S.surface T.surface U.surface)
          (preserves_sumAssoc S.surface T.surface U.surface)) =
      (α_ (obj S) (obj T) (obj U)).hom ≫ (obj S ◁ (μ T U).hom) ≫ (μ S (T.sum U)).hom
  /-- The left unitors agree. -/
  map_leftUnitor : ∀ S : ExtendedSurface,
    (λ_ (obj S)).hom = (unit.hom ▷ obj S) ≫ (μ ExtendedSurface.empty S).hom ≫
      map (ExtendedBordismB.mappingCylinder (S := ExtendedSurface.empty.sum S) (S' := S)
        (emptySum S.surface) (preserves_emptySum S.surface))
  /-- The right unitors agree. -/
  map_rightUnitor : ∀ S : ExtendedSurface,
    (ρ_ (obj S)).hom = (obj S ◁ unit.hom) ≫ (μ S ExtendedSurface.empty).hom ≫
      map (ExtendedBordismB.mappingCylinder (S := S.sum ExtendedSurface.empty) (S' := S)
        (sumEmpty S.surface) (preserves_sumEmpty S.surface))
  /-- The symmetries agree. -/
  map_braiding : ∀ S T : ExtendedSurface,
    (μ S T).hom ≫ map (ExtendedBordismB.mappingCylinder (S := S.sum T) (S' := T.sum S)
        (sumComm S.surface T.surface) (preserves_sumComm S.surface T.surface)) =
      (β_ (obj S) (obj T)).hom ≫ (μ T S).hom

/-- The Maslov correction of two composable bordisms between extended surfaces. -/
def weightShift {S T U : ExtendedSurface} (A : BordismB S.surface T.surface)
    (B : BordismB T.surface U.surface) : ℤ :=
  T.isLagrangian.choose.maslovIndexB (A.pushLagrangian S.lagrangian) T.lagrangian
    (B.pullLagrangian U.lagrangian)

/-- The mapping cylinder of a diffeomorphism has its class. -/
theorem mk_mappingCylinder {S T : ExtendedSurface}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : S.surface.orientation.Preserves T.surface.orientation f) :
    Hom.mk (ExtendedBordismB.mappingCylinder f hf).toBordismB = Hom.ofDiffeo f hf :=
  (Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder f hf)).symm

/-- A surface with the opposite orientation and the same subspace. -/
abbrev oppositeSurface (S : ExtendedSurface) : ExtendedSurface :=
  ⟨S.surface.reverse, S.lagrangian, S.isLagrangian.reverse⟩

/-- The bent cylinder out of the empty surface. -/
abbrev bentCup (S : ExtendedSurface) :
    ExtendedBordismB ExtendedSurface.empty (S.sum (oppositeSurface S)) :=
  ⟨(cylinder S.surface).bendIn, 0⟩

/-- The bent cylinder into the empty surface. -/
abbrev bentCap (S : ExtendedSurface) :
    ExtendedBordismB ((oppositeSurface S).sum S) ExtendedSurface.empty :=
  ⟨(cylinder S.surface).bendOut, 0⟩

variable {obj : ExtendedSurface → ModuleCat.{v} k}
  {map : ∀ {S T : ExtendedSurface}, ExtendedBordismB S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : ExtendedSurface, obj S ⊗ obj T ≅ obj (S.sum T)}
  {unit : 𝟙_ (ModuleCat.{v} k) ≅ obj ExtendedSurface.empty}

namespace IsPlainTheory

variable (H : IsPlainTheory obj map μ unit) {S T U : ExtendedSurface}

include H

/-- An extended bordism in the class of a composite acts as the composite, its weight being
corrected by the shift. -/
theorem map_of_comp (A : ExtendedBordismB S T) (B : ExtendedBordismB T U)
    (X : ExtendedBordismB S U)
    (h : Hom.mk X.toBordismB = (Hom.mk A.toBordismB).comp (Hom.mk B.toBordismB))
    (hw : X.weight = A.weight + B.weight - weightShift A.toBordismB B.toBordismB) :
    map X = map A ≫ map B := by
  obtain ⟨Y, j₁, j₂, hY⟩ := exists_isGluing A.toBordismB B.toBordismB
  refine (H.map_class X ⟨Y, X.weight⟩ (h.trans (Hom.mk_comp_mk_eq_of_isGluing hY)) rfl).trans ?_
  exact H.map_gluing A B ⟨Y, X.weight⟩ j₁ j₂
    ⟨hY, T.isLagrangian.choose, T.isLagrangian.choose_spec.1, hw⟩

/-- Cylinders of suitable weights are inverse to each other. -/
theorem cylinder_inverse (n : ℤ) :
    map (⟨cylinder S.surface, weightShift (S := S) (T := S) (U := S) (cylinder S.surface)
        (cylinder S.surface) - n⟩ : ExtendedBordismB S S) ≫
      map (⟨cylinder S.surface, n⟩ : ExtendedBordismB S S) = 𝟙 (obj S) := by
  rw [← H.map_of_comp _ _ (⟨cylinder S.surface, 0⟩ : ExtendedBordismB S S) (Hom.id_comp _).symm
    (by simp), H.map_cylinder]

/-- An extended bordism in the class of a mapping cylinder acts as it, followed by a cylinder. -/
theorem map_cylinder_comp {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : S.surface.orientation.Preserves T.surface.orientation f) (W : ExtendedBordismB S T)
    (h : Hom.mk W.toBordismB = Hom.ofDiffeo f hf) :
    map W = map (ExtendedBordismB.mappingCylinder f hf) ≫
      map (⟨cylinder T.surface, W.weight + weightShift
        (ExtendedBordismB.mappingCylinder f hf).toBordismB (U := T) (cylinder T.surface)⟩ :
          ExtendedBordismB T T) := by
  refine H.map_of_comp _ _ W ?_ ?_
  · rw [h, mk_mappingCylinder hf]
    exact (Hom.comp_id _).symm
  · show W.weight = (ExtendedBordismB.mappingCylinder f hf).weight + _ - _
    simp [ExtendedBordismB.mappingCylinder]

end IsPlainTheory

/-- The snake of the two bent cylinders acts as a cylinder of some weight. -/
theorem exists_snake (k : Type v) [Field k] (S : ExtendedSurface) : ∃ n : ℤ,
    ∀ {obj : ExtendedSurface → ModuleCat.{v} k}
      {map : ∀ {S T : ExtendedSurface}, ExtendedBordismB S T → (obj S ⟶ obj T)}
      {μ : ∀ S T : ExtendedSurface, obj S ⊗ obj T ≅ obj (S.sum T)}
      {unit : 𝟙_ (ModuleCat.{v} k) ≅ obj ExtendedSurface.empty},
      IsPlainTheory obj map μ unit →
    (λ_ (obj S)).inv ≫
        ((unit.hom ≫ map (bentCup S) ≫ (μ S (oppositeSurface S)).inv) ▷ obj S) ≫
        (α_ (obj S) (obj (oppositeSurface S)) (obj S)).hom ≫
        (obj S ◁ ((μ (oppositeSurface S) S).hom ≫ map (bentCap S) ≫ unit.inv)) ≫
        (ρ_ (obj S)).hom =
      map (⟨cylinder S.surface, n⟩ : ExtendedBordismB S S) := by
  set cyl : ExtendedBordismB S S := ⟨cylinder S.surface, 0⟩
  set α := ExtendedBordismB.mappingCylinder (S := (S.sum (oppositeSurface S)).sum S)
    (S' := S.sum ((oppositeSurface S).sum S)) (sumAssoc S.surface S.surface.reverse S.surface)
    (preserves_sumAssoc S.surface S.surface.reverse S.surface)
  set ρ := ExtendedBordismB.mappingCylinder (S := S.sum ExtendedSurface.empty) (S' := S)
    (sumEmpty S.surface) (preserves_sumEmpty S.surface)
  obtain ⟨X₁, j₁, j₂, h₁⟩ := exists_isGluing α.toBordismB (cyl.sum (bentCap S)).toBordismB
  let Y₁ : ExtendedBordismB _ _ := ⟨X₁, α.weight + (cyl.sum (bentCap S)).weight -
    weightShift α.toBordismB (cyl.sum (bentCap S)).toBordismB⟩
  obtain ⟨X₂, j₃, j₄, h₂⟩ := exists_isGluing ((bentCup S).sum cyl).toBordismB X₁
  let Y₂ : ExtendedBordismB _ _ := ⟨X₂, ((bentCup S).sum cyl).weight + Y₁.weight -
    weightShift ((bentCup S).sum cyl).toBordismB X₁⟩
  obtain ⟨X₃, j₅, j₆, h₃⟩ := exists_isGluing X₂ ρ.toBordismB
  let Y₃ : ExtendedBordismB _ _ := ⟨X₃, Y₂.weight + ρ.weight - weightShift X₂ ρ.toBordismB⟩
  refine ⟨Y₃.weight + weightShift (ExtendedBordismB.mappingCylinder
    (S := ExtendedSurface.empty.sum S) (S' := S) (emptySum S.surface)
    (preserves_emptySum S.surface)).toBordismB (U := S) (cylinder S.surface),
    fun {obj map μ unit} H => ?_⟩
  have e₁ : map Y₁ = map α ≫ map (cyl.sum (bentCap S)) :=
    H.map_of_comp _ _ Y₁ (Hom.mk_comp_mk_eq_of_isGluing h₁).symm rfl
  have e₂ : map Y₂ = map ((bentCup S).sum cyl) ≫ map Y₁ :=
    H.map_of_comp _ _ Y₂ (Hom.mk_comp_mk_eq_of_isGluing h₂).symm rfl
  have e₃ : map Y₃ = map Y₂ ≫ map ρ :=
    H.map_of_comp _ _ Y₃ (Hom.mk_comp_mk_eq_of_isGluing h₃).symm rfl
  have hcl : Hom.mk Y₃.toBordismB =
      Hom.ofDiffeo (emptySum S.surface) (preserves_emptySum S.surface) := by
    show Hom.mk X₃ = _
    have eα : Hom.mk α.toBordismB = Hom.ofDiffeo
        (sumAssoc S.surface S.surface.reverse S.surface)
        (preserves_sumAssoc S.surface S.surface.reverse S.surface) := mk_mappingCylinder _
    have eρ : Hom.mk ρ.toBordismB = Hom.ofDiffeo (sumEmpty S.surface)
        (preserves_sumEmpty S.surface) := mk_mappingCylinder _
    rw [← Hom.mk_comp_mk_eq_of_isGluing h₃, ← Hom.mk_comp_mk_eq_of_isGluing h₂,
      ← Hom.mk_comp_mk_eq_of_isGluing h₁, eα, eρ]
    refine (congrArg (fun φ => Hom.comp φ _) (Hom.zigzag S.surface)).trans ?_
    rw [Hom.comp_assoc]
    refine Eq.trans (congrArg _ ?_) (Hom.comp_id _)
    exact (isoOfDiffeo (sumEmpty S.surface) (preserves_sumEmpty S.surface)).inv_hom_id
  have hn := H.map_cylinder_comp _ Y₃ hcl
  rw [← cancel_epi (λ_ (obj S)).hom, Iso.hom_inv_id_assoc]
  conv_rhs => rw [H.map_leftUnitor, Category.assoc, Category.assoc, ← hn, e₃, e₂, e₁]
  have hcyl : map cyl = 𝟙 (obj S) := H.map_cylinder S
  simp only [Category.assoc]
  rw [← Category.assoc ((μ ExtendedSurface.empty S).hom), H.map_sum, hcyl, tensorHom_id]
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  congr 2
  have hA : ((μ S (oppositeSurface S)).hom ▷ obj S) ≫
      (μ (S.sum (oppositeSurface S)) S).hom ≫ map α = (α_ _ _ _).hom ≫
        (obj S ◁ (μ (oppositeSurface S) S).hom) ≫ (μ S ((oppositeSurface S).sum S)).hom :=
    H.map_associator S (oppositeSurface S) S
  rw [← cancel_epi ((μ S (oppositeSurface S)).hom ▷ obj S), hom_inv_whiskerRight_assoc]
  rw [← Category.assoc ((μ (S.sum (oppositeSurface S)) S).hom),
    ← Category.assoc ((μ S (oppositeSurface S)).hom ▷ obj S), hA]
  simp only [Category.assoc]
  congr 2
  rw [← Category.assoc ((μ S ((oppositeSurface S).sum S)).hom), H.map_sum, hcyl, id_tensorHom,
    Category.assoc]
  congr 1
  rw [← cancel_epi (obj S ◁ unit.hom)]
  simp only [whiskerLeft_hom_inv_assoc]
  exact H.map_rightUnitor S

/-- Four composable extended bordisms have a composite, the same for all theories. -/
theorem exists_closed_composite {A B C D E : ExtendedSurface} (W₁ : ExtendedBordismB A B)
    (W₂ : ExtendedBordismB B C) (W₃ : ExtendedBordismB C D) (W₄ : ExtendedBordismB D E) :
    ∃ X : ExtendedBordismB A E, ∀ {obj : ExtendedSurface → ModuleCat.{v} k}
      {map : ∀ {S T : ExtendedSurface}, ExtendedBordismB S T → (obj S ⟶ obj T)}
      {μ : ∀ S T : ExtendedSurface, obj S ⊗ obj T ≅ obj (S.sum T)}
      {unit : 𝟙_ (ModuleCat.{v} k) ≅ obj ExtendedSurface.empty},
      IsPlainTheory obj map μ unit →
      map X = map W₁ ≫ map W₂ ≫ map W₃ ≫ map W₄ := by
  obtain ⟨X₃, j₁, j₂, h₃⟩ := exists_isGluing W₃.toBordismB W₄.toBordismB
  let Y₃ : ExtendedBordismB C E :=
    ⟨X₃, W₃.weight + W₄.weight - weightShift W₃.toBordismB W₄.toBordismB⟩
  obtain ⟨X₂, j₃, j₄, h₂⟩ := exists_isGluing W₂.toBordismB X₃
  let Y₂ : ExtendedBordismB B E :=
    ⟨X₂, W₂.weight + Y₃.weight - weightShift W₂.toBordismB X₃⟩
  obtain ⟨X₁, j₅, j₆, h₁⟩ := exists_isGluing W₁.toBordismB X₂
  refine ⟨⟨X₁, W₁.weight + Y₂.weight - weightShift W₁.toBordismB X₂⟩, fun {_ map _ _} H => ?_⟩
  rw [H.map_of_comp W₁ Y₂ _ (Hom.mk_comp_mk_eq_of_isGluing h₁).symm rfl,
    H.map_of_comp W₂ Y₃ Y₂ (Hom.mk_comp_mk_eq_of_isGluing h₂).symm rfl,
    H.map_of_comp W₃ W₄ Y₃ (Hom.mk_comp_mk_eq_of_isGluing h₃).symm rfl]

/-- **The dimension of a space is a number of a closed bordism**, the same bordism for all
theories with the same corrections of weights. -/
theorem exists_rank_eq_number (k : Type v) [Field k] (S : ExtendedSurface) : ∃ m : ℤ,
    ∀ {obj : ExtendedSurface → ModuleCat.{v} k}
      {map : ∀ {S T : ExtendedSurface}, ExtendedBordismB S T → (obj S ⟶ obj T)}
      {μ : ∀ S T : ExtendedSurface, obj S ⊗ obj T ≅ obj (S.sum T)}
      {unit : 𝟙_ (ModuleCat.{v} k) ≅ obj ExtendedSurface.empty},
      IsPlainTheory obj map μ unit → Module.Finite k (obj S) ∧
      (unit.hom ≫ map (bentCup S) ≫
          map ((⟨cylinder S.surface, m⟩ : ExtendedBordismB S S).sum
            ⟨cylinder S.surface.reverse, 0⟩) ≫
          map (ExtendedBordismB.mappingCylinder (S := S.sum (oppositeSurface S))
            (S' := (oppositeSurface S).sum S) (sumComm S.surface S.surface.reverse)
            (preserves_sumComm S.surface S.surface.reverse)) ≫
          map (bentCap S) ≫ unit.inv).hom (1 : k) = (Module.finrank k (obj S) : k) := by
  classical
  obtain ⟨n, hn'⟩ := exists_snake k S
  refine ⟨weightShift (S := S) (T := S) (U := S) (cylinder S.surface) (cylinder S.surface) - n,
    fun {obj map μ unit} H => ?_⟩
  have hn := hn' H
  have hm := H.cylinder_inverse (S := S) n
  set m := weightShift (S := S) (T := S) (U := S) (cylinder S.surface) (cylinder S.surface) - n
  set g := map (⟨cylinder S.surface, m⟩ : ExtendedBordismB S S) with hg
  set c := unit.hom ≫ map (bentCup S) ≫ (μ S (oppositeSurface S)).inv with hc
  set e := (μ (oppositeSurface S) S).hom ≫ map (bentCap S) ≫ unit.inv with he
  obtain ⟨F, hF⟩ := TensorProduct.exists_finset (c.hom (1 : k))
  have hx : ∀ x : obj S, x = ∑ i ∈ F, e.hom (i.2 ⊗ₜ[k] g.hom x) • i.1 := by
    intro x
    have hid := congrArg (fun f => (ModuleCat.Hom.hom f) x) hm
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ← hn, ModuleCat.hom_id,
      LinearMap.id_apply] at hid
    refine hid.symm.trans ?_
    change (ρ_ (obj S)).hom.hom ((obj S ◁ e).hom ((α_ (obj S) (obj (oppositeSurface S))
      (obj S)).hom.hom ((c ▷ obj S).hom ((1 : k) ⊗ₜ[k] g.hom x)))) = _
    change (ρ_ (obj S)).hom.hom ((obj S ◁ e).hom ((α_ (obj S) (obj (oppositeSurface S))
      (obj S)).hom.hom (c.hom (1 : k) ⊗ₜ[k] g.hom x))) = _
    rw [hF, TensorProduct.sum_tmul, _root_.map_sum, _root_.map_sum, _root_.map_sum]
    rfl
  have hfin : Module.Finite k (obj S) :=
    ⟨F.image Prod.fst, eq_top_iff.2 fun x _ => by
      rw [hx x]
      exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_image_of_mem Prod.fst hi))⟩
  refine ⟨hfin, ?_⟩
  let φ (i : obj S × obj (oppositeSurface S)) : obj S →ₗ[k] k :=
    LinearMap.comp e.hom ((TensorProduct.mk k _ _ i.2).comp g.hom)
  have hid : LinearMap.id = ∑ i ∈ F, (φ i).smulRight i.1 := LinearMap.ext fun x => by
    rw [LinearMap.sum_apply]; exact hx x
  rw [← LinearMap.trace_id k (obj S), hid, _root_.map_sum]
  simp only [LinearMap.trace_smulRight]
  have hsum := H.map_sum (⟨cylinder S.surface, m⟩ : ExtendedBordismB S S)
    (⟨cylinder S.surface.reverse, 0⟩ : ExtendedBordismB (oppositeSurface S) (oppositeSurface S))
  have hbr := H.map_braiding S (oppositeSurface S)
  have hcyl : map (⟨cylinder S.surface.reverse, 0⟩ :
      ExtendedBordismB (oppositeSurface S) (oppositeSurface S)) = 𝟙 _ :=
    H.map_cylinder (oppositeSurface S)
  rw [← hg, hcyl] at hsum
  have hc' : unit.hom ≫ map (bentCup S) = c ≫ (μ S (oppositeSurface S)).hom := by
    simp [hc, Category.assoc]
  have key : c ≫ (g ⊗ₘ 𝟙 (obj (oppositeSurface S))) ≫ (β_ (obj S) (obj (oppositeSurface S))).hom ≫ e =
      unit.hom ≫ map (bentCup S) ≫
        map ((⟨cylinder S.surface, m⟩ : ExtendedBordismB S S).sum
          (⟨cylinder S.surface.reverse, 0⟩ :
            ExtendedBordismB (oppositeSurface S) (oppositeSurface S))) ≫
        map (ExtendedBordismB.mappingCylinder (S := S.sum (oppositeSurface S))
          (S' := (oppositeSurface S).sum S) (sumComm S.surface S.surface.reverse)
          (preserves_sumComm S.surface S.surface.reverse)) ≫ map (bentCap S) ≫ unit.inv := by
    rw [reassoc_of% hc', reassoc_of% hsum, reassoc_of% hbr, he]
  refine (congrArg (fun f => (ModuleCat.Hom.hom f) (1 : k)) key).symm.trans ?_
  change e.hom ((β_ (obj S) (obj (oppositeSurface S))).hom.hom
    ((g ⊗ₘ 𝟙 (obj (oppositeSurface S))).hom (c.hom (1 : k)))) = _
  rw [hF, _root_.map_sum, _root_.map_sum, _root_.map_sum]
  rfl

/-- **Equal numbers of closed bordisms give equal dimensions**, in characteristic zero. -/
theorem finrank_eq_of_closed_values [CharZero k] {obj' : ExtendedSurface → ModuleCat.{v} k}
    {map' : ∀ {S T : ExtendedSurface}, ExtendedBordismB S T → (obj' S ⟶ obj' T)}
    {μ' : ∀ S T : ExtendedSurface, obj' S ⊗ obj' T ≅ obj' (S.sum T)}
    {unit' : 𝟙_ (ModuleCat.{v} k) ≅ obj' ExtendedSurface.empty}
    (H : IsPlainTheory obj map μ unit) (H' : IsPlainTheory obj' map' μ' unit')
    (heq : ∀ X : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty,
      unit.hom ≫ map X ≫ unit.inv = unit'.hom ≫ map' X ≫ unit'.inv)
    (S : ExtendedSurface) :
    Module.Finite k (obj S) ∧ Module.finrank k (obj S) = Module.finrank k (obj' S) := by
  obtain ⟨m, hm⟩ := exists_rank_eq_number k S
  obtain ⟨hfin, h₁⟩ := hm H
  obtain ⟨-, h₂⟩ := hm H'
  refine ⟨hfin, Nat.cast_injective (R := k) ?_⟩
  rw [← h₁, ← h₂]
  obtain ⟨X, hX⟩ := exists_closed_composite (k := k) (bentCup S)
    ((⟨cylinder S.surface, m⟩ : ExtendedBordismB S S).sum
      (⟨cylinder S.surface.reverse, 0⟩ : ExtendedBordismB (oppositeSurface S) (oppositeSurface S)))
    (ExtendedBordismB.mappingCylinder (S := S.sum (oppositeSurface S))
      (S' := (oppositeSurface S).sum S) (sumComm S.surface S.surface.reverse)
      (preserves_sumComm S.surface S.surface.reverse)) (bentCap S)
  rw [← reassoc_of% (hX H), ← reassoc_of% (hX H'), heq]

end FieldTheoryResults.Orbifold

end
