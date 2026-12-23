/-
Spanning vectors separate points in a theory of extended bordisms.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Duality.Rank

/-!
# Separation from spanning

In a theory of extended bordisms the bent cylinders make the space of the reversed surface dual
to that of the surface.  So a vector vanishes as soon as all bordisms to the empty surface give
zero on its products with a family of vectors whose images under bordisms span every space.

## Main results

* `FieldTheoryResults.Orbifold.IsPlainTheory.eq_zero_of_pairings`: the pairings separate points.
* `FieldTheoryResults.Orbifold.IsPlainTheory.eq_zero_of_span`: so do those with a spanning family.
-/

open scoped Manifold ContDiff TensorProduct
open CategoryTheory MonoidalCategory BordismB BordismB.ClosedOrientedManifold

noncomputable section

universe v w

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] {obj : ExtendedSurface → ModuleCat.{v} k}
  {map : ∀ {S T : ExtendedSurface}, ExtendedBordismB S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : ExtendedSurface, obj S ⊗ obj T ≅ obj (S.sum T)}
  {unit : 𝟙_ (ModuleCat.{v} k) ≅ obj ExtendedSurface.empty}

namespace IsPlainTheory

variable (H : IsPlainTheory obj map μ unit) {S : ExtendedSurface}

include H

/-- A vector killed by all pairings with vectors of other surfaces is zero. -/
theorem eq_zero_of_pairings (a : obj S)
    (h : ∀ (T : ExtendedSurface) (x : obj T)
      (W : ExtendedBordismB (S.sum T) ExtendedSurface.empty),
      unit.inv.hom ((map W).hom ((μ S T).hom.hom (a ⊗ₜ[k] x))) = 0) : a = 0 := by
  classical
  obtain ⟨n, hn⟩ := exists_snake k S
  let T := oppositeSurface S
  let m := weightShift (S := S) (T := S) (U := S) (cylinder S.surface) (cylinder S.surface) - n
  let g := map (⟨cylinder S.surface, m⟩ : ExtendedBordismB S S)
  let c := unit.hom ≫ map (bentCup S) ≫ (μ S T).inv
  obtain ⟨F, hF⟩ := TensorProduct.exists_finset (c.hom (1 : k))
  have hid := congrArg (fun f => (ModuleCat.Hom.hom f) a) (H.cylinder_inverse (S := S) n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ← hn H, ModuleCat.hom_id,
    LinearMap.id_apply] at hid
  -- the cylinder, the symmetry and the cap compose to one bordism
  let σ := ExtendedBordismB.mappingCylinder (S := S.sum T) (S' := T.sum S)
    (sumComm S.surface S.surface.reverse) (preserves_sumComm S.surface S.surface.reverse)
  let cyl : ExtendedBordismB T T := ⟨cylinder S.surface.reverse, 0⟩
  let pre := (⟨cylinder S.surface, m⟩ : ExtendedBordismB S S).sum cyl
  obtain ⟨X₁, i₁, i₂, h₁⟩ := exists_isGluing σ.toBordismB (bentCap S).toBordismB
  let Y₁ : ExtendedBordismB (S.sum T) ExtendedSurface.empty :=
    ⟨X₁, σ.weight + (bentCap S).weight - weightShift σ.toBordismB (bentCap S).toBordismB⟩
  obtain ⟨X₂, i₃, i₄, h₂⟩ := exists_isGluing pre.toBordismB X₁
  let Y₂ : ExtendedBordismB (S.sum T) ExtendedSurface.empty :=
    ⟨X₂, pre.weight + Y₁.weight - weightShift pre.toBordismB X₁⟩
  have hY : map Y₂ = map pre ≫ map σ ≫ map (bentCap S) := by
    rw [H.map_of_comp pre Y₁ Y₂ (Hom.mk_comp_mk_eq_of_isGluing h₂).symm rfl,
      H.map_of_comp σ (bentCap S) Y₁ (Hom.mk_comp_mk_eq_of_isGluing h₁).symm rfl]
  have key : (μ S T).hom ≫ map Y₂ =
      (g ⊗ₘ 𝟙 (obj T)) ≫ (β_ (obj S) (obj T)).hom ≫ (μ T S).hom ≫ map (bentCap S) := by
    have hc : map cyl = 𝟙 (obj T) := H.map_cylinder T
    have hbr : (μ S T).hom ≫ map σ = (β_ (obj S) (obj T)).hom ≫ (μ T S).hom :=
      H.map_braiding S T
    rw [hY, ← Category.assoc, H.map_sum, hc, Category.assoc, ← Category.assoc ((μ S T).hom),
      hbr, Category.assoc]
  refine hid.symm.trans ?_
  change (ρ_ (obj S)).hom.hom ((obj S ◁ ((μ T S).hom ≫ map (bentCap S) ≫ unit.inv)).hom
    ((α_ (obj S) (obj T) (obj S)).hom.hom (c.hom (1 : k) ⊗ₜ[k] g.hom a))) = 0
  rw [hF, TensorProduct.sum_tmul, _root_.map_sum, _root_.map_sum, _root_.map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  change unit.inv.hom ((map (bentCap S)).hom ((μ T S).hom.hom (i.2 ⊗ₜ[k] g.hom a))) • i.1 = 0
  have e : (map Y₂).hom ((μ S T).hom.hom (a ⊗ₜ[k] i.2)) =
      (map (bentCap S)).hom ((μ T S).hom.hom (i.2 ⊗ₜ[k] g.hom a)) :=
    congrArg (fun f => ModuleCat.Hom.hom f (a ⊗ₜ[k] i.2)) key
  rw [← e, h T i.2 Y₂, zero_smul]

/-- A vector killed by all pairings with a family whose images span is zero. -/
theorem eq_zero_of_span {I : Type w} (A : I → ExtendedSurface) (v : ∀ i, obj (A i))
    (hspan : ∀ T, Submodule.span k (Set.range fun q : Σ i, ExtendedBordismB (A i) T =>
      (map q.2).hom (v q.1)) = ⊤)
    (a : obj S)
    (h : ∀ (i : I) (W : ExtendedBordismB (S.sum (A i)) ExtendedSurface.empty),
      unit.inv.hom ((map W).hom ((μ S (A i)).hom.hom (a ⊗ₜ[k] v i))) = 0) : a = 0 := by
  refine H.eq_zero_of_pairings a fun T x W => ?_
  let L : obj T →ₗ[k] k :=
    unit.inv.hom ∘ₗ (map W).hom ∘ₗ (μ S T).hom.hom ∘ₗ TensorProduct.mk k _ _ a
  have hL : ∀ q : Σ i, ExtendedBordismB (A i) T, L ((map q.2).hom (v q.1)) = 0 := by
    rintro ⟨i, W'⟩
    let pre := (⟨cylinder S.surface, 0⟩ : ExtendedBordismB S S).sum W'
    obtain ⟨X, j₁, j₂, hX⟩ := exists_isGluing pre.toBordismB W.toBordismB
    let Y : ExtendedBordismB (S.sum (A i)) ExtendedSurface.empty :=
      ⟨X, pre.weight + W.weight - weightShift pre.toBordismB W.toBordismB⟩
    have e : (μ S (A i)).hom ≫ map Y = (𝟙 (obj S) ⊗ₘ map W') ≫ (μ S T).hom ≫ map W := by
      rw [H.map_of_comp pre W Y (Hom.mk_comp_mk_eq_of_isGluing hX).symm rfl, ← Category.assoc,
        H.map_sum, H.map_cylinder, Category.assoc]
    have e' : (map W).hom ((μ S T).hom.hom (a ⊗ₜ[k] (map W').hom (v i))) =
        (map Y).hom ((μ S (A i)).hom.hom (a ⊗ₜ[k] v i)) :=
      (congrArg (fun f => ModuleCat.Hom.hom f (a ⊗ₜ[k] v i)) e).symm
    exact (congrArg (fun y => unit.inv.hom y) e').trans (h i Y)
  have : L = 0 := LinearMap.ext_on_range (hspan T) fun q => (hL q).trans rfl
  exact LinearMap.congr_fun this x

end IsPlainTheory

end FieldTheoryResults.Orbifold

end
