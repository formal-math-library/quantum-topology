/-
Renumbering the points and coupons at families of planes.
-/
import Canon.Bridge.Proofs.SkeinHomology.Points.Ops

/-!
# Renumbering laws

The operations on points at families of planes are equalities where discs are renumbered:
renumberings compose, and commute with fusing and forgetting, because objects inside planes do
not depend on the numbering of the planes.

## Main statements

* `RibbonGraphB.relabelAt_one`, `relabelAt_mul`: renumberings compose.
* `RibbonGraphB.relabelAt_fuseAt`, `relabelAt_unitAt`: they commute with fusing and forgetting.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open FactorizationHomology FactorizationHomology.Bridge
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

universe w zM uS

section Arrows

variable {D : Type*} [Category D]

/-- An arrow equal to an identity is an equality of objects. -/
theorem exists_eq_eqToHom_of_arrow_mk {A B Z : D} {f : A ⟶ B}
    (h : Arrow.mk f = Arrow.mk (𝟙 Z)) : ∃ e, f = eqToHom e := by
  obtain rfl : A = Z := congrArg (·.left) h
  obtain rfl : B = A := congrArg (·.right) h
  exact ⟨rfl, Arrow.mk_injective _ _ h⟩

/-- Equal functors send an arrow to equal arrows. -/
theorem arrow_mk_map_of_eq {B : Type*} [Category B] {F F' : B ⥤ D} (h : F = F') {P Q : B}
    (f : P ⟶ Q) : Arrow.mk (F.map f) = Arrow.mk (F'.map f) := by
  subst h
  rfl

/-- Equalities of objects around isomorphisms that are equal as arrows. -/
theorem iso_trans_eq_of_arrow_mk_eq {A B A' B' P Q : D} {f : A ≅ B} {g : A' ≅ B'}
    (h : Arrow.mk f.hom = Arrow.mk g.hom) {i : P ≅ A} (hi : ∃ e, i.hom = eqToHom e)
    {b : P = A'} {c : B' = Q} {d : Q ≅ B} (hd : ∃ e, d.hom = eqToHom e) :
    i ≪≫ f = eqToIso b ≪≫ g ≪≫ eqToIso c ≪≫ d := by
  obtain ⟨_, hi⟩ := hi
  obtain ⟨_, hd⟩ := hd
  obtain rfl : A = A' := congrArg (·.left) h
  obtain rfl : B = B' := congrArg (·.right) h
  refine Iso.ext ?_
  simp only [Iso.trans_hom, eqToIso.hom, hi, hd, eqToHom_trans, eqToHom_refl, Category.comp_id,
    Arrow.mk_injective _ _ h]

end Arrows

section Planes

variable {C : Type w} [SmallCategory C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θ)

/-- Morphisms inside renumbered planes are the renumbered morphisms inside the planes. -/
theorem arrow_mk_inPlanes_map_comap {N : Type*} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (ℝ × ℝ) N] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N] {U : Opens N}
    {r : ℕ} {φ φ' : Fin r → PlaneEmbedding N} (σ : Equiv.Perm (Fin r))
    (h : φ' = fun i => φ (σ i)) (hφ : PlaneEmbedding.PairwiseDisjoint φ)
    (hle : ∀ i, (φ i).range ≤ U) (hφ' : PlaneEmbedding.PairwiseDisjoint φ')
    (hle' : ∀ i, (φ' i).range ≤ U)
    {P Q : Fin r → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)} (f : P ⟶ Q) :
    Arrow.mk ((SkeinCat.inPlanes k θ hφ' hle').map ((Pi.comap _ σ).map f)) =
      Arrow.mk ((SkeinCat.inPlanes k θ hφ hle).map f) := by
  subst h
  exact arrow_mk_map_of_eq (SkeinCat.comap_comp_inPlanes k θ hφ hle σ) f

/-- Fusing commutes with renumbering the other discs. -/
theorem arrow_mk_fusePlanes_fixFirst {r : ℕ} (τ : Equiv.Perm (Fin r)) (X : Fin (r + 2) → C) :
    Arrow.mk ((fusePlanes k θ hθ r).hom.app (X ∘ Canon.fixFirst (Canon.fixFirst τ))) =
      Arrow.mk ((Pi.comap _ (Canon.fixFirst τ)).map ((fusePlanes k θ hθ r).hom.app X)) := by
  refine SkeinCat.arrow_mk_pi (Fin.cases ?_ fun q => ?_)
  · have h : (X ∘ Canon.fixFirst (Canon.fixFirst τ)) ∘ ![0, 1] = X ∘ ![0, 1] := funext fun m => by
      fin_cases m <;> rfl
    exact (arrow_mk_fusePlanes_hom_app_zero k θ hθ r _).trans
      ((congrArg (fun Y => Arrow.mk ((SkeinCat.forkPlane k θ hθ).hom.app Y)) h).trans
        (arrow_mk_fusePlanes_hom_app_zero k θ hθ r X).symm)
  · exact (arrow_mk_fusePlanes_hom_app_succ k θ hθ r _ q).trans
      (arrow_mk_fusePlanes_hom_app_succ k θ hθ r X (τ q)).symm

/-- Forgetting commutes with renumbering the other discs. -/
theorem arrow_mk_unitPlanes_fixFirst {r : ℕ} (τ : Equiv.Perm (Fin r)) (X : Fin r → C) :
    Arrow.mk ((unitPlanes k θ hθ r).hom.app (X ∘ τ)) =
      Arrow.mk ((Pi.comap _ (Canon.fixFirst τ)).map ((unitPlanes k θ hθ r).hom.app X)) := by
  refine SkeinCat.arrow_mk_pi (Fin.cases ?_ fun q => ?_)
  · exact (arrow_mk_unitPlanes_hom_app_zero k θ hθ r _).trans
      ((congrArg
          (fun Y => Arrow.mk ((SkeinCat.unitPlane k θ hθ pairwiseDisjoint_noPlane).hom.app Y))
        (funext fun i => i.elim0)).trans (arrow_mk_unitPlanes_hom_app_zero k θ hθ r X).symm)
  · exact (arrow_mk_unitPlanes_hom_app_succ k θ hθ r _ q).trans
      (arrow_mk_unitPlanes_hom_app_succ k θ hθ r X (τ q)).symm

end Planes

variable {C : Type w} [SmallCategory C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θ)
  {M : Type zM} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {U : Opens M} {S : Surface.{max uS zM} false} {ι : S ⟶ orientedSurface.{uS} M}
  (hι : ∀ x, surfacePoint (Surface.Hom.toContinuousMap ι x) ∈ U) {r : ℕ}

/-- The planes of a renumbered family are the planes, renumbered. -/
theorem planeFamily_postcomp_pre_relabel (τ : Equiv.Perm (Fin r)) (e : TamePlanes S r) :
    planeFamily (((DiscSystem.smooth S).pre (Canon.DiscConfiguration.relabel τ) e).postcomp ι) =
      fun i => planeFamily (e.postcomp ι) (τ i) := by
  funext i
  have hext : ∀ {a b : PlaneEmbedding M}, a.toFun = b.toFun → a = b := by
    rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl
    rfl
  refine hext ?_
  show planeMap (((e.planes.precomp (spreadConfig (Canon.DiscConfiguration.relabel τ))).postcomp
    ι).1 i) = planeMap ((e.planes.postcomp ι).1 (τ i))
  rw [← PlanesInto.precomp_postcomp, planeMap_precomp]
  show planeMap ((e.planes.postcomp ι).1 (τ i)) ∘ configMap 0 1 = _
  rw [configMap_zero_one, Function.comp_id]

/-- Morphisms inside the planes of a renumbered family. -/
theorem arrow_mk_inPlanes_pre_relabel (σ : Equiv.Perm (Fin r)) (e : TamePlanes S r)
    {P Q P' Q' : Fin r → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := C)} {f : P ⟶ Q} {f' : P' ⟶ Q'}
    (h : Arrow.mk f' = Arrow.mk ((Pi.comap _ σ).map f)) :
    Arrow.mk ((SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily
        (((DiscSystem.smooth S).pre (Canon.DiscConfiguration.relabel σ) e).postcomp ι))
        (planesWithin_postcomp hι
          ((DiscSystem.smooth S).pre (Canon.DiscConfiguration.relabel σ) e))).map f') =
      Arrow.mk ((SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily (e.postcomp ι))
        (planesWithin_postcomp hι e)).map f) :=
  (congrArg (SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily _)
      (planesWithin_postcomp hι
        ((DiscSystem.smooth S).pre (Canon.DiscConfiguration.relabel σ) e))).mapArrow.obj h).trans
    (arrow_mk_inPlanes_map_comap k θ σ (planeFamily_postcomp_pre_relabel σ e)
      (pairwiseDisjoint_planeFamily _) (planesWithin_postcomp hι e)
      (pairwiseDisjoint_planeFamily _) _ f)

/-- Renumbering is an equality of objects. -/
theorem exists_relabelAt_hom_eq (τ : Equiv.Perm (Fin r)) (e : TamePlanes S r) (X : Fin r → C) :
    ∃ h, ((pointsOps k θ hθ hι).relabelAt τ e X).hom = eqToHom h :=
  exists_eq_eqToHom_of_arrow_mk (arrow_mk_pointsOps_relabelAt k θ hθ hι τ e X)

/-- **Renumbering by the identity does nothing.** -/
theorem relabelAt_one (e : TamePlanes S r) (X : Fin r → C) :
    (pointsOps k θ hθ hι).relabelAt 1 e X =
      DiscSystem.Value.cast (pointsValue k θ hθ hι) ((DiscSystem.smooth S).pre_one e) rfl := by
  obtain ⟨_, h⟩ := exists_relabelAt_hom_eq k θ hθ hι 1 e X
  exact Iso.ext h

/-- **Renumberings compose.** -/
theorem relabelAt_mul (τ τ' : Equiv.Perm (Fin r)) (e : TamePlanes S r) (X : Fin r → C) :
    (pointsOps k θ hθ hι).relabelAt (τ * τ') e X =
      DiscSystem.Value.cast (pointsValue k θ hθ hι)
          ((DiscSystem.smooth S).relabel_mul τ τ' e) rfl ≪≫
        (pointsOps k θ hθ hι).relabelAt τ' _ (X ∘ τ) ≪≫
          (pointsOps k θ hθ hι).relabelAt τ e X := by
  obtain ⟨_, h⟩ := exists_relabelAt_hom_eq k θ hθ hι (τ * τ') e X
  obtain ⟨_, h'⟩ := exists_relabelAt_hom_eq k θ hθ hι τ'
    ((DiscSystem.smooth S).pre (Canon.DiscConfiguration.relabel τ) e) (X ∘ τ)
  obtain ⟨_, h''⟩ := exists_relabelAt_hom_eq k θ hθ hι τ e X
  refine Iso.ext ?_
  simp only [Iso.trans_hom, DiscSystem.Value.cast, eqToIso.hom, h, h', h'', eqToHom_trans]
  rfl

/-- **Renumbering commutes with fusing.** -/
theorem relabelAt_fuseAt (τ : Equiv.Perm (Fin r)) (e : TamePlanes S (r + 1))
    (X : Fin (r + 2) → C) :
    (pointsOps k θ hθ hι).relabelAt (Canon.fixFirst (Canon.fixFirst τ)) _ X ≪≫
        (pointsOps k θ hθ hι).fuseAt e X =
      DiscSystem.Value.cast (pointsValue k θ hθ hι)
          ((DiscSystem.smooth S).pair_relabel τ e) rfl ≪≫
        (pointsOps k θ hθ hι).fuseAt _ _ ≪≫
        DiscSystem.Value.cast (pointsValue k θ hθ hι) rfl
          (Canon.DiscTuple.merge_fixFirst τ X) ≪≫
        (pointsOps k θ hθ hι).relabelAt (Canon.fixFirst τ) e _ := by
  obtain ⟨_, h⟩ := exists_relabelAt_hom_eq k θ hθ hι (Canon.fixFirst (Canon.fixFirst τ))
    ((DiscSystem.smooth S).pre (Canon.DiscConfiguration.pair r) e) X
  obtain ⟨_, h'⟩ := exists_relabelAt_hom_eq k θ hθ hι (Canon.fixFirst τ) e
    ((Canon.DiscTuple.merge C r).obj X)
  have hmid : Arrow.mk ((pointsOps k θ hθ hι).fuseAt e X).hom =
      Arrow.mk ((pointsOps k θ hθ hι).fuseAt ((DiscSystem.smooth S).pre
          (Canon.DiscConfiguration.relabel (Canon.fixFirst τ)) e)
        (X ∘ Canon.fixFirst (Canon.fixFirst τ))).hom :=
    (arrow_mk_pointsOps_fuseAt k θ hθ hι e X).trans
      ((arrow_mk_inPlanes_pre_relabel k θ hι (Canon.fixFirst τ) e
        (arrow_mk_fusePlanes_fixFirst k θ hθ τ X)).symm.trans
          (arrow_mk_pointsOps_fuseAt k θ hθ hι _ _).symm)
  exact iso_trans_eq_of_arrow_mk_eq hmid ⟨_, h⟩ ⟨_, h'⟩

/-- **Renumbering commutes with forgetting.** -/
theorem relabelAt_unitAt (τ : Equiv.Perm (Fin r)) (e : TamePlanes S (r + 1)) (X : Fin r → C) :
    (pointsOps k θ hθ hι).relabelAt τ _ X ≪≫ (pointsOps k θ hθ hι).unitAt e X =
      DiscSystem.Value.cast (pointsValue k θ hθ hι)
          ((DiscSystem.smooth S).drop_relabel τ e) rfl ≪≫
        (pointsOps k θ hθ hι).unitAt _ _ ≪≫
        DiscSystem.Value.cast (pointsValue k θ hθ hι) rfl
          (Canon.DiscTuple.addUnit_fixFirst τ X) ≪≫
        (pointsOps k θ hθ hι).relabelAt (Canon.fixFirst τ) e _ := by
  obtain ⟨_, h⟩ := exists_relabelAt_hom_eq k θ hθ hι τ
    ((DiscSystem.smooth S).pre (Canon.DiscConfiguration.drop r) e) X
  obtain ⟨_, h'⟩ := exists_relabelAt_hom_eq k θ hθ hι (Canon.fixFirst τ) e
    (Fin.cons (𝟙_ C) X)
  have hmid : Arrow.mk ((pointsOps k θ hθ hι).unitAt e X).hom =
      Arrow.mk ((pointsOps k θ hθ hι).unitAt ((DiscSystem.smooth S).pre
          (Canon.DiscConfiguration.relabel (Canon.fixFirst τ)) e) (X ∘ τ)).hom :=
    (arrow_mk_pointsOps_unitAt k θ hθ hι e X).trans
      ((arrow_mk_inPlanes_pre_relabel k θ hι (Canon.fixFirst τ) e
        (arrow_mk_unitPlanes_fixFirst k θ hθ τ X)).symm.trans
          (arrow_mk_pointsOps_unitAt k θ hθ hι _ _).symm)
  exact iso_trans_eq_of_arrow_mk_eq hmid ⟨_, h⟩ ⟨_, h'⟩

end RibbonGraphB

end
