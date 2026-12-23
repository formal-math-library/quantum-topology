/-
The points of a surface inside the planes of a family are juxtaposed points of the standard plane.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.EqualityJuxtaposition
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.EqualityComparisons
import Canon.Bridge.Proofs.SkeinHomology.Points.JuxtaposedPaths
import Canon.Bridge.Proofs.SkeinHomology.Points.LawsRelabel
import Canon.Bridge.Proofs.SkeinHomology.Points.Ops

/-!
# Points inside planes are juxtaposed

The points at configurations in the standard plane carry the operations of points. Inside the planes
of a family on a surface, an operation on the points acts as this operation in the plane which it
touches and leaves the others; so the points are juxtaposed.

## Main definitions

* `RibbonGraphB.standardOps`: the operations on the points of the standard plane.

## Main results

* `RibbonGraphB.nonempty_juxtaposition_pointsOps`: the juxtaposition.
-/

open CategoryTheory MonoidalCategory TopologicalSpace Set Bundle Canon
open FactorizationHomology FactorizationHomology.Bridge
open FactorizationHomology.Bridge.HalfPlane (subConfig Mor Fibre numbering firstNumbering
  pairNumbering dropNumbering arrow_mk_pi_ext)
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

universe w

section Pullback

variable {S : DiscSystem.{0}} {T : DiscSystem} {B E : Type*} [Category B] [Category E]
  [MonoidalCategory B] {V : DiscSystem.Value T B E} {W : DiscSystem.Value S B E}
  {φ : DiscSystem.Map S T} {O : DiscSystem.Ops W} {O' : DiscSystem.Ops V}

/-- Operations equal to pulled back ones have their components. -/
theorem arrow_mk_ops_of_pullback (hW : W = V.pullback φ) (hO : HEq O (O'.pullback φ)) :
    (∀ {r : ℕ} (τ : Equiv.Perm (Fin r)) (c : S.Y r) (X : Fin r → B),
      Arrow.mk (O.relabelAt τ c X).hom =
        Arrow.mk (O'.relabelAt τ (φ.toMap r c) X).hom) ∧
    (∀ {r : ℕ} (c : S.Y (r + 1)) (X : Fin (r + 2) → B),
      Arrow.mk (O.fuseAt c X).hom = Arrow.mk (O'.fuseAt (φ.toMap (r + 1) c) X).hom) ∧
    (∀ {r : ℕ} (c : S.Y (r + 1)) (X : Fin r → B),
      Arrow.mk (O.unitAt c X).hom = Arrow.mk (O'.unitAt (φ.toMap (r + 1) c) X).hom) := by
  subst hW
  obtain rfl := eq_of_heq hO
  exact ⟨DiscSystem.arrow_mk_pullback_relabelAt O', DiscSystem.arrow_mk_pullback_fuseAt O',
    DiscSystem.arrow_mk_pullback_unitAt O'⟩

end Pullback

variable (k : Type w) [CommRing k] {A : Type w} [SmallCategory A] [MonoidalCategory A]
  [BraidedCategory A] [RightRigidCategory A] [Preadditive A] [Linear k A] [MonoidalPreadditive A]
  [MonoidalLinear k A] (θ : 𝟭 A ≅ 𝟭 A) (hθ : TensorCat.IsRibbon θ)

/-- The operations on points of the standard plane. -/
def standardOps : DiscSystem.Ops (standardPoints k θ hθ (A := A)) :=
  (pointsOps k θ hθ surfacePoint_id_mem_top.{w}).pullback
    (DiscSystem.orbitMap (DiscSystem.smooth (orientedSurface.{w + 1} (ℝ × ℝ))) standardPlanes)

/-- The planes of a configuration inside the standard plane. -/
abbrev standardTuple {m : ℕ} (c : DiscConfiguration m 1) :
    TamePlanes (orientedSurface.{w + 1} (ℝ × ℝ)) m :=
  ((DiscSystem.orbitMap (DiscSystem.smooth (orientedSurface.{w + 1} (ℝ × ℝ)))
    standardPlanes).toMap m) c

/-- Objects of copies of the plane placed at the discs inside the standard plane. -/
abbrev inStandardPlanes {m : ℕ} (c : DiscConfiguration m 1) :
    (Fin m → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := A)) ⥤
      SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := A) :=
  SkeinCat.inPlanes k θ (pairwiseDisjoint_planeFamily ((standardTuple.{w} c).postcomp (𝟙 _)))
    (planesWithin_postcomp surfacePoint_id_mem_top.{w} (standardTuple.{w} c))

theorem planeFamily_standardTuple_subConfig {r n m : ℕ} (d : DiscConfiguration r n) {i : Fin n}
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) :
    planeFamily ((standardTuple.{w} (subConfig d ν)).postcomp (𝟙 _)) =
      fun a => configPlane d (ν a).1 := by
  have hext : ∀ {a b : PlaneEmbedding (ℝ × ℝ)}, a.toFun = b.toFun → a = b := by
    rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl
    rfl
  refine funext fun a => hext (funext fun p => ?_)
  show surfacePoint (embeddedPlane (_ ≫ 𝟙 _) (planeCoord p)) = _
  rw [Category.comp_id]
  refine (congrFun (planeMap_precomp (standardPlanes.{w}).planes (subConfig d ν) a) p).trans ?_
  show planeMap standardPlane.{w + 1} _ = _
  rw [planeMap_standardPlane]
  rfl

/-- Morphisms inside planes, numbered in another way. -/
theorem arrow_mk_inPlanes_map_reindex {N : Type*} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (ℝ × ℝ) N] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N] {V : Opens N}
    {m q : ℕ} (e : Fin m ≃ Fin q) {φ : Fin q → PlaneEmbedding N} {φ' : Fin m → PlaneEmbedding N}
    (h : φ' = fun a => φ (e a)) (hφ : PlaneEmbedding.PairwiseDisjoint φ)
    (hle : ∀ i, (φ i).range ≤ V) (hφ' : PlaneEmbedding.PairwiseDisjoint φ')
    (hle' : ∀ i, (φ' i).range ≤ V)
    {P Q : Fin q → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := A)} (f : P ⟶ Q) :
    Arrow.mk ((SkeinCat.inPlanes k θ hφ' hle').map fun a => f (e a)) =
      Arrow.mk ((SkeinCat.inPlanes k θ hφ hle).map f) := by
  subst h
  exact arrow_mk_map_of_eq (SkeinCat.comap_comp_inPlanes k θ hφ hle e) f

/-- **Morphisms at the discs inside one plane**, at any numbering. -/
theorem arrow_mk_inStandardPlanes_map {r n m : ℕ} (d : DiscConfiguration r n) {i : Fin n}
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i)
    {P Q : Fin r → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := A)} (f : P ⟶ Q) :
    Arrow.mk ((inStandardPlanes k θ (subConfig d ν)).map fun a => f (ν a).1) =
      Arrow.mk ((configPlanesIn k θ d).map f i) := by
  let e : Fin m ≃ Fin (Fintype.card {a // d.target a = i}) :=
    ν.trans ((Equiv.subtypeEquivRight fun a =>
      ⟨fun h => Option.some_injective _ h, fun h => congrArg some h⟩).trans
        (planeFibre d.target i).symm)
  have he : ∀ a, (planeFibre d.target i (e a)).1 = (ν a).1 := fun a =>
    congrArg Subtype.val ((planeFibre d.target i).apply_symm_apply _)
  refine Eq.trans (arrow_mk_map_pi_congr _ fun a => ?_)
    (arrow_mk_inPlanes_map_reindex k θ e
      (φ := fun j => configPlane d (planeFibre d.target i j).1)
      ((planeFamily_standardTuple_subConfig d ν).trans
        (funext fun a => congrArg (configPlane d) (he a).symm))
      (SkeinCat.pairwiseDisjoint_fibre d.target (disjoint_configPlane d) i) (fun _ => le_top) _ _
      fun j => f (planeFibre d.target i j).1)
  rw [he a]

variable {M : Type w} [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {U : Opens M} {S : Surface.{w + 1} false} {ι : S ⟶ orientedSurface.{w + 1} M}
  (hι : ∀ x, surfacePoint (Surface.Hom.toContinuousMap ι x) ∈ U)

/-- A morphism at the planes after a configuration is inside the planes. -/
theorem arrow_mk_inPlanes_pre_map {r n : ℕ} (d : DiscConfiguration r n) (y : TamePlanes S n)
    {P Q : Fin r → SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) (C := A)} (f : P ⟶ Q) :
    Arrow.mk ((SkeinCat.inPlanes k θ
        (pairwiseDisjoint_planeFamily (((DiscSystem.smooth S).pre d y).postcomp ι))
        (planesWithin_postcomp hι ((DiscSystem.smooth S).pre d y))).map f) =
      Arrow.mk ((planeJuxtaposition k θ hι y).map ((configPlanesIn k θ d).map f)) :=
  arrow_mk_map_of_eq (configPlanesIn_comp_inPlanes_postcomp k θ hι d y).symm f

/-- The identity of points inside the standard plane. -/
theorem arrow_mk_id_standardPoints {m : ℕ} (c : DiscConfiguration m 1) (Y : Fin m → A) :
    Arrow.mk (𝟙 ((standardPoints k θ hθ).obj c Y)) =
      Arrow.mk ((inStandardPlanes k θ c).map
        (fun a => 𝟙 ((SkeinCat.pointCoupon k θ hθ).obj (Y a)))) :=
  congrArg Arrow.mk ((inStandardPlanes k θ c).map_id
    fun a => (SkeinCat.pointCoupon k θ hθ).obj (Y a)).symm

theorem arrow_mk_standardOps :
    (∀ {m : ℕ} (τ : Equiv.Perm (Fin m)) (c : DiscConfiguration m 1) (Y : Fin m → A),
      Arrow.mk ((standardOps k θ hθ).relabelAt τ c Y).hom =
        Arrow.mk ((pointsOps k θ hθ surfacePoint_id_mem_top.{w}).relabelAt τ
          (standardTuple.{w} c) Y).hom) ∧
    (∀ {m : ℕ} (c : DiscConfiguration (m + 1) 1) (Y : Fin (m + 2) → A),
      Arrow.mk ((standardOps k θ hθ).fuseAt c Y).hom =
        Arrow.mk ((pointsOps k θ hθ surfacePoint_id_mem_top.{w}).fuseAt
          (standardTuple.{w} c) Y).hom) ∧
    (∀ {m : ℕ} (c : DiscConfiguration (m + 1) 1) (Y : Fin m → A),
      Arrow.mk ((standardOps k θ hθ).unitAt c Y).hom =
        Arrow.mk ((pointsOps k θ hθ surfacePoint_id_mem_top.{w}).unitAt
          (standardTuple.{w} c) Y).hom) :=
  arrow_mk_ops_of_pullback (W := standardPoints k θ hθ) (O := standardOps k θ hθ)
    (O' := pointsOps k θ hθ surfacePoint_id_mem_top.{w})
    (φ := DiscSystem.orbitMap (DiscSystem.smooth (orientedSurface.{w + 1} (ℝ × ℝ))) standardPlanes)
    rfl HEq.rfl

theorem arrow_mk_standardOps_fuseAt {m : ℕ} (c : DiscConfiguration (m + 1) 1)
    (Y : Fin (m + 2) → A) :
    Arrow.mk ((standardOps k θ hθ).fuseAt c Y).hom =
      Arrow.mk ((inStandardPlanes k θ c).map ((fusePlanes k θ hθ m).hom.app Y)) :=
  ((arrow_mk_standardOps k θ hθ).2.1 c Y).trans
    (arrow_mk_pointsOps_fuseAt k θ hθ surfacePoint_id_mem_top.{w} (standardTuple.{w} c) Y)

theorem arrow_mk_standardOps_unitAt {m : ℕ} (c : DiscConfiguration (m + 1) 1) (Y : Fin m → A) :
    Arrow.mk ((standardOps k θ hθ).unitAt c Y).hom =
      Arrow.mk ((inStandardPlanes k θ c).map ((unitPlanes k θ hθ m).hom.app Y)) :=
  ((arrow_mk_standardOps k θ hθ).2.2 c Y).trans
    (arrow_mk_pointsOps_unitAt k θ hθ surfacePoint_id_mem_top.{w} (standardTuple.{w} c) Y)

theorem standardPoints_obj_eq {m : ℕ} (c : DiscConfiguration m 1) (Y : Fin m → A) :
    (standardPoints k θ hθ).obj c Y =
      (pointsValue k θ hθ surfacePoint_id_mem_top.{w}).obj (standardTuple.{w} c) Y :=
  rfl

theorem arrow_mk_standardOps_relabelAt {m : ℕ} (τ : Equiv.Perm (Fin m))
    (c : DiscConfiguration m 1) (Y : Fin m → A) :
    Arrow.mk ((standardOps k θ hθ).relabelAt τ c Y).hom =
      Arrow.mk (𝟙 ((standardPoints k θ hθ).obj c Y)) :=
  (((arrow_mk_standardOps k θ hθ).1 τ c Y).trans
    (arrow_mk_pointsOps_relabelAt k θ hθ surfacePoint_id_mem_top.{w} τ
      (standardTuple.{w} c) Y)).trans
    (congrArg (fun P => Arrow.mk (𝟙 P)) (standardPoints_obj_eq k θ hθ c Y).symm)

/-- Fusing inside one plane is the part in it of fusing. -/
theorem arrow_mk_standardOps_fuseAt_first {r n s : ℕ} (d : DiscConfiguration (r + 1) n) {i : Fin n}
    (hx : (Mor.ofConfig d).index 0 = some i)
    (ν : Fin s ≃ {j : Fin r // (Mor.ofConfig d).index j.succ = some i}) (X : Fin (r + 2) → A) :
    Arrow.mk ((standardOps k θ hθ).fuseAt
        (subConfig d (firstNumbering r (Mor.ofConfig d).index i hx ν))
        fun a => X (pairNumbering r (Mor.ofConfig d).index i hx ν a).1).hom =
      Arrow.mk ((configPlanesIn k θ d).map ((fusePlanes k θ hθ r).hom.app X) i) := by
  refine (arrow_mk_standardOps_fuseAt k θ hθ _ _).trans (Eq.trans ?_
    (arrow_mk_inStandardPlanes_map k θ d (firstNumbering r (Mor.ofConfig d).index i hx ν) _))
  refine arrow_mk_map_pi_congr _ fun a => ?_
  induction a using Fin.cases with
  | zero =>
    refine (arrow_mk_fusePlanes_hom_app_zero k θ hθ s _).trans
      ((arrow_mk_app_congr _ ?_).trans (arrow_mk_fusePlanes_hom_app_zero k θ hθ r X).symm)
    funext l
    fin_cases l <;> rfl
  | succ a =>
    exact (arrow_mk_fusePlanes_hom_app_succ k θ hθ s _ a).trans
      (arrow_mk_fusePlanes_hom_app_succ k θ hθ r X (ν a).1).symm

/-- Fusing leaves the other planes. -/
theorem arrow_mk_id_standardPoints_merge {r n m : ℕ} (d : DiscConfiguration (r + 1) n) {i : Fin n}
    (hx : ¬(Mor.ofConfig d).index 0 = some i) (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i)
    (X : Fin (r + 2) → A) :
    Arrow.mk (𝟙 ((standardPoints k θ hθ).obj (subConfig d ν)
        fun a => (DiscTuple.merge A r).obj X (ν a).1)) =
      Arrow.mk ((configPlanesIn k θ d).map ((fusePlanes k θ hθ r).hom.app X) i) := by
  refine (arrow_mk_id_standardPoints k θ hθ _ _).trans
    (Eq.trans (arrow_mk_map_pi_congr _ fun a => ?_) (arrow_mk_inStandardPlanes_map k θ d ν _))
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 fun e : (ν a).1 = 0 => hx (e ▸ (ν a).2)
  rw [← hj]
  exact (arrow_mk_fusePlanes_hom_app_succ k θ hθ r X j).symm

/-- Adding the unit inside one plane is the part in it of adding the unit. -/
theorem arrow_mk_standardOps_unitAt_first {r n s : ℕ} (d : DiscConfiguration (r + 1) n) {i : Fin n}
    (hx : (Mor.ofConfig d).index 0 = some i)
    (ν : Fin s ≃ {j : Fin r // (Mor.ofConfig d).index j.succ = some i}) (X : Fin r → A) :
    Arrow.mk ((standardOps k θ hθ).unitAt
        (subConfig d (firstNumbering r (Mor.ofConfig d).index i hx ν))
        fun a => X (dropNumbering r (Mor.ofConfig d).index i ν a).1).hom =
      Arrow.mk ((configPlanesIn k θ d).map ((unitPlanes k θ hθ r).hom.app X) i) := by
  refine (arrow_mk_standardOps_unitAt k θ hθ _ _).trans (Eq.trans ?_
    (arrow_mk_inStandardPlanes_map k θ d (firstNumbering r (Mor.ofConfig d).index i hx ν) _))
  refine arrow_mk_map_pi_congr _ fun a => ?_
  induction a using Fin.cases with
  | zero =>
    exact (arrow_mk_unitPlanes_hom_app_zero k θ hθ s _).trans
      ((arrow_mk_app_congr _ (funext fun l => l.elim0)).trans
        (arrow_mk_unitPlanes_hom_app_zero k θ hθ r X).symm)
  | succ a =>
    exact (arrow_mk_unitPlanes_hom_app_succ k θ hθ s _ a).trans
      (arrow_mk_unitPlanes_hom_app_succ k θ hθ r X (ν a).1).symm

/-- Adding the unit leaves the other planes. -/
theorem arrow_mk_id_standardPoints_addUnit {r n m : ℕ} (d : DiscConfiguration (r + 1) n)
    {i : Fin n} (hx : ¬(Mor.ofConfig d).index 0 = some i)
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (X : Fin r → A) :
    Arrow.mk (𝟙 ((standardPoints k θ hθ).obj (subConfig d ν)
        fun a => (DiscTuple.addUnit A r).obj X (ν a).1)) =
      Arrow.mk ((configPlanesIn k θ d).map ((unitPlanes k θ hθ r).hom.app X) i) := by
  refine (arrow_mk_id_standardPoints k θ hθ _ _).trans
    (Eq.trans (arrow_mk_map_pi_congr _ fun a => ?_) (arrow_mk_inStandardPlanes_map k θ d ν _))
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 fun e : (ν a).1 = 0 => hx (e ▸ (ν a).2)
  rw [← hj]
  exact (arrow_mk_unitPlanes_hom_app_succ k θ hθ r X j).symm

/-- **Points inside the planes of a family are juxtaposed points of the standard plane.** -/
theorem nonempty_juxtaposition_pointsOps {n : ℕ} (y : TamePlanes S n) :
    Nonempty (HalfPlane.Juxtaposition (pointsOps k θ hθ hι) (standardOps k θ hθ) y
      (planeJuxtaposition k θ hι y)) := by
  refine HalfPlane.nonempty_juxtaposition_of_arrow_mk_eq
    (fun d X => Functor.congr_obj
      (pi_standardPoints_comp_planeJuxtaposition k θ hθ hι y d fun _ => numbering _) X)
    (fun d _ _ φ => arrow_mk_map_of_eq
      (pi_standardPoints_comp_planeJuxtaposition k θ hθ hι y d fun _ => numbering _) φ)
    (fun P μ μ' hμ X => arrow_mk_planeJuxtaposition_map_transport k θ hθ hι y P μ μ' hμ X)
    (fun τ c X => arrow_mk_standardOps_relabelAt k θ hθ τ c X)
    (fun τ e X => arrow_mk_pointsOps_relabelAt k θ hθ hι τ e X) ?_ ?_
  · intro r d X P Q t h₁ h₂
    refine Eq.trans ?_ ((arrow_mk_pointsOps_fuseAt k θ hθ hι _ X).trans
      (arrow_mk_inPlanes_pre_map k θ hι d y _)).symm
    refine arrow_mk_map_pi_congr _ fun i => ?_
    by_cases hx : (Mor.ofConfig d).index 0 = some i
    · exact (h₁ i hx (numbering _)).trans
        (arrow_mk_standardOps_fuseAt_first k θ hθ d hx (numbering _) X)
    · obtain ⟨m, ν, h⟩ := h₂ i hx
      exact h.trans (arrow_mk_id_standardPoints_merge k θ hθ d hx ν X)
  · intro r d X P Q t h₁ h₂
    refine Eq.trans ?_ ((arrow_mk_pointsOps_unitAt k θ hθ hι _ X).trans
      (arrow_mk_inPlanes_pre_map k θ hι d y _)).symm
    refine arrow_mk_map_pi_congr _ fun i => ?_
    by_cases hx : (Mor.ofConfig d).index 0 = some i
    · exact (h₁ i hx (numbering _)).trans
        (arrow_mk_standardOps_unitAt_first k θ hθ d hx (numbering _) X)
    · obtain ⟨m, ν, h⟩ := h₂ i hx
      exact h.trans (arrow_mk_id_standardPoints_addUnit k θ hθ d hx ν X)

end RibbonGraphB

end
