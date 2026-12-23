import Canon.Lemmas.DerivedGeometry.DG.ResolvedAlgebras
import Canon.Lemmas.DerivedGeometry.DG.TupleConstantForms
import Canon.Lemmas.DerivedGeometry.DGModule.BarReplacement.Tuples
import Canon.Lemmas.DerivedGeometry.Postnikov.Comparison
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.StrictPath

/-!
# Strict paths in diagrams, and their semifree models

A diagram of sections `σ`, with retractions `ε` and maps `γ`, gives natural maps of dg algebras
from `A`, `B`, `C` to the exterior algebras of the levels and the paths in them.  The semifree
resolution carries all of them to semifree algebras, and there the constant paths are still
quasi-isomorphisms.

* `DerivedGeometry.PathForms.functor`, `evalNat`, `constNat`: paths, functorially;
* `DerivedGeometry.SupportConditions.fromBaseNat`, `fromTargetNat`, `strictPathNat`, with
  `strictPathNat_eval_one` and `strictPathNat_eval_zero`;
* `DerivedGeometry.semifreeResolutionMaps`: the resolution, into semifree algebras;
* `DerivedGeometry.isHomologyBijective_resolutionMap_const`: constant paths in the models.
-/

universe u

open CategoryTheory CommDGAlgCat DirectSum

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace PathForms

variable (k) in
/-- The paths, as a functor. -/
noncomputable def functor : CommDGAlgCat.{u} k ⥤ CommDGAlgCat.{u} k where
  obj := obj
  map f := PathForms.map f
  map_id _ := tensorMap_id
  map_comp f g := by
    show tensorMap (f ≫ g) (𝟙 _) = tensorMap f (𝟙 _) ≫ tensorMap g (𝟙 _)
    rw [← tensorMap_comp, Category.comp_id]

variable (k) in
/-- The values at a vertex, naturally. -/
noncomputable def evalNat (v : Fin 2) : functor k ⟶ 𝟭 (CommDGAlgCat.{u} k) where
  app S := eval S v
  naturality _ _ f :=
    ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun y => eval_map f v y))

variable (k) in
/-- The constant paths, naturally. -/
noncomputable def constNat : 𝟭 (CommDGAlgCat.{u} k) ⟶ functor k where
  app S := const S
  naturality _ _ f :=
    ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun a => (map_const f a).symm))

variable [Algebra ℚ k]

/-- The constant paths are a quasi-isomorphism. -/
theorem isHomologyBijective_const (S : CommDGAlgCat.{u} k) : IsHomologyBijective (const S) := by
  classical
  refine ⟨fun y hy => ?_, fun a _ ⟨b, hb⟩ => ⟨(eval S 0).hom.toAlgHom b, ?_⟩⟩
  · let a := (eval S 0).hom.toAlgHom y
    have ha : S.obj.d a = 0 := by rw [← (eval S 0).hom.map_d, hy, map_zero]
    let z := y - (const S).hom.toAlgHom a
    have hz₀ : (eval S 0).hom.toAlgHom z = 0 := by rw [map_sub, eval_const, sub_self]
    have hdz : (obj S).obj.d z = 0 := by
      rw [map_sub, hy, ← (const S).hom.map_d, ha, map_zero, sub_zero]
    choose w _ _ hw using fun m => exists_primitive_of_eval_zero (m := m)
      (decompose (obj S).obj.deg z m).2
      (by rw [map_decompose, hz₀, decompose_zero]; rfl)
      (by rw [d_decompose, hdz, decompose_zero]; rfl)
    refine ⟨a, ∑ m ∈ (decompose (obj S).obj.deg z).support, w m, ha, ?_⟩
    rw [map_sum, Finset.sum_congr rfl fun m _ => hw m, sum_support_decompose]
    exact add_sub_cancel _ _
  · rw [← (eval S 0).hom.map_d, hb, eval_const]

end PathForms

section Resolution

variable [Algebra ℚ k]

open CellExtension Factorization in
/-- Cycles and elements of positive degree lift along the resolution, cycles to cycles. -/
theorem exists_resolutionProj_lift {A : CommDGAlgCat.{u} k} {j : ℕ} {c : A.obj.carrier}
    (hc : c ∈ A.obj.deg (j : ℤ)) (h : j = 0 → A.obj.d c = 0) :
    ∃ x ∈ (semifreeResolution A).obj.deg (j : ℤ), (resolutionProj A).hom.toAlgHom x = c ∧
      (A.obj.d c = 0 → (semifreeResolution A).obj.d x = 0) := by
  let f := fromGround A
  obtain ⟨z, hz, hdz, hqz, hz0⟩ : ∃ z ∈ ((tower f).stage j).R.obj.deg ((j : ℤ) - 1),
      ((tower f).stage j).R.obj.d z = 0 ∧
        ((tower f).stage j).state.hom.toAlgHom z = A.obj.d c ∧ (A.obj.d c = 0 → z = 0) := by
    by_cases hdc : A.obj.d c = 0
    · exact ⟨0, zero_mem _, map_zero _, (map_zero _).trans hdc.symm, fun _ => rfl⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero fun hj => hdc (h hj)
    have e : ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) := by omega
    let p : ((tower f).cells i).Index := cell f ⟨A.obj.d c, e ▸ A.obj.d_mem hc⟩ 0 (zero_mem _)
      (map_zero _) ((map_zero _).trans (A.obj.d_d c).symm)
    exact ⟨((tower f).cells i).gen p, e.symm ▸ ((tower f).cells i).gen_mem p,
      ((tower f).d_gen i p).trans (map_zero _), next_state_gen f i p, fun h' => absurd h' hdc⟩
  let p : ((tower f).cells j).Index := cell f ⟨c, hc⟩ z hz hdz hqz
  exact ⟨(extension f).gen ⟨j, p⟩, CellExtension.gen_mem (extension f) ⟨j, p⟩,
    proj_gen f ⟨j, p⟩, fun hdc => (CellExtension.d_gen (extension f) ⟨j, p⟩).trans
      ((congrArg ((tower f).emb j) (hz0 hdc)).trans (map_zero _))⟩

/-- The resolution of an algebra without homology in negative degrees is a quasi-isomorphism. -/
theorem isHomologyBijective_resolutionProj_of_exact {A : CommDGAlgCat.{u} k}
    (hA : ∀ m : ℤ, m < 0 → ∀ a ∈ A.obj.deg m, A.obj.d a = 0 → ∃ b, A.obj.d b = a) :
    IsHomologyBijective (resolutionProj A) := by
  classical
  let R := semifreeResolution A
  let p := (resolutionProj A).hom.toAlgHom
  have hneg : ∀ m : ℤ, m < 0 → ∀ x ∈ R.obj.deg m, x = 0 := fun m hm x hx =>
    CellExtension.eq_zero_of_neg _ groundAlgebra_deg_eq_zero m hm x hx
  refine ⟨fun y hy => ?_, fun a hda ⟨b, hb⟩ => ?_⟩
  · have h : ∀ m : ℤ, ∃ (x : R.obj.carrier) (b : A.obj.carrier), R.obj.d x = 0 ∧
        p x + A.obj.d b = (decompose A.obj.deg y m : A.obj.carrier) := fun m => by
      have hd : A.obj.d (decompose A.obj.deg y m : A.obj.carrier) = 0 := by
        rw [d_decompose, hy, decompose_zero]
        rfl
      rcases lt_or_ge m 0 with hm | hm
      · obtain ⟨b, hb⟩ := hA m hm _ (decompose A.obj.deg y m).2 hd
        exact ⟨0, b, map_zero _, by rw [map_zero, zero_add, hb]⟩
      · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hm
        obtain ⟨x, -, hx, hdx⟩ :=
          exists_resolutionProj_lift (decompose A.obj.deg y j).2 fun _ => hd
        exact ⟨x, 0, hdx hd, by rw [map_zero, add_zero]; exact hx⟩
    choose x b hx hb using h
    refine ⟨∑ m ∈ (decompose A.obj.deg y).support, x m,
      ∑ m ∈ (decompose A.obj.deg y).support, b m, ?_, ?_⟩
    · rw [map_sum, Finset.sum_eq_zero fun m _ => hx m]
    · rw [map_sum, map_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun m _ => hb m,
        sum_support_decompose]
  · have h : ∀ m : ℤ, ∃ c, R.obj.d c = (decompose R.obj.deg a m : R.obj.carrier) := fun m => by
      rcases lt_or_ge m 0 with hm | hm
      · exact ⟨0, by rw [map_zero, hneg m hm _ (decompose R.obj.deg a m).2]⟩
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      let b' : A.obj.carrier := decompose A.obj.deg b ((j : ℤ) + 1)
      have hb' : A.obj.d b' = p (decompose R.obj.deg a (j : ℤ) : R.obj.carrier) := by
        rw [d_decompose, hb, map_decompose, add_sub_cancel_right]
      obtain ⟨x, hxdeg, hx, -⟩ := exists_resolutionProj_lift (A := A) (j := j + 1) (c := b')
        (by rw [Nat.cast_succ]; exact SetLike.coe_mem _) fun h => absurd h j.succ_ne_zero
      obtain ⟨c, -, hc⟩ := resolutionProj_exists_primitive A
        ((decompose R.obj.deg a (j : ℤ) : R.obj.carrier) - R.obj.d x)
        (by rw [map_sub, (resolutionProj A).hom.map_d, hx, hb', sub_self])
        (by rw [map_sub, d_decompose, hda, R.obj.d_d, decompose_zero, sub_zero]; rfl)
      exact ⟨c + x, by rw [map_add, hc, sub_add_cancel]⟩
    choose c hc using h
    exact ⟨∑ m ∈ (decompose R.obj.deg a).support, c m, by
      rw [map_sum, Finset.sum_congr rfl fun m _ => hc m, sum_support_decompose]⟩

/-- The constant paths are still a quasi-isomorphism between the semifree models. -/
theorem isHomologyBijective_resolutionMap_const {S : CommDGAlgCat.{u} k}
    (hS : ∀ m : ℤ, m < 0 → ∀ a ∈ S.obj.deg m, a = 0) :
    IsHomologyBijective (resolutionMap (PathForms.const S)) := by
  have hpath : ∀ m : ℤ, m < 0 → ∀ a ∈ (PathForms.obj S).obj.deg m,
      (PathForms.obj S).obj.d a = 0 → ∃ b, (PathForms.obj S).obj.d b = a := fun m hm a ha hda => by
    obtain ⟨b, -, -, hb⟩ := PathForms.exists_primitive_of_eval_zero ha
      (hS m hm _ ((PathForms.eval S 0).hom.map_mem ha)) hda
    exact ⟨b, hb⟩
  refine IsHomologyBijective.of_trans (isHomologyBijective_resolutionProj_of_exact hpath) ?_
  rw [resolutionMap_proj]
  exact (isHomologyBijective_resolutionProj_of_exact fun m hm a ha _ =>
    ⟨0, by rw [map_zero, hS m hm a ha]⟩).trans (PathForms.isHomologyBijective_const S)

variable (k) in
/-- The semifree resolution, into semifree algebras and their maps. -/
noncomputable def semifreeResolutionMaps : CommDGAlgCat.{u} k ⥤ SemifreeAlgebraMaps k where
  obj A := ⟨semifreeResolution A, isSemifree_semifreeResolution A⟩
  map f := InducedCategory.homMk (resolutionMap f)
  map_id A := InducedCategory.hom_ext (resolutionMap_id A)
  map_comp f g := InducedCategory.hom_ext (resolutionMap_comp f g)

end Resolution

namespace SupportConditions

variable {J : Type*} [Category J] {FA FB FC : J ⥤ CommAlgCat.{u} k}

/-- A level has no elements of negative degree. -/
theorem levelDiagram_deg_eq_zero (ε : FB ⟶ FA) (γ : FB ⟶ FC) (j : J) (m : ℤ) (hm : m < 0)
    (a : ((levelDiagram ε γ).obj j).obj.carrier) (ha : a ∈ ((levelDiagram ε γ).obj j).obj.deg m) :
    a = 0 :=
  eq_zero_of_mem_exteriorDeg k _ _ hm ha

variable (σ : FA ⟶ FB) (ε : FB ⟶ FA) (γ : FB ⟶ FC)

/-- The maps from `C` to the levels. -/
noncomputable def fromTargetNat : FC ⋙ degreeZeroAlgebras k ⟶ levelDiagram ε γ where
  app j := fromTarget (ε.app j).hom (γ.app j).hom
  naturality _ _ f := ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun c =>
    (fromTarget_levelMap (fA := (FA.map f).hom) (fB := (FB.map f).hom) (fC := (FC.map f).hom)
      (naturality_apply ε f) (naturality_apply γ f) c).symm))

/-- The maps from `A` to the levels. -/
noncomputable def fromBaseNat : FA ⋙ degreeZeroAlgebras k ⟶ levelDiagram ε γ where
  app j := fromBase (σ.app j).hom (ε.app j).hom (γ.app j).hom
  naturality _ _ f := ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun a =>
    (fromBase_levelMap (fA := (FA.map f).hom) (fB := (FB.map f).hom) (fC := (FC.map f).hom)
      (naturality_apply ε f) (naturality_apply γ f) (naturality_apply σ f) a).symm))

variable {σ ε} (hσ : σ ≫ ε = 𝟙 FA)

include hσ in
theorem apply_retraction (j : J) (a : FA.obj j) : (ε.app j).hom ((σ.app j).hom a) = a :=
  congrArg (fun m : FA.obj j ⟶ FA.obj j => m.hom a) (NatTrans.congr_app hσ j)

/-- **The strict paths**, naturally. -/
noncomputable def strictPathNat :
    FB ⋙ degreeZeroAlgebras k ⟶ levelDiagram ε γ ⋙ PathForms.functor k where
  app j := strictPath (σ.app j).hom (ε.app j).hom (γ.app j).hom (apply_retraction hσ j)
  naturality i j f := ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun b =>
    (strictPath_levelMap (fA := (FA.map f).hom) (fB := (FB.map f).hom) (fC := (FC.map f).hom)
      (naturality_apply ε f) (naturality_apply γ f) (apply_retraction hσ i) (apply_retraction hσ j)
      (naturality_apply σ f) b).symm))

/-- The path ends at the composite through `A`. -/
theorem strictPathNat_eval_one :
    strictPathNat γ hσ ≫ Functor.whiskerLeft _ (PathForms.evalNat k 1) =
      Functor.whiskerRight ε (degreeZeroAlgebras k) ≫ fromBaseNat σ ε γ := by
  ext j : 2
  refine (strictPath_eval (σ.app j).hom (ε.app j).hom (γ.app j).hom (apply_retraction hσ j) 1).trans
    (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun b =>
      (fromBase_map (σ.app j).hom (ε.app j).hom (γ.app j).hom (apply_retraction hσ j) b).symm)))

/-- The path starts at the composite through `C`. -/
theorem strictPathNat_eval_zero :
    strictPathNat γ hσ ≫ Functor.whiskerLeft _ (PathForms.evalNat k 0) =
      Functor.whiskerRight γ (degreeZeroAlgebras k) ≫ fromTargetNat ε γ := by
  ext j : 2
  refine (strictPath_eval (σ.app j).hom (ε.app j).hom (γ.app j).hom (apply_retraction hσ j) 0).trans
    (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun b =>
      (fromTarget_map (ε.app j).hom (γ.app j).hom b).symm)))

end SupportConditions

end DerivedGeometry
