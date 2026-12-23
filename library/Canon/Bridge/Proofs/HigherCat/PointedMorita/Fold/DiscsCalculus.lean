import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsRule
import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Transporting rules for little discs

A rule pulls back along a functor and an isomorphism of the finite pointed sets, by renumbering
the discs; two rules which share a configuration over every map intersect in a rule; and a rule
moves along a linear isometry of the space of the discs.

## Main definitions

* `Canon.RectilinearFamily.ofIso`, `Canon.RectilinearFamily.relabel`
* `Canon.RectilinearFamily.moveCentre`
* `Canon.LittleDiscs.DiscRule.comap`, `Canon.LittleDiscs.DiscRule.inter`
* `Canon.LittleDiscs.DiscRule.move`
-/

open CategoryTheory
open scoped unitInterval

namespace Canon

namespace RectilinearFamily

variable {n l : ℕ} {X Y Z X' Y' Z' : SegalGamma}

/-- An isomorphism of finite pointed sets sends no point to the base point. -/
theorem exists_toFun_eq_some (e : X ≅ Y) (i : Fin X.card) :
    ∃ j, e.hom.toFun i = some j ∧ e.inv.toFun j = some i :=
  Option.bind_eq_some_iff.1 (congrArg (fun f : X ⟶ X ↦ f.toFun i) e.hom_inv_id)

/-- An isomorphism of finite pointed sets as discs which fill their targets. -/
def ofIso (n : ℕ) (e : X ≅ Y) (l : ℕ) : RectilinearFamily n X Y l where
  map := e.hom
  centre _ := ContinuousMap.const _ 0
  radius _ := ContinuousMap.const _ 1
  radius_pos _ _ := one_pos
  inside _ _ _ := by simp
  separated i j _ hne _ h := by
    obtain ⟨a, ha, ha'⟩ := exists_toFun_eq_some e i
    obtain ⟨b, hb, hb'⟩ := exists_toFun_eq_some e j
    obtain rfl : a = b := Option.some.inj (ha.symm.trans (h.trans hb))
    exact absurd (Option.some.inj (ha'.symm.trans hb')) hne
  centre_of_none _ _ := rfl
  radius_of_none _ _ := rfl
  radius_of_dim_zero _ _ := rfl

theorem ofIso_comp_ofIso (e : X ≅ Y) (e' : Y ≅ Z) :
    (ofIso n e l).comp (ofIso n e' l) = ofIso n (e ≪≫ e') l := by
  refine RectilinearFamily.ext rfl (funext fun i ↦ ContinuousMap.ext fun s ↦ ?_)
    (funext fun i ↦ ContinuousMap.ext fun s ↦ ?_) <;>
  · obtain ⟨j, hj, -⟩ := exists_toFun_eq_some e i
    obtain ⟨k, hk, -⟩ := exists_toFun_eq_some e' j
    simp [comp, compCentre, compRadius, ofIso, hj, hk]

theorem ofIso_refl : ofIso n (Iso.refl X) l = RectilinearFamily.id n X l := rfl

/-- A family with its discs and their targets renumbered. -/
def relabel (a : X' ≅ X) (b : Y ≅ Y') (φ : RectilinearFamily n X Y l) :
    RectilinearFamily n X' Y' l :=
  (ofIso n a l).comp (φ.comp (ofIso n b l))

theorem relabel_map (a : X' ≅ X) (b : Y ≅ Y') (φ : RectilinearFamily n X Y l) :
    (φ.relabel a b).map = a.hom ≫ φ.map ≫ b.hom :=
  rfl

theorem relabel_relabel {X'' Y'' : SegalGamma} (a : X' ≅ X) (b : Y ≅ Y') (a' : X'' ≅ X')
    (b' : Y' ≅ Y'') (φ : RectilinearFamily n X Y l) :
    (φ.relabel a b).relabel a' b' = φ.relabel (a' ≪≫ a) (b ≪≫ b') := by
  simp only [relabel, comp_assoc, ← ofIso_comp_ofIso]

theorem relabel_refl (φ : RectilinearFamily n X Y l) :
    φ.relabel (Iso.refl X) (Iso.refl Y) = φ := by
  simp only [relabel, ofIso_refl, id_comp, comp_id]

theorem relabel_id (a : X' ≅ X) (b : X ≅ X') (h : a ≪≫ b = Iso.refl X') :
    (RectilinearFamily.id n X l).relabel a b = RectilinearFamily.id n X' l := by
  rw [relabel, id_comp, ofIso_comp_ofIso, h, ofIso_refl]

theorem relabel_comp (a : X' ≅ X) (b : Y ≅ Y') (c : Z ≅ Z') (φ : RectilinearFamily n X Y l)
    (ψ : RectilinearFamily n Y Z l) :
    (φ.comp ψ).relabel a c = (φ.relabel a b).comp (ψ.relabel b.symm c) := by
  have h : ∀ w : RectilinearFamily n Y Z' l,
      (ofIso n b l).comp ((ofIso n b.symm l).comp w) = w := fun w ↦ by
    rw [← comp_assoc, ofIso_comp_ofIso, Iso.self_symm_id, ofIso_refl, id_comp]
  simp only [relabel, comp_assoc, h]

theorem relabel_apply (a : X' ≅ X) (b : Y ≅ Y') (φ : RectilinearFamily n X Y l) (i : Fin X'.card)
    (j : Fin X.card) (hj : a.hom.toFun i = some j) (s : TopologicalSimplex l) :
    (φ.relabel a b).centre i s = φ.centre j s ∧ (φ.relabel a b).radius i s = φ.radius j s := by
  rcases hk : φ.map.toFun j with - | k
  · simp [relabel, comp, compCentre, compRadius, ofIso, hj, hk, CategoryStruct.comp,
      φ.centre_of_none j hk, φ.radius_of_none j hk]
  · obtain ⟨k', hk', -⟩ := exists_toFun_eq_some b k
    simp [relabel, comp, compCentre, compRadius, ofIso, hj, hk, hk', CategoryStruct.comp]

/-- A family with its centres moved by a linear isometry. -/
noncomputable def moveCentre (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (φ : RectilinearFamily n X Y l) : RectilinearFamily n X Y l where
  map := φ.map
  centre i := ⟨fun s ↦ L (φ.centre i s), by fun_prop⟩
  radius := φ.radius
  radius_pos := φ.radius_pos
  inside i s h := by simpa using φ.inside i s h
  separated i j s hne h e := by simpa using φ.separated i j s hne h e
  centre_of_none i h := ContinuousMap.ext fun s ↦ by simp [φ.centre_of_none i h]
  radius_of_none := φ.radius_of_none
  radius_of_dim_zero := φ.radius_of_dim_zero

variable (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))

theorem moveCentre_id : (RectilinearFamily.id n X l).moveCentre L = RectilinearFamily.id n X l :=
  RectilinearFamily.ext rfl (funext fun _ ↦ ContinuousMap.ext fun _ ↦ map_zero L) rfl

theorem moveCentre_comp (φ : RectilinearFamily n X Y l) (ψ : RectilinearFamily n Y Z l) :
    (φ.comp ψ).moveCentre L = (φ.moveCentre L).comp (ψ.moveCentre L) := by
  refine RectilinearFamily.ext rfl (funext fun i ↦ ContinuousMap.ext fun s ↦ ?_) rfl
  show L (φ.compCentre ψ i s) = _
  rcases hj : φ.map.toFun i with - | j
  · simp [comp, compCentre, moveCentre, hj]
  rcases hk : ψ.map.toFun j with - | k
  · simp [comp, compCentre, moveCentre, hj, hk]
  · simp [comp, compCentre, moveCentre, hj, hk, map_add, map_smul]

theorem moveCentre_symm (φ : RectilinearFamily n X Y l) :
    (φ.moveCentre L.symm).moveCentre L = φ :=
  RectilinearFamily.ext rfl
    (funext fun i ↦ ContinuousMap.ext fun s ↦ L.apply_symm_apply (φ.centre i s)) rfl

end RectilinearFamily

namespace LittleDiscs.DiscRule

open RectilinearFamily

variable {n : ℕ} {J D : Type} [SmallCategory J] [SmallCategory D] {G : J ⥤ SegalGamma}

/-- A rule pulled back along a functor whose finite pointed sets are renumbered. -/
noncomputable def comap (R : DiscRule n G) (F : D ⥤ J) {G' : D ⥤ SegalGamma} (θ : G' ≅ F ⋙ G) :
    DiscRule n G' where
  Allowed {A B} f φ := R.Allowed (F.map f) (φ.relabel (θ.app A).symm (θ.app B))
  map_eq {A B f φ} h := by
    have e := R.map_eq h
    rw [relabel_map] at e
    have e' : θ.hom.app A ≫ G.map (F.map f) = G'.map f ≫ θ.hom.app B := (θ.hom.naturality f).symm
    rw [← e] at e'
    simp only [Iso.symm_hom, Iso.app_inv, Iso.app_hom, Iso.hom_inv_id_app_assoc] at e'
    exact (cancel_mono (θ.hom.app B)).1 e'
  id_mem A := by
    rw [F.map_id, relabel_id _ _ (Iso.symm_self_id _)]
    exact R.id_mem (F.obj A)
  comp_mem {A B C f g φ ψ} h h' := by
    rw [F.map_comp, relabel_comp _ (θ.app B)]
    exact R.comp_mem h h'
  mix_mem {A B f φ φ'} h h' t := by
    obtain ⟨χ, hχ, e⟩ := R.mix_mem h h' t
    refine ⟨χ.relabel (θ.app A) (θ.app B).symm, ?_, fun i s ↦ ?_⟩
    · rw [relabel_relabel, Iso.symm_self_id, Iso.symm_self_id]
      erw [relabel_refl]
      exact hχ
    · obtain ⟨j, hj, hj'⟩ := exists_toFun_eq_some (θ.app A) i
      rw [(relabel_apply _ _ χ i j hj s).1, (relabel_apply _ _ χ i j hj s).2, (e j s).1, (e j s).2,
        (relabel_apply _ _ φ j i hj' s).1, (relabel_apply _ _ φ j i hj' s).2,
        (relabel_apply _ _ φ' j i hj' s).1, (relabel_apply _ _ φ' j i hj' s).2]
      exact ⟨rfl, rfl⟩
  exists_mem {A B} f := by
    obtain ⟨χ, hχ⟩ := R.exists_mem (F.map f)
    refine ⟨χ.relabel (θ.app A) (θ.app B).symm, ?_⟩
    rw [relabel_relabel, Iso.symm_self_id, Iso.symm_self_id]
    erw [relabel_refl]
    exact hχ

/-- The configurations allowed by two rules, when there is one over every map. -/
def inter (R R' : DiscRule n G)
    (h : ∀ {A B : J} (f : A ⟶ B), ∃ φ, R.Allowed f φ ∧ R'.Allowed f φ) : DiscRule n G where
  Allowed f φ := R.Allowed f φ ∧ R'.Allowed f φ
  map_eq h := R.map_eq h.1
  id_mem A := ⟨R.id_mem A, R'.id_mem A⟩
  comp_mem h h' := ⟨R.comp_mem h.1 h'.1, R'.comp_mem h.2 h'.2⟩
  mix_mem {A B f φ φ'} h h' t := by
    obtain ⟨χ, hχ, e⟩ := R.mix_mem h.1 h'.1 t
    obtain ⟨χ', hχ', e'⟩ := R'.mix_mem h.2 h'.2 t
    have : χ' = χ := RectilinearFamily.ext ((R'.map_eq hχ').trans (R.map_eq hχ).symm)
      (funext fun i ↦ ContinuousMap.ext fun s ↦ (e' i s).1.trans (e i s).1.symm)
      (funext fun i ↦ ContinuousMap.ext fun s ↦ (e' i s).2.trans (e i s).2.symm)
    exact ⟨χ, ⟨hχ, this ▸ hχ'⟩, e⟩
  exists_mem := h

/-- A rule moved along a linear isometry: a configuration is allowed when its image is. -/
noncomputable def move (R : DiscRule n G) (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    DiscRule n G where
  Allowed f φ := R.Allowed f (φ.moveCentre L)
  map_eq {A B f φ} h := (R.map_eq h : (φ.moveCentre L).map = G.map f)
  id_mem A := by
    rw [moveCentre_id]
    exact R.id_mem A
  comp_mem h h' := by
    rw [moveCentre_comp]
    exact R.comp_mem h h'
  mix_mem {A B f φ φ'} h h' t := by
    obtain ⟨χ, hχ, e⟩ := R.mix_mem h h' t
    refine ⟨χ.moveCentre L.symm, by rwa [moveCentre_symm], fun i s ↦ ⟨?_, (e i s).2⟩⟩
    refine L.injective ?_
    show L (L.symm (χ.centre i s)) = _
    rw [L.apply_symm_apply, (e i s).1, map_add, map_smul, map_smul]
    rfl
  exists_mem f := by
    obtain ⟨χ, hχ⟩ := R.exists_mem f
    exact ⟨χ.moveCentre L.symm, by rwa [moveCentre_symm]⟩

end LittleDiscs.DiscRule

end Canon
