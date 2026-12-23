import Canon.Lemmas.DerivedGeometry.DGModule.LevelFibration
import Canon.Lemmas.DerivedGeometry.DGModule.ModuleNerve
import Canon.Lemmas.DerivedGeometry.DGModule.SigmaMapping
import Canon.Lemmas.InfinityCat.CoherentCoproduct
import Canon.Lemmas.InfinityCat.CoherentQuasicategory

/-!
# Coproducts of modules

The mapping objects of the semifree modules over `R` are Kan complexes, so the modules form a
quasicategory, and there every small family of modules has its direct sum as a colimit.

## Main results

* `DerivedGeometry.quasicategory_moduleCategory`: the modules form a quasicategory.
* `DerivedGeometry.exists_isStronglyInitial_moduleCategory_discrete`: small coproducts.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory Limits SSet InfinityCat
open HomotopicalAlgebra SSet.modelCategoryQuillen

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

instance kanComplex_sHom_semifreeModules (M N : (semifreeModules R).Obj) :
    KanComplex (sHom M N) :=
  have := DGModule.kanComplex_mapSpace (M := (M : SemifreeModule R.1.obj)) (N := N)
  isFibrant_of_fibration (mapSpaceIso M N).hom

/-- The modules over a semifree algebra form a quasicategory. -/
theorem quasicategory_moduleCategory : Quasicategory (moduleCategory R) := by
  constructor
  intro n i σ h₀ hn
  obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling h₀ hn (σ ≫ (moduleNerveIso R).inv)
  exact ⟨τ ≫ (moduleNerveIso R).hom, by
    rw [← Category.assoc, ← hτ, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩

/-- A vertex of the coherent nerve of the semifree modules is the vertex of a module. -/
theorem eq_vertexOf_semifreeModules (x : (SimplicialNerve (semifreeModules R).Obj) _⦋0⦌) :
    x = CoherentNerve.vertexOf (x.obj ⟨⟨0⟩⟩) := by
  have : Subsingleton (ULift.{u} (Fin 1)) := ⟨fun a b => ULift.ext _ _ (Subsingleton.elim _ _)⟩
  refine CoherentNerve.enrichedFunctor_ext_of_sigma fun ⟨i⟩ ⟨j⟩ d w => ?_
  obtain rfl : i = ⟨0⟩ := Subsingleton.elim _ _
  obtain rfl : j = ⟨0⟩ := Subsingleton.elim _ _
  obtain rfl : w = CoherentNerve.Chains.id _ d := CoherentNerve.Chains.ext fun k => by
    rw [CoherentNerve.Chains.id_obj]
    ext z
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim ⟨0⟩ z ▸ (w.obj k).left⟩
  exact (congrArg (fun z => (⟨_, _, z⟩ : Σ A B : _, (sHom A B).obj d))
    (CoherentNerve.map_app_id x _ d)).trans
      (CoherentNerve.vertexOf_sigma _ _ _ (CoherentNerve.Chains.id _ d)).symm

/-- The direct sum of a small family of modules is its colimit, so the vertex of a colimit has
every property of modules that passes to direct sums. -/
theorem exists_isStronglyInitial_moduleCategory_discrete_of (J : Type (u + 1)) [Small.{u} J]
    (p : (∐ fun _ : J => (Δ[0] : SSet.{u + 1})) ⟶ moduleCategory R)
    (P : SemifreeModule R.1.obj → Prop)
    (hP : ∀ {I : Type u} (X : I → SemifreeModule R.1.obj),
      (∀ i, P (X i)) → P (SemifreeModule.sigma X))
    (hp : ∀ v : (∐ fun _ : J => (Δ[0] : SSet.{u + 1})) _⦋0⦌, P (((moduleNerveIso R).inv.app _ (p.app _ v)).obj ⟨⟨0⟩⟩)) :
    ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c ∧
      P (((moduleNerveIso R).inv.app _ ((altSlice.forget p).app _ c)).obj ⟨⟨0⟩⟩) := by
  let q := p ≫ (moduleNerveIso R).inv
  let m : J → (semifreeModules R).Obj := fun j =>
    (SSet.yonedaEquiv (Sigma.ι (fun _ : J => (Δ[0] : SSet.{u + 1})) j ≫ q)).obj ⟨⟨0⟩⟩
  have hm : ∀ j, Sigma.ι (fun _ : J => (Δ[0] : SSet.{u + 1})) j ≫ q =
      SSet.const (CoherentNerve.vertexOf (m j)) := fun j => by
    rw [← eq_vertexOf_semifreeModules, ← Equiv.apply_eq_iff_eq SSet.yonedaEquiv,
      yonedaEquiv_const]
  let X : Shrink.{u} J → SemifreeModule R.1.obj := fun s => m ((equivShrink J).symm s)
  let inc : ∀ j, m j ⟶ (show (semifreeModules R).Obj from SemifreeModule.sigma X) := fun j =>
    eqToHom (congrArg m ((equivShrink J).symm_apply_apply j)).symm ≫
      moduleHom (SemifreeModule.sigmaIncl X (equivShrink J j))
  have hinc : ∀ (y : (semifreeModules R).Obj) (d : SimplexCategoryᵒᵖ), Function.Bijective
      fun (x : (sHom (show (semifreeModules R).Obj from SemifreeModule.sigma X) y).obj d) j =>
        CoherentNerve.sComp (CoherentNerve.constSimplex (inc j) d) x := fun y d => by
    have key : ∀ {a b : (semifreeModules R).Obj} (h : a = b)
        (g : b ⟶ (show (semifreeModules R).Obj from SemifreeModule.sigma X))
        (x : (sHom (show (semifreeModules R).Obj from SemifreeModule.sigma X) y).obj d),
        CoherentNerve.sComp (CoherentNerve.constSimplex (eqToHom h ≫ g) d) x =
          CoherentNerve.sCast h.symm rfl
            (CoherentNerve.sComp (CoherentNerve.constSimplex g d) x) := by
      rintro a b rfl g x
      rw [eqToHom_refl, Category.id_comp]
      rfl
    obtain ⟨hinj, hsurj⟩ := sComp_sigmaIncl_bijective X y d
    refine ⟨fun x x' h => hinj (funext fun s => ?_), fun f => ?_⟩
    · obtain ⟨j, rfl⟩ := (equivShrink J).surjective s
      have := congrFun h j
      simp only [inc, key] at this
      have cast_inj : ∀ {a b a' b' : (semifreeModules R).Obj} (ha : a' = a) (hb : b' = b)
          (u v : (sHom a' b').obj d), CoherentNerve.sCast ha hb u = CoherentNerve.sCast ha hb v →
            u = v := by
        rintro a b a' b' rfl rfl u v h
        exact h
      exact cast_inj _ _ _ _ this
    · obtain ⟨x, hx⟩ := hsurj fun s => f ((equivShrink J).symm s)
      refine ⟨x, funext fun j => ?_⟩
      refine (key _ _ x).trans ((congrArg _ (congrFun hx (equivShrink J j))).trans ?_)
      generalize_proofs h₁ h₂
      revert h₁
      rw [(equivShrink J).symm_apply_apply]
      intro h₁
      rfl
  obtain ⟨c, hc, hcm⟩ :=
    CoherentNerve.exists_isStronglyInitial_forget_coproduct inc hinc q hm
  have hq : q ≫ (moduleNerveIso R).hom = p := by simp [q]
  have hT := altSlice.trivialFibrations_postcomp (F := (moduleNerveIso R).hom)
    (fun _ _ _ _ => inferInstance) hq
  refine ⟨_, (isStronglyInitial_app_iff_of_trivialFibration hT c).2 hc, ?_⟩
  rw [show (altSlice.forget p).app _ ((altSlice.postcomp (moduleNerveIso R).hom hq).app _ c) =
      (moduleNerveIso R).hom.app _ ((altSlice.forget q).app _ c) from
    congrArg (fun φ => φ.app (op ⦋0⦌) c) (altSlice.postcomp_forget _ hq), hcm,
    Iso.hom_inv_id_app_apply]
  exact hP X fun s => hp _

/-- The direct sum of a small family of modules is its colimit. -/
theorem exists_isStronglyInitial_moduleCategory_discrete (J : Type (u + 1)) [Small.{u} J]
    (p : (∐ fun _ : J => (Δ[0] : SSet.{u + 1})) ⟶ moduleCategory R) :
    ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c :=
  let ⟨c, hc, _⟩ := exists_isStronglyInitial_moduleCategory_discrete_of R J p (fun _ => True)
    (fun _ _ => trivial) fun _ => trivial
  ⟨c, hc⟩

end DerivedGeometry
