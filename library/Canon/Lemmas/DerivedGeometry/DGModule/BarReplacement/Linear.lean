import Canon.Lemmas.DerivedGeometry.DG.MultilinearUnary
import Canon.Lemmas.DerivedGeometry.DGModule.BarReplacement.Existence
import Canon.Lemmas.DerivedGeometry.DGModule.SemifreeCategory

/-!
# Functorial semifree resolutions of the modules over one algebra

Over a field a map of dg modules over a commutative dg algebra lifts to their contracted resolutions
in exactly one way that keeps the combinations of generators with scalar coefficients.  So every dg
module has a semifree resolution that depends on it as a functor.

## Main results

* `DerivedGeometry.ContractedResolution.existsUnique_hom`: the lift of a map.
* `DerivedGeometry.exists_semifreeResolution_functor`.
-/

universe u

open CategoryTheory

namespace DerivedGeometry

namespace ContractedResolution

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k} {M N : DGModule A.obj}

/-- A map of modules, as a map with one input. -/
private def unary (f : M ⟶ N) : MultilinearMap (𝟙 A.obj) (fun _ : Fin 1 => M) {0} N :=
  MultilinearMap.ofSemilinear (𝟙 A.obj) (fun _ : Fin 1 => M) 0 rfl N f.toLinearMap.toAddMonoidHom
    f.map_mem f.toLinearMap.map_smul f.map_d

/-- Two maps of modules with the same values on homogeneous elements are equal. -/
private theorem hom_ext_homog {f g : M ⟶ N}
    (h : ∀ x : M.Homog, f.toLinearMap x.val = g.toLinearMap x.val) : f = g :=
  DGModule.hom_ext fun x => by
    induction x using M.induction_deg with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | homog n x hx => exact h ⟨n, x, hx⟩

/-- A map that keeps the generators in the combinations with scalar coefficients keeps these. -/
private theorem apply_mem_of_mem_scalarSpan {F G : SemifreeModule A.obj}
    (g : F.toDGModule ⟶ G.toDGModule) (h : ∀ i, g.toLinearMap (F.gen i).val ∈ G.scalarSpan)
    (x : F.basis →₀ A.obj.carrier) (hx : x ∈ F.scalarSpan) : g.toLinearMap x ∈ G.scalarSpan := by
  have hx' : x = ∑ i ∈ x.support, x i • (F.gen i).val :=
    x.sum_single.symm.trans (Finset.sum_congr rfl fun i _ => by
      change _ = x i • Finsupp.single i (1 : A.obj.carrier)
      rw [Finsupp.smul_single, smul_eq_mul, mul_one])
  rw [hx']
  refine (map_sum g.toLinearMap _ _).symm ▸ sum_mem fun i _ => ?_
  obtain ⟨c, hc⟩ := hx i
  rw [map_smul, ← hc]
  exact G.algebraMap_smul_mem_scalarSpan c (h i)

/-- **A map of modules has one lift** to contracted resolutions that keeps the combinations of
generators with scalar coefficients. -/
theorem existsUnique_hom (R : ContractedResolution M) (R' : ContractedResolution N) (f : M ⟶ N) :
    ∃! g : R.Q.toDGModule ⟶ R'.Q.toDGModule, g ≫ R'.map = R.map ≫ f ∧
      ∀ x ∈ R.Q.scalarSpan, g.toLinearMap x ∈ R'.Q.scalarSpan := by
  have key {g : R.Q.toDGModule ⟶ R'.Q.toDGModule} (h : g ≫ R'.map = R.map ≫ f)
      (hg : ∀ x ∈ R.Q.scalarSpan, g.toLinearMap x ∈ R'.Q.scalarSpan) :
      IsLift (fun _ : Fin 1 => R) R' (unary f) (unary g) :=
    ⟨fun x => congrArg (fun j => j.toLinearMap (x 0).val) h, fun i => hg _ (by
      rw [genTuple_of_mem i (Finset.mem_singleton_self 0)]
      exact R.Q.gen_mem_scalarSpan _)⟩
  obtain ⟨G, hG⟩ := exists_isLift (R := fun _ : Fin 1 => R) (R' := R') (unary f)
  obtain ⟨g, hmem, hsmul, hd, rfl⟩ := G.exists_eq_ofSemilinear rfl
  let g' : R.Q.toDGModule ⟶ R'.Q.toDGModule := ⟨⟨g.toAddHom, hsmul⟩, hmem, hd⟩
  have h₁ : g' ≫ R'.map = R.map ≫ f := hom_ext_homog fun x => hG.map_apply fun _ => x
  have h₂ : ∀ x ∈ R.Q.scalarSpan, g'.toLinearMap x ∈ R'.Q.scalarSpan :=
    apply_mem_of_mem_scalarSpan g' fun i => by
      have h : g (genTuple (M := fun _ : Fin 1 => R.Q) (S := {0}) (fun _ => i) 0).val ∈ _ :=
        hG.gen_mem fun _ => i
      rwa [genTuple_of_mem _ (Finset.mem_singleton_self 0)] at h
  exact ⟨g', ⟨h₁, h₂⟩, fun j ⟨h₁', h₂'⟩ => hom_ext_homog fun x =>
    congrArg (fun F => F.toFun fun _ => x) ((key h₁' h₂').eq (key h₁ h₂))⟩

end ContractedResolution

/-- **Functorial semifree resolutions** of the dg modules over a commutative dg algebra over a
field. -/
theorem exists_semifreeResolution_functor {k : Type u} [Field k] (A : CommDGAlgCat.{u} k) :
    ∃ (Q : DGModule A.obj ⥤ SemifreeModuleCat A.obj) (p : Q ⋙ inducedFunctor _ ⟶ 𝟭 _),
      ∀ M, DGModule.quasiIsomorphisms A.obj (p.app M) := by
  let R (M : DGModule A.obj) : ContractedResolution M := (exists_contractedResolution M).some
  choose q hq hu using fun (M N : DGModule A.obj) (f : M ⟶ N) => (R M).existsUnique_hom (R N) f
  have hid (M) : q M M (𝟙 M) = 𝟙 _ := (hu M M (𝟙 M) (𝟙 _)
    ⟨(Category.id_comp (R M).map).trans (Category.comp_id _).symm, fun _ h => h⟩).symm
  have hcomp {M N P} (f : M ⟶ N) (g : N ⟶ P) : q _ _ (f ≫ g) = q _ _ f ≫ q _ _ g :=
    (hu _ _ (f ≫ g) (q _ _ f ≫ q _ _ g) ⟨by
      rw [Category.assoc, (hq _ _ g).1, ← Category.assoc, (hq _ _ f).1, Category.assoc],
        fun x h => (hq _ _ g).2 _ ((hq _ _ f).2 x h)⟩).symm
  refine ⟨{ obj := fun M => (R M).Q
            map := fun f => InducedCategory.homMk (q _ _ f)
            map_id := fun M => InducedCategory.hom_ext (hid M)
            map_comp := fun f g => InducedCategory.hom_ext (hcomp f g) },
    { app := fun M => (R M).map, naturality := fun M N f => (hq M N f).1 }, fun M n =>
      ⟨fun y hy => ?_, fun x hx hb => ?_⟩⟩
  · obtain ⟨x, hx, hdx, rfl⟩ := (R M).exists_cycle_preimage hy.1 hy.2
    exact ⟨x, ⟨hx, hdx⟩, by rw [sub_self]; exact zero_mem _⟩
  · obtain ⟨w, hw, hdw⟩ := hb
    obtain ⟨z, hz, hdz⟩ := (R M).exists_primitive hx.1 hx.2 hw hdw
    exact ⟨z, hz, hdz⟩

end DerivedGeometry
