import Canon.Lemmas.DerivedGeometry.DGHom.FiniteMaps
import Canon.Lemmas.DerivedGeometry.SingularSupport.ActionLinear
import Canon.Lemmas.DerivedGeometry.SingularSupport.FiniteResolution
import Canon.Lemmas.DerivedGeometry.SingularSupport.Thick

/-!
# Transport along homotopy equivalences of semifree modules

Two semifree resolutions of one module are homotopy equivalent.  A homotopy equivalence of
semifree modules induces isomorphisms, linear over the ring of functions on the singularities, of
the total modules of maps, so it preserves singular support.  Hence a semifree module is perfect
exactly when it is a retract of a finite one up to homotopy, a coherent semifree module is
equivalent to one with finitely many generators in each degree, and the classes of degree two of
an algebra with perfect differentials of Tor amplitude `[0, 1]` form a finitely generated module.

## Main results

* `DerivedGeometry.SemifreeModule.exists_homComp_eq_homId`: two resolutions of one module.
* `DerivedGeometry.SemifreeModule.isPerfect_iff_isRetractOfFinite`: perfect semifree modules.
* `DerivedGeometry.DG.TotalHom.precompEquiv`, `DerivedGeometry.DG.TotalHom.postcompEquiv`.
* `DerivedGeometry.DG.mapSupport_eq_of_equiv`: invariance of singular support.
* `DerivedGeometry.DG.exists_finiteCells_equiv`: models of coherent semifree modules.
* `DerivedGeometry.DG.finite_degreeTwoClass`: finiteness of the classes of degree two.
-/

universe u

open CategoryTheory DirectSum

namespace DerivedGeometry

open DGModule

section Resolutions

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}

/-- A map that induces bijections on homology has the lifting property of a quasi-isomorphism. -/
theorem DGModule.InducesIsoOnHomology.isQuasiIsoMap {M N : DGModule R.obj}
    {f : homCycles M N 0} (hf : InducesIsoOnHomology f.1) : IsQuasiIsoMap f :=
  isQuasiIsoMap_of_homology f
    (fun n y hy =>
      let ⟨x, hx, h⟩ := (hf n).1 y hy
      ⟨x, hx, QuotientAddGroup.eq_iff_sub_mem.1 h⟩)
    fun n => (hf n).2

namespace SemifreeModule

/-- The identity of a semifree module is a semifree resolution of it. -/
theorem isSemifreeResolution_self (F : SemifreeModule R.obj) :
    IsSemifreeResolution F F.toDGModule :=
  ⟨AddMonoidHom.id _, (toHomCycle (𝟙 F.toDGModule)).2, fun _ =>
    ⟨fun y hy => ⟨y, hy, rfl⟩, fun _ _ h => h⟩⟩

/-- Two semifree resolutions of one module are homotopy equivalent. -/
theorem exists_homComp_eq_homId {M : DGModule R.obj} {Q F : SemifreeModule R.obj}
    (hQ : IsSemifreeResolution Q M) (hF : IsSemifreeResolution F M) :
    ∃ (a : homHomology F.toDGModule Q.toDGModule 0)
      (b : homHomology Q.toDGModule F.toDGModule 0),
      homComp (add_zero 0) a b = homId Q.toDGModule ∧
        homComp (add_zero 0) b a = homId F.toDGModule := by
  obtain ⟨f, hf, hfi⟩ := hQ
  obtain ⟨g, hg, hgi⟩ := hF
  have hfq := InducesIsoOnHomology.isQuasiIsoMap (f := ⟨f, hf⟩) hfi
  have hgq := InducesIsoOnHomology.isQuasiIsoMap (f := ⟨g, hg⟩) hgi
  obtain ⟨a, ha⟩ := (homComp_bijective (F := F) hfq 0).2 (homClass ⟨g, hg⟩)
  obtain ⟨b, hb⟩ := (homComp_bijective (F := Q) hgq 0).2 (homClass ⟨f, hf⟩)
  have hid : ∀ {S : SemifreeModule R.obj} (y : homHomology S.toDGModule M 0),
      homComp (add_zero 0) y (homId S.toDGModule) = y := fun y => by
    induction y using QuotientAddGroup.induction_on with
    | H y => exact congrArg homClass (Subtype.ext (AddMonoidHom.ext fun _ => rfl))
  refine ⟨a, b, (homComp_bijective hfq 0).1 ?_, (homComp_bijective hgq 0).1 ?_⟩
  · rw [homComp_assoc (hbc := add_zero 0) (h' := add_zero 0), ha, hb, hid]
  · rw [homComp_assoc (hbc := add_zero 0) (h' := add_zero 0), hb, ha, hid]

/-- A retract up to homotopy of a retract of a finite semifree module is one. -/
theorem IsRetractOfFinite.of_retract {Q F : SemifreeModule R.obj} (hQ : Q.IsRetractOfFinite)
    (i : homHomology F.toDGModule Q.toDGModule 0) (r : homHomology Q.toDGModule F.toDGModule 0)
    (h : homComp (add_zero 0) r i = homId F.toDGModule) : F.IsRetractOfFinite := by
  obtain ⟨i, rfl⟩ := QuotientAddGroup.mk_surjective i
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective r
  obtain ⟨P, hP, i', hi', r', hr', hP'⟩ := hQ
  refine ⟨P, hP, _, comp_mem_homCycles (add_zero 0) hi' i.2, _,
    comp_mem_homCycles (add_zero 0) r.2 hr', ?_⟩
  have h' := QuotientAddGroup.eq_iff_sub_mem.1 h.symm
  have e : AddMonoidHom.id _ - (r.1.comp r').comp (i'.comp i.1) =
      (AddMonoidHom.id _ - r.1.comp i.1) +
        (r.1.comp (AddMonoidHom.id _ - r'.comp i')).comp i.1 := by
    simp only [AddMonoidHom.comp_sub, AddMonoidHom.sub_comp, AddMonoidHom.comp_id,
      AddMonoidHom.comp_assoc]
    abel
  rw [e]
  exact add_mem (AddSubgroup.mem_addSubgroupOf.1 h')
    (comp_boundary_left (add_zero 0) (comp_boundary_right (add_zero 0) r.2 hP') i.2)

/-- A semifree module is perfect exactly when it is a retract up to homotopy of a semifree module
on finitely many generators. -/
theorem isPerfect_iff_isRetractOfFinite (F : SemifreeModule R.obj) :
    F.toDGModule.IsPerfect ↔ F.IsRetractOfFinite := by
  refine ⟨fun ⟨Q, hQ, hfin⟩ => ?_, fun h => ⟨F, F.isSemifreeResolution_self, h⟩⟩
  obtain ⟨a, b, -, hba⟩ := exists_homComp_eq_homId hQ F.isSemifreeResolution_self
  exact hfin.of_retract a b hba

end SemifreeModule

end Resolutions

namespace DG

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {F F' G G' : SemifreeModule R.obj}

namespace TotalHom

/-- Composition before two maps whose composite is the identity gives the same class back. -/
theorem precomp_precomp {f : homHomology F'.toDGModule F.toDGModule 0}
    {g : homHomology F.toDGModule F'.toDGModule 0}
    (hfg : homComp (add_zero 0) f g = homId F.toDGModule) (x : TotalHom F G) :
    precomp g (precomp f x) = x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | of n y =>
    rw [precomp_of, precomp_of, ← homComp_assoc (hab := add_zero 0) (h := zero_add n), hfg,
      homComp_homId_right]

/-- Composition after two maps whose composite is the identity gives the same class back. -/
theorem postcomp_postcomp {f : homHomology G'.toDGModule G.toDGModule 0}
    {g : homHomology G.toDGModule G'.toDGModule 0}
    (hfg : homComp (add_zero 0) f g = homId G.toDGModule) (x : TotalHom F G) :
    postcomp f (postcomp g x) = x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | of n y =>
    rw [postcomp_of, postcomp_of, homComp_assoc (hbc := add_zero 0) (h' := add_zero n), hfg,
      homComp_homId_left]

/-- A homotopy equivalence of sources, on the total modules. -/
noncomputable def precompEquiv [Fact (IsSemifree R)] (f : homHomology F'.toDGModule F.toDGModule 0)
    (g : homHomology F.toDGModule F'.toDGModule 0)
    (hfg : homComp (add_zero 0) f g = homId F.toDGModule)
    (hgf : homComp (add_zero 0) g f = homId F'.toDGModule) :
    TotalHom F G ≃ₗ[SingularityRing R] TotalHom F' G where
  toFun := precomp f
  map_add' := map_add _
  map_smul' := precomp_smul f
  invFun := precomp g
  left_inv := precomp_precomp hfg
  right_inv := precomp_precomp hgf

/-- A homotopy equivalence of targets, on the total modules. -/
noncomputable def postcompEquiv [Fact (IsSemifree R)] (f : homHomology G'.toDGModule G.toDGModule 0)
    (g : homHomology G.toDGModule G'.toDGModule 0)
    (hfg : homComp (add_zero 0) f g = homId G.toDGModule)
    (hgf : homComp (add_zero 0) g f = homId G'.toDGModule) :
    TotalHom F G ≃ₗ[SingularityRing R] TotalHom F G' where
  toFun := postcomp g
  map_add' := map_add _
  map_smul' := postcomp_smul g
  invFun := postcomp f
  left_inv := postcomp_postcomp hfg
  right_inv := postcomp_postcomp hgf

/-- Finiteness of the total module passes along homotopy equivalences on both sides. -/
theorem finite_of_equiv [Fact (IsSemifree R)] [Module.Finite (SingularityRing R) (TotalHom F G)]
    (f : homHomology F'.toDGModule F.toDGModule 0) (g : homHomology F.toDGModule F'.toDGModule 0)
    (hfg : homComp (add_zero 0) f g = homId F.toDGModule)
    (hgf : homComp (add_zero 0) g f = homId F'.toDGModule)
    (f' : homHomology G'.toDGModule G.toDGModule 0) (g' : homHomology G.toDGModule G'.toDGModule 0)
    (hfg' : homComp (add_zero 0) f' g' = homId G.toDGModule)
    (hgf' : homComp (add_zero 0) g' f' = homId G'.toDGModule) :
    Module.Finite (SingularityRing R) (TotalHom F' G') :=
  Module.Finite.equiv
    ((precompEquiv f g hfg hgf).trans (postcompEquiv f' g' hfg' hgf'))

end TotalHom

/-- Homotopy equivalent semifree modules have the same singular support. -/
theorem mapSupport_eq_of_equiv [Fact (IsSemifree R)]
    (f : homHomology F'.toDGModule F.toDGModule 0) (g : homHomology F.toDGModule F'.toDGModule 0)
    (hfg : homComp (add_zero 0) f g = homId F.toDGModule)
    (hgf : homComp (add_zero 0) g f = homId F'.toDGModule) :
    mapSupport F = mapSupport F' :=
  (mapSupport_subset_of_retract (add_zero 0) g f hfg).antisymm
    (mapSupport_subset_of_retract (add_zero 0) f g hgf)

/-- A coherent semifree module is homotopy equivalent to one with finitely many generators in each
degree, bounded below, with homology bounded above. -/
theorem exists_finiteCells_equiv [IsNoetherianRing R.zeroHomology]
    (hR : ∀ e < 0, R.obj.deg e = ⊥) (hfin : ∀ n, (DGModule.self R.obj).HasFiniteHomology n)
    (hF : F.toDGModule.IsCoherent) :
    ∃ F' : SemifreeModule R.obj, (∀ q, {i | F'.degree i = q}.Finite) ∧
      (∃ a, ∀ i, a ≤ F'.degree i) ∧
      (∃ b, ∀ n, b < n → F'.toDGModule.HomologyVanishes n) ∧
        ∃ (f : homHomology F'.toDGModule F.toDGModule 0)
          (g : homHomology F.toDGModule F'.toDGModule 0),
          homComp (add_zero 0) f g = homId F.toDGModule ∧
            homComp (add_zero 0) g f = homId F'.toDGModule := by
  obtain ⟨⟨a, b, hab⟩, hfinF⟩ := hF
  obtain ⟨F', hcells, hlow, hres⟩ := exists_finiteCells_resolution hR hfin F.toDGModule
    (fun n hn => hab n (Or.inl hn)) hfinF
  obtain ⟨f, g, hfg, hgf⟩ :=
    SemifreeModule.exists_homComp_eq_homId F.isSemifreeResolution_self hres
  refine ⟨F', hcells, ⟨a, hlow⟩, ⟨b, fun n hn => ?_⟩, f, g, hfg, hgf⟩
  obtain ⟨i, rfl⟩ := QuotientAddGroup.mk_surjective f
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective g
  exact HomologyVanishes.of_retract (add_zero 0) i r hgf (by
    rw [add_zero]
    exact hab n (Or.inr hn))

/-- The classes of degree two of an algebra whose differentials are perfect of Tor amplitude
`[0, 1]` form a finitely generated module over the homology of degree zero. -/
theorem finite_degreeTwoClass [Fact (IsSemifree R)] [Algebra ℚ k] [IsNoetherianRing k]
    (G : FreeGenerators R) [Algebra.FiniteType k R.zeroHomology]
    (hA : IsPerfectOfTorAmplitude (differentials R) 0 1) :
    Module.Finite R.zeroHomology (DegreeTwoClass R) := by
  have : IsNoetherianRing R.zeroHomology := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨Q, hQ, hret, -⟩ := id hA
  let t := toHomCycle G.toDifferentials
  let s := toHomCycle G.ofDifferentials
  have hts : t.1.comp s.1 = AddMonoidHom.id _ := AddMonoidHom.ext G.combineD_coordinates
  have hst : s.1.comp t.1 = AddMonoidHom.id _ := AddMonoidHom.ext G.coordinates_combineD
  have ht : IsSemifreeResolution G.differentialsModule (differentials R) := by
    refine ⟨t.1, t.2, fun n => ⟨fun y hy => ⟨s.1 y, ?_, ?_⟩, fun x _ hx => ?_⟩⟩
    · simpa using apply_mem_cycles s hy
    · rw [show t.1 (s.1 y) = y from DFunLike.congr_fun hts y]
    · rw [show x = s.1 (t.1 x) from (DFunLike.congr_fun hst x).symm]
      simpa using apply_mem_boundaries s hx
  obtain ⟨a, b, -, hba⟩ := SemifreeModule.exists_homComp_eq_homId hQ ht
  have := (hret.of_retract a b hba).finite_homHomology
    (W := DGModule.self R.obj) (fun n => hasFiniteHomology_self
      (finite_homologyModule_of_isPerfectOfTorAmplitude G hA n)) (-1)
  exact Module.Finite.of_injective (precompClass t (-1))
    (injective_precompClass (i := s) (r := t)
      (by rw [hts, sub_self]; exact zero_mem _) (-1))

end DG

end DerivedGeometry
