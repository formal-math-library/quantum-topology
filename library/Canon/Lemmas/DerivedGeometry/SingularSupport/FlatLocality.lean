import Canon.Lemmas.DerivedGeometry.SingularSupport.RelatedClassBaseChange
import Canon.Lemmas.DerivedGeometry.SingularSupport.SingularityMap
import Canon.Lemmas.DerivedGeometry.SingularSupport.Thick
import Canon.Lemmas.DerivedGeometry.SingularSupport.TotalHomFinite
import Canon.Lemmas.RingTheory.SupportAlongMap
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Singular support along flat maps

Let `φ : R → R'` be a map of semifree algebras whose singular codifferential is an isomorphism, so
that the singularities of `R'` map to those of `R`.  Base change carries the action of the
singularity ring on the maps of a semifree module to that on the maps of its base change, along this
map.  So when base change generates these maps, the singular support of the base change of a
coherent module lies over that of the module, and when moreover `φ` is flat on `H₀`, base change of
maps is bijective after tensoring and the related classes generate, every point of the singular
support over the image of `φ` has a point of that of the base change over it.

## Main results

* `DerivedGeometry.DG.totalHomBaseChange_smul`: base change of maps respects the actions.
* `DerivedGeometry.DG.mapSupport_baseChange_subset`: support in a locus ascends to its
  pullback.
* `DerivedGeometry.DG.mapSupport_subset_of_baseChange`: it descends along jointly surjective
  families.
-/

universe u

open CategoryTheory DerivedGeometry.DGModule

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R R' : CommDGAlgCat.{u} k}

/-- Base change of classes of maps respects composition. -/
theorem SemifreeModule.baseChangeHomHomology_homComp (φ : R ⟶ R')
    {F G H : SemifreeModule R.obj} {a b c : ℤ} (h : a + b = c)
    (y : homHomology G.toDGModule H.toDGModule b) (z : homHomology F.toDGModule G.toDGModule a) :
    SemifreeModule.baseChangeHomHomology φ F H c (homComp h y z) =
      homComp h (SemifreeModule.baseChangeHomHomology φ G H b y)
        (SemifreeModule.baseChangeHomHomology φ F G a z) := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective z
  have hc := comp_mem_homCycles h y.2 z.2
  refine congrArg homClass (Subtype.ext ?_)
  refine SemifreeModule.hom_ext_gen (φ := φ.hom)
    (SemifreeModule.homCyclesBaseChange φ F H c ⟨_, hc⟩).2.1
    (comp_mem_homCycles h (SemifreeModule.homCyclesBaseChange φ G H b y).2
      (SemifreeModule.homCyclesBaseChange φ F G a z).2).1 fun i => ?_
  exact (SemifreeModule.homBaseChange_toBaseChange hc.1 _).trans
    ((congrArg (SemifreeModule.homBaseChange (F := G) (G := H) φ.hom b y.1)
      (SemifreeModule.homBaseChange_toBaseChange z.2.1 _)).trans
        (SemifreeModule.homBaseChange_toBaseChange y.2.1 _)).symm

namespace DG

variable (φ : R ⟶ R') (F : SemifreeModule R.obj)

/-- Base change on the total modules of endomorphisms. -/
noncomputable def totalHomBaseChange :
    TotalHom F F →ₛₗ[(CommDGAlgCat.zeroHomologyMap φ).toRingHom]
      TotalHom (F.baseChange φ.hom) (F.baseChange φ.hom) where
  toFun := DirectSum.map fun n =>
    (SemifreeModule.baseChangeHomHomology φ F F n).toAddMonoidHom
  map_add' := map_add _
  map_smul' a x := DFinsupp.ext fun n => (SemifreeModule.baseChangeHomHomology φ F F n).map_smulₛₗ a
    ((show Π₀ n, homHomology F.toDGModule F.toDGModule n from x) n)

theorem totalHomBaseChange_of (n : ℤ) (y : homHomology F.toDGModule F.toDGModule n) :
    totalHomBaseChange φ F (DirectSum.of _ n y) =
      DirectSum.of _ n (SemifreeModule.baseChangeHomHomology φ F F n y) :=
  DirectSum.map_of _ n y

variable {φ F} in
/-- Base change of total modules is a base change if it is one in every degree. -/
theorem isSemilinearBaseChange_totalHom
    (h : ∀ n, (SemifreeModule.baseChangeHomHomology φ F F n).IsSemilinearBaseChange) :
    (totalHomBaseChange φ F).IsSemilinearBaseChange := by
  let := (CommDGAlgCat.zeroHomologyMap φ).toRingHom.toAlgebra
  let := fun n => Module.compHom
    (homHomology (F.baseChange φ.hom).toDGModule (F.baseChange φ.hom).toDGModule n)
    (CommDGAlgCat.zeroHomologyMap φ).toRingHom
  have : ∀ n, IsScalarTower (CommDGAlgCat.zeroHomology R) (CommDGAlgCat.zeroHomology R')
      (homHomology (F.baseChange φ.hom).toDGModule (F.baseChange φ.hom).toDGModule n) :=
    fun n => IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact IsBaseChange.directSum (ε := fun n =>
    { toFun := SemifreeModule.baseChangeHomHomology φ F F n
      map_add' := map_add _
      map_smul' := (SemifreeModule.baseChangeHomHomology φ F F n).map_smulₛₗ }) h

variable [Fact (IsSemifree R)] [Fact (IsSemifree R')]

/-- The hypothesis of a construction. -/
private abbrev Hypothesis {P : Prop} {β : Sort*} (_ : P → β) : Prop := P

variable {φ} in
/-- If the singular codifferential is an isomorphism, the map of singularity rings exists. -/
private theorem relatedMap (h : Function.Bijective (tangentClassMap φ)) :
    Hypothesis (@singularityMap k _ R R' _ _ φ) :=
  ⟨h.1, fun _ => h.2 _⟩

/-- Base change of maps carries the action of a class to that of a related class. -/
theorem totalHomBaseChange_ι_smul {ξ : DegreeTwoClass R} {ξ' : DegreeTwoClass R'}
    (hr : IsRelatedClass φ ξ ξ') (t : TotalHom F F) :
    totalHomBaseChange φ F
        (SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology R) (DegreeTwoClass R) ξ • t) =
      SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology R') (DegreeTwoClass R') ξ' •
        totalHomBaseChange φ F t := by
  induction t using DirectSum.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | add t t' ht ht' => rw [smul_add, map_add, ht, ht', map_add, smul_add]
  | of n y =>
    rw [ι_smul_of, totalHomBaseChange_of, totalHomBaseChange_of,
      SemifreeModule.baseChangeHomHomology_homComp, ι_smul_of,
      baseChangeHomHomology_contractAtiyah F hr]

/-- Base change of maps carries the action of the singularity ring to that of its image. -/
theorem totalHomBaseChange_smul (h : Function.Bijective (tangentClassMap φ))
    (s : SingularityRing R) (t : TotalHom F F) :
    totalHomBaseChange φ F (s • t) =
      singularityMap (relatedMap h) s • totalHomBaseChange φ F t := by
  induction s using SymmetricAlgebra.induction generalizing t with
  | algebraMap a =>
    rw [singularityMap_algebraMap]
    exact (congrArg _ (algebraMap_smul _ _ t)).trans
      (((totalHomBaseChange φ F).map_smulₛₗ _ t).trans (algebraMap_smul _ _ _).symm)
  | ι ξ =>
    obtain ⟨η, hη⟩ := h.2 (pullbackClass φ ξ)
    have hr := (isRelatedClass_iff_tangentClassMap φ).2 hη
    rw [singularityMap_ι (relatedMap h) hr]
    exact totalHomBaseChange_ι_smul φ F hr t
  | mul a b ha hb => rw [mul_smul, ha, hb, map_mul, mul_smul]
  | add a b ha hb => rw [add_smul, map_add, ha, hb, map_add, add_smul]

variable {φ F}

/-- If the related classes generate those of the target, the singularity ring of the source
generates that of the target. -/
theorem span_range_singularityMap (h : Function.Bijective (tangentClassMap φ))
    (hspan : Submodule.span (CommDGAlgCat.zeroHomology R')
      {ξ' : DegreeTwoClass R' | ∃ ξ, IsRelatedClass φ ξ ξ'} = ⊤) :
    Submodule.span (CommDGAlgCat.zeroHomology R')
      (Set.range (singularityMap (relatedMap h))) = ⊤ := by
  let V := Submodule.span (CommDGAlgCat.zeroHomology R')
    (Set.range (singularityMap (relatedMap h)))
  refine eq_top_iff.2 fun s hs => (?_ : s ∈ V)
  clear hs
  induction s using SymmetricAlgebra.induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact V.smul_mem r (Submodule.subset_span ⟨1, map_one _⟩)
  | ι ξ' =>
    refine (Submodule.span_le (p := V.comap (SymmetricAlgebra.ι _ _))).2 ?_
      (hspan ▸ Submodule.mem_top : ξ' ∈ Submodule.span _ _)
    rintro η ⟨ξ, hr⟩
    exact Submodule.subset_span ⟨_, singularityMap_ι (relatedMap h) hr⟩
  | mul a b ha hb =>
    have h' := Submodule.mul_mem_mul ha hb
    rw [Submodule.span_mul_span] at h'
    refine Submodule.span_mono ?_ h'
    rintro _ ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
    exact ⟨x * y, map_mul _ _ _⟩
  | add a b ha hb => exact add_mem ha hb

/-- The singular support of the base change of a coherent module lies over that of the module. -/
theorem mapSupport_baseChange_subset_preimage (hF : F.toDGModule.IsCoherent)
    (h : Function.Bijective (tangentClassMap φ))
    (hbc : ∀ n, (SemifreeModule.baseChangeHomHomology φ F F n).IsSemilinearBaseChange) :
    mapSupport (F.baseChange φ.hom) ⊆
      PrimeSpectrum.comap (singularityMap (relatedMap h)) ⁻¹' mapSupport F := fun q hq => by
  rw [mapSupport_eq_support hF]
  refine Module.comap_mem_support (totalHomBaseChange_smul φ F h) (eq_top_iff.2 fun y hy => ?_)
    (mapSupport_subset_support hq)
  clear hy
  obtain ⟨x, rfl⟩ := ((LinearMap.isSemilinearBaseChange_iff _).1
    (isSemilinearBaseChange_totalHom hbc)).2 y
  let := (CommDGAlgCat.zeroHomologyMap φ).toRingHom.toAlgebra
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | tmul s m => exact Submodule.smul_mem _ s (Submodule.subset_span ⟨m, rfl⟩)
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- Along a flat map every point of the singular support over the image of the map has a point of
that of the base change over it, if the base change is coherent. -/
theorem exists_mem_mapSupport_baseChange (hF : (F.baseChange φ.hom).toDGModule.IsCoherent)
    (hf : (CommDGAlgCat.zeroHomologyMap φ).toRingHom.Flat)
    (h : Function.Bijective (tangentClassMap φ))
    (hspan : Submodule.span (CommDGAlgCat.zeroHomology R')
      {ξ' : DegreeTwoClass R' | ∃ ξ, IsRelatedClass φ ξ ξ'} = ⊤)
    (hbc : ∀ n, (SemifreeModule.baseChangeHomHomology φ F F n).IsSemilinearBaseChange)
    {p : PrimeSpectrum (SingularityRing R)} (hp : p ∈ mapSupport F)
    (himage : PrimeSpectrum.comap (algebraMap (CommDGAlgCat.zeroHomology R) _) p ∈
      Set.range (PrimeSpectrum.comap (CommDGAlgCat.zeroHomologyMap φ).toRingHom)) :
    ∃ q ∈ mapSupport (F.baseChange φ.hom),
      PrimeSpectrum.comap (singularityMap (relatedMap h)) q = p := by
  rw [mapSupport_eq_support hF]
  exact Module.exists_mem_support_comap_eq (totalHomBaseChange_smul φ F h) hf
    (singularityMap_algebraMap (relatedMap h)) (span_range_singularityMap h hspan)
    (isSemilinearBaseChange_totalHom hbc) (mapSupport_subset_support hp) himage

/-- Singular support in a locus gives singular support of the base change in its pullback. -/
theorem mapSupport_baseChange_subset (hc : F.toDGModule.IsCoherent)
    (h : Function.Bijective (tangentClassMap φ))
    (hbc : ∀ n, (SemifreeModule.baseChangeHomHomology φ F F n).IsSemilinearBaseChange)
    {N : Set (PrimeSpectrum (SingularityRing R))} {N' : Set (PrimeSpectrum (SingularityRing R'))}
    (hN : ∀ q p, LiesOver φ q p → (q ∈ N' ↔ p ∈ N)) (hF : mapSupport F ⊆ N) :
    mapSupport (F.baseChange φ.hom) ⊆ N' := fun q hq =>
  (hN q _ ((liesOver_iff (relatedMap h)).2 rfl)).2
    (hF (mapSupport_baseChange_subset_preimage hc h hbc hq))

/-- Singular support in a locus descends along a family of flat maps jointly surjective on the
spectra of `H₀`. -/
theorem mapSupport_subset_of_baseChange {ι : Type*} {S : ι → CommDGAlgCat.{u} k}
    [∀ i, Fact (IsSemifree (S i))] (ψ : ∀ i, R ⟶ S i)
    (hc : ∀ i, (F.baseChange (ψ i).hom).toDGModule.IsCoherent)
    (hf : ∀ i, (CommDGAlgCat.zeroHomologyMap (ψ i)).toRingHom.Flat)
    (h : ∀ i, Function.Bijective (tangentClassMap (ψ i)))
    (hspan : ∀ i, Submodule.span (CommDGAlgCat.zeroHomology (S i))
      {ξ' : DegreeTwoClass (S i) | ∃ ξ, IsRelatedClass (ψ i) ξ ξ'} = ⊤)
    (hbc : ∀ i n, (SemifreeModule.baseChangeHomHomology (ψ i) F F n).IsSemilinearBaseChange)
    (hsurj : ∀ P : PrimeSpectrum (CommDGAlgCat.zeroHomology R), ∃ i, P ∈
      Set.range (PrimeSpectrum.comap (CommDGAlgCat.zeroHomologyMap (ψ i)).toRingHom))
    {N : Set (PrimeSpectrum (SingularityRing R))}
    {N' : ∀ i, Set (PrimeSpectrum (SingularityRing (S i)))}
    (hN : ∀ i q p, LiesOver (ψ i) q p → (q ∈ N' i ↔ p ∈ N))
    (hF : ∀ i, mapSupport (F.baseChange (ψ i).hom) ⊆ N' i) :
    mapSupport F ⊆ N := fun p hp => by
  obtain ⟨i, hi⟩ := hsurj (PrimeSpectrum.comap (algebraMap _ _) p)
  obtain ⟨q, hq, rfl⟩ :=
    exists_mem_mapSupport_baseChange (hc i) (hf i) (h i) (hspan i) (hbc i) hp hi
  exact (hN i q _ ((liesOver_iff (relatedMap (h i))).2 rfl)).1 (hF i hq)

end DG

end DerivedGeometry
